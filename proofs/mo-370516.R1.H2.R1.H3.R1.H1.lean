import OMAReductions.R_mo_370516_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_370516_R1_H2_R1_H3_R1_H1

open OMA.S_mo_370516
open scoped BigOperators TensorProduct

/-! ### Section 1: Algebraic reals and square roots -/

noncomputable def AlgReal : IntermediateField ℚ ℝ :=
  Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
    (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)

lemma algReal_isIntegral (a : AlgReal) : IsIntegral ℚ a :=
  (IntermediateField.isIntegral_iff).mpr a.2

lemma sqrt_mem_algReal {x : AlgReal} (hx : 0 ≤ (x : ℝ)) : Real.sqrt (x : ℝ) ∈ AlgReal := by
  have h1 : IsIntegral AlgReal (Real.sqrt (x : ℝ)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C x, Polynomial.monic_X_pow_sub_C x (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change (Real.sqrt (x : ℝ)) ^ 2 - (x : ℝ) = 0
    rw [Real.sq_sqrt hx, sub_self]
  have : Algebra.IsIntegral ℚ AlgReal := ⟨algReal_isIntegral⟩
  exact isIntegral_trans (Real.sqrt (x : ℝ)) h1

noncomputable def algSqrt (x : AlgReal) (hx : 0 ≤ (x : ℝ)) : AlgReal :=
  ⟨Real.sqrt (x : ℝ), sqrt_mem_algReal hx⟩

lemma algSqrt_coe (x : AlgReal) (hx : 0 ≤ (x : ℝ)) :
    ((algSqrt x hx : AlgReal) : ℝ) = Real.sqrt (x : ℝ) := rfl

lemma algReal_ext {a b : AlgReal} (h : (a : ℝ) = (b : ℝ)) : a = b := Subtype.ext h

/-! ### Section 2: Concrete Grothendieck group X = P(K) / Prisms(K) -/

def ot (x y z : ℝ) : RTet :=
  ![![0, 0, 0], ![x, 0, 0], ![x, y, 0], ![x, y, z]]

def AlgTetR : Type :=
  { t : RTet // (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0 }

def applyIsoTet (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (t : RTet) : RTet :=
  fun i => applyIso R b (t i)

def IsAlgIso (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) : Prop :=
  IsOrthogonal R ∧ (∀ i j, R i j ∈ AlgReal) ∧ (∀ i, b i ∈ AlgReal)

def dj (A B : Set R3) : Prop :=
  Disjoint (interior A) (interior B)

def prismTet1 (A B C w : R3) : RTet :=
  ![A, B, C, fun j => C j + w j]

def prismTet2 (A B C w : R3) : RTet :=
  ![A, B, fun j => B j + w j, fun j => C j + w j]

def prismTet3 (A B C w : R3) : RTet :=
  ![A, fun j => A j + w j, fun j => B j + w j, fun j => C j + w j]

lemma det_applyIsoTet {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b : R3) (t : RTet) :
    |tetDet (applyIsoTet R b t)| = |tetDet t| := by
  have hM : (Matrix.of fun i j : Fin 3 => applyIsoTet R b t i.succ j - applyIsoTet R b t 0 j) =
      (Matrix.of fun i j : Fin 3 => t i.succ j - t 0 j) * R.transpose := by
    ext i j
    simp only [applyIsoTet, applyIso, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hdetR : |R.det| = 1 := by
    have h1 : (R.transpose * R).det = 1 := by rw [hR, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    have hsq : R.det ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  unfold tetDet
  rw [hM, Matrix.det_mul, Matrix.det_transpose, abs_mul, hdetR, mul_one]

lemma tetDet_ne_zero_applyIsoTet {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b : R3)
    {t : RTet} (ht : tetDet t ≠ 0) : tetDet (applyIsoTet R b t) ≠ 0 := by
  intro h0
  have := det_applyIsoTet hR b t
  rw [h0, abs_zero] at this
  exact ht (abs_eq_zero.mp this.symm)

lemma applyIsoTet_mem_alg {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3} (hiso : IsAlgIso R b)
    {t : RTet} (ht : ∀ i j, t i j ∈ AlgReal) :
    ∀ i j, applyIsoTet R b t i j ∈ AlgReal := by
  intro i j
  simp only [applyIsoTet, applyIso]
  refine AlgReal.add_mem ?_ (hiso.2.2 j)
  refine AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hiso.2.1 j k) (ht i k)

def algIsoAct (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (hiso : IsAlgIso R b) (t : AlgTetR) :
    AlgTetR :=
  ⟨applyIsoTet R b t.1, applyIsoTet_mem_alg hiso t.2.1,
    tetDet_ne_zero_applyIsoTet hiso.1 b t.2.2⟩

noncomputable def SubRelGen : Set (AlgTetR →₀ ℤ) :=
  { x | ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (hiso : IsAlgIso R b) (t : AlgTetR),
      x = Finsupp.single (algIsoAct R b hiso t) 1 - Finsupp.single t 1 } ∪
  { x | ∃ (P Q : List AlgTetR),
      P.Pairwise (fun a b => dj (tetSet a.1) (tetSet b.1)) ∧
      Q.Pairwise (fun a b => dj (tetSet a.1) (tetSet b.1)) ∧
      (⋃ t ∈ P, tetSet t.1) = (⋃ t ∈ Q, tetSet t.1) ∧
      x = (P.map fun t => Finsupp.single t 1).sum - (Q.map fun t => Finsupp.single t 1).sum }

noncomputable def PrismGen : Set (AlgTetR →₀ ℤ) :=
  { x | ∃ (A B C w : R3) (t1 t2 t3 : AlgTetR),
      t1.1 = prismTet1 A B C w ∧
      t2.1 = prismTet2 A B C w ∧
      t3.1 = prismTet3 A B C w ∧
      x = Finsupp.single t1 1 + Finsupp.single t2 1 + Finsupp.single t3 1 }

noncomputable def SubRel : AddSubgroup (AlgTetR →₀ ℤ) := AddSubgroup.closure SubRelGen
noncomputable def PrismSub : AddSubgroup (AlgTetR →₀ ℤ) := AddSubgroup.closure PrismGen

abbrev X : Type := (AlgTetR →₀ ℤ) ⧸ (SubRel ⊔ PrismSub)

noncomputable def clsAlg (t : AlgTetR) : X :=
  QuotientAddGroup.mk (Finsupp.single t 1)

noncomputable def cls (t : RTet) : X := by
  classical
  exact if h : (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0 then clsAlg ⟨t, h⟩ else 0

lemma cls_of_alg (t : AlgTetR) : cls t.1 = clsAlg t := by
  unfold cls
  rw [dif_pos t.2]
  rfl

lemma clsAlg_iso {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3} (hiso : IsAlgIso R b) (t : AlgTetR) :
    clsAlg (algIsoAct R b hiso t) = clsAlg t := by
  unfold clsAlg
  rw [QuotientAddGroup.eq]
  have hmem : Finsupp.single (algIsoAct R b hiso t) (1 : ℤ) - Finsupp.single t 1 ∈ SubRel ⊔ PrismSub := by
    refine AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ?_)
    exact Or.inl ⟨R, b, hiso, t, rfl⟩
  have hneg := (SubRel ⊔ PrismSub).neg_mem hmem
  simpa [sub_eq_add_neg, add_comm] using hneg

lemma cls_iso {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3} (hiso : IsAlgIso R b) {t : RTet}
    (ht1 : ∀ i j, t i j ∈ AlgReal) (ht2 : tetDet t ≠ 0) :
    cls (applyIsoTet R b t) = cls t := by
  let ta : AlgTetR := ⟨t, ht1, ht2⟩
  have h1 : cls (applyIsoTet R b t) = clsAlg (algIsoAct R b hiso ta) :=
    cls_of_alg (algIsoAct R b hiso ta)
  rw [h1, clsAlg_iso hiso ta, ← cls_of_alg ta]

lemma clsAlg_dissect {P Q : List AlgTetR}
    (hP : P.Pairwise (fun a b => dj (tetSet a.1) (tetSet b.1)))
    (hQ : Q.Pairwise (fun a b => dj (tetSet a.1) (tetSet b.1)))
    (hU : (⋃ t ∈ P, tetSet t.1) = (⋃ t ∈ Q, tetSet t.1)) :
    (P.map clsAlg).sum = (Q.map clsAlg).sum := by
  have hmap : ∀ L : List AlgTetR,
      (L.map clsAlg).sum = QuotientAddGroup.mk ((L.map fun t => Finsupp.single t (1 : ℤ)).sum) := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, clsAlg]
      rfl
  rw [hmap P, hmap Q, QuotientAddGroup.eq]
  have hmem : (P.map fun t => Finsupp.single t (1 : ℤ)).sum -
      (Q.map fun t => Finsupp.single t 1).sum ∈ SubRel ⊔ PrismSub := by
    refine AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ?_)
    exact Or.inr ⟨P, Q, hP, hQ, hU, rfl⟩
  have hneg := (SubRel ⊔ PrismSub).neg_mem hmem
  simpa [sub_eq_add_neg, add_comm] using hneg

lemma clsAlg_prism (A B C w : R3) (t1 t2 t3 : AlgTetR)
    (h1 : t1.1 = prismTet1 A B C w) (h2 : t2.1 = prismTet2 A B C w)
    (h3 : t3.1 = prismTet3 A B C w) :
    clsAlg t1 + clsAlg t2 + clsAlg t3 = 0 := by
  change QuotientAddGroup.mk (Finsupp.single t1 1 + Finsupp.single t2 1 + Finsupp.single t3 1) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨A, B, C, w, t1, t2, t3, h1, h2, h3, rfl⟩)

lemma clsAlg_eq_of_tetSet {t1 t2 : AlgTetR} (h : tetSet t1.1 = tetSet t2.1) :
    clsAlg t1 = clsAlg t2 := by
  have hd := clsAlg_dissect (P := [t1]) (Q := [t2]) (by simp) (by simp) (by simpa using h)
  simpa using hd

lemma cls_perm {t1 t2 : AlgTetR} (h : Set.range t1.1 = Set.range t2.1) :
    clsAlg t1 = clsAlg t2 :=
  clsAlg_eq_of_tetSet (by simp [tetSet, h])

/-! ### Section 3: Standard simplex and affine homeomorphism toolkit -/

def stdOt : RTet := ot 1 1 1

def stdSet : Set R3 := { x | 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 }
def stdOpen : Set R3 := { x | 0 < x 2 ∧ x 2 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1 }

lemma tetSet_stdOt : tetSet stdOt = stdSet := by
  ext x
  constructor
  · intro hx
    have hconv : Convex ℝ stdSet := by
      intro a ha b hb s t hs ht hst
      rcases ha with ⟨ha1, ha2, ha3, ha4⟩
      rcases hb with ⟨hb1, hb2, hb3, hb4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change 0 ≤ s * a 2 + t * b 2; nlinarith
      · change s * a 2 + t * b 2 ≤ s * a 1 + t * b 1; nlinarith
      · change s * a 1 + t * b 1 ≤ s * a 0 + t * b 0; nlinarith
      · change s * a 0 + t * b 0 ≤ 1; nlinarith
    have hsub : Set.range stdOt ⊆ stdSet := by
      rintro y ⟨i, rfl⟩
      fin_cases i <;> simp [stdOt, ot, stdSet]
    exact convexHull_min hsub hconv hx
  · rintro ⟨h1, h2, h3, h4⟩
    rw [tetSet, convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, ![1 - x 0, x 0 - x 1, x 1 - x 2, x 2], ?_, ?_, ?_⟩
    · intro i _; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_four])]
      ext j
      fin_cases j <;> simp [Fin.sum_univ_four, stdOt, ot]

lemma interior_stdSet : interior stdSet = stdOpen := by
  have hopen : IsOpen stdOpen := by
    have h0 : IsOpen { x : R3 | (0 : ℝ) < x 2 } := isOpen_lt continuous_const (continuous_apply 2)
    have h1 : IsOpen { x : R3 | x 2 < x 1 } := isOpen_lt (continuous_apply 2) (continuous_apply 1)
    have h2 : IsOpen { x : R3 | x 1 < x 0 } := isOpen_lt (continuous_apply 1) (continuous_apply 0)
    have h3 : IsOpen { x : R3 | x 0 < (1 : ℝ) } := isOpen_lt (continuous_apply 0) continuous_const
    exact h0.inter (h1.inter (h2.inter h3))
  have hsub : stdOpen ⊆ stdSet := fun x ⟨a, b, c, d⟩ => ⟨a.le, b.le, c.le, d.le⟩
  apply Set.Subset.antisymm _ (interior_maximal hsub hopen)
  intro x hx
  have hmem := interior_subset hx
  obtain ⟨ε, hε, hball0⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hball : Metric.ball x ε ⊆ stdSet := hball0.trans interior_subset
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hle; push_neg at hle
    have h0 : x 2 = 0 := le_antisymm hle hmem.1
    let y : R3 := ![x 0, x 1, -(ε / 2)]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · change dist (y 0) (x 0) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 1) (x 1) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 2) (x 2) < ε
        simp only [y, Real.dist_eq, h0, sub_zero, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, abs_neg, abs_of_pos (half_pos hε)]; linarith
    have := (hball hy).1
    simp [y] at this; linarith
  · by_contra hle; push_neg at hle
    have h0 : x 2 = x 1 := le_antisymm hmem.2.1 hle
    let y : R3 := ![x 0, x 1, x 1 + ε / 2]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · change dist (y 0) (x 0) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 1) (x 1) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 2) (x 2) < ε
        simp only [y, Real.dist_eq, h0, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
    have := (hball hy).2.1
    simp [y] at this; linarith
  · by_contra hle; push_neg at hle
    have h0 : x 1 = x 0 := le_antisymm hmem.2.2.1 hle
    let y : R3 := ![x 0, x 0 + ε / 2, x 2]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · change dist (y 0) (x 0) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 1) (x 1) < ε
        rw [Real.dist_eq, h0]
        change |x 0 + ε / 2 - x 0| < ε
        rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
      · change dist (y 2) (x 2) < ε; simp [y, Real.dist_eq, hε]
    have := (hball hy).2.2.1
    simp [y] at this; linarith
  · by_contra hle; push_neg at hle
    have h0 : x 0 = 1 := le_antisymm hmem.2.2.2 hle
    let y : R3 := ![1 + ε / 2, x 1, x 2]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · change dist (y 0) (x 0) < ε
        simp only [y, Real.dist_eq, h0, Matrix.cons_val_zero,
          add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
      · change dist (y 1) (x 1) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 2) (x 2) < ε; simp [y, Real.dist_eq, hε]
    have := (hball hy).2.2.2
    simp [y] at this; linarith

def tetStepMat (t : RTet) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![t 1 i - t 0 i, t 2 i - t 1 i, t 3 i - t 2 i] j

lemma det_tetStepMat (t : RTet) : (tetStepMat t).det = tetDet t := by
  unfold tetStepMat tetDet
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

noncomputable def tetAffEquiv (t : RTet) (ht : tetDet t ≠ 0) : R3 ≃ᵃ[ℝ] R3 :=
  let M := tetStepMat t
  have hdet : M.det ≠ 0 := by rw [det_tetStepMat]; exact ht
  let L : R3 ≃ₗ[ℝ] R3 := Matrix.toLin' M |>.equivOfDetNeZero (by simpa [LinearMap.det_toLin'] using hdet)
  L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ R3 (t 0))

lemma tetAffEquiv_apply (t : RTet) (ht : tetDet t ≠ 0) (x : R3) :
    tetAffEquiv t ht x = (tetStepMat t).mulVec x + t 0 := by
  ext i
  simp [tetAffEquiv, Matrix.toLin'_apply, add_comm]

lemma tetAffEquiv_stdOt (t : RTet) (ht : tetDet t ≠ 0) (i : Fin 4) :
    tetAffEquiv t ht (stdOt i) = t i := by
  rw [tetAffEquiv_apply]
  ext j
  fin_cases i <;>
    simp [stdOt, ot, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma image_tetSet_affEquiv (e : R3 ≃ᵃ[ℝ] R3) (t : RTet) :
    e '' tetSet t = tetSet (fun i => e (t i)) := by
  unfold tetSet
  change e.toAffineMap '' convexHull ℝ (Set.range t) = _
  rw [AffineMap.image_convexHull (f := e.toAffineMap), ← Set.range_comp]
  rfl

lemma image_interior_affEquiv (e : R3 ≃ᵃ[ℝ] R3) (S : Set R3) :
    e '' interior S = interior (e '' S) := by
  let h : R3 ≃ₜ R3 := e.toContinuousAffineEquiv.toHomeomorph
  exact h.image_interior S

lemma tetAffEquiv_image_stdSet (t : RTet) (ht : tetDet t ≠ 0) :
    tetAffEquiv t ht '' stdSet = tetSet t := by
  rw [← tetSet_stdOt, image_tetSet_affEquiv]
  congr 1
  funext i
  exact tetAffEquiv_stdOt t ht i

lemma tetAffEquiv_image_stdOpen (t : RTet) (ht : tetDet t ≠ 0) :
    tetAffEquiv t ht '' stdOpen = interior (tetSet t) := by
  rw [← interior_stdSet, image_interior_affEquiv, tetAffEquiv_image_stdSet]

lemma affEquiv_preserves_dj (e : R3 ≃ᵃ[ℝ] R3) {A B : Set R3} (h : dj A B) :
    dj (e '' A) (e '' B) := by
  unfold dj at *
  rw [← image_interior_affEquiv, ← image_interior_affEquiv]
  exact Set.disjoint_image_of_injective e.injective h

/-- Helper: verify tetSet = S and interior(tetSet) = Sopen via an explicit inverse affine map to stdOt. -/
lemma tetSet_and_interior_of_mem {t : RTet} (ht : tetDet t ≠ 0) {S Sopen : Set R3}
    (hS : ∀ x, x ∈ S ↔ (tetAffEquiv t ht).symm x ∈ stdSet)
    (hO : ∀ x, x ∈ Sopen ↔ (tetAffEquiv t ht).symm x ∈ stdOpen) :
    tetSet t = S ∧ interior (tetSet t) = Sopen := by
  have hmem : ∀ (U : Set R3) (x : R3), x ∈ tetAffEquiv t ht '' U ↔ (tetAffEquiv t ht).symm x ∈ U := by
    intro U x
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨(tetAffEquiv t ht).symm x, hx, (tetAffEquiv t ht).apply_symm_apply x⟩
  constructor
  · rw [← tetAffEquiv_image_stdSet t ht]
    ext x
    rw [hmem, hS]
  · rw [← tetAffEquiv_image_stdOpen t ht]
    ext x
    rw [hmem, hO]

/-! ### Section 4: Homothety and Module AlgReal X -/

def scaleTet (c : ℝ) (t : RTet) : RTet :=
  fun i j => c * t i j

lemma tetDet_scaleTet (c : ℝ) (t : RTet) :
    tetDet (scaleTet c t) = c ^ 3 * tetDet t := by
  unfold tetDet scaleTet
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

lemma scaleTet_mem_alg (c : AlgReal) {t : RTet} (ht : ∀ i j, t i j ∈ AlgReal) :
    ∀ i j, scaleTet (c : ℝ) t i j ∈ AlgReal :=
  fun i j => AlgReal.mul_mem c.2 (ht i j)

def scaleAlgTet (c : AlgReal) (hc : (c : ℝ) ≠ 0) (t : AlgTetR) : AlgTetR :=
  ⟨scaleTet c t.1, scaleTet_mem_alg c t.2.1, by
    rw [tetDet_scaleTet]
    exact mul_ne_zero (pow_ne_zero 3 hc) t.2.2⟩

noncomputable def scaleHomF (c : AlgReal) (hc : (c : ℝ) ≠ 0) : (AlgTetR →₀ ℤ) →+ (AlgTetR →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (scaleAlgTet c hc)

noncomputable def scaleAffEquiv (c : ℝ) (hc : c ≠ 0) : R3 ≃ᵃ[ℝ] R3 :=
  (LinearEquiv.smulOfUnit (Units.mk0 c hc) (M := R3)).toAffineEquiv

lemma scaleHomF_preserves_SubRel (c : AlgReal) (hc : (c : ℝ) ≠ 0) :
    SubRel ≤ SubRel.comap (scaleHomF c hc) := by
  rw [SubRel, AddSubgroup.closure_le]
  intro x hx
  show scaleHomF c hc x ∈ AddSubgroup.closure SubRelGen
  rcases hx with ⟨R, b, hiso, t, rfl⟩ | ⟨P, Q, hP, hQ, hU, rfl⟩
  · refine AddSubgroup.subset_closure (Or.inl ?_)
    let b' : R3 := fun j => (c : ℝ) * b j
    have hiso' : IsAlgIso R b' := ⟨hiso.1, hiso.2.1, fun j => AlgReal.mul_mem c.2 (hiso.2.2 j)⟩
    refine ⟨R, b', hiso', scaleAlgTet c hc t, ?_⟩
    simp only [scaleHomF, map_sub, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    congr 2
    apply Subtype.ext
    funext i j
    simp only [scaleAlgTet, algIsoAct, scaleTet, applyIsoTet, applyIso, b']
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · refine AddSubgroup.subset_closure (Or.inr ?_)
    let e := scaleAffEquiv c hc
    refine ⟨P.map (scaleAlgTet c hc), Q.map (scaleAlgTet c hc), ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine hP.imp fun {a b} hab => ?_
      change dj (tetSet (fun i => e (a.1 i))) (tetSet (fun i => e (b.1 i)))
      rw [← image_tetSet_affEquiv, ← image_tetSet_affEquiv]
      exact affEquiv_preserves_dj e hab
    · rw [List.pairwise_map]
      refine hQ.imp fun {a b} hab => ?_
      change dj (tetSet (fun i => e (a.1 i))) (tetSet (fun i => e (b.1 i)))
      rw [← image_tetSet_affEquiv, ← image_tetSet_affEquiv]
      exact affEquiv_preserves_dj e hab
    · have himg : ∀ L : List AlgTetR,
          (⋃ t ∈ L.map (scaleAlgTet c hc), tetSet t.1) = e '' (⋃ t ∈ L, tetSet t.1) := by
        intro L
        induction L with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.mem_cons, Set.iUnion_iUnion_eq_or_left, Set.image_union, ih]
          congr 1
          exact (image_tetSet_affEquiv e a.1).symm
      rw [himg P, himg Q, hU]
    · have hsum : ∀ L : List AlgTetR,
          scaleHomF c hc ((L.map fun t => Finsupp.single t (1 : ℤ)).sum) =
            ((L.map (scaleAlgTet c hc)).map fun t => Finsupp.single t (1 : ℤ)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.map_cons, List.sum_cons]
          congr 1
          simp [scaleHomF]
      rw [map_sub, hsum P, hsum Q]

lemma scaleHomF_preserves_PrismSub (c : AlgReal) (hc : (c : ℝ) ≠ 0) :
    PrismSub ≤ PrismSub.comap (scaleHomF c hc) := by
  rw [PrismSub, AddSubgroup.closure_le]
  intro x hx
  show scaleHomF c hc x ∈ AddSubgroup.closure PrismGen
  rcases hx with ⟨A, B, C, w, t1, t2, t3, h1, h2, h3, rfl⟩
  refine AddSubgroup.subset_closure ⟨fun j => c * A j, fun j => c * B j, fun j => c * C j,
    fun j => c * w j, scaleAlgTet c hc t1, scaleAlgTet c hc t2, scaleAlgTet c hc t3, ?_, ?_, ?_, ?_⟩
  · funext i j; simp only [scaleAlgTet, scaleTet, h1, prismTet1]; fin_cases i <;> simp [mul_add]
  · funext i j; simp only [scaleAlgTet, scaleTet, h2, prismTet2]; fin_cases i <;> simp [mul_add]
  · funext i j; simp only [scaleAlgTet, scaleTet, h3, prismTet3]; fin_cases i <;> simp [mul_add]
  · simp [scaleHomF, map_add, Finsupp.mapDomain_single]

noncomputable def homPos (c : AlgReal) (hc : 0 < (c : ℝ)) : X →+ X :=
  QuotientAddGroup.map (SubRel ⊔ PrismSub) (SubRel ⊔ PrismSub) (scaleHomF c hc.ne') (by
    refine sup_le ?_ ?_
    · exact (scaleHomF_preserves_SubRel c hc.ne').trans (AddSubgroup.comap_mono le_sup_left)
    · exact (scaleHomF_preserves_PrismSub c hc.ne').trans (AddSubgroup.comap_mono le_sup_right))

lemma homPos_clsAlg (c : AlgReal) (hc : 0 < (c : ℝ)) (t : AlgTetR) :
    homPos c hc (clsAlg t) = clsAlg (scaleAlgTet c hc.ne' t) := by
  simp [homPos, clsAlg, scaleHomF]

lemma homPos_one (x : X) : homPos 1 (by norm_num : 0 < ((1 : AlgReal) : ℝ)) x = x := by
  refine QuotientAddGroup.induction_on x fun f => ?_
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f1 f2 ih1 ih2 =>
    rw [QuotientAddGroup.mk_add, map_add, ih1, ih2]
  | single t n =>
    have h1 : scaleAlgTet 1 (by norm_num : ((1 : AlgReal) : ℝ) ≠ 0) t = t := by
      apply Subtype.ext; funext i j; simp [scaleAlgTet, scaleTet]
    change QuotientAddGroup.mk (scaleHomF 1 _ (Finsupp.single t n)) = QuotientAddGroup.mk (Finsupp.single t n)
    simp [scaleHomF, h1]

lemma homPos_mul (c1 c2 : AlgReal) (h1 : 0 < (c1 : ℝ)) (h2 : 0 < (c2 : ℝ)) (x : X) :
    homPos (c1 * c2) (mul_pos h1 h2) x = homPos c1 h1 (homPos c2 h2 x) := by
  refine QuotientAddGroup.induction_on x fun f => ?_
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f1 f2 ih1 ih2 =>
    rw [QuotientAddGroup.mk_add, map_add, map_add, map_add, ih1, ih2]
  | single t n =>
    have hm : scaleAlgTet (c1 * c2) (mul_pos h1 h2).ne' t =
        scaleAlgTet c1 h1.ne' (scaleAlgTet c2 h2.ne' t) := by
      apply Subtype.ext; funext i j
      simp [scaleAlgTet, scaleTet, mul_assoc]
    change QuotientAddGroup.mk (scaleHomF (c1 * c2) _ (Finsupp.single t n)) =
        QuotientAddGroup.mk (scaleHomF c1 _ (scaleHomF c2 _ (Finsupp.single t n)))
    simp [scaleHomF, hm]

/-! ### Homothety additivity: `(c1 + c2) • t = c1 • t + c2 • t` mod prisms -/

lemma tetDet_ot (x y z : ℝ) : tetDet (ot x y z) = x * y * z := by
  unfold tetDet ot
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply]

private lemma tetSet_ot_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    tetSet (ot x y z) = { p : R3 | 0 ≤ p 2 / z ∧ p 2 / z ≤ p 1 / y ∧ p 1 / y ≤ p 0 / x ∧ p 0 / x ≤ 1 } ∧
    interior (tetSet (ot x y z)) = { p : R3 | 0 < p 2 / z ∧ p 2 / z < p 1 / y ∧ p 1 / y < p 0 / x ∧ p 0 / x < 1 } := by
  have hdet : tetDet (ot x y z) ≠ 0 := by rw [tetDet_ot]; positivity
  apply tetSet_and_interior_of_mem hdet
  all_goals
    intro p
    have hinv : (tetAffEquiv (ot x y z) hdet).symm p = ![p 0 / x, p 1 / y, p 2 / z] := by
      apply (tetAffEquiv (ot x y z) hdet).injective
      rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
      ext j; fin_cases j <;>
        simp [ot, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx.ne', hy.ne', hz.ne']
    rw [hinv]; simp [stdSet, stdOpen]

private lemma tetSet_stdPrism1 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let A : R3 := ![a, 0, 0]
    let B : R3 := ![a, a, 0]
    let C : R3 := ![a, a, a]
    let w : R3 := ![b, 0, 0]
    (tetSet (prismTet1 A B C w) = { p : R3 | 0 ≤ (p 0 - a)/b ∧ (p 0 - a)/b ≤ p 2/a ∧ p 2/a ≤ p 1/a ∧ p 1/a ≤ 1 } ∧
     interior (tetSet (prismTet1 A B C w)) = { p : R3 | 0 < (p 0 - a)/b ∧ (p 0 - a)/b < p 2/a ∧ p 2/a < p 1/a ∧ p 1/a < 1 }) ∧
    (tetSet (prismTet2 A B C w) = { p : R3 | 0 ≤ p 2/a ∧ p 2/a ≤ (p 0 - a)/b ∧ (p 0 - a)/b ≤ p 1/a ∧ p 1/a ≤ 1 } ∧
     interior (tetSet (prismTet2 A B C w)) = { p : R3 | 0 < p 2/a ∧ p 2/a < (p 0 - a)/b ∧ (p 0 - a)/b < p 1/a ∧ p 1/a < 1 }) ∧
    (tetSet (prismTet3 A B C w) = { p : R3 | 0 ≤ p 2/a ∧ p 2/a ≤ p 1/a ∧ p 1/a ≤ (p 0 - a)/b ∧ (p 0 - a)/b ≤ 1 } ∧
     interior (tetSet (prismTet3 A B C w)) = { p : R3 | 0 < p 2/a ∧ p 2/a < p 1/a ∧ p 1/a < (p 0 - a)/b ∧ (p 0 - a)/b < 1 }) := by
  intro A B C w
  have haab : 0 < a * a * b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hdet : tetDet (prismTet1 A B C w) ≠ 0 := by
      have heq : tetDet (prismTet1 A B C w) = a * a * b := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [A, B, C, w, Matrix.of_apply]
      rw [heq]; positivity
    apply tetSet_and_interior_of_mem hdet
    all_goals
      intro p
      have hinv : (tetAffEquiv (prismTet1 A B C w) hdet).symm p = ![p 1 / a, p 2 / a, (p 0 - a) / b] := by
        apply (tetAffEquiv (prismTet1 A B C w) hdet).injective
        rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
        ext j; fin_cases j <;>
          simp [prismTet1, A, B, C, w, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · field_simp [hb.ne']; ring
        · field_simp [ha.ne']
        · field_simp [ha.ne']
      rw [hinv]; simp [stdSet, stdOpen]
  · have hdet : tetDet (prismTet2 A B C w) ≠ 0 := by
      have heq : tetDet (prismTet2 A B C w) = -(a * a * b) := by
        unfold tetDet prismTet2; rw [Matrix.det_fin_three]; simp [A, B, C, w, Matrix.of_apply]; ring
      rw [heq]; linarith
    apply tetSet_and_interior_of_mem hdet
    all_goals
      intro p
      have hinv : (tetAffEquiv (prismTet2 A B C w) hdet).symm p = ![p 1 / a, (p 0 - a) / b, p 2 / a] := by
        apply (tetAffEquiv (prismTet2 A B C w) hdet).injective
        rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
        ext j; fin_cases j <;>
          simp [prismTet2, A, B, C, w, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · field_simp [hb.ne']; ring
        · field_simp [ha.ne']
        · field_simp [ha.ne']
      rw [hinv]; simp [stdSet, stdOpen]
  · have hdet : tetDet (prismTet3 A B C w) ≠ 0 := by
      have heq : tetDet (prismTet3 A B C w) = a * a * b := by
        unfold tetDet prismTet3; rw [Matrix.det_fin_three]; simp [A, B, C, w, Matrix.of_apply]; ring
      rw [heq]; positivity
    apply tetSet_and_interior_of_mem hdet
    all_goals
      intro p
      have hinv : (tetAffEquiv (prismTet3 A B C w) hdet).symm p = ![(p 0 - a) / b, p 1 / a, p 2 / a] := by
        apply (tetAffEquiv (prismTet3 A B C w) hdet).injective
        rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
        ext j; fin_cases j <;>
          simp [prismTet3, A, B, C, w, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · field_simp [hb.ne']; ring
        · field_simp [ha.ne']
        · field_simp [ha.ne']
      rw [hinv]; simp [stdSet, stdOpen]

private lemma tetSet_stdPrism2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let A : R3 := ![a, a, 0]
    let B : R3 := ![a + b, a, 0]
    let C : R3 := ![a + b, a + b, 0]
    let w : R3 := ![0, 0, a]
    (tetSet (prismTet1 A B C w) = { p : R3 | 0 ≤ p 2/a ∧ p 2/a ≤ (p 1 - a)/b ∧ (p 1 - a)/b ≤ (p 0 - a)/b ∧ (p 0 - a)/b ≤ 1 } ∧
     interior (tetSet (prismTet1 A B C w)) = { p : R3 | 0 < p 2/a ∧ p 2/a < (p 1 - a)/b ∧ (p 1 - a)/b < (p 0 - a)/b ∧ (p 0 - a)/b < 1 }) ∧
    (tetSet (prismTet2 A B C w) = { p : R3 | 0 ≤ (p 1 - a)/b ∧ (p 1 - a)/b ≤ p 2/a ∧ p 2/a ≤ (p 0 - a)/b ∧ (p 0 - a)/b ≤ 1 } ∧
     interior (tetSet (prismTet2 A B C w)) = { p : R3 | 0 < (p 1 - a)/b ∧ (p 1 - a)/b < p 2/a ∧ p 2/a < (p 0 - a)/b ∧ (p 0 - a)/b < 1 }) ∧
    (tetSet (prismTet3 A B C w) = { p : R3 | 0 ≤ (p 1 - a)/b ∧ (p 1 - a)/b ≤ (p 0 - a)/b ∧ (p 0 - a)/b ≤ p 2/a ∧ p 2/a ≤ 1 } ∧
     interior (tetSet (prismTet3 A B C w)) = { p : R3 | 0 < (p 1 - a)/b ∧ (p 1 - a)/b < (p 0 - a)/b ∧ (p 0 - a)/b < p 2/a ∧ p 2/a < 1 }) := by
  intro A B C w
  have habb : 0 < a * b * b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hdet : tetDet (prismTet1 A B C w) ≠ 0 := by
      have heq : tetDet (prismTet1 A B C w) = a * b * b := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [A, B, C, w, Matrix.of_apply]; ring
      rw [heq]; positivity
    apply tetSet_and_interior_of_mem hdet
    all_goals
      intro p
      have hinv : (tetAffEquiv (prismTet1 A B C w) hdet).symm p = ![(p 0 - a) / b, (p 1 - a) / b, p 2 / a] := by
        apply (tetAffEquiv (prismTet1 A B C w) hdet).injective
        rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
        ext j; fin_cases j <;>
          simp [prismTet1, A, B, C, w, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · rw [div_mul_cancel₀ _ hb.ne']; ring
        · rw [div_mul_cancel₀ _ hb.ne']; ring
        · rw [div_mul_cancel₀ _ ha.ne']
      rw [hinv]; simp [stdSet, stdOpen]
  · have hdet : tetDet (prismTet2 A B C w) ≠ 0 := by
      have heq : tetDet (prismTet2 A B C w) = -(a * b * b) := by
        unfold tetDet prismTet2; rw [Matrix.det_fin_three]
        simp only [A, B, C, w, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
      rw [heq]; exact neg_ne_zero.mpr habb.ne'
    apply tetSet_and_interior_of_mem hdet
    all_goals
      intro p
      have hinv : (tetAffEquiv (prismTet2 A B C w) hdet).symm p = ![(p 0 - a) / b, p 2 / a, (p 1 - a) / b] := by
        apply (tetAffEquiv (prismTet2 A B C w) hdet).injective
        rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
        ext j; fin_cases j <;>
          simp [prismTet2, A, B, C, w, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · rw [div_mul_cancel₀ _ hb.ne']; ring
        · rw [div_mul_cancel₀ _ hb.ne']; ring
        · rw [div_mul_cancel₀ _ ha.ne']
      rw [hinv]; simp [stdSet, stdOpen]
  · have hdet : tetDet (prismTet3 A B C w) ≠ 0 := by
      have heq : tetDet (prismTet3 A B C w) = a * b * b := by
        unfold tetDet prismTet3; rw [Matrix.det_fin_three]; simp [A, B, C, w, Matrix.of_apply]
      rw [heq]; positivity
    apply tetSet_and_interior_of_mem hdet
    all_goals
      intro p
      have hinv : (tetAffEquiv (prismTet3 A B C w) hdet).symm p = ![p 2 / a, (p 0 - a) / b, (p 1 - a) / b] := by
        apply (tetAffEquiv (prismTet3 A B C w) hdet).injective
        rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
        ext j; fin_cases j <;>
          simp [prismTet3, A, B, C, w, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · rw [div_mul_cancel₀ _ hb.ne']; ring
        · rw [div_mul_cancel₀ _ hb.ne']; ring
        · rw [div_mul_cancel₀ _ ha.ne']
      rw [hinv]; simp [stdSet, stdOpen]

private lemma tetSet_ot_shift (a b : ℝ) (hb : 0 < b) :
    tetSet (fun i j => ot b b b i j + a) = { p : R3 | a ≤ p 2 ∧ p 2 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 0 ≤ a + b } ∧
    interior (tetSet (fun i j => ot b b b i j + a)) = { p : R3 | a < p 2 ∧ p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < a + b } := by
  let t : RTet := fun i j => ot b b b i j + a
  change tetSet t = _ ∧ interior (tetSet t) = _
  have hdet : tetDet t ≠ 0 := by
    have heq : tetDet t = b * b * b := by
      unfold tetDet; rw [Matrix.det_fin_three]; simp [t, ot, Matrix.of_apply]
    rw [heq]; positivity
  have hinv_eq : ∀ p : R3, (tetAffEquiv t hdet).symm p = ![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] := by
    intro p
    apply (tetAffEquiv t hdet).injective
    rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
    ext j; fin_cases j <;>
      simp [t, ot, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      (field_simp [hb.ne']; ring)
  apply tetSet_and_interior_of_mem hdet
  · intro p
    rw [hinv_eq]
    have h0 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 0 = (p 0 - a) / b := rfl
    have h1 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 1 = (p 1 - a) / b := rfl
    have h2 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 2 = (p 2 - a) / b := rfl
    simp only [stdSet, Set.mem_setOf_eq, h0, h1, h2]
    constructor
    · intro h
      refine ⟨div_nonneg (by linarith [h.1]) hb.le,
        div_le_div_of_nonneg_right (by linarith [h.2.1]) hb.le,
        div_le_div_of_nonneg_right (by linarith [h.2.2.1]) hb.le,
        (div_le_one hb).mpr (by linarith [h.2.2.2])⟩
    · intro h
      have k1 : 0 ≤ p 2 - a := (div_nonneg_iff.mp h.1).elim (fun x => x.1) (fun x => by linarith [x.2])
      have k2 : p 2 - a ≤ p 1 - a := by
        have := mul_le_mul_of_nonneg_right h.2.1 hb.le
        rwa [div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne'] at this
      have k3 : p 1 - a ≤ p 0 - a := by
        have := mul_le_mul_of_nonneg_right h.2.2.1 hb.le
        rwa [div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne'] at this
      have k4 : p 0 - a ≤ b := (div_le_one hb).mp h.2.2.2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro p
    rw [hinv_eq]
    have h0 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 0 = (p 0 - a) / b := rfl
    have h1 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 1 = (p 1 - a) / b := rfl
    have h2 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 2 = (p 2 - a) / b := rfl
    simp only [stdOpen, Set.mem_setOf_eq, h0, h1, h2]
    constructor
    · intro h
      refine ⟨div_pos (by linarith [h.1]) hb,
        div_lt_div_of_pos_right (by linarith [h.2.1]) hb,
        div_lt_div_of_pos_right (by linarith [h.2.2.1]) hb,
        (div_lt_one hb).mpr (by linarith [h.2.2.2])⟩
    · intro h
      have k1 : 0 < p 2 - a := (div_pos_iff.mp h.1).elim (fun x => x.1) (fun x => by linarith [x.2])
      have k2 : p 2 - a < p 1 - a := by
        have := mul_lt_mul_of_pos_right h.2.1 hb
        rwa [div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne'] at this
      have k3 : p 1 - a < p 0 - a := by
        have := mul_lt_mul_of_pos_right h.2.2.1 hb
        rwa [div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne'] at this
      have k4 : p 0 - a < b := (div_lt_one hb).mp h.2.2.2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma homPos_add_single (c1 c2 : AlgReal) (h1 : 0 < (c1 : ℝ)) (h2 : 0 < (c2 : ℝ)) (t : AlgTetR) :
    homPos (c1 + c2) (add_pos h1 h2) (clsAlg t) =
      homPos c1 h1 (clsAlg t) + homPos c2 h2 (clsAlg t) := by
  let a : ℝ := c1
  let b : ℝ := c2
  have ha : 0 < a := h1
  have hb : 0 < b := h2
  have hab : 0 < a + b := add_pos ha hb
  -- Linear map sending stdOt to t - t 0
  let M := tetStepMat t.1
  have hdetM : M.det ≠ 0 := by rw [det_tetStepMat]; exact t.2.2
  let L : R3 ≃ₗ[ℝ] R3 := Matrix.toLin' M |>.equivOfDetNeZero (by simpa [LinearMap.det_toLin'] using hdetM)
  let e : R3 ≃ᵃ[ℝ] R3 := L.toAffineEquiv
  have he_apply : ∀ x : R3, e x = M.mulVec x := fun x => rfl
  have hM_alg : ∀ i j, M i j ∈ AlgReal := by
    intro i j; fin_cases j <;> simp [M, tetStepMat] <;> exact AlgReal.sub_mem (t.2.1 _ _) (t.2.1 _ _)
  have he_alg : ∀ x : R3, (∀ j, x j ∈ AlgReal) → ∀ j, e x j ∈ AlgReal := by
    intro x hx j
    rw [he_apply]
    simp only [Matrix.mulVec, dotProduct]
    exact AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hM_alg j k) (hx k)
  have he_det : ∀ s : RTet, tetDet s ≠ 0 → tetDet (fun i => e (s i)) ≠ 0 := by
    intro s hs
    have hmat : (Matrix.of fun i j : Fin 3 => e (s i.succ) j - e (s 0) j) =
        (Matrix.of fun i j : Fin 3 => s i.succ j - s 0 j) * M.transpose := by
      ext i j
      simp only [he_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    unfold tetDet; rw [hmat, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hs hdetM
  let mkT : (s : RTet) → (∀ i j, s i j ∈ AlgReal) → tetDet s ≠ 0 → AlgTetR :=
    fun s hs1 hs2 => ⟨fun i => e (s i), fun i => he_alg (s i) (hs1 i), he_det s hs2⟩
  -- Build the 8 standard pieces in R3
  let sBig : RTet := ot (a + b) (a + b) (a + b)
  let sA : RTet := ot a a a
  let sB : RTet := fun i j => ot b b b i j + a
  let A1 : R3 := ![a, 0, 0]; let B1 : R3 := ![a, a, 0]; let C1 : R3 := ![a, a, a]; let w1 : R3 := ![b, 0, 0]
  let A2 : R3 := ![a, a, 0]; let B2 : R3 := ![a + b, a, 0]; let C2 : R3 := ![a + b, a + b, 0]; let w2 : R3 := ![0, 0, a]
  let sP11 := prismTet1 A1 B1 C1 w1
  let sP12 := prismTet2 A1 B1 C1 w1
  let sP13 := prismTet3 A1 B1 C1 w1
  let sP21 := prismTet1 A2 B2 C2 w2
  let sP22 := prismTet2 A2 B2 C2 w2
  let sP23 := prismTet3 A2 B2 C2 w2
  have hc1 : a ∈ AlgReal := c1.2
  have hc2 : b ∈ AlgReal := c2.2
  have hcab : a + b ∈ AlgReal := AlgReal.add_mem hc1 hc2
  have h0 : (0 : ℝ) ∈ AlgReal := AlgReal.zero_mem
  -- Algebraicity and nondegeneracy of all 9 standard tets
  have hBig1 : ∀ i j, sBig i j ∈ AlgReal := by intro i j; fin_cases i <;> fin_cases j <;> simp [sBig, ot, h0, hcab]
  have hBig2 : tetDet sBig ≠ 0 := by rw [tetDet_ot]; positivity
  have hA1 : ∀ i j, sA i j ∈ AlgReal := by intro i j; fin_cases i <;> fin_cases j <;> simp [sA, ot, h0, hc1]
  have hA2 : tetDet sA ≠ 0 := by rw [tetDet_ot]; positivity
  have hB1 : ∀ i j, sB i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [sB, ot, h0, hc1, hc2, hcab]
    all_goals exact AlgReal.add_mem hc2 hc1
  have hB2 : tetDet sB ≠ 0 := by
    have heq : tetDet sB = b * b * b := by
      unfold tetDet sB; rw [Matrix.det_fin_three]; simp [ot, Matrix.of_apply]
    rw [heq]; positivity
  have haab : 0 < a * a * b := by positivity
  have habb : 0 < a * b * b := by positivity
  have hP11_1 : ∀ i j, sP11 i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [sP11, prismTet1, A1, B1, C1, w1, h0, hc1, hc2, hcab]
  have hP11_2 : tetDet sP11 ≠ 0 := by
    have heq : tetDet sP11 = a * a * b := by
      unfold tetDet sP11 prismTet1; rw [Matrix.det_fin_three]; simp [A1, B1, C1, w1, Matrix.of_apply]
    rw [heq]; positivity
  have hP12_1 : ∀ i j, sP12 i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [sP12, prismTet2, A1, B1, C1, w1, h0, hc1, hc2, hcab]
  have hP12_2 : tetDet sP12 ≠ 0 := by
    have heq : tetDet sP12 = -(a * a * b) := by
      unfold tetDet sP12 prismTet2; rw [Matrix.det_fin_three]; simp [A1, B1, C1, w1, Matrix.of_apply]; ring
    rw [heq]; linarith
  have hP13_1 : ∀ i j, sP13 i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [sP13, prismTet3, A1, B1, C1, w1, h0, hc1, hc2, hcab]
  have hP13_2 : tetDet sP13 ≠ 0 := by
    have heq : tetDet sP13 = a * a * b := by
      unfold tetDet sP13 prismTet3; rw [Matrix.det_fin_three]; simp [A1, B1, C1, w1, Matrix.of_apply]; ring
    rw [heq]; positivity
  have hP21_1 : ∀ i j, sP21 i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [sP21, prismTet1, A2, B2, C2, w2, h0, hc1, hc2, hcab]
  have hP21_2 : tetDet sP21 ≠ 0 := by
    have heq : tetDet sP21 = a * b * b := by
      unfold tetDet sP21 prismTet1; rw [Matrix.det_fin_three]; simp [A2, B2, C2, w2, Matrix.of_apply]; ring
    rw [heq]; positivity
  have hP22_1 : ∀ i j, sP22 i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [sP22, prismTet2, A2, B2, C2, w2, h0, hc1, hc2, hcab]
  have hP22_2 : tetDet sP22 ≠ 0 := by
    have heq : tetDet sP22 = -(a * b * b) := by
      unfold tetDet sP22 prismTet2; rw [Matrix.det_fin_three]
      simp only [A2, B2, C2, w2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    rw [heq]; exact neg_ne_zero.mpr habb.ne'
  have hP23_1 : ∀ i j, sP23 i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [sP23, prismTet3, A2, B2, C2, w2, h0, hc1, hc2, hcab]
  have hP23_2 : tetDet sP23 ≠ 0 := by
    have heq : tetDet sP23 = a * b * b := by
      unfold tetDet sP23 prismTet3; rw [Matrix.det_fin_three]; simp [A2, B2, C2, w2, Matrix.of_apply]
    rw [heq]; positivity
  -- Characterizations of the 9 standard sets and interiors
  obtain ⟨hSBig, _⟩ := tetSet_ot_pos hab hab hab
  obtain ⟨hSA, hOA⟩ := tetSet_ot_pos ha ha ha
  obtain ⟨hSB, hOB⟩ := tetSet_ot_shift a b hb
  obtain ⟨⟨hSP11, hOP11⟩, ⟨hSP12, hOP12⟩, ⟨hSP13, hOP13⟩⟩ := tetSet_stdPrism1 a b ha hb
  obtain ⟨⟨hSP21, hOP21⟩, ⟨hSP22, hOP22⟩, ⟨hSP23, hOP23⟩⟩ := tetSet_stdPrism2 a b ha hb
  -- Helper: standard dissection union and pairwise disjointness
  let stdList : List RTet := [sA, sB, sP11, sP12, sP13, sP21, sP22, sP23]
  have hStdU : (⋃ s ∈ stdList, tetSet s) = tetSet sBig := by
    ext p
    simp only [stdList, List.mem_cons, List.not_mem_nil, or_false, Set.iUnion_iUnion_eq_or_left,
      Set.iUnion_iUnion_eq_left, Set.iUnion_empty, Set.union_empty, Set.mem_union]
    rw [hSBig, hSA, hSB, hSP11, hSP12, hSP13, hSP21, hSP22, hSP23]
    simp only [Set.mem_setOf_eq]
    have hdiv : ∀ {u v d : ℝ}, 0 < d → (u / d ≤ v / d ↔ u ≤ v) := fun hd =>
      ⟨fun h => by have := mul_le_mul_of_nonneg_right h hd.le; rwa [div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne'] at this,
       fun h => div_le_div_of_nonneg_right h hd.le⟩
    have hdiv0 : ∀ {u d : ℝ}, 0 < d → (0 ≤ u / d ↔ 0 ≤ u) := fun {u _} hd => by
      simpa using hdiv (u := 0) (v := u) hd
    have hdiv1 : ∀ {u d : ℝ}, 0 < d → (u / d ≤ 1 ↔ u ≤ d) := fun hd => div_le_one hd
    simp only [hdiv0 hab, hdiv0 ha, hdiv0 hb, hdiv hab, hdiv ha, hdiv hb, hdiv1 hab, hdiv1 ha, hdiv1 hb]
    constructor
    · rintro (⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ |
              ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩)
      · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have h0a : p 0 - a ≥ 0 := h1
        have hlt : (p 0 - a) * a ≤ p 2 * b := by
          have := mul_le_mul_of_nonneg_right h2 (mul_pos ha hb).le
          field_simp [ha.ne', hb.ne'] at this; linarith
        have h0b : p 0 - a ≤ b := by nlinarith
        exact ⟨by nlinarith, by linarith, by linarith, by linarith⟩
      · have hlt1 : p 2 * b ≤ (p 0 - a) * a := by
          have := mul_le_mul_of_nonneg_right h2 (mul_pos ha hb).le
          field_simp [ha.ne', hb.ne'] at this; linarith
        have hlt2 : (p 0 - a) * a ≤ p 1 * b := by
          have := mul_le_mul_of_nonneg_right h3 (mul_pos ha hb).le
          field_simp [ha.ne', hb.ne'] at this; linarith
        exact ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩
      · have hlt : p 1 * b ≤ (p 0 - a) * a := by
          have := mul_le_mul_of_nonneg_right h3 (mul_pos ha hb).le
          field_simp [ha.ne', hb.ne'] at this; linarith
        have hp1a : p 1 ≤ a := by nlinarith
        have hap0 : a ≤ p 0 := by nlinarith
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have hlt : p 2 * b ≤ (p 1 - a) * a := by
          have := mul_le_mul_of_nonneg_right h2 (mul_pos ha hb).le
          field_simp [ha.ne', hb.ne'] at this; linarith
        have hp2a : p 2 ≤ a := by nlinarith
        have hap1 : a ≤ p 1 := by nlinarith
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have hlt1 : (p 1 - a) * a ≤ p 2 * b := by
          have := mul_le_mul_of_nonneg_right h2 (mul_pos ha hb).le
          field_simp [ha.ne', hb.ne'] at this; linarith
        have hlt2 : p 2 * b ≤ (p 0 - a) * a := by
          have := mul_le_mul_of_nonneg_right h3 (mul_pos ha hb).le
          field_simp [ha.ne', hb.ne'] at this; linarith
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by linarith⟩
      · have hlt : (p 0 - a) * a ≤ p 2 * b := by
          have := mul_le_mul_of_nonneg_right h3 (mul_pos ha hb).le
          field_simp [ha.ne', hb.ne'] at this; linarith
        exact ⟨by nlinarith, by linarith, by linarith, by nlinarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      by_cases hx0 : p 0 ≤ a
      · exact Or.inl ⟨h0, h1, h2, hx0⟩
      · push_neg at hx0
        by_cases hx1 : p 1 ≤ a
        · -- Piece P1: 0 ≤ p2 ≤ p1 ≤ a ≤ p0 ≤ a+b
          rcases le_total ((p 0 - a) / b) (p 2 / a) with hc | hc
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hc, h1, hx1⟩))
          · rcases le_total ((p 0 - a) / b) (p 1 / a) with hd | hd
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hc, hd, hx1⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, hd, by linarith⟩))))
        · push_neg at hx1
          by_cases hx2 : p 2 ≤ a
          · -- Piece P2: 0 ≤ p2 ≤ a ≤ p1 ≤ p0 ≤ a+b
            rcases le_total (p 2 / a) ((p 1 - a) / b) with hc | hc
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hc, by linarith, by linarith⟩)))))
            · rcases le_total (p 2 / a) ((p 0 - a) / b) with hd | hd
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, hc, hd, by linarith⟩))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, hd, hx2⟩))))))
          · push_neg at hx2
            exact Or.inr (Or.inl ⟨hx2.le, h1, h2, h3⟩)
  -- Helper for disjointness of interiors on stdList
  have hStdDj : stdList.Pairwise (fun u v => dj (tetSet u) (tetSet v)) := by
    have hlt_a : ∀ {u : ℝ}, u / a < 1 → u < a := fun h => (div_lt_one ha).mp h
    have hgt_a : ∀ {u : ℝ}, 0 < (u - a) / b → a < u := by
      intro u h; have := (div_pos_iff_of_pos_right hb).mp h; linarith
    have hA_box : ∀ p ∈ interior (tetSet sA), p 0 < a := by
      intro p hp; rw [show sA = ot a a a from rfl, hOA] at hp; exact hlt_a hp.2.2.2
    have hB_box : ∀ p ∈ interior (tetSet sB), a < p 2 ∧ a < p 1 ∧ a < p 0 := by
      intro p hp; rw [show sB = (fun i j => ot b b b i j + a) from rfl, hOB] at hp
      exact ⟨hp.1, by linarith [hp.1, hp.2.1], by linarith [hp.1, hp.2.1, hp.2.2.1]⟩
    have hP11_box : ∀ p ∈ interior (tetSet sP11), a < p 0 ∧ p 1 < a ∧ (p 0 - a) / b < p 2 / a := by
      intro p hp; rw [show sP11 = prismTet1 A1 B1 C1 w1 from rfl, hOP11] at hp
      exact ⟨hgt_a hp.1, hlt_a hp.2.2.2, hp.2.1⟩
    have hP12_box : ∀ p ∈ interior (tetSet sP12), a < p 0 ∧ p 1 < a ∧ p 2 / a < (p 0 - a) / b ∧ (p 0 - a) / b < p 1 / a := by
      intro p hp; rw [show sP12 = prismTet2 A1 B1 C1 w1 from rfl, hOP12] at hp
      exact ⟨hgt_a (lt_trans hp.1 hp.2.1), hlt_a hp.2.2.2, hp.2.1, hp.2.2.1⟩
    have hP13_box : ∀ p ∈ interior (tetSet sP13), a < p 0 ∧ p 1 < a ∧ p 1 / a < (p 0 - a) / b := by
      intro p hp; rw [show sP13 = prismTet3 A1 B1 C1 w1 from rfl, hOP13] at hp
      exact ⟨hgt_a (lt_trans (lt_trans hp.1 hp.2.1) hp.2.2.1), hlt_a (lt_trans hp.2.2.1 hp.2.2.2), hp.2.2.1⟩
    have hP21_box : ∀ p ∈ interior (tetSet sP21), a < p 1 ∧ p 2 < a ∧ p 2 / a < (p 1 - a) / b := by
      intro p hp; rw [show sP21 = prismTet1 A2 B2 C2 w2 from rfl, hOP21] at hp
      exact ⟨hgt_a (lt_trans hp.1 hp.2.1), hlt_a (lt_trans (lt_trans hp.2.1 hp.2.2.1) hp.2.2.2), hp.2.1⟩
    have hP22_box : ∀ p ∈ interior (tetSet sP22), a < p 1 ∧ p 2 < a ∧ (p 1 - a) / b < p 2 / a ∧ p 2 / a < (p 0 - a) / b := by
      intro p hp; rw [show sP22 = prismTet2 A2 B2 C2 w2 from rfl, hOP22] at hp
      exact ⟨hgt_a hp.1, hlt_a (lt_trans hp.2.2.1 hp.2.2.2), hp.2.1, hp.2.2.1⟩
    have hP23_box : ∀ p ∈ interior (tetSet sP23), a < p 1 ∧ p 2 < a ∧ (p 0 - a) / b < p 2 / a := by
      intro p hp; rw [show sP23 = prismTet3 A2 B2 C2 w2 from rfl, hOP23] at hp
      exact ⟨hgt_a hp.1, hlt_a hp.2.2.2, hp.2.2.1⟩
    have hA_full : ∀ p ∈ interior (tetSet sA), p 2 < a ∧ p 1 < a ∧ p 0 < a := by
      intro p hp; rw [show sA = ot a a a from rfl, hOA] at hp
      exact ⟨hlt_a (lt_trans hp.2.1 (lt_trans hp.2.2.1 hp.2.2.2)), hlt_a (lt_trans hp.2.2.1 hp.2.2.2), hlt_a hp.2.2.2⟩
    have hP1_p2 : ∀ {s}, (∀ p ∈ interior (tetSet s), a < p 0 ∧ p 1 < a) →
        ∀ p ∈ interior (tetSet s), a < p 0 ∧ p 1 < a := fun h => h
    simp only [stdList, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true,
      dj, Set.disjoint_left]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
            ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro p h1 h2; linarith [hA_box p h1, (hB_box p h2).2.2]
    · intro p h1 h2; linarith [hA_box p h1, (hP11_box p h2).1]
    · intro p h1 h2; linarith [hA_box p h1, (hP12_box p h2).1]
    · intro p h1 h2; linarith [hA_box p h1, (hP13_box p h2).1]
    · intro p h1 h2; linarith [(hA_full p h1).2.1, (hP21_box p h2).1]
    · intro p h1 h2; linarith [(hA_full p h1).2.1, (hP22_box p h2).1]
    · intro p h1 h2; linarith [(hA_full p h1).2.1, (hP23_box p h2).1]
    · intro p h1 h2; linarith [(hB_box p h1).2.1, (hP11_box p h2).2.1]
    · intro p h1 h2; linarith [(hB_box p h1).2.1, (hP12_box p h2).2.1]
    · intro p h1 h2; linarith [(hB_box p h1).2.1, (hP13_box p h2).2.1]
    · intro p h1 h2; linarith [(hB_box p h1).1, (hP21_box p h2).2.1]
    · intro p h1 h2; linarith [(hB_box p h1).1, (hP22_box p h2).2.1]
    · intro p h1 h2; linarith [(hB_box p h1).1, (hP23_box p h2).2.1]
    · intro p h1 h2; linarith [(hP11_box p h1).2.2, (hP12_box p h2).2.2.1]
    · intro p h1 h2
      rw [show sP11 = prismTet1 A1 B1 C1 w1 from rfl, hOP11] at h1
      linarith [h1.2.1, h1.2.2.1, (hP13_box p h2).2.2]
    · intro p h1 h2; linarith [(hP11_box p h1).2.1, (hP21_box p h2).1]
    · intro p h1 h2; linarith [(hP11_box p h1).2.1, (hP22_box p h2).1]
    · intro p h1 h2; linarith [(hP11_box p h1).2.1, (hP23_box p h2).1]
    · intro p h1 h2; linarith [(hP12_box p h1).2.2.2, (hP13_box p h2).2.2]
    · intro p h1 h2; linarith [(hP12_box p h1).2.1, (hP21_box p h2).1]
    · intro p h1 h2; linarith [(hP12_box p h1).2.1, (hP22_box p h2).1]
    · intro p h1 h2; linarith [(hP12_box p h1).2.1, (hP23_box p h2).1]
    · intro p h1 h2; linarith [(hP13_box p h1).2.1, (hP21_box p h2).1]
    · intro p h1 h2; linarith [(hP13_box p h1).2.1, (hP22_box p h2).1]
    · intro p h1 h2; linarith [(hP13_box p h1).2.1, (hP23_box p h2).1]
    · intro p h1 h2; linarith [(hP21_box p h1).2.2, (hP22_box p h2).2.2.1]
    · intro p h1 h2
      rw [show sP21 = prismTet1 A2 B2 C2 w2 from rfl, hOP21] at h1
      linarith [h1.2.1, h1.2.2.1, (hP23_box p h2).2.2]
    · intro p h1 h2; linarith [(hP22_box p h1).2.2.2, (hP23_box p h2).2.2]
  -- Push forward by e!
  let tBig := mkT sBig hBig1 hBig2
  let tA := mkT sA hA1 hA2
  let tB := mkT sB hB1 hB2
  let tP11 := mkT sP11 hP11_1 hP11_2
  let tP12 := mkT sP12 hP12_1 hP12_2
  let tP13 := mkT sP13 hP13_1 hP13_2
  let tP21 := mkT sP21 hP21_1 hP21_2
  let tP22 := mkT sP22 hP22_1 hP22_2
  let tP23 := mkT sP23 hP23_1 hP23_2
  let L8 : List AlgTetR := [tA, tB, tP11, tP12, tP13, tP21, tP22, tP23]
  have hL8_dj : L8.Pairwise (fun u v => dj (tetSet u.1) (tetSet v.1)) := by
    have hmap : ∀ {u v : RTet}, dj (tetSet u) (tetSet v) →
        dj (tetSet (fun i => e (u i))) (tetSet (fun i => e (v i))) := by
      intro u v huv
      rw [← image_tetSet_affEquiv, ← image_tetSet_affEquiv]
      exact affEquiv_preserves_dj e huv
    have h1 : (stdList.map (fun s i => e (s i))).Pairwise (fun u v => dj (tetSet u) (tetSet v)) :=
      List.pairwise_map.mpr (hStdDj.imp fun h => hmap h)
    have h2 : (L8.map Subtype.val).Pairwise (fun u v => dj (tetSet u) (tetSet v)) := h1
    exact (List.pairwise_map (f := Subtype.val) (R := fun u v => dj (tetSet u) (tetSet v))).mp h2
  have hL8_U : (⋃ u ∈ [tBig], tetSet u.1) = (⋃ u ∈ L8, tetSet u.1) := by
    have h1 : (⋃ u ∈ [tBig], tetSet u.1) = e '' tetSet sBig := by
      simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
      exact (image_tetSet_affEquiv e sBig).symm
    have h2 : (⋃ u ∈ L8, tetSet u.1) = e '' (⋃ s ∈ stdList, tetSet s) := by
      simp only [L8, stdList, List.mem_cons, List.not_mem_nil, or_false,
        Set.iUnion_iUnion_eq_or_left, Set.iUnion_iUnion_eq_left, Set.iUnion_empty, Set.union_empty, Set.image_union]
      change tetSet (fun i => e (sA i)) ∪ (tetSet (fun i => e (sB i)) ∪
        (tetSet (fun i => e (sP11 i)) ∪ (tetSet (fun i => e (sP12 i)) ∪
        (tetSet (fun i => e (sP13 i)) ∪ (tetSet (fun i => e (sP21 i)) ∪
        (tetSet (fun i => e (sP22 i)) ∪ tetSet (fun i => e (sP23 i)))))))) = _
      simp only [← image_tetSet_affEquiv]
    rw [h1, h2, hStdU]
  have hdis := clsAlg_dissect (P := [tBig]) (Q := L8) (by simp) hL8_dj hL8_U
  simp only [L8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hdis
  -- Kill the two prisms
  have he_add : ∀ u v : R3, e (fun j => u j + v j) = fun j => e u j + e v j :=
    fun u v => map_add L u v
  have hPr1 : clsAlg tP11 + clsAlg tP12 + clsAlg tP13 = 0 := by
    apply clsAlg_prism (e A1) (e B1) (e C1) (e w1) tP11 tP12 tP13
    · change (fun i => e (sP11 i)) = prismTet1 (e A1) (e B1) (e C1) (e w1)
      funext i; rcases i with ⟨_ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · exact he_add C1 w1
      · omega
    · change (fun i => e (sP12 i)) = prismTet2 (e A1) (e B1) (e C1) (e w1)
      funext i; rcases i with ⟨_ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · exact he_add B1 w1
      · exact he_add C1 w1
      · omega
    · change (fun i => e (sP13 i)) = prismTet3 (e A1) (e B1) (e C1) (e w1)
      funext i; rcases i with ⟨_ | _ | _ | _ | n, hn⟩
      · rfl
      · exact he_add A1 w1
      · exact he_add B1 w1
      · exact he_add C1 w1
      · omega
  have hPr2 : clsAlg tP21 + clsAlg tP22 + clsAlg tP23 = 0 := by
    apply clsAlg_prism (e A2) (e B2) (e C2) (e w2) tP21 tP22 tP23
    · change (fun i => e (sP21 i)) = prismTet1 (e A2) (e B2) (e C2) (e w2)
      funext i; rcases i with ⟨_ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · exact he_add C2 w2
      · omega
    · change (fun i => e (sP22 i)) = prismTet2 (e A2) (e B2) (e C2) (e w2)
      funext i; rcases i with ⟨_ | _ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · exact he_add B2 w2
      · exact he_add C2 w2
      · omega
    · change (fun i => e (sP23 i)) = prismTet3 (e A2) (e B2) (e C2) (e w2)
      funext i; rcases i with ⟨_ | _ | _ | _ | n, hn⟩
      · rfl
      · exact he_add A2 w2
      · exact he_add B2 w2
      · exact he_add C2 w2
      · omega
  have hsimp : clsAlg tBig = clsAlg tA + clsAlg tB := by
    calc clsAlg tBig
        = clsAlg tA + clsAlg tB + (clsAlg tP11 + clsAlg tP12 + clsAlg tP13) +
          (clsAlg tP21 + clsAlg tP22 + clsAlg tP23) := by rw [hdis]; abel
      _ = clsAlg tA + clsAlg tB := by rw [hPr1, hPr2, add_zero, add_zero]
  -- Relate tBig, tA, tB to scaled copies of t by pure translations!
  have htr : ∀ (d : AlgReal) (hd : (d : ℝ) ≠ 0) (v : R3) (hv : ∀ j, v j ∈ AlgReal),
      ∀ (u : AlgTetR), (∀ i j, u.1 i j = (d : ℝ) * (t.1 i j - t.1 0 j) + v j) →
      clsAlg u = clsAlg (scaleAlgTet d hd t) := by
    intro d hd v hv u hu
    let b' : R3 := fun j => v j - (d : ℝ) * t.1 0 j
    have hiso : IsAlgIso (1 : Matrix (Fin 3) (Fin 3) ℝ) b' := by
      refine ⟨by simp [IsOrthogonal], ?_, ?_⟩
      · intro i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, AlgReal.one_mem, AlgReal.zero_mem]
      · intro j; exact AlgReal.sub_mem (hv j) (AlgReal.mul_mem d.2 (t.2.1 0 j))
    have heq : u = algIsoAct 1 b' hiso (scaleAlgTet d hd t) := by
      apply Subtype.ext; funext i j
      rw [hu i j]
      simp [algIsoAct, applyIsoTet, applyIso, scaleAlgTet, scaleTet, b', Matrix.one_apply]
      ring
    rw [heq, clsAlg_iso]
  have hMe : ∀ (i : Fin 4) (j : Fin 3), e (stdOt i) j = t.1 i j - t.1 0 j := by
    intro i j
    rw [he_apply]
    fin_cases i <;> simp [stdOt, ot, M, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hBig_eq : clsAlg tBig = clsAlg (scaleAlgTet (c1 + c2) hab.ne' t) := by
    refine htr (c1 + c2) hab.ne' 0 (fun _ => AlgReal.zero_mem) tBig fun i j => ?_
    have hs : sBig i = (a + b) • stdOt i := by
      ext k; fin_cases i <;> fin_cases k <;> simp [sBig, stdOt, ot]
    change e (sBig i) j = (a + b) * (t.1 i j - t.1 0 j) + 0
    rw [hs, show e ((a + b) • stdOt i) = (a + b) • e (stdOt i) from map_smul L (a + b) (stdOt i)]
    simp [hMe i j]
  have hA_eq : clsAlg tA = clsAlg (scaleAlgTet c1 ha.ne' t) := by
    refine htr c1 ha.ne' 0 (fun _ => AlgReal.zero_mem) tA fun i j => ?_
    have hs : sA i = a • stdOt i := by
      ext k; fin_cases i <;> fin_cases k <;> simp [sA, stdOt, ot]
    change e (sA i) j = a * (t.1 i j - t.1 0 j) + 0
    rw [hs, show e (a • stdOt i) = a • e (stdOt i) from map_smul L a (stdOt i)]
    simp [hMe i j]
  have hB_eq : clsAlg tB = clsAlg (scaleAlgTet c2 hb.ne' t) := by
    let v : R3 := e (fun _ => a)
    have hv : ∀ j, v j ∈ AlgReal := he_alg (fun _ => a) (fun _ => hc1)
    refine htr c2 hb.ne' v hv tB fun i j => ?_
    have hs : sB i = b • stdOt i + (fun _ => a) := by
      ext k; fin_cases i <;> fin_cases k <;> simp [sB, stdOt, ot]
    change e (sB i) j = b * (t.1 i j - t.1 0 j) + v j
    rw [hs, show e (b • stdOt i + (fun _ => a)) = b • e (stdOt i) + e (fun _ => a) from by
      change L (b • stdOt i + (fun _ => a)) = _; rw [map_add, map_smul]; rfl]
    simp [hMe i j, v]
  rw [homPos_clsAlg, homPos_clsAlg, homPos_clsAlg, ← hBig_eq, ← hA_eq, ← hB_eq, hsimp]

lemma homPos_add (c1 c2 : AlgReal) (h1 : 0 < (c1 : ℝ)) (h2 : 0 < (c2 : ℝ)) (x : X) :
    homPos (c1 + c2) (add_pos h1 h2) x = homPos c1 h1 x + homPos c2 h2 x := by
  refine QuotientAddGroup.induction_on x fun f => ?_
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f1 f2 ih1 ih2 =>
    rw [QuotientAddGroup.mk_add, map_add, map_add, map_add, ih1, ih2]
    abel
  | single t n =>
    have hsm : QuotientAddGroup.mk (s := SubRel ⊔ PrismSub) (Finsupp.single t n) = n • clsAlg t := by
      have h1 : n • (Finsupp.single t (1 : ℤ)) = Finsupp.single t n := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have h2 := map_zsmul (QuotientAddGroup.mk' (SubRel ⊔ PrismSub)) n (Finsupp.single t (1 : ℤ))
      rw [h1] at h2
      exact h2
    change homPos (c1 + c2) _ (QuotientAddGroup.mk (Finsupp.single t n)) =
      homPos c1 _ (QuotientAddGroup.mk (Finsupp.single t n)) +
      homPos c2 _ (QuotientAddGroup.mk (Finsupp.single t n))
    rw [hsm, map_zsmul, map_zsmul, map_zsmul, homPos_add_single c1 c2 h1 h2 t]
    exact smul_add (M := ℤ) (A := X) n _ _

lemma homPos_congr {a b : AlgReal} (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (h : a = b) (x : X) :
    homPos a ha x = homPos b hb x := by
  subst h; rfl

noncomputable def smulAlg (c : AlgReal) (x : X) : X := by
  classical
  exact if h1 : 0 < (c : ℝ) then homPos c h1 x
    else if h2 : (c : ℝ) < 0 then -(homPos (-c) (neg_pos.mpr h2) x)
    else 0

lemma smulAlg_pos {c : AlgReal} (hc : 0 < (c : ℝ)) (x : X) :
    smulAlg c x = homPos c hc x := by
  unfold smulAlg; rw [dif_pos hc]

lemma smulAlg_neg (c : AlgReal) (x : X) : smulAlg (-c) x = -(smulAlg c x) := by
  unfold smulAlg
  by_cases h1 : 0 < (c : ℝ)
  · have hn1 : ¬ (0 < ((-c : AlgReal) : ℝ)) := by simp; linarith
    have hn2 : ((-c : AlgReal) : ℝ) < 0 := by simp; linarith
    rw [dif_pos h1, dif_neg hn1, dif_pos hn2]
    congr 2; simp
  · by_cases h2 : (c : ℝ) < 0
    · have hp : 0 < ((-c : AlgReal) : ℝ) := by simp; linarith
      rw [dif_neg h1, dif_pos h2, dif_pos hp, neg_neg]
    · have h0 : (c : ℝ) = 0 := by linarith
      have hc0 : c = 0 := algReal_ext h0
      subst hc0
      simp

lemma smulAlg_zero (x : X) : smulAlg 0 x = 0 := by
  unfold smulAlg; simp

lemma smulAlg_add_right (c : AlgReal) (x y : X) :
    smulAlg c (x + y) = smulAlg c x + smulAlg c y := by
  unfold smulAlg
  split_ifs with h1 h2
  · exact map_add _ x y
  · rw [map_add, neg_add]
  · simp

lemma smulAlg_add_left (c1 c2 : AlgReal) (x : X) :
    smulAlg (c1 + c2) x = smulAlg c1 x + smulAlg c2 x := by
  have haux : ∀ a b : AlgReal, 0 < (a : ℝ) → 0 < (b : ℝ) →
      smulAlg (a - b) x = smulAlg a x - smulAlg b x := by
    intro a b ha hb
    rcases lt_trichotomy (a : ℝ) (b : ℝ) with hlt | heq | hgt
    · have hba : 0 < ((b - a : AlgReal) : ℝ) := by
        change 0 < (b : ℝ) - (a : ℝ); linarith
      have heq1 : b = a + (b - a) := by ring
      have h1 := homPos_add a (b - a) ha hba x
      have h2 : homPos b hb x = homPos a ha x + homPos (b - a) hba x := by
        rw [homPos_congr hb (add_pos ha hba) heq1 x]; exact h1
      rw [show a - b = -(b - a) by ring, smulAlg_neg, smulAlg_pos hba, smulAlg_pos ha, smulAlg_pos hb]
      rw [h2]; abel
    · have hab : a = b := algReal_ext heq
      subst hab; rw [sub_self, smulAlg_zero, sub_self]
    · have hab : 0 < ((a - b : AlgReal) : ℝ) := by
        change 0 < (a : ℝ) - (b : ℝ); linarith
      have heq1 : a = b + (a - b) := by ring
      have h1 := homPos_add b (a - b) hb hab x
      have h2 : homPos a ha x = homPos b hb x + homPos (a - b) hab x := by
        rw [homPos_congr ha (add_pos hb hab) heq1 x]; exact h1
      rw [smulAlg_pos hab, smulAlg_pos ha, smulAlg_pos hb, h2]; abel
  rcases lt_trichotomy (c1 : ℝ) 0 with h1n | h1z | h1p
  · rcases lt_trichotomy (c2 : ℝ) 0 with h2n | h2z | h2p
    · have h1' : 0 < ((-c1 : AlgReal) : ℝ) := by simp; linarith
      have h2' : 0 < ((-c2 : AlgReal) : ℝ) := by simp; linarith
      calc smulAlg (c1 + c2) x = smulAlg (-((-c1) + (-c2))) x := by congr 1; ring
        _ = -(smulAlg ((-c1) + (-c2)) x) := smulAlg_neg _ x
        _ = -(homPos ((-c1) + (-c2)) (add_pos h1' h2') x) := by rw [smulAlg_pos]
        _ = -(homPos (-c1) h1' x + homPos (-c2) h2' x) := by rw [homPos_add]
        _ = -(smulAlg (-c1) x) + -(smulAlg (-c2) x) := by rw [smulAlg_pos h1', smulAlg_pos h2', neg_add]
        _ = smulAlg c1 x + smulAlg c2 x := by rw [smulAlg_neg, smulAlg_neg, neg_neg, neg_neg]
    · have hc2 : c2 = 0 := algReal_ext h2z; subst hc2; simp [smulAlg_zero]
    · have h1' : 0 < ((-c1 : AlgReal) : ℝ) := by simp; linarith
      calc smulAlg (c1 + c2) x = smulAlg (c2 - (-c1)) x := by congr 1; ring
        _ = smulAlg c2 x - smulAlg (-c1) x := haux c2 (-c1) h2p h1'
        _ = smulAlg c1 x + smulAlg c2 x := by rw [smulAlg_neg]; abel
  · have hc1 : c1 = 0 := algReal_ext h1z; subst hc1; simp [smulAlg_zero]
  · rcases lt_trichotomy (c2 : ℝ) 0 with h2n | h2z | h2p
    · have h2' : 0 < ((-c2 : AlgReal) : ℝ) := by simp; linarith
      calc smulAlg (c1 + c2) x = smulAlg (c1 - (-c2)) x := by congr 1; ring
        _ = smulAlg c1 x - smulAlg (-c2) x := haux c1 (-c2) h1p h2'
        _ = smulAlg c1 x + smulAlg c2 x := by rw [smulAlg_neg]; abel
    · have hc2 : c2 = 0 := algReal_ext h2z; subst hc2; simp [smulAlg_zero]
    · rw [smulAlg_pos (add_pos h1p h2p), smulAlg_pos h1p, smulAlg_pos h2p, homPos_add]

lemma smulAlg_mul (c1 c2 : AlgReal) (x : X) :
    smulAlg (c1 * c2) x = smulAlg c1 (smulAlg c2 x) := by
  rcases lt_trichotomy (c1 : ℝ) 0 with h1n | h1z | h1p
  · have h1' : 0 < ((-c1 : AlgReal) : ℝ) := by simp; linarith
    rcases lt_trichotomy (c2 : ℝ) 0 with h2n | h2z | h2p
    · have h2' : 0 < ((-c2 : AlgReal) : ℝ) := by simp; linarith
      have hm : c1 * c2 = (-c1) * (-c2) := by ring
      rw [hm, smulAlg_pos (mul_pos h1' h2'), homPos_mul]
      have h1s : smulAlg c1 (smulAlg c2 x) = -(homPos (-c1) h1' (smulAlg c2 x)) := by
        have := smulAlg_neg (-c1) (smulAlg c2 x)
        rw [neg_neg, smulAlg_pos h1'] at this
        exact this
      have h2s : smulAlg c2 x = -(homPos (-c2) h2' x) := by
        have := smulAlg_neg (-c2) x
        rw [neg_neg, smulAlg_pos h2'] at this
        exact this
      rw [h1s, h2s, map_neg, neg_neg]
    · have hc2 : c2 = 0 := algReal_ext h2z; subst hc2; simp only [mul_zero, smulAlg_zero]
      have : smulAlg c1 0 = 0 := by
        have := smulAlg_add_right c1 0 0; simpa using this.symm
      exact this.symm
    · have hm : c1 * c2 = -((-c1) * c2) := by ring
      rw [hm, smulAlg_neg, smulAlg_pos (mul_pos h1' h2p), homPos_mul]
      have : smulAlg c1 (smulAlg c2 x) = -(smulAlg (-c1) (smulAlg c2 x)) := by
        rw [← smulAlg_neg, neg_neg]
      rw [this, smulAlg_pos h1', smulAlg_pos h2p]
  · have hc1 : c1 = 0 := algReal_ext h1z; subst hc1; simp [smulAlg_zero]
  · rcases lt_trichotomy (c2 : ℝ) 0 with h2n | h2z | h2p
    · have h2' : 0 < ((-c2 : AlgReal) : ℝ) := by simp; linarith
      have hm : c1 * c2 = -(c1 * (-c2)) := by ring
      rw [hm, smulAlg_neg, smulAlg_pos (mul_pos h1p h2'), homPos_mul]
      have : smulAlg c2 x = -(homPos (-c2) h2' x) := by
        rw [← smulAlg_pos h2', ← smulAlg_neg, neg_neg]
      rw [this, smulAlg_pos h1p, map_neg]
    · have hc2 : c2 = 0 := algReal_ext h2z; subst hc2
      simp only [mul_zero, smulAlg_zero]
      rw [smulAlg_pos h1p, map_zero]
    · rw [smulAlg_pos (mul_pos h1p h2p), smulAlg_pos h1p, smulAlg_pos h2p, homPos_mul]

noncomputable instance : Module AlgReal X where
  smul := smulAlg
  one_smul x := by change smulAlg 1 x = x; rw [smulAlg_pos (by norm_num)]; exact homPos_one x
  mul_smul := smulAlg_mul
  smul_zero c := by
    change smulAlg c 0 = 0
    have h := smulAlg_add_right c 0 0
    simpa using h.symm
  smul_add := smulAlg_add_right
  add_smul := smulAlg_add_left
  zero_smul := smulAlg_zero

lemma smul_cls_pos (c : AlgReal) (hc : 0 < (c : ℝ)) {t : RTet}
    (ht1 : ∀ i j, t i j ∈ AlgReal) (ht2 : tetDet t ≠ 0) :
    c • cls t = cls (scaleTet c t) := by
  let ta : AlgTetR := ⟨t, ht1, ht2⟩
  change smulAlg c (cls ta.1) = cls (scaleAlgTet c hc.ne' ta).1
  rw [cls_of_alg, cls_of_alg, smulAlg_pos hc, homPos_clsAlg]

/-! ### Section 5: Canonical orthoscheme T(u, v) -/

noncomputable def T (u v : AlgReal) : X := by
  classical
  exact if h : (0 < (u : ℝ) ∧ (u : ℝ) < 1) ∧ (0 < (v : ℝ) ∧ (v : ℝ) < 1) then
    let ca : ℝ := Real.sqrt ((1 - (u : ℝ)) / (u : ℝ))
    let cb : ℝ := Real.sqrt ((1 - (v : ℝ)) / (v : ℝ))
    cls (ot ca (ca * cb) cb)
  else 0

/-! ### Section 6: CutEdge for cls and H1 (S1, Orth, S4, S3) -/

lemma isOrth_fin3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : R 0 0 * R 0 0 + R 1 0 * R 1 0 + R 2 0 * R 2 0 = 1)
    (h01 : R 0 0 * R 0 1 + R 1 0 * R 1 1 + R 2 0 * R 2 1 = 0)
    (h02 : R 0 0 * R 0 2 + R 1 0 * R 1 2 + R 2 0 * R 2 2 = 0)
    (h11 : R 0 1 * R 0 1 + R 1 1 * R 1 1 + R 2 1 * R 2 1 = 1)
    (h12 : R 0 1 * R 0 2 + R 1 1 * R 1 2 + R 2 1 * R 2 2 = 0)
    (h22 : R 0 2 * R 0 2 + R 1 2 * R 1 2 + R 2 2 * R 2 2 = 1) :
    IsOrthogonal R := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · exact h00
  · exact h01
  · exact h02
  · show R 0 1 * R 0 0 + R 1 1 * R 1 0 + R 2 1 * R 2 0 = 0; rw [← h01]; ring
  · exact h11
  · exact h12
  · show R 0 2 * R 0 0 + R 1 2 * R 1 0 + R 2 2 * R 2 0 = 0; rw [← h02]; ring
  · show R 0 2 * R 0 1 + R 1 2 * R 1 1 + R 2 2 * R 2 1 = 0; rw [← h12]; ring
  · exact h22

lemma ot_mem_alg {x y z : ℝ} (hx : x ∈ AlgReal) (hy : y ∈ AlgReal) (hz : z ∈ AlgReal) :
    ∀ i j, ot x y z i j ∈ AlgReal := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [ot, hx, hy, hz, AlgReal.zero_mem]

lemma T_eq_cls {u v : AlgReal} (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1) (hv : 0 < (v : ℝ) ∧ (v : ℝ) < 1) :
    T u v = cls (ot (Real.sqrt ((1 - (u : ℝ)) / (u : ℝ)))
      (Real.sqrt ((1 - (u : ℝ)) / (u : ℝ)) * Real.sqrt ((1 - (v : ℝ)) / (v : ℝ)))
      (Real.sqrt ((1 - (v : ℝ)) / (v : ℝ)))) := by
  unfold T; rw [dif_pos ⟨hu, hv⟩]

lemma S1_symm (u v : AlgReal) (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1) (hv : 0 < (v : ℝ) ∧ (v : ℝ) < 1) :
    T u v = T v u := by
  rw [T_eq_cls hu hv, T_eq_cls hv hu]
  let caA : AlgReal := algSqrt ((1 - u) / u) (by
    change 0 ≤ (1 - (u : ℝ)) / (u : ℝ); exact div_nonneg (by linarith [hu.2]) hu.1.le)
  let cbA : AlgReal := algSqrt ((1 - v) / v) (by
    change 0 ≤ (1 - (v : ℝ)) / (v : ℝ); exact div_nonneg (by linarith [hv.2]) hv.1.le)
  have hca_eq : (caA : ℝ) = Real.sqrt ((1 - (u : ℝ)) / (u : ℝ)) := by
    simp [caA, algSqrt]
  have hcb_eq : (cbA : ℝ) = Real.sqrt ((1 - (v : ℝ)) / (v : ℝ)) := by
    simp [cbA, algSqrt]
  rw [← hca_eq, ← hcb_eq]
  let ca : ℝ := caA
  let cb : ℝ := cbA
  have hca_pos : 0 < ca := by rw [show ca = _ from hca_eq]; exact Real.sqrt_pos.mpr (div_pos (by linarith [hu.2]) hu.1)
  have hcb_pos : 0 < cb := by rw [show cb = _ from hcb_eq]; exact Real.sqrt_pos.mpr (div_pos (by linarith [hv.2]) hv.1)
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]]
  let b : R3 := ![cb, ca * cb, ca]
  have hiso : IsAlgIso R b := by
    refine ⟨isOrth_fin3 (by simp [R]) (by simp [R]) (by simp [R])
      (by simp [R]) (by simp [R]) (by simp [R]), ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;>
        simp [R, AlgReal.zero_mem, AlgReal.neg_mem, AlgReal.one_mem]
    · intro i; fin_cases i <;> simp [b, ca, cb, caA.2, cbA.2, AlgReal.mul_mem caA.2 cbA.2]
  have ht1 : ∀ i j, ot ca (ca * cb) cb i j ∈ AlgReal :=
    ot_mem_alg caA.2 (AlgReal.mul_mem caA.2 cbA.2) cbA.2
  have ht2 : tetDet (ot ca (ca * cb) cb) ≠ 0 := by rw [tetDet_ot]; positivity
  have hs1 : ∀ i j, ot cb (cb * ca) ca i j ∈ AlgReal :=
    ot_mem_alg cbA.2 (AlgReal.mul_mem cbA.2 caA.2) caA.2
  have hs2 : tetDet (ot cb (cb * ca) ca) ≠ 0 := by rw [tetDet_ot]; positivity
  change cls (ot ca (ca * cb) cb) = cls (ot cb (cb * ca) ca)
  rw [← cls_iso hiso ht1 ht2]
  let ta : AlgTetR := ⟨applyIsoTet R b (ot ca (ca * cb) cb),
    applyIsoTet_mem_alg hiso ht1, tetDet_ne_zero_applyIsoTet hiso.1 b ht2⟩
  let tb : AlgTetR := ⟨ot cb (cb * ca) ca, hs1, hs2⟩
  change cls ta.1 = cls tb.1
  rw [cls_of_alg, cls_of_alg]
  apply cls_perm
  have hv0 : applyIsoTet R b (ot ca (ca * cb) cb) 0 = ot cb (cb * ca) ca 3 := by
    ext j; fin_cases j <;> simp [applyIsoTet, applyIso, R, b, ot, Fin.sum_univ_three] <;> ring
  have hv1 : applyIsoTet R b (ot ca (ca * cb) cb) 1 = ot cb (cb * ca) ca 2 := by
    ext j; fin_cases j <;> simp [applyIsoTet, applyIso, R, b, ot, Fin.sum_univ_three] <;> ring
  have hv2 : applyIsoTet R b (ot ca (ca * cb) cb) 2 = ot cb (cb * ca) ca 1 := by
    ext j; fin_cases j <;> simp [applyIsoTet, applyIso, R, b, ot, Fin.sum_univ_three] <;> ring
  have hv3 : applyIsoTet R b (ot ca (ca * cb) cb) 3 = ot cb (cb * ca) ca 0 := by
    ext j; fin_cases j <;> simp [applyIsoTet, applyIso, R, b, ot, Fin.sum_univ_three] <;> ring
  ext p
  simp only [Set.mem_range, ta, tb]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨3, hv0.symm⟩
    · exact ⟨2, hv1.symm⟩
    · exact ⟨1, hv2.symm⟩
    · exact ⟨0, hv3.symm⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨3, hv3⟩
    · exact ⟨2, hv2⟩
    · exact ⟨1, hv1⟩
    · exact ⟨0, hv0⟩

lemma Orth_eq (x y z : AlgReal) (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) (hz : 0 < (z : ℝ)) :
    cls (ot x y z) = (x * z / y) • T (z ^ 2 / (y ^ 2 + z ^ 2)) (x ^ 2 / (y ^ 2 + x ^ 2)) := by
  let u : AlgReal := z ^ 2 / (y ^ 2 + z ^ 2)
  let v : AlgReal := x ^ 2 / (y ^ 2 + x ^ 2)
  have hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
    change 0 < (z : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (z : ℝ) ^ 2) ∧ (z : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (z : ℝ) ^ 2) < 1
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; nlinarith⟩
  have hv : 0 < (v : ℝ) ∧ (v : ℝ) < 1 := by
    change 0 < (x : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (x : ℝ) ^ 2) ∧ (x : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (x : ℝ) ^ 2) < 1
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; nlinarith⟩
  rw [T_eq_cls hu hv]
  have hca : Real.sqrt ((1 - (u : ℝ)) / (u : ℝ)) = (y : ℝ) / (z : ℝ) := by
    have h1 : (1 - (u : ℝ)) / (u : ℝ) = ((y : ℝ) / (z : ℝ)) ^ 2 := by
      change (1 - (z : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (z : ℝ) ^ 2)) / ((z : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (z : ℝ) ^ 2)) = _
      have hd : (y : ℝ) ^ 2 + (z : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hd, hz.ne']; ring
    rw [h1, Real.sqrt_sq (div_nonneg hy.le hz.le)]
  have hcb : Real.sqrt ((1 - (v : ℝ)) / (v : ℝ)) = (y : ℝ) / (x : ℝ) := by
    have h1 : (1 - (v : ℝ)) / (v : ℝ) = ((y : ℝ) / (x : ℝ)) ^ 2 := by
      change (1 - (x : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (x : ℝ) ^ 2)) / ((x : ℝ) ^ 2 / ((y : ℝ) ^ 2 + (x : ℝ) ^ 2)) = _
      have hd : (y : ℝ) ^ 2 + (x : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hd, hx.ne']; ring
    rw [h1, Real.sqrt_sq (div_nonneg hy.le hx.le)]
  rw [hca, hcb]
  have hc : 0 < ((x * z / y : AlgReal) : ℝ) := by
    change 0 < (x : ℝ) * (z : ℝ) / (y : ℝ); positivity
  have ht1 : ∀ i j, ot ((y : ℝ) / z) ((y : ℝ) / z * ((y : ℝ) / x)) ((y : ℝ) / x) i j ∈ AlgReal :=
    ot_mem_alg (AlgReal.div_mem y.2 z.2)
      (AlgReal.mul_mem (AlgReal.div_mem y.2 z.2) (AlgReal.div_mem y.2 x.2))
      (AlgReal.div_mem y.2 x.2)
  have ht2 : tetDet (ot ((y : ℝ) / z) ((y : ℝ) / z * ((y : ℝ) / x)) ((y : ℝ) / x)) ≠ 0 := by
    rw [tetDet_ot]; positivity
  rw [smul_cls_pos (x * z / y) hc ht1 ht2]
  congr 1
  have h1 : (x : ℝ) * z / y * ((y : ℝ) / z) = x := by field_simp [hy.ne', hz.ne']
  have h2 : (x : ℝ) * z / y * ((y : ℝ) / z * ((y : ℝ) / x)) = y := by field_simp [hx.ne', hy.ne', hz.ne']
  have h3 : (x : ℝ) * z / y * ((y : ℝ) / x) = z := by field_simp [hx.ne', hy.ne']
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleTet, ot, h1, h2, h3]

private lemma vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma fin4_ext {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext i; fin_cases i <;> assumption

private lemma fin3_ext {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i; fin_cases i <;> assumption

private lemma S4_t2_eq (A B C : AlgReal) (hA : 0 < (A : ℝ)) (hB : 0 < (B : ℝ)) (hC : 0 < (C : ℝ)) :
    cls (prismTet2 ![0, 0, 0] ![(A : ℝ), 0, 0] ![(A : ℝ), (B : ℝ), 0] ![0, 0, (C : ℝ)]) =
      cls (ot A C B) := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  have hiso : IsAlgIso R 0 := ⟨isOrth_fin3 (by simp [R]) (by simp [R]) (by simp [R])
    (by simp [R]) (by simp [R]) (by simp [R]),
    by intro i j; fin_cases i <;> fin_cases j <;> simp [R, AlgReal.zero_mem, AlgReal.one_mem],
    fun _ => AlgReal.zero_mem⟩
  have heq : prismTet2 ![0, 0, 0] ![(A : ℝ), 0, 0] ![(A : ℝ), (B : ℝ), 0] ![0, 0, (C : ℝ)] =
      applyIsoTet R 0 (ot A C B) := by
    apply fin4_ext <;> apply fin3_ext <;>
      (simp only [prismTet2, applyIsoTet, applyIso, R, ot, Fin.sum_univ_three, Pi.zero_apply,
        vec4_0, vec4_1, vec4_2, vec4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  rw [heq]
  exact cls_iso hiso (ot_mem_alg A.2 C.2 B.2) (by rw [tetDet_ot]; positivity)

private lemma S4_t3_eq (A B C : AlgReal) (hA : 0 < (A : ℝ)) (hB : 0 < (B : ℝ)) (hC : 0 < (C : ℝ)) :
    cls (prismTet3 ![0, 0, 0] ![(A : ℝ), 0, 0] ![(A : ℝ), (B : ℝ), 0] ![0, 0, (C : ℝ)]) =
      cls (ot C A B) := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  have hiso : IsAlgIso R 0 := ⟨isOrth_fin3 (by simp [R]) (by simp [R]) (by simp [R])
    (by simp [R]) (by simp [R]) (by simp [R]),
    by intro i j; fin_cases i <;> fin_cases j <;> simp [R, AlgReal.zero_mem, AlgReal.one_mem],
    fun _ => AlgReal.zero_mem⟩
  have heq : prismTet3 ![0, 0, 0] ![(A : ℝ), 0, 0] ![(A : ℝ), (B : ℝ), 0] ![0, 0, (C : ℝ)] =
      applyIsoTet R 0 (ot C A B) := by
    apply fin4_ext <;> apply fin3_ext <;>
      (simp only [prismTet3, applyIsoTet, applyIso, R, ot, Fin.sum_univ_three, Pi.zero_apply,
        vec4_0, vec4_1, vec4_2, vec4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  rw [heq]
  exact cls_iso hiso (ot_mem_alg C.2 A.2 B.2) (by rw [tetDet_ot]; positivity)

private lemma S4_prism_aux (A B C : AlgReal) (hA : 0 < (A : ℝ)) (hB : 0 < (B : ℝ)) (hC : 0 < (C : ℝ)) :
    cls (ot A B C) + cls (ot A C B) + cls (ot C A B) = 0 := by
  let p0 : R3 := ![0, 0, 0]; let p1 : R3 := ![A, 0, 0]; let p2 : R3 := ![A, B, 0]; let w : R3 := ![0, 0, C]
  have hABC : 0 < (A : ℝ) * B * C := by positivity
  have ht1_alg : ∀ i j, prismTet1 p0 p1 p2 w i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [prismTet1, p0, p1, p2, w, AlgReal.zero_mem, A.2, B.2, C.2]
  have ht1_det : tetDet (prismTet1 p0 p1 p2 w) ≠ 0 := by
    have heq : tetDet (prismTet1 p0 p1 p2 w) = (A : ℝ) * B * C := by
      unfold tetDet prismTet1; rw [Matrix.det_fin_three]
      simp only [p0, p1, p2, w, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    rw [heq]; positivity
  have ht2_alg : ∀ i j, prismTet2 p0 p1 p2 w i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [prismTet2, p0, p1, p2, w, AlgReal.zero_mem, A.2, B.2, C.2]
  have ht2_det : tetDet (prismTet2 p0 p1 p2 w) ≠ 0 := by
    have heq : tetDet (prismTet2 p0 p1 p2 w) = -((A : ℝ) * B * C) := by
      unfold tetDet prismTet2; rw [Matrix.det_fin_three]
      simp only [p0, p1, p2, w, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    rw [heq]; linarith
  have ht3_alg : ∀ i j, prismTet3 p0 p1 p2 w i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [prismTet3, p0, p1, p2, w, AlgReal.zero_mem, A.2, B.2, C.2]
  have ht3_det : tetDet (prismTet3 p0 p1 p2 w) ≠ 0 := by
    have heq : tetDet (prismTet3 p0 p1 p2 w) = (A : ℝ) * B * C := by
      unfold tetDet prismTet3; rw [Matrix.det_fin_three]
      simp only [p0, p1, p2, w, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    rw [heq]; positivity
  have hpr : cls (prismTet1 p0 p1 p2 w) + cls (prismTet2 p0 p1 p2 w) + cls (prismTet3 p0 p1 p2 w) = 0 := by
    let t1 : AlgTetR := ⟨prismTet1 p0 p1 p2 w, ht1_alg, ht1_det⟩
    let t2 : AlgTetR := ⟨prismTet2 p0 p1 p2 w, ht2_alg, ht2_det⟩
    let t3 : AlgTetR := ⟨prismTet3 p0 p1 p2 w, ht3_alg, ht3_det⟩
    change cls t1.1 + cls t2.1 + cls t3.1 = 0
    rw [cls_of_alg, cls_of_alg, cls_of_alg]
    exact clsAlg_prism p0 p1 p2 w t1 t2 t3 rfl rfl rfl
  have ht1_eq : prismTet1 p0 p1 p2 w = ot A B C := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [prismTet1, ot, p0, p1, p2, w]
  rw [ht1_eq, S4_t2_eq A B C hA hB hC, S4_t3_eq A B C hA hB hC] at hpr
  exact hpr

lemma S4_kuhn (a b c : AlgReal) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hc : 0 < (c : ℝ)) :
    (b * c) • T (b / (b + a)) (c / (c + a)) +
    (c * a) • T (c / (c + b)) (a / (a + b)) +
    (a * b) • T (a / (a + c)) (b / (b + c)) = 0 := by
  let A : AlgReal := algSqrt a ha.le
  let B : AlgReal := algSqrt b hb.le
  let C : AlgReal := algSqrt c hc.le
  have hA : 0 < (A : ℝ) := Real.sqrt_pos.mpr ha
  have hB : 0 < (B : ℝ) := Real.sqrt_pos.mpr hb
  have hC : 0 < (C : ℝ) := Real.sqrt_pos.mpr hc
  have hA2 : A ^ 2 = a := algReal_ext (by change (Real.sqrt (a : ℝ)) ^ 2 = a; exact Real.sq_sqrt ha.le)
  have hB2 : B ^ 2 = b := algReal_ext (by change (Real.sqrt (b : ℝ)) ^ 2 = b; exact Real.sq_sqrt hb.le)
  have hC2 : C ^ 2 = c := algReal_ext (by change (Real.sqrt (c : ℝ)) ^ 2 = c; exact Real.sq_sqrt hc.le)
  have hpr := S4_prism_aux A B C hA hB hC
  rw [Orth_eq A B C hA hB hC, Orth_eq A C B hA hC hB, Orth_eq C A B hC hA hB] at hpr
  rw [hA2, hB2, hC2] at hpr
  have hS1_2 : T (b / (c + b)) (a / (c + a)) = T (a / (a + c)) (b / (b + c)) := by
    have h1 : b / (c + b) = b / (b + c) := by ring
    have h2 : a / (c + a) = a / (a + c) := by ring
    rw [h1, h2]
    exact S1_symm (b / (b + c)) (a / (a + c))
      ⟨by change 0 < (b : ℝ) / ((b : ℝ) + c); positivity,
       by change (b : ℝ) / ((b : ℝ) + c) < 1; rw [div_lt_one (by linarith)]; linarith⟩
      ⟨by change 0 < (a : ℝ) / ((a : ℝ) + c); positivity,
       by change (a : ℝ) / ((a : ℝ) + c) < 1; rw [div_lt_one (by linarith)]; linarith⟩
  have h1c : c / (b + c) = c / (c + b) := by ring
  have h1a : a / (b + a) = a / (a + b) := by ring
  have h3b : b / (a + b) = b / (b + a) := by ring
  have h3c : c / (a + c) = c / (c + a) := by ring
  rw [hS1_2, h1c, h1a, h3b, h3c] at hpr
  -- Multiply hpr by A * B * C!
  have hmul := congrArg (fun z : X => (A * B * C) • z) hpr
  simp only [smul_add, smul_smul, smul_zero] at hmul
  have hc1 : A * B * C * (A * C / B) = c * a := by
    have hBn : B ≠ 0 := fun h => hB.ne' (congrArg Subtype.val h)
    calc A * B * C * (A * C / B) = A ^ 2 * C ^ 2 * (B / B) := by ring
      _ = a * c * 1 := by rw [hA2, hC2, div_self hBn]
      _ = c * a := by ring
  have hc2 : A * B * C * (A * B / C) = a * b := by
    have hCn : C ≠ 0 := fun h => hC.ne' (congrArg Subtype.val h)
    calc A * B * C * (A * B / C) = A ^ 2 * B ^ 2 * (C / C) := by ring
      _ = a * b * 1 := by rw [hA2, hB2, div_self hCn]
      _ = a * b := by ring
  have hc3 : A * B * C * (C * B / A) = b * c := by
    have hAn : A ≠ 0 := fun h => hA.ne' (congrArg Subtype.val h)
    calc A * B * C * (C * B / A) = B ^ 2 * C ^ 2 * (A / A) := by ring
      _ = b * c * 1 := by rw [hB2, hC2, div_self hAn]
      _ = b * c := by ring
  rw [hc1, hc2, hc3] at hmul
  calc (b * c) • T (b / (b + a)) (c / (c + a)) + (c * a) • T (c / (c + b)) (a / (a + b)) +
        (a * b) • T (a / (a + c)) (b / (b + c))
      = (c * a) • T (c / (c + b)) (a / (a + b)) + (a * b) • T (a / (a + c)) (b / (b + c)) +
        (b * c) • T (b / (b + a)) (c / (c + a)) := by abel
    _ = 0 := hmul

lemma CutEdge_cls {P Q R S : R3} (hdet : tetDet ![P, Q, R, S] ≠ 0)
    (halg : ∀ i j, (![P, Q, R, S] : RTet) i j ∈ AlgReal)
    {t : AlgReal} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    let M : R3 := fun j => (1 - (t : ℝ)) * Q j + (t : ℝ) * R j
    cls ![P, Q, R, S] = cls ![P, Q, M, S] + cls ![P, M, R, S] := by
  intro M
  let s1 : RTet := ![![0, 0, 0], ![1, 0, 0], ![1, t, 0], ![1, 1, 1]]
  let s2 : RTet := ![![0, 0, 0], ![1, t, 0], ![1, 1, 0], ![1, 1, 1]]
  have h1t : 0 < 1 - (t : ℝ) := by linarith
  have hdet1 : tetDet s1 ≠ 0 := by
    have heq : tetDet s1 = (t : ℝ) := by
      unfold tetDet s1; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
    rw [heq]; linarith
  have hdet2 : tetDet s2 ≠ 0 := by
    have heq : tetDet s2 = 1 - (t : ℝ) := by
      unfold tetDet s2; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
    rw [heq]; linarith
  have hinv1 : ∀ p : R3, (tetAffEquiv s1 hdet1).symm p = ![p 0, (p 1 - (1 - t) * p 2) / t, p 2] := by
    intro p
    apply (tetAffEquiv s1 hdet1).injective
    rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
    ext j; fin_cases j <;> simp [s1, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp [ht0.ne']; ring
  have hs1 : tetSet s1 = { p : R3 | 0 ≤ p 2 ∧ p 2 ≤ p 1 ∧ p 1 ≤ (t : ℝ) * p 0 + (1 - t) * p 2 ∧ p 0 ≤ 1 } ∧
      interior (tetSet s1) = { p : R3 | 0 < p 2 ∧ p 2 < p 1 ∧ p 1 < (t : ℝ) * p 0 + (1 - t) * p 2 ∧ p 0 < 1 } := by
    apply tetSet_and_interior_of_mem hdet1
    · intro p
      rw [hinv1]
      have k0 : (![p 0, (p 1 - (1 - (t : ℝ)) * p 2) / t, p 2] : R3) 0 = p 0 := rfl
      have k1 : (![p 0, (p 1 - (1 - (t : ℝ)) * p 2) / t, p 2] : R3) 1 = (p 1 - (1 - t) * p 2) / t := rfl
      have k2 : (![p 0, (p 1 - (1 - (t : ℝ)) * p 2) / t, p 2] : R3) 2 = p 2 := rfl
      simp only [stdSet, Set.mem_setOf_eq, k0, k1, k2]
      constructor
      · rintro ⟨a, b, c, d⟩
        refine ⟨a, ?_, ?_, d⟩
        · rw [le_div_iff₀ ht0]; nlinarith
        · rw [div_le_iff₀ ht0]; nlinarith
      · rintro ⟨a, b, c, d⟩
        rw [le_div_iff₀ ht0] at b; rw [div_le_iff₀ ht0] at c
        exact ⟨a, by nlinarith, by nlinarith, d⟩
    · intro p
      rw [hinv1]
      have k0 : (![p 0, (p 1 - (1 - (t : ℝ)) * p 2) / t, p 2] : R3) 0 = p 0 := rfl
      have k1 : (![p 0, (p 1 - (1 - (t : ℝ)) * p 2) / t, p 2] : R3) 1 = (p 1 - (1 - t) * p 2) / t := rfl
      have k2 : (![p 0, (p 1 - (1 - (t : ℝ)) * p 2) / t, p 2] : R3) 2 = p 2 := rfl
      simp only [stdOpen, Set.mem_setOf_eq, k0, k1, k2]
      constructor
      · rintro ⟨a, b, c, d⟩
        refine ⟨a, ?_, ?_, d⟩
        · rw [lt_div_iff₀ ht0]; nlinarith
        · rw [div_lt_iff₀ ht0]; nlinarith
      · rintro ⟨a, b, c, d⟩
        rw [lt_div_iff₀ ht0] at b; rw [div_lt_iff₀ ht0] at c
        exact ⟨a, by nlinarith, by nlinarith, d⟩
  have hinv2 : ∀ p : R3, (tetAffEquiv s2 hdet2).symm p = ![p 0, (p 1 - (t : ℝ) * p 0) / (1 - t), p 2] := by
    intro p
    apply (tetAffEquiv s2 hdet2).injective
    rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
    ext j; fin_cases j <;> simp [s2, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp [h1t.ne']; ring
  have hs2 : tetSet s2 = { p : R3 | 0 ≤ p 2 ∧ (t : ℝ) * p 0 + (1 - t) * p 2 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 0 ≤ 1 } ∧
      interior (tetSet s2) = { p : R3 | 0 < p 2 ∧ (t : ℝ) * p 0 + (1 - t) * p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < 1 } := by
    apply tetSet_and_interior_of_mem hdet2
    · intro p
      rw [hinv2]
      have k0 : (![p 0, (p 1 - (t : ℝ) * p 0) / (1 - t), p 2] : R3) 0 = p 0 := rfl
      have k1 : (![p 0, (p 1 - (t : ℝ) * p 0) / (1 - t), p 2] : R3) 1 = (p 1 - (t : ℝ) * p 0) / (1 - t) := rfl
      have k2 : (![p 0, (p 1 - (t : ℝ) * p 0) / (1 - t), p 2] : R3) 2 = p 2 := rfl
      simp only [stdSet, Set.mem_setOf_eq, k0, k1, k2]
      constructor
      · rintro ⟨a, b, c, d⟩
        refine ⟨a, ?_, ?_, d⟩
        · rw [le_div_iff₀ h1t]; nlinarith
        · rw [div_le_iff₀ h1t]; nlinarith
      · rintro ⟨a, b, c, d⟩
        rw [le_div_iff₀ h1t] at b; rw [div_le_iff₀ h1t] at c
        exact ⟨a, by nlinarith, by nlinarith, d⟩
    · intro p
      rw [hinv2]
      have k0 : (![p 0, (p 1 - (t : ℝ) * p 0) / (1 - t), p 2] : R3) 0 = p 0 := rfl
      have k1 : (![p 0, (p 1 - (t : ℝ) * p 0) / (1 - t), p 2] : R3) 1 = (p 1 - (t : ℝ) * p 0) / (1 - t) := rfl
      have k2 : (![p 0, (p 1 - (t : ℝ) * p 0) / (1 - t), p 2] : R3) 2 = p 2 := rfl
      simp only [stdOpen, Set.mem_setOf_eq, k0, k1, k2]
      constructor
      · rintro ⟨a, b, c, d⟩
        refine ⟨a, ?_, ?_, d⟩
        · rw [lt_div_iff₀ h1t]; nlinarith
        · rw [div_lt_iff₀ h1t]; nlinarith
      · rintro ⟨a, b, c, d⟩
        rw [lt_div_iff₀ h1t] at b; rw [div_lt_iff₀ h1t] at c
        exact ⟨a, by nlinarith, by nlinarith, d⟩
  have hU_std : tetSet stdOt = tetSet s1 ∪ tetSet s2 := by
    rw [tetSet_stdOt, hs1.1, hs2.1]
    ext p; simp only [stdSet, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, c, d⟩
      rcases le_total (p 1) ((t : ℝ) * p 0 + (1 - t) * p 2) with h | h
      · exact Or.inl ⟨a, b, h, d⟩
      · exact Or.inr ⟨a, h, c, d⟩
    · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
      · exact ⟨a, b, by nlinarith, d⟩
      · exact ⟨a, by nlinarith, c, d⟩
  have hdj_std : dj (tetSet s1) (tetSet s2) := by
    unfold dj; rw [hs1.2, hs2.2, Set.disjoint_left]
    intro p h1 h2; linarith [h1.2.2.1, h2.2.1]
  -- Push forward by e = tetAffEquiv ![P, Q, R, S] hdet
  let e := tetAffEquiv ![P, Q, R, S] hdet
  have he_s1 : (fun i => e (s1 i)) = ![P, Q, M, S] := by
    funext i j
    rw [tetAffEquiv_apply]
    fin_cases i <;> simp [s1, M, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have he_s2 : (fun i => e (s2 i)) = ![P, M, R, S] := by
    funext i j
    rw [tetAffEquiv_apply]
    fin_cases i <;> simp [s2, M, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hM_alg : ∀ j, M j ∈ AlgReal := fun j =>
    AlgReal.add_mem (AlgReal.mul_mem (AlgReal.sub_mem AlgReal.one_mem t.2) (halg 1 j))
      (AlgReal.mul_mem t.2 (halg 2 j))
  have ht1_alg : ∀ i j, (![P, Q, M, S] : RTet) i j ∈ AlgReal := by
    intro i j; fin_cases i
    · exact halg 0 j
    · exact halg 1 j
    · exact hM_alg j
    · exact halg 3 j
  have ht2_alg : ∀ i j, (![P, M, R, S] : RTet) i j ∈ AlgReal := by
    intro i j; fin_cases i
    · exact halg 0 j
    · exact hM_alg j
    · exact halg 2 j
    · exact halg 3 j
  have hdet_eq : ∀ s : RTet, tetDet (fun i => e (s i)) = tetDet s * tetDet ![P, Q, R, S] := by
    intro s
    have hmat : (Matrix.of fun i j : Fin 3 => e (s i.succ) j - e (s 0) j) =
        (Matrix.of fun i j : Fin 3 => s i.succ j - s 0 j) * (tetStepMat ![P, Q, R, S]).transpose := by
      ext i j
      simp only [e, tetAffEquiv_apply, Pi.add_apply, add_sub_add_right_eq_sub, Matrix.of_apply,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    unfold tetDet; rw [hmat, Matrix.det_mul, Matrix.det_transpose, det_tetStepMat]; rfl
  have hd1 : tetDet ![P, Q, M, S] ≠ 0 := by
    rw [← he_s1, hdet_eq]; exact mul_ne_zero hdet1 hdet
  have hd2 : tetDet ![P, M, R, S] ≠ 0 := by
    rw [← he_s2, hdet_eq]; exact mul_ne_zero hdet2 hdet
  let T0 : AlgTetR := ⟨![P, Q, R, S], halg, hdet⟩
  let T1 : AlgTetR := ⟨![P, Q, M, S], ht1_alg, hd1⟩
  let T2 : AlgTetR := ⟨![P, M, R, S], ht2_alg, hd2⟩
  have hU : (⋃ u ∈ [T0], tetSet u.1) = (⋃ u ∈ [T1, T2], tetSet u.1) := by
    have hL : (⋃ u ∈ [T0], tetSet u.1) = tetSet ![P, Q, R, S] := by
      simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]; rfl
    have hR : (⋃ u ∈ [T1, T2], tetSet u.1) = tetSet ![P, Q, M, S] ∪ tetSet ![P, M, R, S] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.iUnion_iUnion_eq_or_left,
        Set.iUnion_iUnion_eq_left, Set.iUnion_empty, Set.union_empty]; rfl
    rw [hL, hR, ← he_s1, ← he_s2, ← image_tetSet_affEquiv, ← image_tetSet_affEquiv, ← Set.image_union,
      ← hU_std, tetSet_stdOt, tetAffEquiv_image_stdSet]
  have hdj : ([T1, T2] : List AlgTetR).Pairwise (fun a b => dj (tetSet a.1) (tetSet b.1)) := by
    rw [List.pairwise_pair]
    change dj (tetSet ![P, Q, M, S]) (tetSet ![P, M, R, S])
    rw [← he_s1, ← he_s2, ← image_tetSet_affEquiv, ← image_tetSet_affEquiv]
    exact affEquiv_preserves_dj e hdj_std
  have hres := clsAlg_dissect (P := [T0]) (Q := [T1, T2]) (by simp) hdj hU
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hres
  rw [cls_of_alg T0, cls_of_alg T1, cls_of_alg T2]; exact hres

private lemma corner_split_aux (xp yp zp t ca sa y0 z1 z2 : AlgReal)
    (hxp : 0 < (xp : ℝ)) (hyp : 0 < (yp : ℝ)) (hzp : 0 < (zp : ℝ))
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hy0 : 0 < (y0 : ℝ)) (hz1 : 0 < (z1 : ℝ)) (hz2 : 0 < (z2 : ℝ))
    (hcs : (ca : ℝ) ^ 2 + (sa : ℝ) ^ 2 = 1)
    (hM1 : (y0 : ℝ) * ca = (1 - (t : ℝ)) * yp)
    (hM2 : (y0 : ℝ) * sa = (t : ℝ) * zp)
    (hZ1a : (z1 : ℝ) * sa = (t : ℝ) * yp)
    (hZ1b : (z1 : ℝ) * ca = (t : ℝ) * zp)
    (hZ2a : (z2 : ℝ) * sa = (1 - (t : ℝ)) * yp)
    (hZ2b : (z2 : ℝ) * ca = (1 - (t : ℝ)) * zp) :
    cls ![![0, 0, 0], ![0, (yp : ℝ), 0], ![0, 0, (zp : ℝ)], ![(xp : ℝ), 0, 0]] =
      cls (ot xp y0 z1) + cls (ot xp y0 z2) := by
  have halg : ∀ i j, (![![0, 0, 0], ![0, (yp : ℝ), 0], ![0, 0, (zp : ℝ)], ![(xp : ℝ), 0, 0]] : RTet) i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [AlgReal.zero_mem, xp.2, yp.2, zp.2]
  have hdet : tetDet ![![0, 0, 0], ![0, (yp : ℝ), 0], ![0, 0, (zp : ℝ)], ![(xp : ℝ), 0, 0]] ≠ 0 := by
    have heq : tetDet ![![0, 0, 0], ![0, (yp : ℝ), 0], ![0, 0, (zp : ℝ)], ![(xp : ℝ), 0, 0]] =
        (yp : ℝ) * zp * xp := by
      unfold tetDet; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
    rw [heq]; positivity
  have hcut := CutEdge_cls hdet halg ht0 ht1
  dsimp only at hcut
  let M : R3 := fun j => (1 - (t : ℝ)) * (![0, (yp : ℝ), 0] : R3) j + (t : ℝ) * (![0, 0, (zp : ℝ)] : R3) j
  let b1 : R3 := ![xp, 0, 0]
  -- First piece
  let R1 : Matrix (Fin 3) (Fin 3) ℝ := ![![-1, 0, 0], ![0, ca, sa], ![0, sa, -ca]]
  have hiso1 : IsAlgIso R1 b1 :=
    ⟨isOrth_fin3 (by simp [R1]) (by simp [R1]) (by simp [R1])
       (by simp [R1]; nlinarith [hcs]) (by simp [R1]; ring) (by simp [R1]; nlinarith [hcs]),
     by intro i j; fin_cases i <;> fin_cases j <;> simp [R1, AlgReal.zero_mem, AlgReal.one_mem, AlgReal.neg_mem, ca.2, sa.2],
     by intro i; fin_cases i <;> simp [b1, xp.2, AlgReal.zero_mem]⟩
  have hpiece1 : cls ![![0, 0, 0], ![0, (yp : ℝ), 0], M, ![(xp : ℝ), 0, 0]] = cls (ot xp y0 z1) := by
    rw [← cls_iso hiso1 (ot_mem_alg xp.2 y0.2 z1.2) (by rw [tetDet_ot]; positivity)]
    have hsub1 : ∀ i j, (![![0, 0, 0], ![0, (yp : ℝ), 0], M, ![(xp : ℝ), 0, 0]] : RTet) i j ∈ AlgReal := by
      intro i j; fin_cases i <;> fin_cases j <;>
        simp [M, AlgReal.zero_mem, xp.2, yp.2, zp.2, AlgReal.mul_mem, AlgReal.sub_mem, AlgReal.one_mem, t.2]
    have hdet1 : tetDet ![![0, 0, 0], ![0, (yp : ℝ), 0], M, ![(xp : ℝ), 0, 0]] ≠ 0 := by
      have heq : tetDet ![![0, 0, 0], ![0, (yp : ℝ), 0], M, ![(xp : ℝ), 0, 0]] =
          (t : ℝ) * yp * zp * xp := by
        unfold tetDet; rw [Matrix.det_fin_three]
        simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
      rw [heq]; positivity
    let ta : AlgTetR := ⟨_, hsub1, hdet1⟩
    let tb : AlgTetR := ⟨applyIsoTet R1 b1 (ot xp y0 z1),
      applyIsoTet_mem_alg hiso1 (ot_mem_alg xp.2 y0.2 z1.2),
      tetDet_ne_zero_applyIsoTet hiso1.1 b1 (by rw [tetDet_ot]; positivity)⟩
    change cls ta.1 = cls tb.1; rw [cls_of_alg, cls_of_alg]
    apply cls_perm
    have h0 : tb.1 0 = ta.1 3 := by
      change applyIsoTet R1 b1 (ot xp y0 z1) 0 = _
      ext j; fin_cases j <;> simp [ta, applyIsoTet, applyIso, R1, b1, ot, Fin.sum_univ_three]
    have h1 : tb.1 1 = ta.1 0 := by
      change applyIsoTet R1 b1 (ot xp y0 z1) 1 = _
      ext j; fin_cases j <;> simp [ta, applyIsoTet, applyIso, R1, b1, ot, Fin.sum_univ_three]
    have h2 : tb.1 2 = ta.1 2 := by
      change applyIsoTet R1 b1 (ot xp y0 z1) 2 = _
      ext j; fin_cases j <;> simp [ta, M, applyIsoTet, applyIso, R1, b1, ot, Fin.sum_univ_three]
      · linarith [hM1]
      · linarith [hM2]
    have h3 : tb.1 3 = ta.1 1 := by
      change applyIsoTet R1 b1 (ot xp y0 z1) 3 = _
      ext j; fin_cases j <;> simp [ta, applyIsoTet, applyIso, R1, b1, ot, Fin.sum_univ_three]
      · linarith [hM1, hZ1a]
      · linarith [hM2, hZ1b]
    ext v; simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨1, h1⟩
      · exact ⟨3, h3⟩
      · exact ⟨2, h2⟩
      · exact ⟨0, h0⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨3, h0.symm⟩
      · exact ⟨0, h1.symm⟩
      · exact ⟨2, h2.symm⟩
      · exact ⟨1, h3.symm⟩
  -- Second piece
  let R2 : Matrix (Fin 3) (Fin 3) ℝ := ![![-1, 0, 0], ![0, ca, -sa], ![0, sa, ca]]
  have hiso2 : IsAlgIso R2 b1 :=
    ⟨isOrth_fin3 (by simp [R2]) (by simp [R2]) (by simp [R2])
       (by simp [R2]; nlinarith [hcs]) (by simp [R2]; ring) (by simp [R2]; nlinarith [hcs]),
     by intro i j; fin_cases i <;> fin_cases j <;> simp [R2, AlgReal.zero_mem, AlgReal.one_mem, AlgReal.neg_mem, ca.2, sa.2],
     by intro i; fin_cases i <;> simp [b1, xp.2, AlgReal.zero_mem]⟩
  have hpiece2 : cls ![![0, 0, 0], M, ![0, 0, (zp : ℝ)], ![(xp : ℝ), 0, 0]] = cls (ot xp y0 z2) := by
    rw [← cls_iso hiso2 (ot_mem_alg xp.2 y0.2 z2.2) (by rw [tetDet_ot]; positivity)]
    have hsub2 : ∀ i j, (![![0, 0, 0], M, ![0, 0, (zp : ℝ)], ![(xp : ℝ), 0, 0]] : RTet) i j ∈ AlgReal := by
      intro i j; fin_cases i <;> fin_cases j <;>
        simp [M, AlgReal.zero_mem, xp.2, yp.2, zp.2, AlgReal.mul_mem, AlgReal.sub_mem, AlgReal.one_mem, t.2]
    have hdet2 : tetDet ![![0, 0, 0], M, ![0, 0, (zp : ℝ)], ![(xp : ℝ), 0, 0]] ≠ 0 := by
      have heq : tetDet ![![0, 0, 0], M, ![0, 0, (zp : ℝ)], ![(xp : ℝ), 0, 0]] =
          (1 - (t : ℝ)) * yp * zp * xp := by
        unfold tetDet; rw [Matrix.det_fin_three]; simp [M, Matrix.of_apply]
      rw [heq]; have : 0 < 1 - (t : ℝ) := by linarith
      positivity
    let ta : AlgTetR := ⟨_, hsub2, hdet2⟩
    let tb : AlgTetR := ⟨applyIsoTet R2 b1 (ot xp y0 z2),
      applyIsoTet_mem_alg hiso2 (ot_mem_alg xp.2 y0.2 z2.2),
      tetDet_ne_zero_applyIsoTet hiso2.1 b1 (by rw [tetDet_ot]; positivity)⟩
    change cls ta.1 = cls tb.1; rw [cls_of_alg, cls_of_alg]
    apply cls_perm
    have h0 : tb.1 0 = ta.1 3 := by
      change applyIsoTet R2 b1 (ot xp y0 z2) 0 = _
      ext j; fin_cases j <;> simp [ta, applyIsoTet, applyIso, R2, b1, ot, Fin.sum_univ_three]
    have h1 : tb.1 1 = ta.1 0 := by
      change applyIsoTet R2 b1 (ot xp y0 z2) 1 = _
      ext j; fin_cases j <;> simp [ta, applyIsoTet, applyIso, R2, b1, ot, Fin.sum_univ_three]
    have h2 : tb.1 2 = ta.1 1 := by
      change applyIsoTet R2 b1 (ot xp y0 z2) 2 = _
      ext j; fin_cases j <;> simp [ta, M, applyIsoTet, applyIso, R2, b1, ot, Fin.sum_univ_three]
      · linarith [hM1]
      · linarith [hM2]
    have h3 : tb.1 3 = ta.1 2 := by
      change applyIsoTet R2 b1 (ot xp y0 z2) 3 = _
      ext j; fin_cases j <;> simp [ta, applyIsoTet, applyIso, R2, b1, ot, Fin.sum_univ_three]
      · linarith [hM1, hZ2a]
      · linarith [hM2, hZ2b]
    ext v; simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
      · exact ⟨0, h0⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨3, h0.symm⟩
      · exact ⟨0, h1.symm⟩
      · exact ⟨1, h2.symm⟩
      · exact ⟨2, h3.symm⟩
  rw [hcut]; exact congrArg₂ (· + ·) hpiece1 hpiece2

private lemma corner_cyc_aux (x y z : AlgReal) (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) (hz : 0 < (z : ℝ)) :
    cls ![![0, 0, 0], ![0, (y : ℝ), 0], ![0, 0, (z : ℝ)], ![(x : ℝ), 0, 0]] =
      cls ![![0, 0, 0], ![0, (x : ℝ), 0], ![0, 0, (y : ℝ)], ![(z : ℝ), 0, 0]] := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  have hiso : IsAlgIso R 0 := ⟨isOrth_fin3 (by simp [R]) (by simp [R]) (by simp [R])
    (by simp [R]) (by simp [R]) (by simp [R]),
    by intro i j; fin_cases i <;> fin_cases j <;> simp [R, AlgReal.zero_mem, AlgReal.one_mem],
    fun _ => AlgReal.zero_mem⟩
  have h1 : ∀ i j, (![![0, 0, 0], ![0, (y : ℝ), 0], ![0, 0, (z : ℝ)], ![(x : ℝ), 0, 0]] : RTet) i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [AlgReal.zero_mem, x.2, y.2, z.2]
  have h2 : ∀ i j, (![![0, 0, 0], ![0, (x : ℝ), 0], ![0, 0, (y : ℝ)], ![(z : ℝ), 0, 0]] : RTet) i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [AlgReal.zero_mem, x.2, y.2, z.2]
  have hd1 : tetDet ![![0, 0, 0], ![0, (y : ℝ), 0], ![0, 0, (z : ℝ)], ![(x : ℝ), 0, 0]] ≠ 0 := by
    have heq : tetDet ![![0, 0, 0], ![0, (y : ℝ), 0], ![0, 0, (z : ℝ)], ![(x : ℝ), 0, 0]] = (y : ℝ) * z * x := by
      unfold tetDet; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
    rw [heq]; positivity
  have hd2 : tetDet ![![0, 0, 0], ![0, (x : ℝ), 0], ![0, 0, (y : ℝ)], ![(z : ℝ), 0, 0]] ≠ 0 := by
    have heq : tetDet ![![0, 0, 0], ![0, (x : ℝ), 0], ![0, 0, (y : ℝ)], ![(z : ℝ), 0, 0]] = (x : ℝ) * y * z := by
      unfold tetDet; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
    rw [heq]; positivity
  rw [← cls_iso hiso h2 hd2]
  let ta : AlgTetR := ⟨_, h1, hd1⟩
  let tb : AlgTetR := ⟨applyIsoTet R 0 _, applyIsoTet_mem_alg hiso h2, tetDet_ne_zero_applyIsoTet hiso.1 0 hd2⟩
  change cls ta.1 = cls tb.1; rw [cls_of_alg, cls_of_alg]
  apply cls_perm
  have k0 : tb.1 0 = ta.1 0 := by ext j; fin_cases j <;> simp [ta, tb, applyIsoTet, applyIso, R, Fin.sum_univ_three]
  have k1 : tb.1 1 = ta.1 3 := by ext j; fin_cases j <;> simp [ta, tb, applyIsoTet, applyIso, R, Fin.sum_univ_three]
  have k2 : tb.1 2 = ta.1 1 := by ext j; fin_cases j <;> simp [ta, tb, applyIsoTet, applyIso, R, Fin.sum_univ_three]
  have k3 : tb.1 3 = ta.1 2 := by ext j; fin_cases j <;> simp [ta, tb, applyIsoTet, applyIso, R, Fin.sum_univ_three]
  ext v; simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i
    · exact ⟨0, k0⟩
    · exact ⟨2, k2⟩
    · exact ⟨3, k3⟩
    · exact ⟨1, k1⟩
  · rintro ⟨i, rfl⟩; fin_cases i
    · exact ⟨0, k0.symm⟩
    · exact ⟨3, k1.symm⟩
    · exact ⟨1, k2.symm⟩
    · exact ⟨2, k3.symm⟩

lemma S3_right_corner (a b c : AlgReal) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hc : 0 < (c : ℝ)) :
    a • T (a / (a + b)) ((a + b) / (a + b + c)) + b • T (b / (b + a)) ((a + b) / (a + b + c)) =
    b • T (b / (b + c)) ((b + c) / (b + c + a)) + c • T (c / (c + b)) ((b + c) / (b + c + a)) := by
  have hcorner : ∀ (p q r : AlgReal) (hp : 0 < (p : ℝ)) (hq : 0 < (q : ℝ)) (hr : 0 < (r : ℝ)),
      let xp : AlgReal := algSqrt (p * q) (mul_nonneg hp.le hq.le)
      let yp : AlgReal := algSqrt (p * r) (mul_nonneg hp.le hr.le)
      let zp : AlgReal := algSqrt (q * r) (mul_nonneg hq.le hr.le)
      cls ![![0, 0, 0], ![0, (yp : ℝ), 0], ![0, 0, (zp : ℝ)], ![(xp : ℝ), 0, 0]] =
        p • T (p / (p + q)) ((p + q) / (p + q + r)) + q • T (q / (q + p)) ((p + q) / (p + q + r)) := by
    intro p q r hp hq hr xp yp zp
    have hxp : 0 < (xp : ℝ) := Real.sqrt_pos.mpr (mul_pos hp hq)
    have hyp : 0 < (yp : ℝ) := Real.sqrt_pos.mpr (mul_pos hp hr)
    have hzp : 0 < (zp : ℝ) := Real.sqrt_pos.mpr (mul_pos hq hr)
    let t : AlgReal := p / (p + q)
    have ht0 : 0 < (t : ℝ) := by change 0 < (p : ℝ) / ((p : ℝ) + q); positivity
    have ht1 : (t : ℝ) < 1 := by
      change (p : ℝ) / ((p : ℝ) + q) < 1; rw [div_lt_one (by linarith)]; linarith
    let ca : AlgReal := algSqrt (q / (p + q)) (by change 0 ≤ (q : ℝ) / ((p : ℝ) + q); positivity)
    let sa : AlgReal := algSqrt (p / (p + q)) (by change 0 ≤ (p : ℝ) / ((p : ℝ) + q); positivity)
    let y0 : AlgReal := algSqrt (p * q * r / (p + q)) (by
      change 0 ≤ (p : ℝ) * q * r / ((p : ℝ) + q); positivity)
    let z1 : AlgReal := p * algSqrt (r / (p + q)) (by change 0 ≤ (r : ℝ) / ((p : ℝ) + q); positivity)
    let z2 : AlgReal := q * algSqrt (r / (p + q)) (by change 0 ≤ (r : ℝ) / ((p : ℝ) + q); positivity)
    have hy0 : 0 < (y0 : ℝ) := Real.sqrt_pos.mpr (by change 0 < (p : ℝ) * q * r / ((p : ℝ) + q); positivity)
    have hz1 : 0 < (z1 : ℝ) := mul_pos hp (Real.sqrt_pos.mpr (by change 0 < (r : ℝ) / ((p : ℝ) + q); positivity))
    have hz2 : 0 < (z2 : ℝ) := mul_pos hq (Real.sqrt_pos.mpr (by change 0 < (r : ℝ) / ((p : ℝ) + q); positivity))
    have hpq : (p : ℝ) + q ≠ 0 := by linarith
    have hcs : (ca : ℝ) ^ 2 + (sa : ℝ) ^ 2 = 1 := by
      change (Real.sqrt ((q : ℝ) / ((p : ℝ) + q))) ^ 2 + (Real.sqrt ((p : ℝ) / ((p : ℝ) + q))) ^ 2 = 1
      rw [Real.sq_sqrt (div_nonneg hq.le (by linarith)), Real.sq_sqrt (div_nonneg hp.le (by linarith))]
      field_simp [hpq]; ring
    have h1t : 1 - (t : ℝ) = (q : ℝ) / ((p : ℝ) + q) := by
      change 1 - (p : ℝ) / ((p : ℝ) + q) = _; field_simp [hpq]; ring
    have hM1 : (y0 : ℝ) * ca = (1 - (t : ℝ)) * yp := by
      rw [h1t]
      change Real.sqrt ((p : ℝ) * q * r / ((p : ℝ) + q)) * Real.sqrt ((q : ℝ) / ((p : ℝ) + q)) =
        (q : ℝ) / ((p : ℝ) + q) * Real.sqrt ((p : ℝ) * r)
      rw [← Real.sqrt_mul (by positivity)]
      have heq : (p : ℝ) * q * r / ((p : ℝ) + q) * ((q : ℝ) / ((p : ℝ) + q)) =
          ((q : ℝ) / ((p : ℝ) + q)) ^ 2 * ((p : ℝ) * r) := by field_simp [hpq]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hq.le (by linarith))]
    have hM2 : (y0 : ℝ) * sa = (t : ℝ) * zp := by
      change Real.sqrt ((p : ℝ) * q * r / ((p : ℝ) + q)) * Real.sqrt ((p : ℝ) / ((p : ℝ) + q)) =
        (p : ℝ) / ((p : ℝ) + q) * Real.sqrt ((q : ℝ) * r)
      rw [← Real.sqrt_mul (by positivity)]
      have heq : (p : ℝ) * q * r / ((p : ℝ) + q) * ((p : ℝ) / ((p : ℝ) + q)) =
          ((p : ℝ) / ((p : ℝ) + q)) ^ 2 * ((q : ℝ) * r) := by field_simp [hpq]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hp.le (by linarith))]
    have hZ1a : (z1 : ℝ) * sa = (t : ℝ) * yp := by
      change (p : ℝ) * Real.sqrt ((r : ℝ) / ((p : ℝ) + q)) * Real.sqrt ((p : ℝ) / ((p : ℝ) + q)) =
        (p : ℝ) / ((p : ℝ) + q) * Real.sqrt ((p : ℝ) * r)
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      have heq : (r : ℝ) / ((p : ℝ) + q) * ((p : ℝ) / ((p : ℝ) + q)) =
          (1 / ((p : ℝ) + q)) ^ 2 * ((p : ℝ) * r) := by field_simp [hpq]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    have hZ1b : (z1 : ℝ) * ca = (t : ℝ) * zp := by
      change (p : ℝ) * Real.sqrt ((r : ℝ) / ((p : ℝ) + q)) * Real.sqrt ((q : ℝ) / ((p : ℝ) + q)) =
        (p : ℝ) / ((p : ℝ) + q) * Real.sqrt ((q : ℝ) * r)
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      have heq : (r : ℝ) / ((p : ℝ) + q) * ((q : ℝ) / ((p : ℝ) + q)) =
          (1 / ((p : ℝ) + q)) ^ 2 * ((q : ℝ) * r) := by field_simp [hpq]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    have hZ2a : (z2 : ℝ) * sa = (1 - (t : ℝ)) * yp := by
      rw [h1t]
      change (q : ℝ) * Real.sqrt ((r : ℝ) / ((p : ℝ) + q)) * Real.sqrt ((p : ℝ) / ((p : ℝ) + q)) =
        (q : ℝ) / ((p : ℝ) + q) * Real.sqrt ((p : ℝ) * r)
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      have heq : (r : ℝ) / ((p : ℝ) + q) * ((p : ℝ) / ((p : ℝ) + q)) =
          (1 / ((p : ℝ) + q)) ^ 2 * ((p : ℝ) * r) := by field_simp [hpq]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    have hZ2b : (z2 : ℝ) * ca = (1 - (t : ℝ)) * zp := by
      rw [h1t]
      change (q : ℝ) * Real.sqrt ((r : ℝ) / ((p : ℝ) + q)) * Real.sqrt ((q : ℝ) / ((p : ℝ) + q)) =
        (q : ℝ) / ((p : ℝ) + q) * Real.sqrt ((q : ℝ) * r)
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      have heq : (r : ℝ) / ((p : ℝ) + q) * ((q : ℝ) / ((p : ℝ) + q)) =
          (1 / ((p : ℝ) + q)) ^ 2 * ((q : ℝ) * r) := by field_simp [hpq]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    rw [corner_split_aux xp yp zp t ca sa y0 z1 z2 hxp hyp hzp ht0 ht1 hy0 hz1 hz2
      hcs hM1 hM2 hZ1a hZ1b hZ2a hZ2b, Orth_eq xp y0 z1 hxp hy0 hz1, Orth_eq xp y0 z2 hxp hy0 hz2]
    have hxp2 : (xp : ℝ) ^ 2 = (p : ℝ) * q := Real.sq_sqrt (mul_nonneg hp.le hq.le)
    have hy02 : (y0 : ℝ) ^ 2 = (p : ℝ) * q * r / ((p : ℝ) + q) :=
      Real.sq_sqrt (by change 0 ≤ (p : ℝ) * q * r / ((p : ℝ) + q); positivity)
    have hz12 : (z1 : ℝ) ^ 2 = (p : ℝ) ^ 2 * r / ((p : ℝ) + q) := by
      change ((p : ℝ) * Real.sqrt ((r : ℝ) / ((p : ℝ) + q))) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hz22 : (z2 : ℝ) ^ 2 = (q : ℝ) ^ 2 * r / ((p : ℝ) + q) := by
      change ((q : ℝ) * Real.sqrt ((r : ℝ) / ((p : ℝ) + q))) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hs1 : xp * z1 / y0 = p := by
      apply algReal_ext
      have hpos1 : 0 ≤ (xp : ℝ) * z1 / y0 := by positivity
      have hsq : ((xp : ℝ) * z1 / y0) ^ 2 = (p : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, hxp2, hy02, hz12]; field_simp [hpq, hq.ne', hr.ne']
      exact (sq_eq_sq₀ hpos1 hp.le).mp hsq
    have hs2 : xp * z2 / y0 = q := by
      apply algReal_ext
      have hpos2 : 0 ≤ (xp : ℝ) * z2 / y0 := by positivity
      have hsq : ((xp : ℝ) * z2 / y0) ^ 2 = (q : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, hxp2, hy02, hz22]; field_simp [hpq, hp.ne', hr.ne']
      exact (sq_eq_sq₀ hpos2 hq.le).mp hsq
    have hu1 : z1 ^ 2 / (y0 ^ 2 + z1 ^ 2) = p / (p + q) := by
      apply algReal_ext
      simp only [IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_pow]
      rw [hy02, hz12]; field_simp [hpq, hp.ne', hr.ne']; ring
    have hu2 : z2 ^ 2 / (y0 ^ 2 + z2 ^ 2) = q / (q + p) := by
      apply algReal_ext
      simp only [IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_pow]
      rw [hy02, hz22]; field_simp [hpq, hq.ne', hr.ne']; ring
    have hv1 : xp ^ 2 / (y0 ^ 2 + xp ^ 2) = (p + q) / (p + q + r) := by
      apply algReal_ext
      simp only [IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_pow]
      rw [hy02, hxp2]; field_simp [hpq, hp.ne', hq.ne', show (p : ℝ) + q + r ≠ 0 by linarith]; ring
    rw [hs1, hs2, hu1, hu2, hv1]
  rw [← hcorner a b c ha hb hc, ← hcorner b c a hb hc ha]
  have h1 : algSqrt (b * a) (mul_nonneg hb.le ha.le) = algSqrt (a * b) (mul_nonneg ha.le hb.le) :=
    algReal_ext (by simp [algSqrt, mul_comm])
  have h2 : algSqrt (c * a) (mul_nonneg hc.le ha.le) = algSqrt (a * c) (mul_nonneg ha.le hc.le) :=
    algReal_ext (by simp [algSqrt, mul_comm])
  rw [h1, h2]
  exact corner_cyc_aux (algSqrt (a * b) (mul_nonneg ha.le hb.le))
    (algSqrt (a * c) (mul_nonneg ha.le hc.le))
    (algSqrt (b * c) (mul_nonneg hb.le hc.le))
    (Real.sqrt_pos.mpr (mul_pos ha hb)) (Real.sqrt_pos.mpr (mul_pos ha hc))
    (Real.sqrt_pos.mpr (mul_pos hb hc))

lemma cls_dissect_rtet (P Q : List RTet)
    (hP : ∀ t ∈ P, (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0)
    (hQ : ∀ t ∈ Q, (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0)
    (hdP : P.Pairwise fun a b => dj (tetSet a) (tetSet b))
    (hdQ : Q.Pairwise fun a b => dj (tetSet a) (tetSet b))
    (hU : (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t)) :
    (P.map cls).sum = (Q.map cls).sum := by
  have hlift : ∀ L : List RTet, (∀ t ∈ L, (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) →
      ∃ LA : List AlgTetR, LA.map (fun x : AlgTetR => x.1) = L := by
    intro L hL; induction L with
    | nil => exact ⟨[], rfl⟩
    | cons a l ih =>
      obtain ⟨la, hla⟩ := ih (fun t ht => hL t (by simp [ht]))
      exact ⟨⟨a, hL a (by simp)⟩ :: la, congr_arg (List.cons a) hla⟩
  obtain ⟨PA, hPA_val⟩ := hlift P hP
  obtain ⟨QA, hQA_val⟩ := hlift Q hQ
  have hPA_dj : PA.Pairwise fun a b => dj (tetSet a.1) (tetSet b.1) := by
    rw [← hPA_val] at hdP
    exact (List.pairwise_map (f := fun x : AlgTetR => x.1) (R := fun a b => dj (tetSet a) (tetSet b))).mp hdP
  have hQA_dj : QA.Pairwise fun a b => dj (tetSet a.1) (tetSet b.1) := by
    rw [← hQA_val] at hdQ
    exact (List.pairwise_map (f := fun x : AlgTetR => x.1) (R := fun a b => dj (tetSet a) (tetSet b))).mp hdQ
  have hU_eq : ∀ (L : List AlgTetR),
      (⋃ t ∈ L, tetSet t.1) = (⋃ t ∈ L.map (fun x : AlgTetR => x.1), tetSet t) := by
    intro L; ext x; simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, ha, hx⟩; exact ⟨a.1, List.mem_map.mpr ⟨a, ha, rfl⟩, hx⟩
    · rintro ⟨t, ht, hx⟩; rcases List.mem_map.mp ht with ⟨a, ha, rfl⟩; exact ⟨a, ha, hx⟩
  have hU' : (⋃ t ∈ PA, tetSet t.1) = (⋃ t ∈ QA, tetSet t.1) := by
    rw [hU_eq PA, hU_eq QA, hPA_val, hQA_val, hU]
  have h1 := clsAlg_dissect hPA_dj hQA_dj hU'
  have hmap : ∀ (L : List AlgTetR), (L.map clsAlg).sum = ((L.map fun x : AlgTetR => x.1).map cls).sum := by
    intro L; induction L with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, cls_of_alg]
  rw [hmap PA, hmap QA, hPA_val, hQA_val] at h1
  exact h1

lemma cls_prism_rtet (A B C w : R3)
    (ht1 : (∀ i j, prismTet1 A B C w i j ∈ AlgReal) ∧ tetDet (prismTet1 A B C w) ≠ 0)
    (ht2 : (∀ i j, prismTet2 A B C w i j ∈ AlgReal) ∧ tetDet (prismTet2 A B C w) ≠ 0)
    (ht3 : (∀ i j, prismTet3 A B C w i j ∈ AlgReal) ∧ tetDet (prismTet3 A B C w) ≠ 0) :
    cls (prismTet1 A B C w) + cls (prismTet2 A B C w) + cls (prismTet3 A B C w) = 0 := by
  let t1 : AlgTetR := ⟨prismTet1 A B C w, ht1.1, ht1.2⟩
  let t2 : AlgTetR := ⟨prismTet2 A B C w, ht2.1, ht2.2⟩
  let t3 : AlgTetR := ⟨prismTet3 A B C w, ht3.1, ht3.2⟩
  change cls t1.1 + cls t2.1 + cls t3.1 = 0
  rw [cls_of_alg, cls_of_alg, cls_of_alg]
  exact clsAlg_prism A B C w t1 t2 t3 rfl rfl rfl

lemma cls_universal (Y : Type) [AddCommGroup Y] (f : RTet → Y)
    (hiso : ∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ AlgReal) → (∀ i, b i ∈ AlgReal) →
      ((∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) → f (fun i => applyIso R b (t i)) = f t)
    (hdis : ∀ P Q : List RTet,
      (∀ t ∈ P, (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) →
      (∀ t ∈ Q, (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) →
      (P.Pairwise fun a b => dj (tetSet a) (tetSet b)) →
      (Q.Pairwise fun a b => dj (tetSet a) (tetSet b)) →
      (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t) → (P.map f).sum = (Q.map f).sum)
    (hpr : ∀ A B C w : R3,
      ((∀ i j, prismTet1 A B C w i j ∈ AlgReal) ∧ tetDet (prismTet1 A B C w) ≠ 0) →
      ((∀ i j, prismTet2 A B C w i j ∈ AlgReal) ∧ tetDet (prismTet2 A B C w) ≠ 0) →
      ((∀ i j, prismTet3 A B C w i j ∈ AlgReal) ∧ tetDet (prismTet3 A B C w) ≠ 0) →
      f (prismTet1 A B C w) + f (prismTet2 A B C w) + f (prismTet3 A B C w) = 0) :
    ∃ φ : X →+ Y, ∀ t, ((∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) → φ (cls t) = f t := by
  let g : (AlgTetR →₀ ℤ) →+ Y := Finsupp.liftAddHom fun t : AlgTetR =>
    { toFun := fun n : ℤ => n • f t.1
      map_zero' := by simp
      map_add' := fun a b => add_zsmul (f t.1) a b }
  have hg_single : ∀ t : AlgTetR, g (Finsupp.single t 1) = f t.1 := by
    intro t; simp [g]
  have hg_list : ∀ L : List AlgTetR, g (L.map fun t => Finsupp.single t (1 : ℤ)).sum = (L.map fun t => f t.1).sum := by
    intro L; induction L with
    | nil => simp
    | cons a l ih => simp [map_add, hg_single, ih]
  have hker : SubRel ⊔ PrismSub ≤ g.ker := by
    refine sup_le ?_ ?_
    · rw [SubRel, AddSubgroup.closure_le]
      rintro x (⟨R, b, hi, t, rfl⟩ | ⟨P, Q, hdP, hdQ, hU, rfl⟩)
      · change g _ = 0
        rw [map_sub, hg_single, hg_single]
        exact sub_eq_zero.mpr (hiso R b t.1 hi.1 hi.2.1 hi.2.2 t.2)
      · change g _ = 0
        rw [map_sub, hg_list, hg_list]
        have hP_ok : ∀ t ∈ P.map (fun x : AlgTetR => x.1), (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0 := by
          intro t ht; rcases List.mem_map.mp ht with ⟨a, _, rfl⟩; exact a.2
        have hQ_ok : ∀ t ∈ Q.map (fun x : AlgTetR => x.1), (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0 := by
          intro t ht; rcases List.mem_map.mp ht with ⟨a, _, rfl⟩; exact a.2
        have hP_dj : (P.map fun x : AlgTetR => x.1).Pairwise fun a b => dj (tetSet a) (tetSet b) :=
          (List.pairwise_map (f := fun x : AlgTetR => x.1) (R := fun a b => dj (tetSet a) (tetSet b))).mpr hdP
        have hQ_dj : (Q.map fun x : AlgTetR => x.1).Pairwise fun a b => dj (tetSet a) (tetSet b) :=
          (List.pairwise_map (f := fun x : AlgTetR => x.1) (R := fun a b => dj (tetSet a) (tetSet b))).mpr hdQ
        have hU' : (⋃ t ∈ P.map (fun x : AlgTetR => x.1), tetSet t) =
            (⋃ t ∈ Q.map (fun x : AlgTetR => x.1), tetSet t) := by
          have heq : ∀ L : List AlgTetR,
              (⋃ t ∈ L.map (fun x : AlgTetR => x.1), tetSet t) = (⋃ t ∈ L, tetSet t.1) := by
            intro L; ext p; simp only [Set.mem_iUnion, exists_prop]
            constructor
            · rintro ⟨t, ht, hp⟩; rcases List.mem_map.mp ht with ⟨a, ha, rfl⟩; exact ⟨a, ha, hp⟩
            · rintro ⟨a, ha, hp⟩; exact ⟨a.1, List.mem_map.mpr ⟨a, ha, rfl⟩, hp⟩
          rw [heq P, heq Q, hU]
        have heq := hdis (P.map fun x : AlgTetR => x.1) (Q.map fun x : AlgTetR => x.1)
          hP_ok hQ_ok hP_dj hQ_dj hU'
        have hmf : ∀ L : List AlgTetR, ((L.map fun x : AlgTetR => x.1).map f).sum = (L.map fun t => f t.1).sum := by
          intro L; induction L with | nil => rfl | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]
        rw [hmf P, hmf Q] at heq
        exact sub_eq_zero.mpr heq
    · rw [PrismSub, AddSubgroup.closure_le]
      rintro x ⟨A, B, C, w, t1, t2, t3, h1, h2, h3, rfl⟩
      change g _ = 0
      rw [map_add, map_add, hg_single, hg_single, hg_single, h1, h2, h3]
      exact hpr A B C w (h1 ▸ t1.2) (h2 ▸ t2.2) (h3 ▸ t3.2)
  refine ⟨QuotientAddGroup.lift (SubRel ⊔ PrismSub) g hker, ?_⟩
  intro t ht
  let ta : AlgTetR := ⟨t, ht.1, ht.2⟩
  change QuotientAddGroup.lift (SubRel ⊔ PrismSub) g hker (cls ta.1) = f ta.1
  rw [cls_of_alg]
  exact hg_single ta


lemma proof_H1 : OMA.R_mo_370516_R1_H2_R1_H3_R1.H1 :=
  ⟨X, inferInstance, (inferInstance : Module AlgReal X), cls, T,
    ⟨fun R b t hR1 hR2 hb ht => cls_iso ⟨hR1, hR2, hb⟩ ht.1 ht.2,
     cls_dissect_rtet, cls_prism_rtet⟩,
    fun Y _ f hf => cls_universal Y f hf.1 hf.2.1 hf.2.2,
    fun P Q R S hok u hu => CutEdge_cls hok.2 hok.1 hu.1 hu.2,
    fun u v hu hv => T_eq_cls hu hv,
    S1_symm, S3_right_corner, S4_kuhn, Orth_eq⟩

end OMA.P_mo_370516_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_370516_R1_H2_R1_H3_R1.H1 :=
  OMA.P_mo_370516_R1_H2_R1_H3_R1_H1.proof_H1
