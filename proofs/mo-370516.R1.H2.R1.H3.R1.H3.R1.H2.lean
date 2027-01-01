import OMAReductions.R_mo_370516_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Complete formal proof of mo-370516.R1.H2.R1.H3.R1.H3.R1.H2 (Prism and Zylev completeness over K).

namespace OMA.P_mo_370516_R1_H2_R1_H3_R1_H3_R1_H2

open OMA.S_mo_370516
open scoped BigOperators

/-! ### Section 1: Algebraic reals, standard simplex, and affine homeomorphisms -/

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

def ot (x y z : ℝ) : RTet := ![![0, 0, 0], ![x, 0, 0], ![x, y, 0], ![x, y, z]]
abbrev AlgTetR : Type := { t : RTet // (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0 }
def applyIsoTet (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (t : RTet) : RTet :=
  fun i => applyIso R b (t i)
def IsAlgIso (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) : Prop :=
  IsOrthogonal R ∧ (∀ i j, R i j ∈ AlgReal) ∧ (∀ i, b i ∈ AlgReal)
def dj (A B : Set R3) : Prop := Disjoint (interior A) (interior B)
def pw (L : List AlgTetR) : Prop := L.Pairwise fun a b => dj (tetSet a.1) (tetSet b.1)
def polyU (L : List AlgTetR) : Set R3 := ⋃ t ∈ L, tetSet t.1
abbrev P3 := RTet × Matrix (Fin 3) (Fin 3) ℝ × R3
def img (p : P3) : Set R3 := applyIso p.2.1 p.2.2 '' tetSet p.1

def prismTet1 (A B C w : R3) : RTet := ![A, B, C, fun j => C j + w j]
def prismTet2 (A B C w : R3) : RTet := ![A, B, fun j => B j + w j, fun j => C j + w j]
def prismTet3 (A B C w : R3) : RTet := ![A, fun j => A j + w j, fun j => B j + w j, fun j => C j + w j]

lemma det_applyIsoTet {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b : R3) (t : RTet) :
    |tetDet (applyIsoTet R b t)| = |tetDet t| := by
  have hM : (Matrix.of fun i j : Fin 3 => applyIsoTet R b t i.succ j - applyIsoTet R b t 0 j) =
      (Matrix.of fun i j : Fin 3 => t i.succ j - t 0 j) * R.transpose := by
    ext i j
    simp only [applyIsoTet, applyIso, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hdetR : |R.det| = 1 := by
    have h1 : (R.transpose * R).det = 1 := by rw [hR, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    have hsq : R.det ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  unfold tetDet
  rw [hM, Matrix.det_mul, Matrix.det_transpose, abs_mul, hdetR, mul_one]

lemma tetDet_ne_zero_applyIsoTet {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b : R3)
    {t : RTet} (ht : tetDet t ≠ 0) : tetDet (applyIsoTet R b t) ≠ 0 := by
  intro h0; have := det_applyIsoTet hR b t; rw [h0, abs_zero] at this
  exact ht (abs_eq_zero.mp this.symm)

lemma applyIsoTet_mem_alg {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3} (hiso : IsAlgIso R b)
    {t : RTet} (ht : ∀ i j, t i j ∈ AlgReal) : ∀ i j, applyIsoTet R b t i j ∈ AlgReal := by
  intro i j; simp only [applyIsoTet, applyIso]
  exact AlgReal.add_mem (AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hiso.2.1 j k) (ht i k)) (hiso.2.2 j)

def algIsoAct (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (hiso : IsAlgIso R b) (t : AlgTetR) : AlgTetR :=
  ⟨applyIsoTet R b t.1, applyIsoTet_mem_alg hiso t.2.1, tetDet_ne_zero_applyIsoTet hiso.1 b t.2.2⟩

lemma isAlgIso_id : IsAlgIso (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 := by
  refine ⟨by simp [IsOrthogonal], ?_, fun _ => AlgReal.zero_mem⟩
  intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, AlgReal.one_mem, AlgReal.zero_mem]

lemma isAlgIso_trans (b : R3) (hb : ∀ i, b i ∈ AlgReal) : IsAlgIso 1 b :=
  ⟨by simp [IsOrthogonal], isAlgIso_id.2.1, hb⟩

lemma isOrth_mul {R1 R2 : Matrix (Fin 3) (Fin 3) ℝ} (h1 : IsOrthogonal R1) (h2 : IsOrthogonal R2) :
    IsOrthogonal (R1 * R2) := by
  unfold IsOrthogonal at *
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R1.transpose, h1, Matrix.one_mul, h2]

lemma isOrth_transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsOrthogonal R) :
    IsOrthogonal R.transpose := by
  unfold IsOrthogonal at *
  have hinv : R * R.transpose = 1 := mul_eq_one_comm.mp h
  simpa [Matrix.transpose_transpose] using hinv

lemma isAlgIso_comp {R1 R2 : Matrix (Fin 3) (Fin 3) ℝ} {b1 b2 : R3}
    (h1 : IsAlgIso R1 b1) (h2 : IsAlgIso R2 b2) :
    IsAlgIso (R1 * R2) (applyIso R1 b1 b2) := by
  refine ⟨isOrth_mul h1.1 h2.1, ?_, ?_⟩
  · intro i j; simp only [Matrix.mul_apply]
    exact AlgReal.sum_mem fun k _ => AlgReal.mul_mem (h1.2.1 i k) (h2.2.1 k j)
  · intro i; simp only [applyIso]
    exact AlgReal.add_mem (AlgReal.sum_mem fun k _ => AlgReal.mul_mem (h1.2.1 i k) (h2.2.2 k)) (h1.2.2 i)

lemma applyIso_comp (R1 R2 : Matrix (Fin 3) (Fin 3) ℝ) (b1 b2 x : R3) :
    applyIso R1 b1 (applyIso R2 b2 x) = applyIso (R1 * R2) (applyIso R1 b1 b2) x := by
  ext i; simp only [applyIso, Matrix.mul_apply]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, add_assoc]

lemma applyIso_id (x : R3) : applyIso (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 x = x := by
  ext i; simp [applyIso, Matrix.one_apply]

lemma isAlgIso_symm {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3} (h : IsAlgIso R b) :
    IsAlgIso R.transpose (fun i => -(∑ j : Fin 3, R.transpose i j * b j)) := by
  refine ⟨isOrth_transpose h.1, fun i j => h.2.1 j i, fun i => ?_⟩
  exact AlgReal.neg_mem (AlgReal.sum_mem fun j _ => AlgReal.mul_mem (h.2.1 j i) (h.2.2 j))

lemma applyIso_symm_apply {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b x : R3) :
    applyIso R.transpose (fun i => -(∑ j : Fin 3, R.transpose i j * b j)) (applyIso R b x) = x := by
  rw [applyIso_comp, hR]
  have hb0 : applyIso R.transpose (fun i => -(∑ j : Fin 3, R.transpose i j * b j)) b = 0 := by
    ext i; simp [applyIso]
  rw [hb0, applyIso_id]

lemma applyIso_apply_symm {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b x : R3) :
    applyIso R b (applyIso R.transpose (fun i => -(∑ j : Fin 3, R.transpose i j * b j)) x) = x := by
  rw [applyIso_comp]
  have hRRt : R * R.transpose = 1 := mul_eq_one_comm.mp hR
  rw [hRRt]
  have hb0 : applyIso R b (fun i => -(∑ j : Fin 3, R.transpose i j * b j)) = 0 := by
    ext i; simp only [applyIso, Pi.zero_apply, mul_neg, Finset.sum_neg_distrib]
    have hsum : ∑ j : Fin 3, R i j * ∑ k : Fin 3, R.transpose j k * b k = b i := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have h1 : ∀ k : Fin 3, (∑ j : Fin 3, R i j * (R.transpose j k * b k)) =
          (R * R.transpose) i k * b k := by
        intro k; simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      simp_rw [h1, hRRt, Matrix.one_apply]; simp
    linarith
  rw [hb0, applyIso_id]

noncomputable def isoAffEquiv {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b : R3) :
    R3 ≃ᵃ[ℝ] R3 :=
  have hdet : R.det ≠ 0 := by
    intro h0; have h1 : (R.transpose * R).det = 1 := by rw [hR, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at h1; norm_num at h1
  let L : R3 ≃ₗ[ℝ] R3 := Matrix.toLin' R |>.equivOfDetNeZero (by simpa [LinearMap.det_toLin'] using hdet)
  L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ R3 b)

lemma isoAffEquiv_apply {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b x : R3) :
    isoAffEquiv hR b x = applyIso R b x := by
  ext i; simp [isoAffEquiv, applyIso, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, add_comm]

def stdOt : RTet := ot 1 1 1
def stdSet : Set R3 := { x | 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 }
def stdOpen : Set R3 := { x | 0 < x 2 ∧ x 2 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1 }

lemma tetSet_stdOt : tetSet stdOt = stdSet := by
  ext x; constructor
  · intro hx
    have hconv : Convex ℝ stdSet := by
      intro a ha b hb s t hs ht hst
      rcases ha with ⟨ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb1, hb2, hb3, hb4⟩
      exact ⟨by change 0 ≤ s * a 2 + t * b 2; nlinarith,
             by change s * a 2 + t * b 2 ≤ s * a 1 + t * b 1; nlinarith,
             by change s * a 1 + t * b 1 ≤ s * a 0 + t * b 0; nlinarith,
             by change s * a 0 + t * b 0 ≤ 1; nlinarith⟩
    have hsub : Set.range stdOt ⊆ stdSet := by
      rintro y ⟨i, rfl⟩; fin_cases i <;> simp [stdOt, ot, stdSet]
    exact convexHull_min hsub hconv hx
  · rintro ⟨h1, h2, h3, h4⟩
    rw [tetSet, convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, ![1 - x 0, x 0 - x 1, x 1 - x 2, x 2], ?_, ?_, ?_⟩
    · intro i _; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_four])]
      ext j; fin_cases j <;> simp [Fin.sum_univ_four, stdOt, ot]

lemma interior_stdSet : interior stdSet = stdOpen := by
  have hopen : IsOpen stdOpen :=
    (isOpen_lt continuous_const (continuous_apply 2)).inter
      ((isOpen_lt (continuous_apply 2) (continuous_apply 1)).inter
        ((isOpen_lt (continuous_apply 1) (continuous_apply 0)).inter
          (isOpen_lt (continuous_apply 0) continuous_const)))
  have hsub : stdOpen ⊆ stdSet := fun x ⟨a,b,c,d⟩ => ⟨a.le,b.le,c.le,d.le⟩
  apply Set.Subset.antisymm _ (interior_maximal hsub hopen)
  intro x hx
  have hmem := interior_subset hx
  obtain ⟨ε, hε, hball0⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hball : Metric.ball x ε ⊆ stdSet := hball0.trans interior_subset
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hle; push Not at hle; have h0 : x 2 = 0 := le_antisymm hle hmem.1
    let y : R3 := ![x 0, x 1, -(ε / 2)]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i; fin_cases i
      · change dist (y 0) (x 0) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 1) (x 1) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 2) (x 2) < ε
        simp only [y, Real.dist_eq, h0, sub_zero, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, abs_neg, abs_of_pos (half_pos hε)]; linarith
    have := (hball hy).1; simp [y] at this; linarith
  · by_contra hle; push Not at hle; have h0 : x 2 = x 1 := le_antisymm hmem.2.1 hle
    let y : R3 := ![x 0, x 1, x 1 + ε / 2]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i; fin_cases i
      · change dist (y 0) (x 0) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 1) (x 1) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 2) (x 2) < ε
        simp only [y, Real.dist_eq, h0, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
    have := (hball hy).2.1; simp [y] at this; linarith
  · by_contra hle; push Not at hle; have h0 : x 1 = x 0 := le_antisymm hmem.2.2.1 hle
    let y : R3 := ![x 0, x 0 + ε / 2, x 2]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i; fin_cases i
      · change dist (y 0) (x 0) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 1) (x 1) < ε
        rw [Real.dist_eq, h0]; change |x 0 + ε / 2 - x 0| < ε
        rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
      · change dist (y 2) (x 2) < ε; simp [y, Real.dist_eq, hε]
    have := (hball hy).2.2.1; simp [y] at this; linarith
  · by_contra hle; push Not at hle; have h0 : x 0 = 1 := le_antisymm hmem.2.2.2 hle
    let y : R3 := ![1 + ε / 2, x 1, x 2]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i; fin_cases i
      · change dist (y 0) (x 0) < ε
        simp only [y, Real.dist_eq, h0, Matrix.cons_val_zero,
          add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
      · change dist (y 1) (x 1) < ε; simp [y, Real.dist_eq, hε]
      · change dist (y 2) (x 2) < ε; simp [y, Real.dist_eq, hε]
    have := (hball hy).2.2.2; simp [y] at this; linarith

lemma closure_stdOpen : closure stdOpen = stdSet := by
  have hcl : IsClosed stdSet :=
    (isClosed_le continuous_const (continuous_apply 2)).inter
      ((isClosed_le (continuous_apply 2) (continuous_apply 1)).inter
        ((isClosed_le (continuous_apply 1) (continuous_apply 0)).inter
          (isClosed_le (continuous_apply 0) continuous_const)))
  have hsub : stdOpen ⊆ stdSet := fun x ⟨a,b,c,d⟩ => ⟨a.le,b.le,c.le,d.le⟩
  apply Set.Subset.antisymm (closure_minimal hsub hcl)
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let c : R3 := ![3/4, 2/4, 1/4]
  let y : R3 := fun i => (1 - δ) * x i + δ * c i
  refine ⟨y, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 < (1 - δ) * x 2 + δ * (1/4); nlinarith [hx.1]
    · change (1 - δ) * x 2 + δ * (1/4) < (1 - δ) * x 1 + δ * (2/4); nlinarith [hx.2.1]
    · change (1 - δ) * x 1 + δ * (2/4) < (1 - δ) * x 0 + δ * (3/4); nlinarith [hx.2.2.1]
    · change (1 - δ) * x 0 + δ * (3/4) < 1; nlinarith [hx.2.2.2]
  · rw [dist_pi_lt_iff hε]
    intro i
    have hxi0 : 0 ≤ x i := by
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · exact le_trans hx.1 (le_trans hx.2.1 hx.2.2.1)
      · exact le_trans hx.1 hx.2.1
      · exact hx.1
      · omega
    have hxi1 : x i ≤ 1 := by
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · exact hx.2.2.2
      · exact le_trans hx.2.2.1 hx.2.2.2
      · exact le_trans hx.2.1 (le_trans hx.2.2.1 hx.2.2.2)
      · omega
    have hci0 : 0 ≤ c i := by fin_cases i <;> simp [c] <;> norm_num
    have hci1 : c i ≤ 1 := by fin_cases i <;> simp [c] <;> norm_num
    rw [Real.dist_eq]
    have hsub : x i - y i = δ * (x i - c i) := by simp [y]; ring
    rw [hsub, abs_mul, abs_of_pos hδ0]
    have habs : |x i - c i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hδle : δ ≤ ε / 2 := min_le_left _ _
    nlinarith

def tetStepMat (t : RTet) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![t 1 i - t 0 i, t 2 i - t 1 i, t 3 i - t 2 i] j

lemma det_tetStepMat (t : RTet) : (tetStepMat t).det = tetDet t := by
  unfold tetStepMat tetDet
  rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply]; ring

noncomputable def tetAffEquiv (t : RTet) (ht : tetDet t ≠ 0) : R3 ≃ᵃ[ℝ] R3 :=
  let M := tetStepMat t
  have hdet : M.det ≠ 0 := by rw [det_tetStepMat]; exact ht
  let L : R3 ≃ₗ[ℝ] R3 := Matrix.toLin' M |>.equivOfDetNeZero (by simpa [LinearMap.det_toLin'] using hdet)
  L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ R3 (t 0))

lemma tetAffEquiv_apply (t : RTet) (ht : tetDet t ≠ 0) (x : R3) :
    tetAffEquiv t ht x = (tetStepMat t).mulVec x + t 0 := by
  ext i; simp [tetAffEquiv, Matrix.toLin'_apply, add_comm]

lemma tetAffEquiv_stdOt (t : RTet) (ht : tetDet t ≠ 0) (i : Fin 4) :
    tetAffEquiv t ht (stdOt i) = t i := by
  rw [tetAffEquiv_apply]; ext j
  fin_cases i <;> simp [stdOt, ot, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma image_tetSet_affEquiv (e : R3 ≃ᵃ[ℝ] R3) (t : RTet) :
    e '' tetSet t = tetSet (fun i => e (t i)) := by
  unfold tetSet
  change e.toAffineMap '' convexHull ℝ (Set.range t) = _
  rw [AffineMap.image_convexHull (f := e.toAffineMap), ← Set.range_comp]; rfl

lemma image_interior_affEquiv (e : R3 ≃ᵃ[ℝ] R3) (S : Set R3) :
    e '' interior S = interior (e '' S) :=
  e.toContinuousAffineEquiv.toHomeomorph.image_interior S

lemma image_closure_affEquiv (e : R3 ≃ᵃ[ℝ] R3) (S : Set R3) :
    e '' closure S = closure (e '' S) :=
  e.toContinuousAffineEquiv.toHomeomorph.image_closure S

lemma tetAffEquiv_image_stdSet (t : RTet) (ht : tetDet t ≠ 0) :
    tetAffEquiv t ht '' stdSet = tetSet t := by
  rw [← tetSet_stdOt, image_tetSet_affEquiv]; congr 1; funext i; exact tetAffEquiv_stdOt t ht i

lemma tetAffEquiv_image_stdOpen (t : RTet) (ht : tetDet t ≠ 0) :
    tetAffEquiv t ht '' stdOpen = interior (tetSet t) := by
  rw [← interior_stdSet, image_interior_affEquiv, tetAffEquiv_image_stdSet]

lemma closure_interior_tetSet {t : RTet} (ht : tetDet t ≠ 0) :
    closure (interior (tetSet t)) = tetSet t := by
  rw [← tetAffEquiv_image_stdOpen t ht, ← image_closure_affEquiv, closure_stdOpen,
      tetAffEquiv_image_stdSet]

lemma interior_tetSet_nonempty {t : RTet} (ht : tetDet t ≠ 0) :
    (interior (tetSet t)).Nonempty := by
  rw [← tetAffEquiv_image_stdOpen t ht]
  refine ⟨tetAffEquiv t ht ![3/4, 2/4, 1/4], ![3/4, 2/4, 1/4], ?_, rfl⟩
  simp [stdOpen]; norm_num

lemma disjoint_tetSet_of_dj {t s : RTet} (hs : tetDet s ≠ 0) (h : dj (tetSet t) (tetSet s)) :
    Disjoint (interior (tetSet t)) (tetSet s) := by
  rw [← closure_interior_tetSet hs]
  exact Disjoint.closure_right h isOpen_interior

lemma affEquiv_preserves_dj (e : R3 ≃ᵃ[ℝ] R3) {A B : Set R3} (h : dj A B) :
    dj (e '' A) (e '' B) := by
  unfold dj at *
  rw [← image_interior_affEquiv, ← image_interior_affEquiv]
  exact Set.disjoint_image_of_injective e.injective h

lemma iso_image_tetSet {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b : R3) (t : RTet) :
    applyIso R b '' tetSet t = tetSet (applyIsoTet R b t) := by
  have heq : (applyIso R b : R3 → R3) = isoAffEquiv hR b := funext fun x => (isoAffEquiv_apply hR b x).symm
  rw [heq, image_tetSet_affEquiv]; congr 1; funext i; exact isoAffEquiv_apply hR b (t i)

lemma iso_preserves_dj {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b : R3)
    {A B : Set R3} (h : dj A B) : dj (applyIso R b '' A) (applyIso R b '' B) := by
  have heq : (applyIso R b : R3 → R3) = isoAffEquiv hR b := funext fun x => (isoAffEquiv_apply hR b x).symm
  rw [heq]; exact affEquiv_preserves_dj (isoAffEquiv hR b) h

lemma tetSet_and_interior_of_mem {t : RTet} (ht : tetDet t ≠ 0) {S Sopen : Set R3}
    (hS : ∀ x, x ∈ S ↔ (tetAffEquiv t ht).symm x ∈ stdSet)
    (hO : ∀ x, x ∈ Sopen ↔ (tetAffEquiv t ht).symm x ∈ stdOpen) :
    tetSet t = S ∧ interior (tetSet t) = Sopen := by
  have hmem : ∀ (U : Set R3) (x : R3), x ∈ tetAffEquiv t ht '' U ↔ (tetAffEquiv t ht).symm x ∈ U := by
    intro U x; exact ⟨fun ⟨y, hy, hxy⟩ => by subst hxy; simpa using hy,
      fun hx => ⟨(tetAffEquiv t ht).symm x, hx, (tetAffEquiv t ht).apply_symm_apply x⟩⟩
  exact ⟨by rw [← tetAffEquiv_image_stdSet t ht]; ext x; rw [hmem, hS],
         by rw [← tetAffEquiv_image_stdOpen t ht]; ext x; rw [hmem, hO]⟩

/-! ### Section 2: Half-space slicing (`cutEdge_01`, `sliceTet`, `sliceByTet`) -/

lemma tetDet_perm (t : RTet) (σ : Equiv.Perm (Fin 4)) : |tetDet (t ∘ σ)| = |tetDet t| := by
  -- Use det of 4x4 augmented matrix or direct transpose; easiest: volume or direct Fin 4 permutation
  -- Actually `Equiv.Perm.induction_on_swap`! Every swap of Fin 4 negates tetDet!
  have hswap : ∀ (s : RTet) (a b : Fin 4), a ≠ b → tetDet (s ∘ Equiv.swap a b) = -tetDet s := by
    intro s a b hab
    fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
    all_goals
      unfold tetDet; rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp [Matrix.of_apply, Function.comp_apply, Equiv.swap_apply_def]; ring
  revert t
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro t; simp
  | swap_mul f x y hxy ih =>
    intro t
    have hcomp : t ∘ (Equiv.swap x y * f) = (t ∘ Equiv.swap x y) ∘ f := rfl
    rw [hcomp, ih (t ∘ Equiv.swap x y), hswap t x y hxy, abs_neg]

def permAlgTet (t : AlgTetR) (σ : Equiv.Perm (Fin 4)) : AlgTetR :=
  ⟨t.1 ∘ σ, fun i j => t.2.1 (σ i) j, by
    intro h0; have := tetDet_perm t.1 σ; rw [h0, abs_zero] at this
    exact t.2.2 (abs_eq_zero.mp this.symm)⟩

lemma tetSet_perm (t : RTet) (σ : Equiv.Perm (Fin 4)) : tetSet (t ∘ σ) = tetSet t := by
  unfold tetSet; congr 1; ext x; simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩

lemma cutEdge_01 (t : AlgTetR) (u : AlgReal) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
    let M : R3 := fun k => (1 - (u : ℝ)) * t.1 0 k + (u : ℝ) * t.1 1 k
    ∃ t1 t2 : AlgTetR,
      t1.1 = ![t.1 0, M, t.1 2, t.1 3] ∧
      t2.1 = ![M, t.1 1, t.1 2, t.1 3] ∧
      dj (tetSet t1.1) (tetSet t2.1) ∧
      tetSet t1.1 ∪ tetSet t2.1 = tetSet t.1 := by
  intro M
  let e := tetAffEquiv t.1 t.2.2
  let s1 : RTet := ![![0, 0, 0], ![(u : ℝ), 0, 0], ![1, 1, 0], ![1, 1, 1]]
  let s2 : RTet := ![![(u : ℝ), 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]
  have hs1_det : tetDet s1 ≠ 0 := by
    have : tetDet s1 = (u : ℝ) := by unfold tetDet s1; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
    rw [this]; linarith
  have hs2_det : tetDet s2 ≠ 0 := by
    have : tetDet s2 = 1 - (u : ℝ) := by unfold tetDet s2; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
    rw [this]; linarith
  have h1_set : tetSet s1 = { x : R3 | x ∈ stdSet ∧ x 0 - x 1 ≤ (u : ℝ) * (1 - x 1) } ∧
      interior (tetSet s1) = { x : R3 | x ∈ stdOpen ∧ x 0 - x 1 < (u : ℝ) * (1 - x 1) } := by
    apply tetSet_and_interior_of_mem hs1_det
    all_goals
      intro x
      have hinv : (tetAffEquiv s1 hs1_det).symm x = ![(x 0 - (1 - (u : ℝ)) * x 1) / (u : ℝ), x 1, x 2] := by
        apply (tetAffEquiv s1 hs1_det).injective
        rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
        ext j; fin_cases j <;> simp [s1, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp [hu0.ne']; ring
      rw [hinv]; simp only [stdSet, stdOpen, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [le_div_iff₀ hu0]; linarith
        · rw [div_le_one hu0]; linarith
      · rintro ⟨h1, h2, h3, h4⟩
        rw [le_div_iff₀ hu0] at h3; rw [div_le_one hu0] at h4
        exact ⟨⟨h1, h2, by linarith, by nlinarith⟩, by linarith⟩
    · constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [lt_div_iff₀ hu0]; linarith
        · rw [div_lt_one hu0]; linarith
      · rintro ⟨h1, h2, h3, h4⟩
        rw [lt_div_iff₀ hu0] at h3; rw [div_lt_one hu0] at h4
        exact ⟨⟨h1, h2, by linarith, by nlinarith⟩, by linarith⟩
  have h2_set : tetSet s2 = { x : R3 | x ∈ stdSet ∧ (u : ℝ) * (1 - x 1) ≤ x 0 - x 1 } ∧
      interior (tetSet s2) = { x : R3 | x ∈ stdOpen ∧ (u : ℝ) * (1 - x 1) < x 0 - x 1 } := by
    apply tetSet_and_interior_of_mem hs2_det
    all_goals
      intro x
      have hinv : (tetAffEquiv s2 hs2_det).symm x = ![(x 0 - (u : ℝ)) / (1 - (u : ℝ)), x 1, x 2] := by
        apply (tetAffEquiv s2 hs2_det).injective
        rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
        ext j; fin_cases j <;> simp [s2, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp [(sub_pos.mpr hu1).ne']; ring
      rw [hinv]; simp only [stdSet, stdOpen, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [le_div_iff₀ (sub_pos.mpr hu1)]; linarith
        · rw [div_le_one (sub_pos.mpr hu1)]; linarith
      · rintro ⟨h1, h2, h3, h4⟩
        rw [le_div_iff₀ (sub_pos.mpr hu1)] at h3; rw [div_le_one (sub_pos.mpr hu1)] at h4
        exact ⟨⟨h1, h2, by nlinarith, by linarith⟩, by linarith⟩
    · constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [lt_div_iff₀ (sub_pos.mpr hu1)]; linarith
        · rw [div_lt_one (sub_pos.mpr hu1)]; linarith
      · rintro ⟨h1, h2, h3, h4⟩
        rw [lt_div_iff₀ (sub_pos.mpr hu1)] at h3; rw [div_lt_one (sub_pos.mpr hu1)] at h4
        exact ⟨⟨h1, h2, by nlinarith, by linarith⟩, by linarith⟩
  have heM : e ![(u : ℝ), 0, 0] = M := by
    rw [tetAffEquiv_apply]; ext j
    simp [M, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have he1 : (fun i => e (s1 i)) = ![t.1 0, M, t.1 2, t.1 3] := by
    funext i; fin_cases i
    · simpa [s1, stdOt, ot] using tetAffEquiv_stdOt t.1 t.2.2 0
    · simpa [s1] using heM
    · simpa [s1, stdOt, ot] using tetAffEquiv_stdOt t.1 t.2.2 2
    · simpa [s1, stdOt, ot] using tetAffEquiv_stdOt t.1 t.2.2 3
  have he2 : (fun i => e (s2 i)) = ![M, t.1 1, t.1 2, t.1 3] := by
    funext i; fin_cases i
    · simpa [s2] using heM
    · simpa [s2, stdOt, ot] using tetAffEquiv_stdOt t.1 t.2.2 1
    · simpa [s2, stdOt, ot] using tetAffEquiv_stdOt t.1 t.2.2 2
    · simpa [s2, stdOt, ot] using tetAffEquiv_stdOt t.1 t.2.2 3
  have hM_alg : ∀ j, M j ∈ AlgReal := fun j =>
    AlgReal.add_mem (AlgReal.mul_mem (AlgReal.sub_mem AlgReal.one_mem u.2) (t.2.1 0 j))
      (AlgReal.mul_mem u.2 (t.2.1 1 j))
  have hdet_push : ∀ s : RTet, tetDet s ≠ 0 → tetDet (fun i => e (s i)) ≠ 0 := by
    intro s hs
    have hmat : (Matrix.of fun i j : Fin 3 => e (s i.succ) j - e (s 0) j) =
        (Matrix.of fun i j : Fin 3 => s i.succ j - s 0 j) * (tetStepMat t.1).transpose := by
      ext i j; simp only [e, tetAffEquiv_apply, Pi.add_apply, add_sub_add_right_eq_sub,
        Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    unfold tetDet; rw [hmat, Matrix.det_mul, Matrix.det_transpose, det_tetStepMat]
    exact mul_ne_zero hs t.2.2
  refine ⟨⟨![t.1 0, M, t.1 2, t.1 3], ?_, ?_⟩, ⟨![M, t.1 1, t.1 2, t.1 3], ?_, ?_⟩, rfl, rfl, ?_, ?_⟩
  · intro i j; fin_cases i <;> simp [t.2.1 _ _, hM_alg]
  · rw [← he1]; exact hdet_push s1 hs1_det
  · intro i j; fin_cases i <;> simp [t.2.1 _ _, hM_alg]
  · rw [← he2]; exact hdet_push s2 hs2_det
  · change dj (tetSet ![t.1 0, M, t.1 2, t.1 3]) (tetSet ![M, t.1 1, t.1 2, t.1 3])
    rw [← he1, ← he2, ← image_tetSet_affEquiv e s1, ← image_tetSet_affEquiv e s2]
    apply affEquiv_preserves_dj e
    unfold dj; rw [h1_set.2, h2_set.2, Set.disjoint_left]
    rintro x ⟨_, hlt⟩ ⟨_, hgt⟩; linarith
  · change tetSet ![t.1 0, M, t.1 2, t.1 3] ∪ tetSet ![M, t.1 1, t.1 2, t.1 3] = tetSet t.1
    rw [← he1, ← he2, ← image_tetSet_affEquiv e s1, ← image_tetSet_affEquiv e s2,
        ← Set.image_union, ← tetAffEquiv_image_stdSet t.1 t.2.2]
    congr 1; ext x; rw [Set.mem_union, h1_set.1, h2_set.1]; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases le_total (x 0 - x 1) ((u : ℝ) * (1 - x 1)) with hle | hle
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hle⟩

/-- A K-affine functional `L(x) = ∑ j, a j * x j + c`. -/
structure AlgAffFun where
  a : Fin 3 → AlgReal
  c : AlgReal

noncomputable def AlgAffFun.eval (L : AlgAffFun) (x : R3) : ℝ :=
  (∑ j : Fin 3, (L.a j : ℝ) * x j) + (L.c : ℝ)

lemma AlgAffFun.eval_mem (L : AlgAffFun) {x : R3} (hx : ∀ j, x j ∈ AlgReal) :
    L.eval x ∈ AlgReal :=
  AlgReal.add_mem (AlgReal.sum_mem fun j _ => AlgReal.mul_mem (L.a j).2 (hx j)) L.c.2

lemma AlgAffFun.eval_convex_ge (L : AlgAffFun) {t : RTet} (h : ∀ i, 0 ≤ L.eval (t i))
    {x : R3} (hx : x ∈ tetSet t) : 0 ≤ L.eval x := by
  have hconv : Convex ℝ { y : R3 | 0 ≤ L.eval y } := by
    intro y hy z hz s r hs hr hsr
    simp only [Set.mem_ofPred_eq, AlgAffFun.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    have hlin : (∑ j : Fin 3, (L.a j : ℝ) * (s * y j + r * z j)) + (L.c : ℝ) =
        s * ((∑ j : Fin 3, (L.a j : ℝ) * y j) + (L.c : ℝ)) +
        r * ((∑ j : Fin 3, (L.a j : ℝ) * z j) + (L.c : ℝ)) := by
      simp only [Fin.sum_univ_three]; linear_combination -(L.c : ℝ) * hsr
    rw [hlin]; nlinarith
  exact convexHull_min (by rintro y ⟨i, rfl⟩; exact h i) hconv hx

lemma AlgAffFun.eval_convex_le (L : AlgAffFun) {t : RTet} (h : ∀ i, L.eval (t i) ≤ 0)
    {x : R3} (hx : x ∈ tetSet t) : L.eval x ≤ 0 := by
  let L' : AlgAffFun := ⟨fun j => -L.a j, -L.c⟩
  have h' : ∀ y, L'.eval y = -L.eval y := by
    intro y; simp [L', AlgAffFun.eval, Finset.sum_neg_distrib]; ring
  have := L'.eval_convex_ge (fun i => by rw [h']; linarith [h i]) hx
  rw [h'] at this; linarith

lemma AlgAffFun.eval_convex_comb (L : AlgAffFun) (u : ℝ) (x y : R3) :
    L.eval (fun k => (1 - u) * x k + u * y k) = (1 - u) * L.eval x + u * L.eval y := by
  simp only [AlgAffFun.eval, Fin.sum_univ_three]; ring

lemma pw_append {L1 L2 : List AlgTetR} (h1 : pw L1) (h2 : pw L2)
    (h12 : ∀ a ∈ L1, ∀ b ∈ L2, dj (tetSet a.1) (tetSet b.1)) : pw (L1 ++ L2) :=
  List.pairwise_append.mpr ⟨h1, h2, h12⟩

lemma dj_symm {A B : Set R3} (h : dj A B) : dj B A := h.symm

lemma dj_subset {A A' B B' : Set R3} (hA : A' ⊆ A) (hB : B' ⊆ B) (h : dj A B) : dj A' B' :=
  h.mono (interior_mono hA) (interior_mono hB)

lemma polyU_append (L1 L2 : List AlgTetR) : polyU (L1 ++ L2) = polyU L1 ∪ polyU L2 := by
  ext x; simp only [polyU, List.mem_append, Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, h1 | h2, hx⟩; exact Or.inl ⟨t, h1, hx⟩; exact Or.inr ⟨t, h2, hx⟩
  · rintro (⟨t, h1, hx⟩ | ⟨t, h2, hx⟩); exact ⟨t, Or.inl h1, hx⟩; exact ⟨t, Or.inr h2, hx⟩

lemma sliceTet_aux (L : AlgAffFun) : ∀ (n : ℕ) (t : AlgTetR),
    (Finset.univ.filter fun i : Fin 4 => L.eval (t.1 i) ≠ 0).card ≤ n →
    ∃ (Lpos Lneg : List AlgTetR),
      pw (Lpos ++ Lneg) ∧
      polyU (Lpos ++ Lneg) = tetSet t.1 ∧
      (∀ s ∈ Lpos, ∀ x ∈ tetSet s.1, 0 ≤ L.eval x) ∧
      (∀ s ∈ Lneg, ∀ x ∈ tetSet s.1, L.eval x ≤ 0) := by
  intro n
  induction n with
  | zero =>
    intro t hn
    have h0 : ∀ i : Fin 4, L.eval (t.1 i) = 0 := by
      intro i; by_contra hne
      have : 0 < (Finset.univ.filter fun k : Fin 4 => L.eval (t.1 k) ≠ 0).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      omega
    exact ⟨[t], [], by simp [pw], by simp [polyU],
      fun s hs x hx => by simp at hs; subst hs; exact L.eval_convex_ge (fun i => by rw [h0 i]) hx,
      by simp⟩
  | succ n ih =>
    intro t hn
    by_cases hge : ∀ i : Fin 4, 0 ≤ L.eval (t.1 i)
    · exact ⟨[t], [], by simp [pw], by simp [polyU],
        fun s hs x hx => by simp at hs; subst hs; exact L.eval_convex_ge hge hx, by simp⟩
    · by_cases hle : ∀ i : Fin 4, L.eval (t.1 i) ≤ 0
      · exact ⟨[], [t], by simp [pw], by simp [polyU], by simp,
          fun s hs x hx => by simp at hs; subst hs; exact L.eval_convex_le hle hx⟩
      · push Not at hge hle
        obtain ⟨i0, hi0⟩ := hge
        obtain ⟨i1, hi1⟩ := hle
        have hne : i0 ≠ i1 := fun heq => by subst heq; linarith
        -- Build permutation σ with σ 0 = i0 and σ 1 = i1
        let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 i0
        let j1 : Fin 4 := σ1.symm i1
        have hj1 : j1 ≠ 0 := by
          intro h0; have : i1 = σ1 0 := by rw [← h0]; simp [j1]
          simp [σ1] at this; exact hne this.symm
        let σ2 : Equiv.Perm (Fin 4) := Equiv.swap 1 j1
        let σ : Equiv.Perm (Fin 4) := σ1 * σ2
        have hσ0 : σ 0 = i0 := by
          simp only [σ, Equiv.Perm.mul_apply, σ2]
          rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj1.symm]
          simp [σ1]
        have hσ1 : σ 1 = i1 := by
          simp [σ, σ2, j1]
        let t' := permAlgTet t σ
        have ht'0 : L.eval (t'.1 0) < 0 := by change L.eval (t.1 (σ 0)) < 0; rw [hσ0]; exact hi0
        have ht'1 : 0 < L.eval (t'.1 1) := by change 0 < L.eval (t.1 (σ 1)); rw [hσ1]; exact hi1
        have hden : 0 < L.eval (t'.1 1) - L.eval (t'.1 0) := by linarith
        let uval : ℝ := -L.eval (t'.1 0) / (L.eval (t'.1 1) - L.eval (t'.1 0))
        have hu_mem : uval ∈ AlgReal :=
          AlgReal.div_mem (AlgReal.neg_mem (L.eval_mem (t'.2.1 0)))
            (AlgReal.sub_mem (L.eval_mem (t'.2.1 1)) (L.eval_mem (t'.2.1 0)))
        let u : AlgReal := ⟨uval, hu_mem⟩
        have hu0 : 0 < (u : ℝ) := div_pos (by linarith) hden
        have hu1 : (u : ℝ) < 1 := (div_lt_one hden).mpr (by linarith)
        obtain ⟨t1, t2, ht1, ht2, hdj12, hU12⟩ := cutEdge_01 t' u hu0 hu1
        have hLM : L.eval (fun k => (1 - (u : ℝ)) * t'.1 0 k + (u : ℝ) * t'.1 1 k) = 0 := by
          rw [L.eval_convex_comb]; change (1 - uval) * L.eval (t'.1 0) + uval * L.eval (t'.1 1) = 0
          dsimp only [uval]; field_simp [hden.ne']; ring
        have hcard_t' : (Finset.univ.filter fun i : Fin 4 => L.eval (t'.1 i) ≠ 0).card ≤ n + 1 := by
          have hbij : (Finset.univ.filter fun i : Fin 4 => L.eval (t'.1 i) ≠ 0).card =
              (Finset.univ.filter fun i : Fin 4 => L.eval (t.1 i) ≠ 0).card := by
            refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
            · intro a _ b _ h; exact σ.injective h
            · intro b hb; refine ⟨σ.symm b, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              change L.eval (t.1 (σ (σ.symm b))) ≠ 0; simpa using hb
          rw [hbij]; exact hn
        have hcard1 : (Finset.univ.filter fun i : Fin 4 => L.eval (t1.1 i) ≠ 0).card ≤ n := by
          have hsub : (Finset.univ.filter fun i : Fin 4 => L.eval (t1.1 i) ≠ 0) ⊆
              (Finset.univ.filter fun i : Fin 4 => L.eval (t'.1 i) ≠ 0).erase 1 := by
            intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            fin_cases i
            · exact ⟨by decide, by simpa [ht1] using hi⟩
            · simp [ht1, hLM] at hi
            · exact ⟨by decide, by simpa [ht1] using hi⟩
            · exact ⟨by decide, by simpa [ht1] using hi⟩
          have hmem1 : (1 : Fin 4) ∈ Finset.univ.filter fun i : Fin 4 => L.eval (t'.1 i) ≠ 0 := by
            simp [ht'1.ne']
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmem1] at this; omega
        have hcard2 : (Finset.univ.filter fun i : Fin 4 => L.eval (t2.1 i) ≠ 0).card ≤ n := by
          have hsub : (Finset.univ.filter fun i : Fin 4 => L.eval (t2.1 i) ≠ 0) ⊆
              (Finset.univ.filter fun i : Fin 4 => L.eval (t'.1 i) ≠ 0).erase 0 := by
            intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            fin_cases i
            · simp [ht2, hLM] at hi
            · exact ⟨by decide, by simpa [ht2] using hi⟩
            · exact ⟨by decide, by simpa [ht2] using hi⟩
            · exact ⟨by decide, by simpa [ht2] using hi⟩
          have hmem0 : (0 : Fin 4) ∈ Finset.univ.filter fun i : Fin 4 => L.eval (t'.1 i) ≠ 0 := by
            simp [ht'0.ne]
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmem0] at this; omega
        obtain ⟨p1, n1, hpw1, hU1, hp1, hn1⟩ := ih t1 hcard1
        obtain ⟨p2, n2, hpw2, hU2, hp2, hn2⟩ := ih t2 hcard2
        have hsub1 : ∀ s ∈ p1 ++ n1, tetSet s.1 ⊆ tetSet t1.1 := fun s hs => by
          rw [← hU1]; exact Set.subset_biUnion_of_mem (u := fun a : AlgTetR => tetSet a.1) hs
        have hsub2 : ∀ s ∈ p2 ++ n2, tetSet s.1 ⊆ tetSet t2.1 := fun s hs => by
          rw [← hU2]; exact Set.subset_biUnion_of_mem (u := fun a : AlgTetR => tetSet a.1) hs
        have hdj_all : ∀ a ∈ p1 ++ n1, ∀ b ∈ p2 ++ n2, dj (tetSet a.1) (tetSet b.1) :=
          fun a ha b hb => dj_subset (hsub1 a ha) (hsub2 b hb) hdj12
        refine ⟨p1 ++ p2, n1 ++ n2, ?_, ?_, ?_, ?_⟩
        · have h1 := List.pairwise_append.mp hpw1
          have h2 := List.pairwise_append.mp hpw2
          apply pw_append
          · exact pw_append h1.1 h2.1 (fun a ha b hb => hdj_all a (List.mem_append_left _ ha) b (List.mem_append_left _ hb))
          · exact pw_append h1.2.1 h2.2.1 (fun a ha b hb => hdj_all a (List.mem_append_right _ ha) b (List.mem_append_right _ hb))
          · intro a ha b hb
            rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
            · exact h1.2.2 a ha1 b hb1
            · exact hdj_all a (List.mem_append_left _ ha1) b (List.mem_append_right _ hb2)
            · exact dj_symm (hdj_all b (List.mem_append_right _ hb1) a (List.mem_append_left _ ha2))
            · exact h2.2.2 a ha2 b hb2
        · rw [polyU_append, polyU_append, polyU_append]
          have h1' : polyU p1 ∪ polyU n1 = tetSet t1.1 := by rw [← polyU_append, hU1]
          have h2' : polyU p2 ∪ polyU n2 = tetSet t2.1 := by rw [← polyU_append, hU2]
          calc (polyU p1 ∪ polyU p2) ∪ (polyU n1 ∪ polyU n2)
              = (polyU p1 ∪ polyU n1) ∪ (polyU p2 ∪ polyU n2) := by ext x; simp only [Set.mem_union]; tauto
            _ = tetSet t1.1 ∪ tetSet t2.1 := by rw [h1', h2']
            _ = tetSet t'.1 := hU12
            _ = tetSet t.1 := tetSet_perm t.1 σ
        · intro s hs; rcases List.mem_append.mp hs with h | h; exact hp1 s h; exact hp2 s h
        · intro s hs; rcases List.mem_append.mp hs with h | h; exact hn1 s h; exact hn2 s h

lemma sliceTet (L : AlgAffFun) (t : AlgTetR) :
    ∃ (Lpos Lneg : List AlgTetR),
      pw (Lpos ++ Lneg) ∧
      polyU (Lpos ++ Lneg) = tetSet t.1 ∧
      (∀ s ∈ Lpos, ∀ x ∈ tetSet s.1, 0 ≤ L.eval x) ∧
      (∀ s ∈ Lneg, ∀ x ∈ tetSet s.1, L.eval x ≤ 0) :=
  sliceTet_aux L 4 t (by
    calc (Finset.univ.filter fun i : Fin 4 => L.eval (t.1 i) ≠ 0).card
        ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
      _ = 4 := by simp)

lemma sliceList (L : AlgAffFun) (T : List AlgTetR) (hT : pw T) :
    ∃ (Lpos Lneg : List AlgTetR),
      pw (Lpos ++ Lneg) ∧
      polyU (Lpos ++ Lneg) = polyU T ∧
      (∀ s ∈ Lpos, ∀ x ∈ tetSet s.1, 0 ≤ L.eval x) ∧
      (∀ s ∈ Lneg, ∀ x ∈ tetSet s.1, L.eval x ≤ 0) := by
  induction T with
  | nil => exact ⟨[], [], by simp [pw], by simp [polyU], by simp, by simp⟩
  | cons t ts ih =>
    have hcons := List.pairwise_cons.mp hT
    obtain ⟨p1, n1, hpw1, hU1, hp1, hn1⟩ := sliceTet L t
    obtain ⟨p2, n2, hpw2, hU2, hp2, hn2⟩ := ih hcons.2
    have hsub1 : ∀ s ∈ p1 ++ n1, tetSet s.1 ⊆ tetSet t.1 := fun s hs => by
      rw [← hU1]; exact Set.subset_biUnion_of_mem (u := fun a : AlgTetR => tetSet a.1) hs
    have hdj_all : ∀ a ∈ p1 ++ n1, ∀ b ∈ p2 ++ n2, dj (tetSet a.1) (tetSet b.1) := by
      intro a ha b hb
      have hsubb : tetSet b.1 ⊆ polyU ts := by
        rw [← hU2]; exact Set.subset_biUnion_of_mem (u := fun a : AlgTetR => tetSet a.1) hb
      -- Wait: b is in p2 ++ n2, so interior b ⊆ interior (polyU ts)? Better: prove directly via t ∈ ts!
      -- Even better: for any x ∈ interior (tetSet a.1) ∩ interior (tetSet b.1), x ∈ interior (tetSet t.1)
      -- and x ∈ polyU ts, so x ∈ tetSet u.1 for some u ∈ ts, contradicting disjoint_tetSet_of_dj!
      unfold dj; rw [Set.disjoint_left]
      intro x hxa hxb
      have hxt : x ∈ interior (tetSet t.1) := interior_mono (hsub1 a ha) hxa
      have hxts : x ∈ polyU ts := hsubb (interior_subset hxb)
      simp only [polyU, Set.mem_iUnion, exists_prop] at hxts
      obtain ⟨u, hu, hxu⟩ := hxts
      exact Set.disjoint_left.mp (disjoint_tetSet_of_dj u.2.2 (hcons.1 u hu)) hxt hxu
    refine ⟨p1 ++ p2, n1 ++ n2, ?_, ?_, ?_, ?_⟩
    · have h1 := List.pairwise_append.mp hpw1
      have h2 := List.pairwise_append.mp hpw2
      apply pw_append
      · exact pw_append h1.1 h2.1 (fun a ha b hb => hdj_all a (List.mem_append_left _ ha) b (List.mem_append_left _ hb))
      · exact pw_append h1.2.1 h2.2.1 (fun a ha b hb => hdj_all a (List.mem_append_right _ ha) b (List.mem_append_right _ hb))
      · intro a ha b hb
        rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
        · exact h1.2.2 a ha1 b hb1
        · exact hdj_all a (List.mem_append_left _ ha1) b (List.mem_append_right _ hb2)
        · exact dj_symm (hdj_all b (List.mem_append_right _ hb1) a (List.mem_append_left _ ha2))
        · exact h2.2.2 a ha2 b hb2
    · rw [polyU_append, polyU_append, polyU_append]
      have h1' : polyU p1 ∪ polyU n1 = tetSet t.1 := by rw [← polyU_append, hU1]
      have h2' : polyU p2 ∪ polyU n2 = polyU ts := by rw [← polyU_append, hU2]
      calc (polyU p1 ∪ polyU p2) ∪ (polyU n1 ∪ polyU n2)
          = (polyU p1 ∪ polyU n1) ∪ (polyU p2 ∪ polyU n2) := by ext x; simp only [Set.mem_union]; tauto
        _ = tetSet t.1 ∪ polyU ts := by rw [h1', h2']
        _ = polyU (t :: ts) := by ext x; simp [polyU]
    · intro s hs; rcases List.mem_append.mp hs with h | h; exact hp1 s h; exact hp2 s h
    · intro s hs; rcases List.mem_append.mp hs with h | h; exact hn1 s h; exact hn2 s h

lemma tetHalfspaces (U : AlgTetR) :
    ∃ L0 L1 L2 L3 : AlgAffFun,
      (∀ x, x ∈ tetSet U.1 ↔ 0 ≤ L0.eval x ∧ 0 ≤ L1.eval x ∧ 0 ≤ L2.eval x ∧ 0 ≤ L3.eval x) ∧
      (∀ x, x ∈ interior (tetSet U.1) ↔ 0 < L0.eval x ∧ 0 < L1.eval x ∧ 0 < L2.eval x ∧ 0 < L3.eval x) := by
  let M := tetStepMat U.1
  have hdetM : M.det ≠ 0 := by rw [det_tetStepMat]; exact U.2.2
  let Minv := M⁻¹
  have hM_alg : ∀ i j, M i j ∈ AlgReal := fun i j => by
    fin_cases j <;> simp [M, tetStepMat] <;> exact AlgReal.sub_mem (U.2.1 _ _) (U.2.1 _ _)
  have hdet_alg : M.det ∈ AlgReal := by
    rw [Matrix.det_apply]
    refine AlgReal.sum_mem fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simpa using AlgReal.prod_mem fun i _ => hM_alg (σ i) i
    · rw [h]; simpa using AlgReal.neg_mem (AlgReal.prod_mem fun i _ => hM_alg (σ i) i)
  have hMinv_alg : ∀ i j, Minv i j ∈ AlgReal := by
    intro i j
    rw [show Minv = Ring.inverse M.det • M.adjugate from Matrix.inv_def M, Ring.inverse_eq_inv']
    simp only [Matrix.smul_apply, smul_eq_mul]
    refine AlgReal.mul_mem (AlgReal.inv_mem hdet_alg) ?_
    rw [Matrix.adjugate_apply, Matrix.det_fin_three]
    fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply, hM_alg, AlgReal.zero_mem, AlgReal.one_mem,
      AlgReal.mul_mem, AlgReal.sub_mem, AlgReal.add_mem]
  have hinv_eq : ∀ x : R3, (tetAffEquiv U.1 U.2.2).symm x = Minv.mulVec (x - U.1 0) := by
    intro x
    apply (tetAffEquiv U.1 U.2.2).injective
    rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply, Matrix.mulVec_mulVec]
    have hmul : M * Minv = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdetM)
    rw [hmul, Matrix.one_mulVec]; ext j; simp
  let mkL : (Fin 3 → AlgReal) → AlgReal → AlgAffFun := fun a c => ⟨a, c⟩
  let rowFun : Fin 3 → AlgAffFun := fun r =>
    ⟨fun j => ⟨Minv r j, hMinv_alg r j⟩,
     ⟨-(∑ j : Fin 3, Minv r j * U.1 0 j), AlgReal.neg_mem (AlgReal.sum_mem fun j _ =>
       AlgReal.mul_mem (hMinv_alg r j) (U.2.1 0 j))⟩⟩
  have hrow_eval : ∀ (r : Fin 3) (x : R3), (rowFun r).eval x = (tetAffEquiv U.1 U.2.2).symm x r := by
    intro r x; rw [hinv_eq]
    simp only [rowFun, AlgAffFun.eval, Matrix.mulVec, dotProduct, Pi.sub_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  let L0 : AlgAffFun := rowFun 2
  let L1 : AlgAffFun := ⟨fun j => (rowFun 1).a j - (rowFun 2).a j, (rowFun 1).c - (rowFun 2).c⟩
  let L2 : AlgAffFun := ⟨fun j => (rowFun 0).a j - (rowFun 1).a j, (rowFun 0).c - (rowFun 1).c⟩
  let L3 : AlgAffFun := ⟨fun j => -(rowFun 0).a j, 1 - (rowFun 0).c⟩
  have hL0 : ∀ x, L0.eval x = (tetAffEquiv U.1 U.2.2).symm x 2 := hrow_eval 2
  have hL1 : ∀ x, L1.eval x = (tetAffEquiv U.1 U.2.2).symm x 1 - (tetAffEquiv U.1 U.2.2).symm x 2 := by
    intro x; rw [← hrow_eval 1, ← hrow_eval 2]
    simp [L1, AlgAffFun.eval, Fin.sum_univ_three]; ring
  have hL2 : ∀ x, L2.eval x = (tetAffEquiv U.1 U.2.2).symm x 0 - (tetAffEquiv U.1 U.2.2).symm x 1 := by
    intro x; rw [← hrow_eval 0, ← hrow_eval 1]
    simp [L2, AlgAffFun.eval, Fin.sum_univ_three]; ring
  have hL3 : ∀ x, L3.eval x = 1 - (tetAffEquiv U.1 U.2.2).symm x 0 := by
    intro x; rw [← hrow_eval 0]
    simp [L3, AlgAffFun.eval, Fin.sum_univ_three]; ring
  refine ⟨L0, L1, L2, L3, ?_, ?_⟩
  · intro x
    rw [← tetAffEquiv_image_stdSet U.1 U.2.2]
    have hmem : x ∈ tetAffEquiv U.1 U.2.2 '' stdSet ↔ (tetAffEquiv U.1 U.2.2).symm x ∈ stdSet :=
      ⟨fun ⟨y, hy, hxy⟩ => by subst hxy; simpa using hy,
       fun hx => ⟨(tetAffEquiv U.1 U.2.2).symm x, hx, (tetAffEquiv U.1 U.2.2).apply_symm_apply x⟩⟩
    rw [hmem, hL0, hL1, hL2, hL3]; simp only [stdSet, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x
    rw [← tetAffEquiv_image_stdOpen U.1 U.2.2]
    have hmem : x ∈ tetAffEquiv U.1 U.2.2 '' stdOpen ↔ (tetAffEquiv U.1 U.2.2).symm x ∈ stdOpen :=
      ⟨fun ⟨y, hy, hxy⟩ => by subst hxy; simpa using hy,
       fun hx => ⟨(tetAffEquiv U.1 U.2.2).symm x, hx, (tetAffEquiv U.1 U.2.2).apply_symm_apply x⟩⟩
    rw [hmem, hL0, hL1, hL2, hL3]; simp only [stdOpen, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma sliceListByTet (U : AlgTetR) (T : List AlgTetR) (hT : pw T) :
    ∃ (Lin Lout : List AlgTetR),
      pw (Lin ++ Lout) ∧
      polyU (Lin ++ Lout) = polyU T ∧
      (∀ s ∈ Lin, tetSet s.1 ⊆ tetSet U.1) ∧
      (∀ s ∈ Lout, dj (tetSet s.1) (tetSet U.1)) := by
  obtain ⟨L0, L1, L2, L3, hcl, hop⟩ := tetHalfspaces U
  obtain ⟨p0, n0, hpw0, hU0, hp0, hn0⟩ := sliceList L0 T hT
  have hpw_p0 : pw p0 := (List.pairwise_append.mp hpw0).1
  obtain ⟨p1, n1, hpw1, hU1, hp1, hn1⟩ := sliceList L1 p0 hpw_p0
  have hpw_p1 : pw p1 := (List.pairwise_append.mp hpw1).1
  obtain ⟨p2, n2, hpw2, hU2, hp2, hn2⟩ := sliceList L2 p1 hpw_p1
  have hpw_p2 : pw p2 := (List.pairwise_append.mp hpw2).1
  obtain ⟨p3, n3, hpw3, hU3, hp3, hn3⟩ := sliceList L3 p2 hpw_p2
  -- Helper: refinement of a sublist preserves pairwise disjointness against another disjoint list
  have href_dj : ∀ {A B R : List AlgTetR},
      (∀ a ∈ A, ∀ b ∈ B, dj (tetSet a.1) (tetSet b.1)) →
      polyU R = polyU A →
      ∀ r ∈ R, ∀ b ∈ B, dj (tetSet r.1) (tetSet b.1) := by
    intro A B R hAB hRA r hr b hb
    unfold dj; rw [Set.disjoint_left]
    intro x hxr hxb
    have hxA : x ∈ polyU A := by rw [← hRA]; exact Set.mem_biUnion hr (interior_subset hxr)
    simp only [polyU, Set.mem_iUnion, exists_prop] at hxA
    obtain ⟨a, ha, hxa⟩ := hxA
    exact Set.disjoint_left.mp (disjoint_tetSet_of_dj a.2.2 (dj_symm (hAB a ha b hb))) hxb hxa
  have h0_dj := (List.pairwise_append.mp hpw0)
  have h1_dj := (List.pairwise_append.mp hpw1)
  have h2_dj := (List.pairwise_append.mp hpw2)
  have h3_dj := (List.pairwise_append.mp hpw3)
  have h_p1n1_n0 : ∀ a ∈ p1 ++ n1, ∀ b ∈ n0, dj (tetSet a.1) (tetSet b.1) :=
    href_dj h0_dj.2.2 hU1
  have h_p2n2_n1 : ∀ a ∈ p2 ++ n2, ∀ b ∈ n1, dj (tetSet a.1) (tetSet b.1) :=
    href_dj h1_dj.2.2 hU2
  have h_p2n2_n0 : ∀ a ∈ p2 ++ n2, ∀ b ∈ n0, dj (tetSet a.1) (tetSet b.1) :=
    href_dj (fun a ha b hb => h_p1n1_n0 a (List.mem_append_left _ ha) b hb) hU2
  have h_p3n3_n2 : ∀ a ∈ p3 ++ n3, ∀ b ∈ n2, dj (tetSet a.1) (tetSet b.1) :=
    href_dj h2_dj.2.2 hU3
  have h_p3n3_n1 : ∀ a ∈ p3 ++ n3, ∀ b ∈ n1, dj (tetSet a.1) (tetSet b.1) :=
    href_dj (fun a ha b hb => h_p2n2_n1 a (List.mem_append_left _ ha) b hb) hU3
  have h_p3n3_n0 : ∀ a ∈ p3 ++ n3, ∀ b ∈ n0, dj (tetSet a.1) (tetSet b.1) :=
    href_dj (fun a ha b hb => h_p2n2_n0 a (List.mem_append_left _ ha) b hb) hU3
  refine ⟨p3, n3 ++ n2 ++ n1 ++ n0, ?_, ?_, ?_, ?_⟩
  · have h_all : pw (((p3 ++ n3) ++ n2) ++ n1 ++ n0) := by
      refine pw_append (pw_append (pw_append hpw3 h2_dj.2.1 h_p3n3_n2) h1_dj.2.1 ?_) h0_dj.2.1 ?_
      · intro a ha b hb
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact h_p3n3_n1 a ha1 b hb
        · exact h_p2n2_n1 a (List.mem_append_right _ ha2) b hb
      · intro a ha b hb
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases List.mem_append.mp ha1 with ha11 | ha12
          · exact h_p3n3_n0 a ha11 b hb
          · exact h_p2n2_n0 a (List.mem_append_right _ ha12) b hb
        · exact h_p1n1_n0 a (List.mem_append_right _ ha2) b hb
    simpa [List.append_assoc] using h_all
  · calc polyU (p3 ++ (n3 ++ n2 ++ n1 ++ n0))
        = polyU (p3 ++ n3) ∪ polyU n2 ∪ polyU n1 ∪ polyU n0 := by
          simp only [polyU_append, Set.union_assoc]
      _ = polyU (p2 ++ n2) ∪ polyU n1 ∪ polyU n0 := by rw [hU3, ← polyU_append]
      _ = polyU (p1 ++ n1) ∪ polyU n0 := by rw [hU2, ← polyU_append]
      _ = polyU (p0 ++ n0) := by rw [hU1, ← polyU_append]
      _ = polyU T := hU0
  · intro s hs x hx
    rw [hcl]
    have hx3 : 0 ≤ L3.eval x := hp3 s hs x hx
    have hxp2 : x ∈ polyU p2 := by rw [← hU3]; exact Set.mem_biUnion (List.mem_append_left _ hs) hx
    simp only [polyU, Set.mem_iUnion, exists_prop] at hxp2
    obtain ⟨s2, hs2, hxs2⟩ := hxp2
    have hx2 : 0 ≤ L2.eval x := hp2 s2 hs2 x hxs2
    have hxp1 : x ∈ polyU p1 := by rw [← hU2]; exact Set.mem_biUnion (List.mem_append_left _ hs2) hxs2
    simp only [polyU, Set.mem_iUnion, exists_prop] at hxp1
    obtain ⟨s1, hs1, hxs1⟩ := hxp1
    have hx1 : 0 ≤ L1.eval x := hp1 s1 hs1 x hxs1
    have hxp0 : x ∈ polyU p0 := by rw [← hU1]; exact Set.mem_biUnion (List.mem_append_left _ hs1) hxs1
    simp only [polyU, Set.mem_iUnion, exists_prop] at hxp0
    obtain ⟨s0, hs0, hxs0⟩ := hxp0
    have hx0 : 0 ≤ L0.eval x := hp0 s0 hs0 x hxs0
    exact ⟨hx0, hx1, hx2, hx3⟩
  · intro s hs
    unfold dj; rw [Set.disjoint_left]; intro x hxs hxU
    have hxU' := (hop x).mp hxU
    simp only [List.mem_append] at hs
    rcases hs with ((h3 | h2) | h1) | h0
    · linarith [hn3 s h3 x (interior_subset hxs), hxU'.2.2.2]
    · linarith [hn2 s h2 x (interior_subset hxs), hxU'.2.2.1]
    · linarith [hn1 s h1 x (interior_subset hxs), hxU'.2.1]
    · linarith [hn0 s h0 x (interior_subset hxs), hxU'.1]

/-! ### Section 3: ScissorsEq, Common Refinement, Transitivity, Disjoint Union, Scaling, Volume -/

lemma isClosed_stdSet : IsClosed stdSet :=
  (isClosed_le continuous_const (continuous_apply 2)).inter
    ((isClosed_le (continuous_apply 2) (continuous_apply 1)).inter
      ((isClosed_le (continuous_apply 1) (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) continuous_const)))

lemma isClosed_tetSet {t : RTet} (ht : tetDet t ≠ 0) : IsClosed (tetSet t) := by
  rw [← tetAffEquiv_image_stdSet t ht]
  exact (tetAffEquiv t ht).toContinuousAffineEquiv.toHomeomorph.isClosed_image.mpr isClosed_stdSet

lemma isClosed_polyU (L : List AlgTetR) : IsClosed (polyU L) := by
  induction L with
  | nil => simp [polyU]
  | cons t ts ih =>
    have heq : polyU (t :: ts) = tetSet t.1 ∪ polyU ts := by ext x; simp [polyU]
    rw [heq]; exact (isClosed_tetSet t.2.2).union ih

/-- Refine a disjoint list `T` against a disjoint list `U` covering `T`. -/
lemma refine_against (U : List AlgTetR) (hU : pw U) :
    ∀ (T : List AlgTetR), pw T → polyU T ⊆ polyU U →
    ∃ R : List (AlgTetR × AlgTetR),
      pw (R.map Prod.fst) ∧
      polyU (R.map Prod.fst) = polyU T ∧
      (∀ p ∈ R, p.2 ∈ U ∧ tetSet p.1.1 ⊆ tetSet p.2.1) := by
  induction U with
  | nil =>
    intro T _ hsub
    have hTnil : T = [] := by
      cases T with
      | nil => rfl
      | cons t ts =>
        obtain ⟨x, hx⟩ := interior_tetSet_nonempty t.2.2
        have hxT : x ∈ polyU (t :: ts) := by
          simp only [polyU, List.mem_cons, Set.mem_iUnion, exists_prop]
          exact ⟨t, Or.inl rfl, interior_subset hx⟩
        have : x ∈ polyU [] := hsub hxT
        simp [polyU] at this
    subst hTnil
    exact ⟨[], by simp [pw], by simp [polyU], by simp⟩
  | cons u us ih =>
    intro T hT hsub
    have hUcons := List.pairwise_cons.mp hU
    obtain ⟨Lin, Lout, hpw_io, hU_io, hLin, hLout⟩ := sliceListByTet u T hT
    have hpw_split := List.pairwise_append.mp hpw_io
    have hLout_sub : polyU Lout ⊆ polyU us := by
      intro x hx
      simp only [polyU, Set.mem_iUnion, exists_prop] at hx
      obtain ⟨s, hs, hxs⟩ := hx
      have hcl : tetSet s.1 ⊆ polyU us := by
        rw [← closure_interior_tetSet s.2.2]
        apply closure_minimal _ (isClosed_polyU us)
        intro y hy
        have hyT : y ∈ polyU T := by
          rw [← hU_io]; exact Set.mem_biUnion (List.mem_append_right _ hs) (interior_subset hy)
        have hyU := hsub hyT
        simp only [polyU, List.mem_cons, Set.mem_iUnion, exists_prop] at hyU ⊢
        rcases hyU with ⟨w, hwu | hw, hyw⟩
        · exact absurd (hwu ▸ hyw) (Set.disjoint_left.mp (disjoint_tetSet_of_dj u.2.2 (hLout s hs)) hy)
        · exact ⟨w, hw, hyw⟩
      exact hcl hxs
    obtain ⟨R2, hpwR2, hUR2, hmemR2⟩ := ih hUcons.2 Lout hpw_split.2.1 hLout_sub
    let R1 : List (AlgTetR × AlgTetR) := Lin.map fun s => (s, u)
    have hR1_fst : R1.map Prod.fst = Lin := by simp [R1, List.map_map, Function.comp_def]
    refine ⟨R1 ++ R2, ?_, ?_, ?_⟩
    · rw [List.map_append, hR1_fst]
      refine pw_append hpw_split.1 hpwR2 ?_
      intro a ha b hb
      unfold dj; rw [Set.disjoint_left]; intro x hxa hxb
      have hxout : x ∈ polyU Lout := by rw [← hUR2]; exact Set.mem_biUnion hb (interior_subset hxb)
      simp only [polyU, Set.mem_iUnion, exists_prop] at hxout
      obtain ⟨s, hs, hxs⟩ := hxout
      exact Set.disjoint_left.mp (disjoint_tetSet_of_dj s.2.2 (hpw_split.2.2 a ha s hs)) hxa hxs
    · rw [List.map_append, hR1_fst, polyU_append, hUR2, ← polyU_append, hU_io]
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · simp only [R1, List.mem_map] at hp1
        obtain ⟨s, hs, rfl⟩ := hp1
        exact ⟨by simp, hLin s hs⟩
      · obtain ⟨hm, hsub2⟩ := hmemR2 p hp2
        exact ⟨by simp [hm], hsub2⟩

def ScissorsEq (P Q : List AlgTetR) : Prop :=
  ∃ ps : List P3,
    (∀ p ∈ ps, ((∀ i j, p.1 i j ∈ AlgReal) ∧ tetDet p.1 ≠ 0) ∧ IsAlgIso p.2.1 p.2.2) ∧
    ps.Pairwise (fun a b => dj (tetSet a.1) (tetSet b.1)) ∧
    ps.Pairwise (fun a b => dj (img a) (img b)) ∧
    (⋃ p ∈ ps, tetSet p.1) = polyU P ∧
    (⋃ p ∈ ps, img p) = polyU Q

lemma scissorsEq_of_union_eq {P Q : List AlgTetR} (hP : pw P) (hU : polyU P = polyU Q) :
    ScissorsEq P Q := by
  let ps : List P3 := P.map fun t => (t.1, 1, 0)
  have himg : ∀ t : AlgTetR, img (t.1, 1, 0) = tetSet t.1 := by
    intro t; simp only [img]; rw [show applyIso 1 0 = id from funext applyIso_id, Set.image_id]
  refine ⟨ps, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp only [ps, List.mem_map] at hp; obtain ⟨t, _, rfl⟩ := hp; exact ⟨t.2, isAlgIso_id⟩
  · exact List.pairwise_map.mpr hP
  · refine List.pairwise_map.mpr (hP.imp fun h => ?_); simpa [himg] using h
  · ext x; simp [ps, polyU]
  · rw [← hU]; ext x
    simp only [polyU, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, hp, hx⟩; rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩; rw [himg] at hx; exact ⟨t, ht, hx⟩
    · rintro ⟨t, ht, hx⟩; exact ⟨(t.1, 1, 0), List.mem_map.mpr ⟨t, ht, rfl⟩, by rw [himg]; exact hx⟩

lemma scissorsEq_refl {P : List AlgTetR} (hP : pw P) : ScissorsEq P P :=
  scissorsEq_of_union_eq hP rfl

lemma scissorsEq_symm {P Q : List AlgTetR} (h : ScissorsEq P Q) : ScissorsEq Q P := by
  rcases h with ⟨ps, hok, hdom, himg, hUP, hUQ⟩
  let invP : P3 → P3 := fun p =>
    (applyIsoTet p.2.1 p.2.2 p.1, p.2.1.transpose, fun i => -(∑ j : Fin 3, p.2.1.transpose i j * p.2.2 j))
  have hdom_eq : ∀ p ∈ ps, tetSet (invP p).1 = img p := fun p hp =>
    (iso_image_tetSet (hok p hp).2.1 p.2.2 p.1).symm
  have himg_eq : ∀ p ∈ ps, img (invP p) = tetSet p.1 := by
    intro p hp
    simp only [img, invP]
    rw [← iso_image_tetSet (hok p hp).2.1 p.2.2 p.1, ← Set.image_comp]
    rw [show (applyIso p.2.1.transpose (fun i => -∑ j : Fin 3, p.2.1.transpose i j * p.2.2 j) ∘
        applyIso p.2.1 p.2.2) = id from funext fun x => applyIso_symm_apply (hok p hp).2.1 p.2.2 x,
      Set.image_id]
  refine ⟨ps.map invP, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨⟨halg, hdet⟩, hiso⟩ := hok p hp
    exact ⟨⟨applyIsoTet_mem_alg hiso halg, tetDet_ne_zero_applyIsoTet hiso.1 p.2.2 hdet⟩, isAlgIso_symm hiso⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_iff_forall_sublist.mpr (by
      intro a b hab
      have ha : a ∈ ps := hab.subset (by simp)
      have hb : b ∈ ps := hab.subset (by simp)
      rw [hdom_eq a ha, hdom_eq b hb]
      exact List.pairwise_iff_forall_sublist.mp himg hab))
  · rw [List.pairwise_map]
    exact (List.pairwise_iff_forall_sublist.mpr (by
      intro a b hab
      have ha : a ∈ ps := hab.subset (by simp)
      have hb : b ∈ ps := hab.subset (by simp)
      rw [himg_eq a ha, himg_eq b hb]
      exact List.pairwise_iff_forall_sublist.mp hdom hab))
  · rw [← hUQ]; ext x; simp only [List.mem_map, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨q, ⟨p, hp, rfl⟩, hxq⟩; rw [hdom_eq p hp] at hxq; exact ⟨p, hp, hxq⟩
    · rintro ⟨p, hp, hxp⟩; exact ⟨invP p, ⟨p, hp, rfl⟩, by rwa [hdom_eq p hp]⟩
  · rw [← hUP]; ext x; simp only [List.mem_map, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨q, ⟨p, hp, rfl⟩, hxq⟩; rw [himg_eq p hp] at hxq; exact ⟨p, hp, hxq⟩
    · rintro ⟨p, hp, hxp⟩; exact ⟨invP p, ⟨p, hp, rfl⟩, by rwa [himg_eq p hp]⟩

lemma pairwise_attach {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) :
    l.attach.Pairwise (fun a b => R a.1 b.1) := by
  have h1 : (l.attach.map Subtype.val).Pairwise R := by
    simpa [List.attach_map_subtype_val] using h
  exact List.pairwise_map.mp h1

lemma scissorsEq_trans {P Q S : List AlgTetR} (h1 : ScissorsEq P Q) (h2 : ScissorsEq Q S) :
    ScissorsEq P S := by
  rcases h1 with ⟨ps1, hok1, hdom1, himg1, hUP1, hUQ1⟩
  rcases h2 with ⟨ps2, hok2, hdom2, himg2, hUQ2, hUS2⟩
  let toAlg1 : (p : P3) → p ∈ ps1 → AlgTetR := fun p hp =>
    algIsoAct p.2.1 p.2.2 (hok1 p hp).2 ⟨p.1, (hok1 p hp).1⟩
  let toAlg2 : (p : P3) → p ∈ ps2 → AlgTetR := fun p hp => ⟨p.1, (hok2 p hp).1⟩
  let Q2 : List AlgTetR := ps2.attach.map fun p => toAlg2 p.1 p.2
  have hQ2_pw : pw Q2 := List.pairwise_map.mpr (pairwise_attach hdom2)
  have hQ2_U : polyU Q2 = polyU Q := by
    rw [← hUQ2]; ext x
    simp only [polyU, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, hx⟩
      rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
      exact ⟨p.1, p.2, hx⟩
    · rintro ⟨p, hp, hx⟩
      exact ⟨toAlg2 p hp, List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, hx⟩
  -- For each p1 ∈ ps1, refine [toAlg1 p1 hp1] against Q2, then match each owner in Q2 to its p2 ∈ ps2!
  have hfind2 : ∀ u ∈ Q2, ∃ p2 ∈ ps2, tetSet u.1 = tetSet p2.1 := by
    intro u hu; simp only [Q2, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hu
    obtain ⟨p2, hp2, rfl⟩ := hu; exact ⟨p2, hp2, rfl⟩
  -- Even simpler: refine Q1 := ps1.attach.map toAlg1 ALL AT ONCE against Q2?
  -- Better: refine each single p1 ∈ ps1 so we remember WHICH p1 it came from!
  have href_each : ∀ p1 : { x // x ∈ ps1 },
      ∃ R : List (AlgTetR × { y // y ∈ ps2 }),
        pw (R.map Prod.fst) ∧
        polyU (R.map Prod.fst) = img p1.1 ∧
        (∀ r ∈ R, tetSet r.1.1 ⊆ tetSet r.2.1.1) := by
    intro p1
    let t1 := toAlg1 p1.1 p1.2
    have ht1_set : tetSet t1.1 = img p1.1 := (iso_image_tetSet (hok1 p1.1 p1.2).2.1 p1.1.2.2 p1.1.1).symm
    have hsub : polyU [t1] ⊆ polyU Q2 := by
      rw [hQ2_U, ← hUQ1]; intro x hx
      simp only [polyU, List.mem_singleton, Set.mem_iUnion, exists_prop] at hx
      obtain ⟨_, rfl, hx⟩ := hx; rw [ht1_set] at hx
      exact Set.mem_biUnion p1.2 hx
    obtain ⟨R0, hpw0, hU0, hmem0⟩ := refine_against Q2 hQ2_pw [t1] (by simp [pw]) hsub
    -- Lift each owner u ∈ Q2 to a witness p2 ∈ ps2.attach
    have hlift : ∀ r : AlgTetR × AlgTetR, r ∈ R0 → ∃ p2 : { y // y ∈ ps2 }, tetSet r.1.1 ⊆ tetSet p2.1.1 := by
      intro r hr
      obtain ⟨hu, hru⟩ := hmem0 r hr
      obtain ⟨p2, hp2, heq⟩ := hfind2 r.2 hu
      exact ⟨⟨p2, hp2⟩, by rwa [← heq]⟩
    -- Use Classical.choose to build R
    let R : List (AlgTetR × { y // y ∈ ps2 }) :=
      R0.attach.map fun r => (r.1.1, Classical.choose (hlift r.1 r.2))
    have hfst : R.map Prod.fst = R0.map Prod.fst := by
      simp only [R, List.map_map, Function.comp_def]
      conv_rhs => rw [← List.attach_map_subtype_val R0]
      simp [List.map_map, Function.comp_def]
    refine ⟨R, ?_, ?_, ?_⟩
    · rw [hfst]; exact hpw0
    · rw [hfst, hU0]; simp [polyU, ht1_set]
    · intro r hr; simp only [R, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      exact Classical.choose_spec (hlift r0 hr0)
  -- Collect all pieces across all p1 ∈ ps1.attach
  let allPieces : List (AlgTetR × { x // x ∈ ps1 } × { y // y ∈ ps2 }) :=
    ps1.attach.flatMap fun p1 => (Classical.choose (href_each p1)).map fun r => (r.1, p1, r.2)
  let mkP3 : AlgTetR × { x // x ∈ ps1 } × { y // y ∈ ps2 } → P3 := fun item =>
    let r := item.1; let p1 := item.2.1; let p2 := item.2.2
    let R1 := p1.1.2.1; let b1 := p1.1.2.2
    let R2 := p2.1.2.1; let b2 := p2.1.2.2
    let b1inv : R3 := fun i => -(∑ j : Fin 3, R1.transpose i j * b1 j)
    let rdom : RTet := applyIsoTet R1.transpose b1inv r.1
    (rdom, R2 * R1, applyIso R2 b2 b1)
  have hspec := fun p1 => Classical.choose_spec (href_each p1)
  have hall_pw : pw (allPieces.map Prod.fst) := by
    -- Pairwise disjoint across different p1 (since each lies in img p1) and within each p1 (by hspec)
    have hflat : ∀ (L : List { x // x ∈ ps1 }),
        L.Pairwise (fun a b => dj (img a.1) (img b.1)) →
        pw ((L.flatMap fun p1 => (Classical.choose (href_each p1)).map fun r => (r.1, p1, r.2)).map Prod.fst) := by
      intro L hL
      induction L with
      | nil => simp [pw]
      | cons a l ih =>
        have hc := List.pairwise_cons.mp hL
        simp only [List.flatMap_cons, List.map_append]
        apply pw_append
        · have heq : ((Classical.choose (href_each a)).map fun r => (r.1, a, r.2)).map Prod.fst =
              (Classical.choose (href_each a)).map Prod.fst := by simp [List.map_map, Function.comp_def]
          rw [heq]; exact (hspec a).1
        · exact ih hc.2
        · intro u hu v hv
          rcases List.mem_map.mp hu with ⟨item_a, hu', rfl⟩
          rcases List.mem_map.mp hv with ⟨item_b, hv', rfl⟩
          rcases List.mem_map.mp hu' with ⟨ra, hra, rfl⟩
          rcases List.mem_flatMap.mp hv' with ⟨b', hb', hv''⟩
          rcases List.mem_map.mp hv'' with ⟨rb, hrb, rfl⟩
          have hsub_a : tetSet ra.1.1 ⊆ img a.1 := by
            rw [← (hspec a).2.1]
            exact Set.subset_biUnion_of_mem (u := fun x : AlgTetR => tetSet x.1) (List.mem_map.mpr ⟨ra, hra, rfl⟩)
          have hsub_b : tetSet rb.1.1 ⊆ img b'.1 := by
            rw [← (hspec b').2.1]
            exact Set.subset_biUnion_of_mem (u := fun x : AlgTetR => tetSet x.1) (List.mem_map.mpr ⟨rb, hrb, rfl⟩)
          exact dj_subset hsub_a hsub_b (hc.1 b' hb')
    apply hflat ps1.attach (pairwise_attach himg1)
  have hmk_dom : ∀ item ∈ allPieces,
      tetSet (mkP3 item).1 = applyIso item.2.1.1.2.1.transpose
        (fun i => -(∑ j : Fin 3, item.2.1.1.2.1.transpose i j * item.2.1.1.2.2 j)) '' tetSet item.1.1 := by
    intro item _
    exact (iso_image_tetSet (isOrth_transpose (hok1 item.2.1.1 item.2.1.2).2.1) _ item.1.1).symm
  have hmk_img : ∀ item ∈ allPieces,
      img (mkP3 item) = applyIso item.2.2.1.2.1 item.2.2.1.2.2 '' tetSet item.1.1 := by
    intro item _
    simp only [img, mkP3]
    rw [← iso_image_tetSet (isOrth_transpose (hok1 item.2.1.1 item.2.1.2).2.1) _ item.1.1, ← Set.image_comp]
    congr 1; ext x; simp only [Function.comp_apply]
    rw [← applyIso_comp, applyIso_apply_symm (hok1 item.2.1.1 item.2.1.2).2.1]
  have hitem_sub : ∀ item ∈ allPieces, tetSet item.1.1 ⊆ img item.2.1.1 ∧ tetSet item.1.1 ⊆ tetSet item.2.2.1.1 := by
    intro item hi
    simp only [allPieces, List.mem_flatMap, List.mem_attach, true_and, List.mem_map] at hi
    obtain ⟨p1, r, hr, rfl⟩ := hi
    exact ⟨by rw [← (hspec p1).2.1]; exact Set.subset_biUnion_of_mem (u := fun x : AlgTetR => tetSet x.1) (List.mem_map.mpr ⟨r, hr, rfl⟩), (hspec p1).2.2 r hr⟩
  have hQ_all : polyU (allPieces.map Prod.fst) = polyU Q := by
    rw [← hUQ1]; ext x
    simp only [polyU, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, hxt⟩
      rcases List.mem_map.mp ht with ⟨item, hitem, rfl⟩
      rcases List.mem_flatMap.mp hitem with ⟨p1, _, hitem'⟩
      rcases List.mem_map.mp hitem' with ⟨r, hr, rfl⟩
      exact ⟨p1.1, p1.2, by
        rw [← (hspec p1).2.1]
        exact Set.mem_biUnion (List.mem_map.mpr ⟨r, hr, rfl⟩) hxt⟩
    · rintro ⟨p1, hp1, hxp⟩
      rw [← (hspec ⟨p1, hp1⟩).2.1] at hxp
      simp only [polyU, Set.mem_iUnion, exists_prop] at hxp
      obtain ⟨t, ht, hxt⟩ := hxp
      rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩
      refine ⟨r.1, List.mem_map.mpr ⟨(r.1, ⟨p1, hp1⟩, r.2), ?_, rfl⟩, hxt⟩
      exact List.mem_flatMap.mpr ⟨⟨p1, hp1⟩, List.mem_attach _ _, List.mem_map.mpr ⟨r, hr, rfl⟩⟩
  refine ⟨allPieces.map mkP3, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; simp only [List.mem_map] at hq; obtain ⟨item, _, rfl⟩ := hq
    have h1i := (hok1 item.2.1.1 item.2.1.2).2
    have h2i := (hok2 item.2.2.1 item.2.2.2).2
    have h1inv := isAlgIso_symm h1i
    exact ⟨⟨applyIsoTet_mem_alg h1inv item.1.2.1, tetDet_ne_zero_applyIsoTet h1inv.1 _ item.1.2.2⟩,
           isAlgIso_comp h2i h1i⟩
  · -- pwDom: compare two items a, b in allPieces
    rw [List.pairwise_map]
    have hpw_idx : ∀ (L : List (AlgTetR × { x // x ∈ ps1 } × { y // y ∈ ps2 })),
        (∀ x ∈ L, x ∈ allPieces) →
        pw (L.map Prod.fst) →
        L.Pairwise (fun a b => dj (tetSet (mkP3 a).1) (tetSet (mkP3 b).1)) := by
      intro L hL hpwL
      induction L with
      | nil => simp
      | cons a l ih =>
        have hc := List.pairwise_cons.mp hpwL
        refine List.pairwise_cons.mpr ⟨?_, ih (fun x hx => hL x (by simp [hx])) hc.2⟩
        intro b hb
        have ha_mem := hL a (by simp)
        have hb_mem := hL b (by simp [hb])
        rw [hmk_dom a ha_mem, hmk_dom b hb_mem]
        by_cases hp1 : a.2.1 = b.2.1
        · rw [hp1]
          exact iso_preserves_dj (isOrth_transpose (hok1 b.2.1.1 b.2.1.2).2.1) _
            (hc.1 b.1 (List.mem_map_of_mem hb))
        · -- a.2.1 ≠ b.2.1: map back to tetSet a.2.1.1 and tetSet b.2.1.1!
          have hsub_a : applyIso a.2.1.1.2.1.transpose
              (fun i => -∑ j : Fin 3, a.2.1.1.2.1.transpose i j * a.2.1.1.2.2 j) '' tetSet a.1.1 ⊆ tetSet a.2.1.1.1 := by
            have := Set.image_mono (f := applyIso a.2.1.1.2.1.transpose
              (fun i => -∑ j : Fin 3, a.2.1.1.2.1.transpose i j * a.2.1.1.2.2 j)) (hitem_sub a ha_mem).1
            refine this.trans ?_
            simp only [img, ← Set.image_comp]
            intro y ⟨z, hz, hyz⟩; rw [← hyz]; simp only [Function.comp_apply]
            rwa [applyIso_symm_apply (hok1 a.2.1.1 a.2.1.2).2.1]
          have hsub_b : applyIso b.2.1.1.2.1.transpose
              (fun i => -∑ j : Fin 3, b.2.1.1.2.1.transpose i j * b.2.1.1.2.2 j) '' tetSet b.1.1 ⊆ tetSet b.2.1.1.1 := by
            have := Set.image_mono (f := applyIso b.2.1.1.2.1.transpose
              (fun i => -∑ j : Fin 3, b.2.1.1.2.1.transpose i j * b.2.1.1.2.2 j)) (hitem_sub b hb_mem).1
            refine this.trans ?_
            simp only [img, ← Set.image_comp]
            intro y ⟨z, hz, hyz⟩; rw [← hyz]; simp only [Function.comp_apply]
            rwa [applyIso_symm_apply (hok1 b.2.1.1 b.2.1.2).2.1]
          -- Show dj (tetSet a.2.1.1.1) (tetSet b.2.1.1.1) from hdom1!
          -- Wait: what if a.2.1 and b.2.1 are EQUAL as P3 values at different indices?
          -- Impossible! If a.2.1.1 = b.2.1.1 as P3 values, then their isometries are EQUAL so the first branch works!
          -- Actually just split on a.2.1.1 = b.2.1.1!
          by_cases hval : a.2.1.1 = b.2.1.1
          · rw [hval]; exact iso_preserves_dj (isOrth_transpose (hok1 b.2.1.1 b.2.1.2).2.1) _
              (hc.1 b.1 (List.mem_map_of_mem hb))
          · have hdj12 : dj (tetSet a.2.1.1.1) (tetSet b.2.1.1.1) := by
              have hpair := List.pairwise_iff_getElem.mp hdom1
              obtain ⟨ia, hia, hgeta⟩ := List.getElem_of_mem a.2.1.2
              obtain ⟨ib, hib, hgetb⟩ := List.getElem_of_mem b.2.1.2
              rcases lt_trichotomy ia ib with hlt | heq | hgt
              · rw [← hgeta, ← hgetb]; exact hpair ia ib hia hib hlt
              · subst heq; exact absurd (hgeta.symm.trans hgetb) hval
              · rw [← hgeta, ← hgetb]; exact dj_symm (hpair ib ia hib hia hgt)
            exact dj_subset hsub_a hsub_b hdj12
    exact hpw_idx allPieces (fun _ h => h) hall_pw
  · -- pwImg: same argument using a.2.2.1 = b.2.2.1 vs ≠!
    rw [List.pairwise_map]
    have hpw_idx : ∀ (L : List (AlgTetR × { x // x ∈ ps1 } × { y // y ∈ ps2 })),
        (∀ x ∈ L, x ∈ allPieces) →
        pw (L.map Prod.fst) →
        L.Pairwise (fun a b => dj (img (mkP3 a)) (img (mkP3 b))) := by
      intro L hL hpwL
      induction L with
      | nil => simp
      | cons a l ih =>
        have hc := List.pairwise_cons.mp hpwL
        refine List.pairwise_cons.mpr ⟨?_, ih (fun x hx => hL x (by simp [hx])) hc.2⟩
        intro b hb
        have ha_mem := hL a (by simp)
        have hb_mem := hL b (by simp [hb])
        rw [hmk_img a ha_mem, hmk_img b hb_mem]
        by_cases hval : a.2.2.1 = b.2.2.1
        · rw [hval]; exact iso_preserves_dj (hok2 b.2.2.1 b.2.2.2).2.1 _
            (hc.1 b.1 (List.mem_map_of_mem hb))
        · have hsub_a : applyIso a.2.2.1.2.1 a.2.2.1.2.2 '' tetSet a.1.1 ⊆ img a.2.2.1 :=
            Set.image_mono (hitem_sub a ha_mem).2
          have hsub_b : applyIso b.2.2.1.2.1 b.2.2.1.2.2 '' tetSet b.1.1 ⊆ img b.2.2.1 :=
            Set.image_mono (hitem_sub b hb_mem).2
          have hdj12 : dj (img a.2.2.1) (img b.2.2.1) := by
            have hpair := List.pairwise_iff_getElem.mp himg2
            obtain ⟨ia, hia, hgeta⟩ := List.getElem_of_mem a.2.2.2
            obtain ⟨ib, hib, hgetb⟩ := List.getElem_of_mem b.2.2.2
            rcases lt_trichotomy ia ib with hlt | heq | hgt
            · rw [← hgeta, ← hgetb]; exact hpair ia ib hia hib hlt
            · subst heq; exact absurd (hgeta.symm.trans hgetb) hval
            · rw [← hgeta, ← hgetb]; exact dj_symm (hpair ib ia hib hia hgt)
          exact dj_subset hsub_a hsub_b hdj12
    exact hpw_idx allPieces (fun _ h => h) hall_pw
  · -- Union of domains = polyU P
    rw [← hUP1]; ext x
    simp only [List.mem_map, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨q, ⟨item, hitem, rfl⟩, hxq⟩
      rw [hmk_dom item hitem] at hxq
      obtain ⟨y, hy, rfl⟩ := hxq
      have hy_img : y ∈ img item.2.1.1 := (hitem_sub item hitem).1 hy
      obtain ⟨z, hz, rfl⟩ := hy_img
      rw [applyIso_symm_apply (hok1 item.2.1.1 item.2.1.2).2.1]
      exact ⟨item.2.1.1, item.2.1.2, hz⟩
    · rintro ⟨p1, hp1, hxp⟩
      have himgx : applyIso p1.2.1 p1.2.2 x ∈ img p1 := ⟨x, hxp, rfl⟩
      rw [← (hspec ⟨p1, hp1⟩).2.1] at himgx
      simp only [polyU, Set.mem_iUnion, exists_prop] at himgx
      obtain ⟨t, ht, hrt⟩ := himgx
      rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩
      let item : AlgTetR × { x // x ∈ ps1 } × { y // y ∈ ps2 } := (r.1, ⟨p1, hp1⟩, r.2)
      have hitem : item ∈ allPieces := by
        refine List.mem_flatMap.mpr ⟨⟨p1, hp1⟩, List.mem_attach _ _, List.mem_map.mpr ⟨r, hr, rfl⟩⟩
      refine ⟨mkP3 item, ⟨item, hitem, rfl⟩, ?_⟩
      rw [hmk_dom item hitem]
      exact ⟨applyIso p1.2.1 p1.2.2 x, hrt, applyIso_symm_apply (hok1 p1 hp1).2.1 p1.2.2 x⟩
  · -- Union of images = polyU S
    rw [← hUS2]; apply Set.Subset.antisymm
    · intro y hy; simp only [List.mem_map, Set.mem_iUnion, exists_prop] at hy ⊢
      obtain ⟨q, ⟨item, hitem, rfl⟩, hyq⟩ := hy
      rw [hmk_img item hitem] at hyq
      obtain ⟨x, hx, rfl⟩ := hyq
      exact ⟨item.2.2.1, item.2.2.2, ⟨x, (hitem_sub item hitem).2 hx, rfl⟩⟩
    · -- Closedness: every img p2 = closure (interior (img p2)), and every point of interior (img p2) is hit!
      have hcl_lhs : IsClosed (⋃ q ∈ allPieces.map mkP3, img q) := by
        let imgs : List AlgTetR := allPieces.attach.map fun item =>
          algIsoAct item.1.2.2.1.2.1 item.1.2.2.1.2.2 (hok2 item.1.2.2.1 item.1.2.2.2).2 item.1.1
        have heq : (⋃ q ∈ allPieces.map mkP3, img q) = polyU imgs := by
          ext y; simp only [polyU, Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨q, hq, hyq⟩
            rcases List.mem_map.mp hq with ⟨item, hitem, rfl⟩
            rw [hmk_img item hitem, iso_image_tetSet (hok2 item.2.2.1 item.2.2.2).2.1] at hyq
            exact ⟨algIsoAct item.2.2.1.2.1 item.2.2.1.2.2 (hok2 item.2.2.1 item.2.2.2).2 item.1,
                   List.mem_map.mpr ⟨⟨item, hitem⟩, List.mem_attach _ _, rfl⟩, hyq⟩
          · rintro ⟨t, ht, hyt⟩
            rcases List.mem_map.mp ht with ⟨⟨item, hitem⟩, _, rfl⟩
            refine ⟨mkP3 item, List.mem_map.mpr ⟨item, hitem, rfl⟩, ?_⟩
            rw [hmk_img item hitem, iso_image_tetSet (hok2 item.2.2.1 item.2.2.2).2.1]; exact hyt
        rw [heq]; exact isClosed_polyU imgs
      intro y hy; simp only [Set.mem_iUnion, exists_prop] at hy
      obtain ⟨p2, hp2, hyp⟩ := hy
      have hcl_p2 : img p2 ⊆ ⋃ q ∈ allPieces.map mkP3, img q := by
        have hdet2 : tetDet (applyIsoTet p2.2.1 p2.2.2 p2.1) ≠ 0 :=
          tetDet_ne_zero_applyIsoTet (hok2 p2 hp2).2.1 p2.2.2 (hok2 p2 hp2).1.2
        rw [img, iso_image_tetSet (hok2 p2 hp2).2.1, ← closure_interior_tetSet hdet2]
        apply closure_minimal _ hcl_lhs
        intro z hz
        rw [← iso_image_tetSet (hok2 p2 hp2).2.1] at hz
        have hz' : z ∈ applyIso p2.2.1 p2.2.2 '' interior (tetSet p2.1) := by
          have heq : (applyIso p2.2.1 p2.2.2 : R3 → R3) = isoAffEquiv (hok2 p2 hp2).2.1 p2.2.2 :=
            funext fun u => (isoAffEquiv_apply _ _ u).symm
          rw [heq, image_interior_affEquiv]; rwa [← heq]
        obtain ⟨x, hx_int, rfl⟩ := hz'
        have hxQ : x ∈ polyU Q := by rw [← hUQ2]; exact Set.mem_biUnion hp2 (interior_subset hx_int)
        rw [← hQ_all] at hxQ
        simp only [polyU, List.mem_map, Set.mem_iUnion, exists_prop] at hxQ
        obtain ⟨t, ⟨item, hitem, rfl⟩, hxt⟩ := hxQ
        -- Check that item.2.2.1 MUST have tetSet item.2.2.1.1 = tetSet p2.1? Actually item.2.2.1 = p2!
        have heq_p2 : item.2.2.1 = p2 := by
          by_contra hne
          have hdj : dj (tetSet p2.1) (tetSet item.2.2.1.1) := by
            have hpair := List.pairwise_iff_getElem.mp hdom2
            obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem hp2
            obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem item.2.2.2
            rcases lt_trichotomy i1 i2 with hlt | heq | hgt
            · rw [← hg1, ← hg2]; exact hpair i1 i2 hi1 hi2 hlt
            · subst heq; exact absurd (hg2.symm.trans hg1) hne
            · rw [← hg1, ← hg2]; exact dj_symm (hpair i2 i1 hi2 hi1 hgt)
          exact Set.disjoint_left.mp (disjoint_tetSet_of_dj (hok2 item.2.2.1 item.2.2.2).1.2 hdj)
            hx_int ((hitem_sub item hitem).2 hxt)
        refine Set.mem_biUnion (List.mem_map_of_mem hitem) ?_
        rw [hmk_img item hitem, heq_p2]; exact ⟨x, hxt, rfl⟩
      exact hcl_p2 hyp

lemma scissorsEq_append {P1 P2 Q1 Q2 : List AlgTetR}
    (h1 : ScissorsEq P1 Q1) (h2 : ScissorsEq P2 Q2)
    (hP : ∀ a ∈ P1, ∀ b ∈ P2, dj (tetSet a.1) (tetSet b.1))
    (hQ : ∀ a ∈ Q1, ∀ b ∈ Q2, dj (tetSet a.1) (tetSet b.1)) :
    ScissorsEq (P1 ++ P2) (Q1 ++ Q2) := by
  rcases h1 with ⟨ps1, hok1, hdom1, himg1, hUP1, hUQ1⟩
  rcases h2 with ⟨ps2, hok2, hdom2, himg2, hUP2, hUQ2⟩
  refine ⟨ps1 ++ ps2, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rcases List.mem_append.mp hp with h | h; exact hok1 p h; exact hok2 p h
  · refine List.pairwise_append.mpr ⟨hdom1, hdom2, fun a ha b hb => ?_⟩
    unfold dj; rw [Set.disjoint_left]; intro x hxa hxb
    have hx1 : x ∈ polyU P1 := by rw [← hUP1]; exact Set.mem_biUnion ha (interior_subset hxa)
    have hx2 : x ∈ polyU P2 := by rw [← hUP2]; exact Set.mem_biUnion hb (interior_subset hxb)
    -- Wait: x is in interior (tetSet a.1) and interior (tetSet b.1), so open nhd of x hits interior of some p1 ∈ P1!
    -- Even simpler: x ∈ interior (tetSet a.1) ⊆ interior (polyU P1), and x ∈ interior (tetSet b.1) ⊆ interior (polyU P2)!
    -- Better: a ∈ ps1 has tetSet a.1 ⊆ polyU P1, and if x ∈ interior (tetSet a.1), then x ∈ tetSet p1.1 for some p1,
    -- wait: could x lie on the boundary between two tets in P1?
    -- YES! Take y ∈ interior (tetSet a.1) ∩ interior (tetSet b.1) ∩ interior (tetSet p1.1)!
    -- Since U := interior (tetSet a.1) ∩ interior (tetSet b.1) is nonempty open and U ⊆ polyU P1 = ⋃ p1 ∈ P1, closure (interior p1),
    -- wait: does U intersect interior (tetSet p1.1) for some p1 ∈ P1?!
    -- YES! Prove helper: for any nonempty open U ⊆ polyU L, ∃ t ∈ L, (U ∩ interior (tetSet t.1)).Nonempty!
    -- Proof by induction on L: if U ∩ interior (tetSet t.1) = ∅, then U ∩ tetSet t.1 = ∅ (open disjoint from closure!),
    -- so U ⊆ polyU ts!
    have hhit : ∀ (L : List AlgTetR) (U : Set R3), IsOpen U → U.Nonempty → U ⊆ polyU L →
        ∃ t ∈ L, (U ∩ interior (tetSet t.1)).Nonempty := by
      intro L
      induction L with
      | nil => intro U _ ⟨y, hy⟩ hsub; have := hsub hy; simp [polyU] at this
      | cons t ts ih =>
        intro U hUo hUne hsub
        by_cases hne : (U ∩ interior (tetSet t.1)).Nonempty
        · exact ⟨t, by simp, hne⟩
        · have hdisj : Disjoint U (tetSet t.1) := by
            rw [← closure_interior_tetSet t.2.2]
            exact Disjoint.closure_right (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)) hUo
          have hsub' : U ⊆ polyU ts := by
            intro y hy
            have hy' := hsub hy
            simp only [polyU, List.mem_cons, Set.mem_iUnion, exists_prop] at hy' ⊢
            rcases hy' with ⟨w, rfl | hw, hyw⟩
            · exact absurd hyw (Set.disjoint_left.mp hdisj hy)
            · exact ⟨w, hw, hyw⟩
          obtain ⟨u, hu, hhit'⟩ := ih U hUo hUne hsub'
          exact ⟨u, by simp [hu], hhit'⟩
    let U := interior (tetSet a.1) ∩ interior (tetSet b.1)
    have hUo : IsOpen U := isOpen_interior.inter isOpen_interior
    have hUne : U.Nonempty := ⟨x, hxa, hxb⟩
    have hU1 : U ⊆ polyU P1 := fun y hy => by rw [← hUP1]; exact Set.mem_biUnion ha (interior_subset hy.1)
    obtain ⟨p1, hp1, y, hyU, hyp1⟩ := hhit P1 U hUo hUne hU1
    let V := U ∩ interior (tetSet p1.1)
    have hVo : IsOpen V := hUo.inter isOpen_interior
    have hVne : V.Nonempty := ⟨y, hyU, hyp1⟩
    have hV2 : V ⊆ polyU P2 := fun z hz => by rw [← hUP2]; exact Set.mem_biUnion hb (interior_subset hz.1.2)
    obtain ⟨p2, hp2, z, hzV, hzp2⟩ := hhit P2 V hVo hVne hV2
    exact Set.disjoint_left.mp (hP p1 hp1 p2 hp2) hzV.2 hzp2
  · refine List.pairwise_append.mpr ⟨himg1, himg2, fun a ha b hb => ?_⟩
    unfold dj; rw [Set.disjoint_left]; intro x hxa hxb
    have hhit : ∀ (L : List AlgTetR) (U : Set R3), IsOpen U → U.Nonempty → U ⊆ polyU L →
        ∃ t ∈ L, (U ∩ interior (tetSet t.1)).Nonempty := by
      intro L
      induction L with
      | nil => intro U _ ⟨y, hy⟩ hsub; have := hsub hy; simp [polyU] at this
      | cons t ts ih =>
        intro U hUo hUne hsub
        by_cases hne : (U ∩ interior (tetSet t.1)).Nonempty
        · exact ⟨t, by simp, hne⟩
        · have hdisj : Disjoint U (tetSet t.1) := by
            rw [← closure_interior_tetSet t.2.2]
            exact Disjoint.closure_right (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)) hUo
          have hsub' : U ⊆ polyU ts := by
            intro y hy
            have hy' := hsub hy
            simp only [polyU, List.mem_cons, Set.mem_iUnion, exists_prop] at hy' ⊢
            rcases hy' with ⟨w, rfl | hw, hyw⟩
            · exact absurd hyw (Set.disjoint_left.mp hdisj hy)
            · exact ⟨w, hw, hyw⟩
          obtain ⟨u, hu, hhit'⟩ := ih U hUo hUne hsub'
          exact ⟨u, by simp [hu], hhit'⟩
    let U := interior (img a) ∩ interior (img b)
    have hUo : IsOpen U := isOpen_interior.inter isOpen_interior
    have hUne : U.Nonempty := ⟨x, hxa, hxb⟩
    have hU1 : U ⊆ polyU Q1 := fun y hy => by rw [← hUQ1]; exact Set.mem_biUnion ha (interior_subset hy.1)
    obtain ⟨q1, hq1, y, hyU, hyq1⟩ := hhit Q1 U hUo hUne hU1
    let V := U ∩ interior (tetSet q1.1)
    have hVo : IsOpen V := hUo.inter isOpen_interior
    have hVne : V.Nonempty := ⟨y, hyU, hyq1⟩
    have hV2 : V ⊆ polyU Q2 := fun z hz => by rw [← hUQ2]; exact Set.mem_biUnion hb (interior_subset hz.1.2)
    obtain ⟨q2, hq2, z, hzV, hzq2⟩ := hhit Q2 V hVo hVne hV2
    exact Set.disjoint_left.mp (hQ q1 hq1 q2 hq2) hzV.2 hzq2
  · rw [polyU_append, ← hUP1, ← hUP2]; ext x; simp only [List.mem_append, Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, h1 | h2, hx⟩; exact Or.inl ⟨p, h1, hx⟩; exact Or.inr ⟨p, h2, hx⟩
    · rintro (⟨p, h1, hx⟩ | ⟨p, h2, hx⟩); exact ⟨p, Or.inl h1, hx⟩; exact ⟨p, Or.inr h2, hx⟩
  · rw [polyU_append, ← hUQ1, ← hUQ2]; ext x; simp only [List.mem_append, Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, h1 | h2, hx⟩; exact Or.inl ⟨p, h1, hx⟩; exact Or.inr ⟨p, h2, hx⟩
    · rintro (⟨p, h1, hx⟩ | ⟨p, h2, hx⟩); exact ⟨p, Or.inl h1, hx⟩; exact ⟨p, Or.inr h2, hx⟩

lemma scissorsEq_iso {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3} (hiso : IsAlgIso R b)
    {P : List AlgTetR} (hP : pw P) :
    ScissorsEq P (P.map (algIsoAct R b hiso)) := by
  let ps : List P3 := P.map fun t => (t.1, R, b)
  refine ⟨ps, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp only [ps, List.mem_map] at hp; obtain ⟨t, _, rfl⟩ := hp; exact ⟨t.2, hiso⟩
  · exact List.pairwise_map.mpr hP
  · exact List.pairwise_map.mpr (hP.imp fun h => iso_preserves_dj hiso.1 b h)
  · ext x; simp [ps, polyU]
  · ext x; simp only [ps, img, polyU, List.mem_map, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
      exact ⟨algIsoAct R b hiso t, ⟨t, ht, rfl⟩, by
        change x ∈ tetSet (applyIsoTet R b t.1); rwa [← iso_image_tetSet hiso.1 b t.1]⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
      exact ⟨(t.1, R, b), ⟨t, ht, rfl⟩, by rwa [iso_image_tetSet hiso.1 b t.1]⟩

def scaleTet (c : ℝ) (t : RTet) : RTet := fun i j => c * t i j

lemma tetDet_scaleTet (c : ℝ) (t : RTet) : tetDet (scaleTet c t) = c ^ 3 * tetDet t := by
  unfold tetDet scaleTet; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply]; ring

def scaleAlgTet (c : AlgReal) (hc : (c : ℝ) ≠ 0) (t : AlgTetR) : AlgTetR :=
  ⟨scaleTet (c : ℝ) t.1, fun i j => AlgReal.mul_mem c.2 (t.2.1 i j),
   by rw [tetDet_scaleTet]; exact mul_ne_zero (pow_ne_zero 3 hc) t.2.2⟩

def scalePoly (c : AlgReal) (hc : (c : ℝ) ≠ 0) (P : List AlgTetR) : List AlgTetR :=
  P.map (scaleAlgTet c hc)

noncomputable def scaleAffEquiv (c : ℝ) (hc : c ≠ 0) : R3 ≃ᵃ[ℝ] R3 :=
  ({ toFun := fun x j => c * x j
     invFun := fun x j => c⁻¹ * x j
     map_add' := fun x y => by ext j; simp [mul_add]
     map_smul' := fun r x => by ext j; simp; ring
     left_inv := fun x => by ext j; simp [inv_mul_cancel_left₀ hc]
     right_inv := fun x => by ext j; simp [mul_inv_cancel_left₀ hc] } : R3 ≃ₗ[ℝ] R3).toAffineEquiv

lemma scaleAffEquiv_apply (c : ℝ) (hc : c ≠ 0) (x : R3) :
    scaleAffEquiv c hc x = fun j => c * x j := rfl

lemma scaleTet_tetSet (c : ℝ) (hc : c ≠ 0) (t : RTet) :
    tetSet (scaleTet c t) = scaleAffEquiv c hc '' tetSet t :=
  (image_tetSet_affEquiv (scaleAffEquiv c hc) t).symm

lemma pw_scalePoly (c : AlgReal) (hc : (c : ℝ) ≠ 0) {P : List AlgTetR} (hP : pw P) :
    pw (scalePoly c hc P) := by
  rw [pw, scalePoly, List.pairwise_map]
  exact hP.imp fun h => by
    change dj (tetSet (scaleTet c _)) (tetSet (scaleTet c _))
    rw [scaleTet_tetSet c hc, scaleTet_tetSet c hc]
    exact affEquiv_preserves_dj (scaleAffEquiv c hc) h

lemma scissorsEq_scale (c : AlgReal) (hc : (c : ℝ) ≠ 0) {P Q : List AlgTetR}
    (h : ScissorsEq P Q) : ScissorsEq (scalePoly c hc P) (scalePoly c hc Q) := by
  rcases h with ⟨ps, hok, hdom, himg, hUP, hUQ⟩
  let scP : P3 → P3 := fun p => (scaleTet c p.1, p.2.1, fun i => (c : ℝ) * p.2.2 i)
  have hsc_img : ∀ p : P3, img (scP p) = scaleAffEquiv c hc '' img p := by
    intro p; simp only [img, scP, scaleTet_tetSet c hc, ← Set.image_comp]
    congr 1; ext x i
    simp only [Function.comp_apply, applyIso, scaleAffEquiv_apply]
    rw [mul_add, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨ps.map scP, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨⟨halg, hdet⟩, hiso⟩ := hok p hp
    refine ⟨⟨fun i j => AlgReal.mul_mem c.2 (halg i j), ?_⟩, hiso.1, hiso.2.1,
            fun i => AlgReal.mul_mem c.2 (hiso.2.2 i)⟩
    rw [tetDet_scaleTet]; exact mul_ne_zero (pow_ne_zero 3 hc) hdet
  · rw [List.pairwise_map]
    exact hdom.imp fun h => by
      change dj (tetSet (scaleTet c _)) (tetSet (scaleTet c _))
      rw [scaleTet_tetSet c hc, scaleTet_tetSet c hc]
      exact affEquiv_preserves_dj (scaleAffEquiv c hc) h
  · rw [List.pairwise_map]
    exact himg.imp fun h => by rw [hsc_img, hsc_img]; exact affEquiv_preserves_dj (scaleAffEquiv c hc) h
  · have h1 : (⋃ q ∈ ps.map scP, tetSet q.1) = scaleAffEquiv c hc '' (⋃ p ∈ ps, tetSet p.1) := by
      ext y; simp only [List.mem_map, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩
        rw [show (scP p).1 = scaleTet c p.1 from rfl, scaleTet_tetSet c hc] at hy
        obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, ⟨p, hp, hx⟩, rfl⟩
      · rintro ⟨x, ⟨p, hp, hx⟩, rfl⟩
        exact ⟨scP p, ⟨p, hp, rfl⟩, by rw [show (scP p).1 = scaleTet c p.1 from rfl, scaleTet_tetSet c hc]; exact ⟨x, hx, rfl⟩⟩
    have h2 : polyU (scalePoly c hc P) = scaleAffEquiv c hc '' polyU P := by
      ext y; simp only [polyU, scalePoly, List.mem_map, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
        change y ∈ tetSet (scaleTet c t.1) at hy; rw [scaleTet_tetSet c hc] at hy
        obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
      · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
        exact ⟨scaleAlgTet c hc t, ⟨t, ht, rfl⟩, by change _ ∈ tetSet (scaleTet c t.1); rw [scaleTet_tetSet c hc]; exact ⟨x, hx, rfl⟩⟩
    rw [h1, h2, hUP]
  · have h1 : (⋃ q ∈ ps.map scP, img q) = scaleAffEquiv c hc '' (⋃ p ∈ ps, img p) := by
      ext y; simp only [List.mem_map, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩; rw [hsc_img] at hy
        obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, ⟨p, hp, hx⟩, rfl⟩
      · rintro ⟨x, ⟨p, hp, hx⟩, rfl⟩
        exact ⟨scP p, ⟨p, hp, rfl⟩, by rw [hsc_img]; exact ⟨x, hx, rfl⟩⟩
    have h2 : polyU (scalePoly c hc Q) = scaleAffEquiv c hc '' polyU Q := by
      ext y; simp only [polyU, scalePoly, List.mem_map, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
        change y ∈ tetSet (scaleTet c t.1) at hy; rw [scaleTet_tetSet c hc] at hy
        obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
      · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
        exact ⟨scaleAlgTet c hc t, ⟨t, ht, rfl⟩, by change _ ∈ tetSet (scaleTet c t.1); rw [scaleTet_tetSet c hc]; exact ⟨x, hx, rfl⟩⟩
    rw [h1, h2, hUQ]

/-! #### Volume invariance of ScissorsEq via Lebesgue measure -/

noncomputable def polyDetVol (P : List AlgTetR) : ℝ :=
  (P.map fun t => |tetDet t.1|).sum

lemma volume_stdSet_eq_open :
    MeasureTheory.volume stdSet = MeasureTheory.volume stdOpen := by
  have hsub : stdSet \ stdOpen ⊆
      ({ x : R3 | x 2 = 0 } ∪ { x : R3 | x 2 = x 1 } ∪
       { x : R3 | x 1 = x 0 } ∪ { x : R3 | x 0 = 1 }) := by
    intro x ⟨h1, h2⟩
    simp only [stdSet, stdOpen, Set.mem_ofPred_eq] at h1 h2
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hall; push Not at hall
    exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm hall.1.1.1), lt_of_le_of_ne h1.2.1 hall.1.1.2,
              lt_of_le_of_ne h1.2.2.1 hall.1.2, lt_of_le_of_ne h1.2.2.2 hall.2⟩
  have hzero_lin : ∀ (f : R3 →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 →
      MeasureTheory.volume { x : R3 | f x = c } = 0 := by
    intro f c hf
    by_cases hne : ({ x : R3 | f x = c } : Set R3).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hset : { x : R3 | f x = c } = (fun y => y + -x0) ⁻¹' (LinearMap.ker f : Set R3) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
        rw [map_add, map_neg, hx0]; constructor <;> intro h <;> linarith
      rw [hset, MeasureTheory.measure_preimage_add_right]
      have hne_top : LinearMap.ker f ≠ ⊤ := by
        intro htop; apply hf; exact LinearMap.ext fun x => LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
      exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker f) hne_top
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, MeasureTheory.measure_empty]
  let f0 : R3 →ₗ[ℝ] ℝ := { toFun := fun y => y 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let f1 : R3 →ₗ[ℝ] ℝ := { toFun := fun y => y 2 - y 1, map_add' := fun a b => by simp; ring, map_smul' := fun r a => by simp; ring }
  let f2 : R3 →ₗ[ℝ] ℝ := { toFun := fun y => y 1 - y 0, map_add' := fun a b => by simp; ring, map_smul' := fun r a => by simp; ring }
  let f3 : R3 →ₗ[ℝ] ℝ := { toFun := fun y => y 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hz0 : MeasureTheory.volume { x : R3 | x 2 = 0 } = 0 :=
    hzero_lin f0 0 (fun h => by have := LinearMap.congr_fun h ![0,0,1]; simp [f0] at this)
  have hz1 : MeasureTheory.volume { x : R3 | x 2 = x 1 } = 0 := by
    have heq : { x : R3 | x 2 = x 1 } = { x : R3 | f1 x = 0 } := by ext x; simp [f1, sub_eq_zero]
    rw [heq]; exact hzero_lin f1 0 (fun h => by have := LinearMap.congr_fun h ![0,0,1]; simp [f1] at this)
  have hz2 : MeasureTheory.volume { x : R3 | x 1 = x 0 } = 0 := by
    have heq : { x : R3 | x 1 = x 0 } = { x : R3 | f2 x = 0 } := by ext x; simp [f2, sub_eq_zero]
    rw [heq]; exact hzero_lin f2 0 (fun h => by have := LinearMap.congr_fun h ![0,1,0]; simp [f2] at this)
  have hz3 : MeasureTheory.volume { x : R3 | x 0 = 1 } = 0 :=
    hzero_lin f3 1 (fun h => by have := LinearMap.congr_fun h ![1,0,0]; simp [f3] at this)
  have hdiff0 : MeasureTheory.volume (stdSet \ stdOpen) = 0 := by
    refine MeasureTheory.measure_mono_null hsub ?_
    exact MeasureTheory.measure_union_null (MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null hz0 hz1) hz2) hz3
  have hsub' : stdOpen ⊆ stdSet := fun x ⟨a,b,c,d⟩ => ⟨a.le,b.le,c.le,d.le⟩
  have hun : stdOpen ∪ (stdSet \ stdOpen) = stdSet := Set.union_sdiff_cancel hsub'
  refine le_antisymm ?_ (MeasureTheory.measure_mono hsub')
  calc MeasureTheory.volume stdSet
      = MeasureTheory.volume (stdOpen ∪ (stdSet \ stdOpen)) := by rw [hun]
    _ ≤ MeasureTheory.volume stdOpen + MeasureTheory.volume (stdSet \ stdOpen) :=
        MeasureTheory.measure_union_le _ _
    _ = MeasureTheory.volume stdOpen := by rw [hdiff0, add_zero]

lemma stdSet_sub_unitCube : stdSet ⊆ Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 := by
  intro x hx i _
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact ⟨le_trans hx.1 (le_trans hx.2.1 hx.2.2.1), hx.2.2.2⟩
  · exact ⟨le_trans hx.1 hx.2.1, le_trans hx.2.2.1 hx.2.2.2⟩
  · exact ⟨hx.1, le_trans hx.2.1 (le_trans hx.2.2.1 hx.2.2.2)⟩
  · omega

lemma volume_stdSet_pos_and_ne_top :
    MeasureTheory.volume stdSet ≠ 0 ∧ MeasureTheory.volume stdSet ≠ ⊤ := by
  constructor
  · rw [volume_stdSet_eq_open]
    have hopen : IsOpen stdOpen :=
      (isOpen_lt continuous_const (continuous_apply 2)).inter
        ((isOpen_lt (continuous_apply 2) (continuous_apply 1)).inter
          ((isOpen_lt (continuous_apply 1) (continuous_apply 0)).inter
            (isOpen_lt (continuous_apply 0) continuous_const)))
    have hne : stdOpen.Nonempty := ⟨![3/4, 2/4, 1/4], by simp [stdOpen]; norm_num⟩
    exact (hopen.measure_pos MeasureTheory.volume hne).ne'
  · refine ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono stdSet_sub_unitCube) ?_)
    rw [MeasureTheory.volume_pi_pi]; simp

lemma volume_tetSet {t : RTet} (ht : tetDet t ≠ 0) :
    MeasureTheory.volume (tetSet t) = ENNReal.ofReal |tetDet t| * MeasureTheory.volume stdSet := by
  rw [← tetAffEquiv_image_stdSet t ht]
  let M := tetStepMat t
  let f : R3 →ₗ[ℝ] R3 := Matrix.toLin' M
  have himg : tetAffEquiv t ht '' stdSet = (· + t 0) '' (f '' stdSet) := by
    ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨f y, ⟨y, hy, rfl⟩, by rw [tetAffEquiv_apply]; simp [f, M, Matrix.toLin'_apply]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by rw [tetAffEquiv_apply]; simp [f, M, Matrix.toLin'_apply]⟩
  have h1 : MeasureTheory.volume ((· + t 0) '' (f '' stdSet)) = MeasureTheory.volume (f '' stdSet) := by
    have hpre : (· + t 0) '' (f '' stdSet) = (· + -t 0) ⁻¹' (f '' stdSet) := by
      ext x; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hxy⟩ => by rw [← hxy]; simpa using hy, fun hx => ⟨x + -t 0, hx, by simp⟩⟩
    rw [hpre, MeasureTheory.measure_preimage_add_right]
  rw [himg, h1, MeasureTheory.Measure.addHaar_image_linearMap]
  simp only [f, M, LinearMap.det_toLin', det_tetStepMat]

lemma volume_tetSet_eq_interior {t : RTet} (ht : tetDet t ≠ 0) :
    MeasureTheory.volume (tetSet t) = MeasureTheory.volume (interior (tetSet t)) := by
  let M := tetStepMat t
  let f : R3 →ₗ[ℝ] R3 := Matrix.toLin' M
  have himg : ∀ S : Set R3, tetAffEquiv t ht '' S = (· + t 0) '' (f '' S) := by
    intro S; ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨f y, ⟨y, hy, rfl⟩, by rw [tetAffEquiv_apply]; simp [f, M, Matrix.toLin'_apply]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by rw [tetAffEquiv_apply]; simp [f, M, Matrix.toLin'_apply]⟩
  have htr : ∀ S : Set R3, MeasureTheory.volume ((· + t 0) '' S) = MeasureTheory.volume S := by
    intro S
    have hpre : (· + t 0) '' S = (· + -t 0) ⁻¹' S := by
      ext x; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hxy⟩ => by rw [← hxy]; simpa using hy, fun hx => ⟨x + -t 0, hx, by simp⟩⟩
    rw [hpre, MeasureTheory.measure_preimage_add_right]
  calc MeasureTheory.volume (tetSet t)
      = MeasureTheory.volume (tetAffEquiv t ht '' stdSet) := by rw [tetAffEquiv_image_stdSet t ht]
    _ = MeasureTheory.volume (tetAffEquiv t ht '' stdOpen) := by
        rw [himg stdSet, himg stdOpen, htr, htr, MeasureTheory.Measure.addHaar_image_linearMap,
            MeasureTheory.Measure.addHaar_image_linearMap, volume_stdSet_eq_open]
    _ = MeasureTheory.volume (interior (tetSet t)) := by rw [tetAffEquiv_image_stdOpen t ht]

lemma volume_polyU_of_pw {L : List AlgTetR} (hL : pw L) :
    MeasureTheory.volume (polyU L) = ENNReal.ofReal (polyDetVol L) * MeasureTheory.volume stdSet := by
  induction L with
  | nil => simp [polyU, polyDetVol]
  | cons t ts ih =>
    have hc := List.pairwise_cons.mp hL
    have heq : polyU (t :: ts) = tetSet t.1 ∪ polyU ts := by ext x; simp [polyU]
    have hdiff_null : ∀ u : AlgTetR, MeasureTheory.volume (tetSet u.1 \ interior (tetSet u.1)) = 0 := by
      intro u
      have hlt : MeasureTheory.volume (interior (tetSet u.1)) ≠ ⊤ := by
        rw [← volume_tetSet_eq_interior u.2.2, volume_tetSet u.2.2]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_stdSet_pos_and_ne_top.2
      have hadd := MeasureTheory.measure_sdiff (interior_subset (s := tetSet u.1))
        isOpen_interior.nullMeasurableSet hlt
      rw [hadd, volume_tetSet_eq_interior u.2.2, tsub_self]
    have hinter0 : MeasureTheory.volume (tetSet t.1 ∩ polyU ts) = 0 := by
      have hsub : tetSet t.1 ∩ polyU ts ⊆
          (tetSet t.1 \ interior (tetSet t.1)) ∪
          (⋃ u ∈ ts, tetSet u.1 \ interior (tetSet u.1)) := by
        intro x ⟨hxt, hxts⟩
        by_cases h1 : x ∈ interior (tetSet t.1)
        · simp only [polyU, Set.mem_iUnion, exists_prop] at hxts
          obtain ⟨u, hu, hxu⟩ := hxts
          exact absurd hxu (Set.disjoint_left.mp (disjoint_tetSet_of_dj u.2.2 (hc.1 u hu)) h1)
        · exact Or.inl ⟨hxt, h1⟩
      refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null (hdiff_null t) ?_)
      have hunion_null : ∀ L : List AlgTetR, MeasureTheory.volume (⋃ u ∈ L, tetSet u.1 \ interior (tetSet u.1)) = 0 := by
        intro L; induction L with
        | nil => simp
        | cons a as iha =>
          have heqU : (⋃ u ∈ a :: as, tetSet u.1 \ interior (tetSet u.1)) =
              (tetSet a.1 \ interior (tetSet a.1)) ∪ (⋃ u ∈ as, tetSet u.1 \ interior (tetSet u.1)) := by
            ext x; simp
          rw [heqU]; exact MeasureTheory.measure_union_null (hdiff_null a) iha
      exact hunion_null ts
    have hmeas : MeasureTheory.volume (tetSet t.1 ∪ polyU ts) =
        MeasureTheory.volume (tetSet t.1) + MeasureTheory.volume (polyU ts) := by
      have h1 := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume)
        (s := tetSet t.1) (isClosed_polyU ts).measurableSet
      rw [hinter0, add_zero] at h1; exact h1
    rw [heq, hmeas, volume_tetSet t.2.2, ih hc.2, ← add_mul]
    have hnn1 : 0 ≤ |tetDet t.1| := abs_nonneg _
    have hnn2 : 0 ≤ polyDetVol ts := by
      unfold polyDetVol; exact List.sum_nonneg (by intro x hx; simp at hx; obtain ⟨u, _, rfl⟩ := hx; exact abs_nonneg _)
    rw [← ENNReal.ofReal_add hnn1 hnn2]; simp [polyDetVol]

lemma scissorsEq_vol {P Q : List AlgTetR} (hP : pw P) (hQ : pw Q) (h : ScissorsEq P Q) :
    polyDetVol P = polyDetVol Q := by
  rcases h with ⟨ps, hok, hdom, himg, hUP, hUQ⟩
  let domL : List AlgTetR := ps.attach.map fun p => ⟨p.1.1, (hok p.1 p.2).1⟩
  let imgL : List AlgTetR := ps.attach.map fun p => algIsoAct p.1.2.1 p.1.2.2 (hok p.1 p.2).2 ⟨p.1.1, (hok p.1 p.2).1⟩
  have hdomL_pw : pw domL := List.pairwise_map.mpr (pairwise_attach hdom)
  have himgL_pw : pw imgL := List.pairwise_map.mpr ((pairwise_attach himg).imp fun {a b} hab => by
      change dj (tetSet (applyIsoTet a.1.2.1 a.1.2.2 a.1.1)) (tetSet (applyIsoTet b.1.2.1 b.1.2.2 b.1.1))
      rw [← iso_image_tetSet (hok a.1 a.2).2.1, ← iso_image_tetSet (hok b.1 b.2).2.1]; exact hab)
  have hdomL_U : polyU domL = polyU P := by
    rw [← hUP]; ext x
    simp only [polyU, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, hx⟩
      rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
      exact ⟨p.1, p.2, hx⟩
    · rintro ⟨p, hp, hx⟩
      exact ⟨⟨p.1, (hok p hp).1⟩, List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, hx⟩
  have himgL_U : polyU imgL = polyU Q := by
    rw [← hUQ]; ext x
    simp only [polyU, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, hxt⟩
      rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
      change x ∈ tetSet (applyIsoTet p.1.2.1 p.1.2.2 p.1.1) at hxt
      exact ⟨p.1, p.2, by rw [img, iso_image_tetSet (hok p.1 p.2).2.1]; exact hxt⟩
    · rintro ⟨p, hp, hxp⟩
      refine ⟨algIsoAct p.2.1 p.2.2 (hok p hp).2 ⟨p.1, (hok p hp).1⟩,
        List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      change x ∈ tetSet (applyIsoTet p.2.1 p.2.2 p.1)
      rwa [← iso_image_tetSet (hok p hp).2.1]
  have hvol_eq : polyDetVol domL = polyDetVol imgL := by
    have h1 : polyDetVol domL = (ps.attach.map fun p => |tetDet p.1.1|).sum := by
      change ((ps.attach.map fun p => (⟨p.1.1, (hok p.1 p.2).1⟩ : AlgTetR)).map fun t => |tetDet t.1|).sum = _
      rw [List.map_map]; rfl
    have h2 : polyDetVol imgL = (ps.attach.map fun p => |tetDet (applyIsoTet p.1.2.1 p.1.2.2 p.1.1)|).sum := by
      change ((ps.attach.map fun p => algIsoAct p.1.2.1 p.1.2.2 (hok p.1 p.2).2 ⟨p.1.1, (hok p.1 p.2).1⟩).map fun t => |tetDet t.1|).sum = _
      rw [List.map_map]; rfl
    rw [h1, h2]; congr 1
    exact List.map_congr_left fun p _ => (det_applyIsoTet (hok p.1 p.2).2.1 p.1.2.2 p.1.1).symm
  have hP_eq : MeasureTheory.volume (polyU P) = MeasureTheory.volume (polyU domL) := by rw [hdomL_U]
  have hQ_eq : MeasureTheory.volume (polyU Q) = MeasureTheory.volume (polyU imgL) := by rw [himgL_U]
  rw [volume_polyU_of_pw hP, volume_polyU_of_pw hdomL_pw] at hP_eq
  rw [volume_polyU_of_pw hQ, volume_polyU_of_pw himgL_pw] at hQ_eq
  obtain ⟨hpos, htop⟩ := volume_stdSet_pos_and_ne_top
  have hnn : ∀ L : List AlgTetR, 0 ≤ polyDetVol L := fun L =>
    List.sum_nonneg (by intro x hx; simp at hx; obtain ⟨u, _, rfl⟩ := hx; exact abs_nonneg _)
  have hP1 : polyDetVol P = polyDetVol domL := by
    have := (ENNReal.mul_left_inj hpos htop).mp hP_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (hnn P) (hnn domL)).mp this
  have hQ1 : polyDetVol Q = polyDetVol imgL := by
    have := (ENNReal.mul_left_inj hpos htop).mp hQ_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (hnn Q) (hnn imgL)).mp this
  rw [hP1, hQ1, hvol_eq]

/-! ### Section 4: Canonical Boxes, Rectangle Scaling, and Oblique Prism -> Box -/

lemma pw_map_iso {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3} (hiso : IsAlgIso R b)
    {L : List AlgTetR} (hL : pw L) : pw (L.map (algIsoAct R b hiso)) := by
  rw [pw, List.pairwise_map]
  exact hL.imp fun {a b'} hab => by
    change dj (tetSet (applyIsoTet R b a.1)) (tetSet (applyIsoTet R b b'.1))
    rw [← iso_image_tetSet hiso.1 b a.1, ← iso_image_tetSet hiso.1 b b'.1]
    exact iso_preserves_dj hiso.1 b hab

lemma polyU_map_iso {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3} (hiso : IsAlgIso R b) (L : List AlgTetR) :
    polyU (L.map (algIsoAct R b hiso)) = applyIso R b '' polyU L := by
  ext y; simp only [polyU, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨t, ht, hyt⟩
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    change y ∈ tetSet (applyIsoTet R b s.1) at hyt
    rw [← iso_image_tetSet hiso.1 b s.1] at hyt
    obtain ⟨x, hx, rfl⟩ := hyt; exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
  · rintro ⟨x, ⟨s, hs, hxs⟩, rfl⟩
    refine ⟨algIsoAct R b hiso s, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    change _ ∈ tetSet (applyIsoTet R b s.1)
    rw [← iso_image_tetSet hiso.1 b s.1]; exact ⟨x, hxs, rfl⟩

/-- Super-lemma: if `polyU A ⊆ polyU B` and `polyDetVol A = polyDetVol B`, then `polyU A = polyU B`! -/
lemma polyU_eq_of_subset_of_vol_eq {A B : List AlgTetR} (hA : pw A) (hB : pw B)
    (hsub : polyU A ⊆ polyU B) (hvol : polyDetVol A = polyDetVol B) :
    polyU A = polyU B := by
  apply Set.Subset.antisymm hsub
  intro x hx
  by_contra hnot
  simp only [polyU, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨b, hb, hxb⟩ := hx
  have hclA : IsClosed (polyU A) := isClosed_polyU A
  -- Since x ∈ tetSet b.1 = closure (interior (tetSet b.1)) and x ∈ (polyU A)ᶜ (open),
  -- interior (tetSet b.1) ∩ (polyU A)ᶜ is nonempty open!
  have hopen : IsOpen (interior (tetSet b.1) ∩ (polyU A)ᶜ) := isOpen_interior.inter hclA.isOpen_compl
  have hne : (interior (tetSet b.1) ∩ (polyU A)ᶜ).Nonempty := by
    rw [← closure_interior_tetSet b.2.2] at hxb
    have := mem_closure_iff.mp hxb (polyU A)ᶜ hclA.isOpen_compl hnot
    simpa [Set.inter_comm] using this
  have hpos : 0 < MeasureTheory.volume (interior (tetSet b.1) ∩ (polyU A)ᶜ) :=
    hopen.measure_pos MeasureTheory.volume hne
  have hsub_diff : interior (tetSet b.1) ∩ (polyU A)ᶜ ⊆ polyU B \ polyU A := fun y hy =>
    ⟨Set.mem_biUnion hb (interior_subset hy.1), hy.2⟩
  have hdiff_pos : 0 < MeasureTheory.volume (polyU B \ polyU A) :=
    lt_of_lt_of_le hpos (MeasureTheory.measure_mono hsub_diff)
  have hfin : MeasureTheory.volume (polyU A) ≠ ⊤ := by
    rw [volume_polyU_of_pw hA]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_stdSet_pos_and_ne_top.2
  have hdiff_eq := MeasureTheory.measure_sdiff hsub (isClosed_polyU A).nullMeasurableSet hfin
  rw [volume_polyU_of_pw hB, volume_polyU_of_pw hA, hvol, tsub_self] at hdiff_eq
  exact absurd hdiff_eq (ne_of_gt hdiff_pos)

lemma polyDetVol_map_iso {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3} (hiso : IsAlgIso R b) (L : List AlgTetR) :
    polyDetVol (L.map (algIsoAct R b hiso)) = polyDetVol L := by
  unfold polyDetVol; rw [List.map_map]; congr 1
  refine List.map_congr_left fun t _ => ?_
  exact det_applyIsoTet hiso.1 b t.1

lemma polyDetVol_append (L1 L2 : List AlgTetR) :
    polyDetVol (L1 ++ L2) = polyDetVol L1 + polyDetVol L2 := by
  simp [polyDetVol]

/-- Master 1-cut dissection lemma (uses volume equality to eliminate surjectivity & boundary checks!). -/
lemma scissorsEq_of_cut {P Q : List AlgTetR} (hP : pw P) (hQ : pw Q) (L : AlgAffFun)
    {R1 R2 : Matrix (Fin 3) (Fin 3) ℝ} {b1 b2 : R3}
    (h1 : IsAlgIso R1 b1) (h2 : IsAlgIso R2 b2)
    (hvol : polyDetVol P = polyDetVol Q)
    (hdj : dj (applyIso R1 b1 '' (polyU P ∩ { x | 0 ≤ L.eval x }))
              (applyIso R2 b2 '' (polyU P ∩ { x | L.eval x ≤ 0 })))
    (hsub1 : applyIso R1 b1 '' (polyU P ∩ { x | 0 ≤ L.eval x }) ⊆ polyU Q)
    (hsub2 : applyIso R2 b2 '' (polyU P ∩ { x | L.eval x ≤ 0 }) ⊆ polyU Q) :
    ScissorsEq P Q := by
  obtain ⟨Lpos, Lneg, hpw, hUP, hp, hn⟩ := sliceList L P hP
  have hsp := List.pairwise_append.mp hpw
  have hpos_sub : polyU Lpos ⊆ polyU P ∩ { x | 0 ≤ L.eval x } := by
    intro x hx; simp only [polyU, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨by rw [← hUP]; exact Set.mem_biUnion (List.mem_append_left _ hs) hxs, hp s hs x hxs⟩
  have hneg_sub : polyU Lneg ⊆ polyU P ∩ { x | L.eval x ≤ 0 } := by
    intro x hx; simp only [polyU, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨by rw [← hUP]; exact Set.mem_biUnion (List.mem_append_right _ hs) hxs, hn s hs x hxs⟩
  have hdj_img : ∀ a ∈ Lpos.map (algIsoAct R1 b1 h1), ∀ b ∈ Lneg.map (algIsoAct R2 b2 h2),
      dj (tetSet a.1) (tetSet b.1) := by
    intro a ha b hb
    have ha_sub : tetSet a.1 ⊆ applyIso R1 b1 '' (polyU P ∩ { x | 0 ≤ L.eval x }) := by
      have hsub1 : tetSet a.1 ⊆ polyU (Lpos.map (algIsoAct R1 b1 h1)) :=
        Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) ha
      rw [polyU_map_iso] at hsub1
      exact hsub1.trans (Set.image_mono hpos_sub)
    have hb_sub : tetSet b.1 ⊆ applyIso R2 b2 '' (polyU P ∩ { x | L.eval x ≤ 0 }) := by
      have hsub2 : tetSet b.1 ⊆ polyU (Lneg.map (algIsoAct R2 b2 h2)) :=
        Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hb
      rw [polyU_map_iso] at hsub2
      exact hsub2.trans (Set.image_mono hneg_sub)
    exact dj_subset ha_sub hb_sub hdj
  let M := Lpos.map (algIsoAct R1 b1 h1) ++ Lneg.map (algIsoAct R2 b2 h2)
  have hstep1 : ScissorsEq P (Lpos ++ Lneg) := scissorsEq_of_union_eq hP hUP.symm
  have hstep2 : ScissorsEq (Lpos ++ Lneg) M :=
    scissorsEq_append (scissorsEq_iso h1 hsp.1) (scissorsEq_iso h2 hsp.2.1) hsp.2.2 hdj_img
  have hpwM : pw M := pw_append (pw_map_iso h1 hsp.1) (pw_map_iso h2 hsp.2.1) hdj_img
  have hvolM : polyDetVol M = polyDetVol Q := by
    have hvol1 := scissorsEq_vol hP hpw hstep1
    have hvol2 : polyDetVol M = polyDetVol (Lpos ++ Lneg) := by
      simp only [M, polyDetVol_append, polyDetVol_map_iso]
    linarith
  have hsubM : polyU M ⊆ polyU Q := by
    rw [polyU_append, polyU_map_iso, polyU_map_iso]
    exact Set.union_subset ((Set.image_mono hpos_sub).trans hsub1) ((Set.image_mono hneg_sub).trans hsub2)
  exact scissorsEq_trans hstep1 (scissorsEq_trans hstep2
    (scissorsEq_of_union_eq hpwM (polyU_eq_of_subset_of_vol_eq hpwM hQ hsubM hvolM)))

/-! #### Rectangular boxes `rectBox a b c` and canonical boxes `canonBox V` -/

def boxSet (a b c : ℝ) : Set R3 :=
  { x | 0 ≤ x 0 ∧ x 0 ≤ a ∧ 0 ≤ x 1 ∧ x 1 ≤ b ∧ 0 ≤ x 2 ∧ x 2 ≤ c }

def unitBoxTet (k : Fin 6) : RTet :=
  match k with
  | 0 => ![![0,0,0], ![1,0,0], ![1,1,0], ![1,1,1]]
  | 1 => ![![0,0,0], ![1,0,0], ![1,0,1], ![1,1,1]]
  | 2 => ![![0,0,0], ![0,0,1], ![1,0,1], ![1,1,1]]
  | 3 => ![![0,0,0], ![0,1,0], ![1,1,0], ![1,1,1]]
  | 4 => ![![0,0,0], ![0,1,0], ![0,1,1], ![1,1,1]]
  | 5 => ![![0,0,0], ![0,0,1], ![0,1,1], ![1,1,1]]

def diagTet (a b c : ℝ) (t : RTet) : RTet :=
  fun i j => ![a, b, c] j * t i j

noncomputable def diagAffEquiv (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : R3 ≃ᵃ[ℝ] R3 :=
  ({ toFun := fun x j => ![a, b, c] j * x j
     invFun := fun x j => (![a, b, c] j)⁻¹ * x j
     map_add' := fun x y => by ext j; simp [mul_add]
     map_smul' := fun r x => by ext j; simp; ring
     left_inv := fun x => by
       ext j; fin_cases j <;> simp [inv_mul_cancel_left₀, ha, hb, hc]
     right_inv := fun x => by
       ext j; fin_cases j <;> simp [mul_inv_cancel_left₀, ha, hb, hc] } : R3 ≃ₗ[ℝ] R3).toAffineEquiv

lemma diagTet_det (a b c : ℝ) (t : RTet) : tetDet (diagTet a b c t) = a * b * c * tetDet t := by
  unfold tetDet diagTet; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply]; ring

lemma unitBoxTet_det (k : Fin 6) : |tetDet (unitBoxTet k)| = 1 := by
  fin_cases k <;> (unfold tetDet unitBoxTet; rw [Matrix.det_fin_three]; simp [Matrix.of_apply])

lemma unitBoxTet_alg (k : Fin 6) : ∀ i j, unitBoxTet k i j ∈ AlgReal := by
  intro i j; fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [unitBoxTet, AlgReal.zero_mem, AlgReal.one_mem]

def mkUnitBoxTet (k : Fin 6) : AlgTetR :=
  ⟨unitBoxTet k, unitBoxTet_alg k, fun h0 => by
    have := unitBoxTet_det k; rw [h0, abs_zero] at this; norm_num at this⟩

def unitBoxList : List AlgTetR :=
  [mkUnitBoxTet 0, mkUnitBoxTet 1, mkUnitBoxTet 2, mkUnitBoxTet 3, mkUnitBoxTet 4, mkUnitBoxTet 5]

lemma unitBoxTet_set (k : Fin 6) :
    let σ : Equiv.Perm (Fin 3) :=
      match k with
      | 0 => 1
      | 1 => Equiv.swap 1 2
      | 2 => Equiv.swap 0 2 * Equiv.swap 1 2
      | 3 => Equiv.swap 0 1
      | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
      | 5 => Equiv.swap 0 2
    tetSet (unitBoxTet k) = { x | 0 ≤ x (σ 2) ∧ x (σ 2) ≤ x (σ 1) ∧ x (σ 1) ≤ x (σ 0) ∧ x (σ 0) ≤ 1 } ∧
    interior (tetSet (unitBoxTet k)) = { x | 0 < x (σ 2) ∧ x (σ 2) < x (σ 1) ∧ x (σ 1) < x (σ 0) ∧ x (σ 0) < 1 } := by
  intro σ
  have hdet : tetDet (unitBoxTet k) ≠ 0 := fun h0 => by
    have := unitBoxTet_det k; rw [h0, abs_zero] at this; norm_num at this
  apply tetSet_and_interior_of_mem hdet
  all_goals
    intro x
    have hinv : (tetAffEquiv (unitBoxTet k) hdet).symm x = fun j => x (σ j) := by
      apply (tetAffEquiv (unitBoxTet k) hdet).injective
      rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
      ext j; fin_cases k <;> fin_cases j <;>
        simp [σ, unitBoxTet, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Equiv.swap_apply_def]
    rw [hinv]; simp [stdSet, stdOpen]

lemma unitBoxList_props :
    pw unitBoxList ∧ polyU unitBoxList = boxSet 1 1 1 ∧ polyDetVol unitBoxList = 6 := by
  have h0 := unitBoxTet_set 0; have h1 := unitBoxTet_set 1; have h2 := unitBoxTet_set 2
  have h3 := unitBoxTet_set 3; have h4 := unitBoxTet_set 4; have h5 := unitBoxTet_set 5
  dsimp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0 h1 h2 h3 h4 h5
  simp only [Fin.isValue, ite_true, ite_false, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide,
    show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_⟩
  · unfold pw unitBoxList
    have hdj_pair : ∀ (i j : Fin 6), i < j → dj (tetSet (mkUnitBoxTet i).1) (tetSet (mkUnitBoxTet j).1) := by
      intro i j hij
      unfold dj; rw [Set.disjoint_left]; intro x ha hb
      change x ∈ interior (tetSet (unitBoxTet i)) at ha
      change x ∈ interior (tetSet (unitBoxTet j)) at hb
      have hi := (unitBoxTet_set i).2; have hj := (unitBoxTet_set j).2
      rw [hi] at ha; rw [hj] at hb
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals
        simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
          Fin.isValue, ite_true, ite_false, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide,
          show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide,
          show (2:Fin 3) ≠ 1 by decide, Set.mem_ofPred_eq] at ha hb
        linarith
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩⟩⟩
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact hdj_pair 0 1 (by decide)
      · exact hdj_pair 0 2 (by decide)
      · exact hdj_pair 0 3 (by decide)
      · exact hdj_pair 0 4 (by decide)
      · exact hdj_pair 0 5 (by decide)
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact hdj_pair 1 2 (by decide)
      · exact hdj_pair 1 3 (by decide)
      · exact hdj_pair 1 4 (by decide)
      · exact hdj_pair 1 5 (by decide)
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact hdj_pair 2 3 (by decide)
      · exact hdj_pair 2 4 (by decide)
      · exact hdj_pair 2 5 (by decide)
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hdj_pair 3 4 (by decide)
      · exact hdj_pair 3 5 (by decide)
    · intro b hb; simp only [List.mem_singleton] at hb; subst hb
      exact hdj_pair 4 5 (by decide)
  · ext x; unfold polyU unitBoxList boxSet
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, rfl | rfl | rfl | rfl | rfl | rfl, hx⟩
      · change x ∈ tetSet (unitBoxTet 0) at hx; rw [h0.1] at hx; exact ⟨by linarith [hx.1,hx.2.1,hx.2.2.1], hx.2.2.2, by linarith [hx.1,hx.2.1], by linarith [hx.2.2.1,hx.2.2.2], hx.1, by linarith [hx.2.1,hx.2.2.1,hx.2.2.2]⟩
      · change x ∈ tetSet (unitBoxTet 1) at hx; rw [h1.1] at hx; exact ⟨by linarith [hx.1,hx.2.1,hx.2.2.1], hx.2.2.2, hx.1, by linarith [hx.2.1,hx.2.2.1,hx.2.2.2], by linarith [hx.1,hx.2.1], by linarith [hx.2.2.1,hx.2.2.2]⟩
      · change x ∈ tetSet (unitBoxTet 2) at hx; rw [h2.1] at hx; exact ⟨by linarith [hx.1,hx.2.1], by linarith [hx.2.2.1,hx.2.2.2], hx.1, by linarith [hx.2.1,hx.2.2.1,hx.2.2.2], by linarith [hx.1,hx.2.1,hx.2.2.1], hx.2.2.2⟩
      · change x ∈ tetSet (unitBoxTet 3) at hx; rw [h3.1] at hx; exact ⟨by linarith [hx.1,hx.2.1], by linarith [hx.2.2.1,hx.2.2.2], by linarith [hx.1,hx.2.1,hx.2.2.1], hx.2.2.2, hx.1, by linarith [hx.2.1,hx.2.2.1,hx.2.2.2]⟩
      · change x ∈ tetSet (unitBoxTet 4) at hx; rw [h4.1] at hx; exact ⟨hx.1, by linarith [hx.2.1,hx.2.2.1,hx.2.2.2], by linarith [hx.1,hx.2.1,hx.2.2.1], hx.2.2.2, by linarith [hx.1,hx.2.1], by linarith [hx.2.2.1,hx.2.2.2]⟩
      · change x ∈ tetSet (unitBoxTet 5) at hx; rw [h5.1] at hx; exact ⟨hx.1, by linarith [hx.2.1,hx.2.2.1,hx.2.2.2], by linarith [hx.1,hx.2.1], by linarith [hx.2.2.1,hx.2.2.2], by linarith [hx.1,hx.2.1,hx.2.2.1], hx.2.2.2⟩
    · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
      rcases le_total (x 2) (x 1) with c1 | c1 <;>
      rcases le_total (x 1) (x 0) with c2 | c2 <;>
      rcases le_total (x 2) (x 0) with c3 | c3
      · exact ⟨mkUnitBoxTet 0, Or.inl rfl, by change x ∈ tetSet (unitBoxTet 0); rw [h0.1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · exact ⟨mkUnitBoxTet 0, Or.inl rfl, by change x ∈ tetSet (unitBoxTet 0); rw [h0.1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · exact ⟨mkUnitBoxTet 3, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by change x ∈ tetSet (unitBoxTet 3); rw [h3.1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · exact ⟨mkUnitBoxTet 4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by change x ∈ tetSet (unitBoxTet 4); rw [h4.1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · exact ⟨mkUnitBoxTet 1, Or.inr (Or.inl rfl), by change x ∈ tetSet (unitBoxTet 1); rw [h1.1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · exact ⟨mkUnitBoxTet 2, Or.inr (Or.inr (Or.inl rfl)), by change x ∈ tetSet (unitBoxTet 2); rw [h2.1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · exact ⟨mkUnitBoxTet 4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by change x ∈ tetSet (unitBoxTet 4); rw [h4.1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · exact ⟨mkUnitBoxTet 5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by change x ∈ tetSet (unitBoxTet 5); rw [h5.1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · change |tetDet (unitBoxTet 0)| + (|tetDet (unitBoxTet 1)| + (|tetDet (unitBoxTet 2)| +
      (|tetDet (unitBoxTet 3)| + (|tetDet (unitBoxTet 4)| + (|tetDet (unitBoxTet 5)| + 0))))) = 6
    simp only [unitBoxTet_det]; norm_num

def rectBox (a b c : AlgReal) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hc : 0 < (c : ℝ)) : List AlgTetR :=
  unitBoxList.map fun t =>
    ⟨diagTet a b c t.1,
     fun i j => by fin_cases j <;> simp [diagTet, AlgReal.mul_mem, a.2, b.2, c.2, t.2.1],
     by rw [diagTet_det]; exact mul_ne_zero (by positivity) t.2.2⟩

lemma rectBox_props (a b c : AlgReal) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hc : 0 < (c : ℝ)) :
    pw (rectBox a b c ha hb hc) ∧
    polyU (rectBox a b c ha hb hc) = boxSet a b c ∧
    polyDetVol (rectBox a b c ha hb hc) = 6 * (a : ℝ) * b * c := by
  let e := diagAffEquiv a b c ha.ne' hb.ne' hc.ne'
  have hdiag : ∀ t : RTet, tetSet (diagTet a b c t) = e '' tetSet t :=
    fun t => (image_tetSet_affEquiv e t).symm
  refine ⟨?_, ?_, ?_⟩
  · change (unitBoxList.map _).Pairwise _
    rw [List.pairwise_map]
    exact unitBoxList_props.1.imp fun h => by
      change dj (tetSet (diagTet a b c _)) (tetSet (diagTet a b c _))
      rw [hdiag, hdiag]; exact affEquiv_preserves_dj e h
  · have hU : polyU (rectBox a b c ha hb hc) = e '' polyU unitBoxList := by
      ext y; simp only [polyU, rectBox, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨_, ht, hy⟩; rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
        change y ∈ tetSet (diagTet a b c s.1) at hy; rw [hdiag] at hy
        obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
      · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
        refine ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
        change _ ∈ tetSet (diagTet a b c s.1); rw [hdiag]; exact ⟨x, hx, rfl⟩
    rw [hU, unitBoxList_props.2.1]
    ext y; simp only [Set.mem_image, boxSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨h0, h1, h2, h3, h4, h5⟩, rfl⟩
      exact ⟨by change 0 ≤ (a:ℝ)*x 0; nlinarith, by change (a:ℝ)*x 0 ≤ a; nlinarith,
             by change 0 ≤ (b:ℝ)*x 1; nlinarith, by change (b:ℝ)*x 1 ≤ b; nlinarith,
             by change 0 ≤ (c:ℝ)*x 2; nlinarith, by change (c:ℝ)*x 2 ≤ c; nlinarith⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      refine ⟨![y 0 / a, y 1 / b, y 2 / c], ?_, ?_⟩
      · exact ⟨div_nonneg h0 ha.le, (div_le_one ha).mpr h1, div_nonneg h2 hb.le,
               (div_le_one hb).mpr h3, div_nonneg h4 hc.le, (div_le_one hc).mpr h5⟩
      · ext j; fin_cases j <;> simp [e, diagAffEquiv, mul_div_cancel₀, ha.ne', hb.ne', hc.ne']
  · have hmap : polyDetVol (rectBox a b c ha hb hc) =
        (a : ℝ) * b * c * polyDetVol unitBoxList := by
      unfold polyDetVol rectBox
      rw [← List.sum_map_mul_left]
      simp only [List.map_map, Function.comp_def]
      congr 1; refine List.map_congr_left fun t _ => ?_
      change |tetDet (diagTet a b c t.1)| = (a : ℝ) * b * c * |tetDet t.1|
      rw [diagTet_det, abs_mul, abs_of_pos (by positivity)]
    rw [hmap, unitBoxList_props.2.2]; ring

noncomputable def canonBox (V : AlgReal) (hV : 0 ≤ (V : ℝ)) : List AlgTetR := by
  classical
  exact if h : 0 < (V : ℝ) then rectBox 1 1 V one_pos one_pos h else []

lemma canonBox_props (V : AlgReal) (hV : 0 ≤ (V : ℝ)) :
    pw (canonBox V hV) ∧ polyDetVol (canonBox V hV) = 6 * (V : ℝ) := by
  unfold canonBox; split_ifs with h
  · have := rectBox_props 1 1 V one_pos one_pos h
    exact ⟨this.1, by rw [this.2.2]; simp⟩
  · have h0 : (V : ℝ) = 0 := le_antisymm (not_lt.mp h) hV
    exact ⟨by simp [pw], by simp [polyDetVol, h0]⟩

lemma canonBox_polyU_pos (V : AlgReal) (hV : 0 < (V : ℝ)) :
    polyU (canonBox V hV.le) = boxSet 1 1 V := by
  unfold canonBox; rw [dif_pos hV]; exact (rectBox_props 1 1 V one_pos one_pos hV).2.1

lemma dj_of_linear_sep (a : Fin 3 → ℝ) (c : ℝ) (k : Fin 3) (hak : a k ≠ 0) {A B : Set R3}
    (hA : ∀ x ∈ A, (∑ j : Fin 3, a j * x j) + c ≤ 0)
    (hB : ∀ x ∈ B, 0 ≤ (∑ j : Fin 3, a j * x j) + c) : dj A B := by
  unfold dj; rw [Set.disjoint_left]; intro x hxA hxB
  obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.mp isOpen_interior x hxA
  obtain ⟨ε2, hε2, hb2⟩ := Metric.isOpen_iff.mp isOpen_interior x hxB
  let ε := min ε1 ε2
  have hε : 0 < ε := lt_min hε1 hε2
  have h0 : (∑ j : Fin 3, a j * x j) + c = 0 := le_antisymm (hA x (interior_subset hxA)) (hB x (interior_subset hxB))
  let δ : ℝ := if 0 < a k then ε / 2 else -(ε / 2)
  have hδ_abs : |δ| < ε := by
    dsimp only [δ]; split_ifs <;> simp [abs_of_pos (half_pos hε)] <;> linarith
  let y : R3 := Function.update x k (x k + δ)
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro j
    by_cases hjk : j = k
    · subst hjk; simp [y, hδ_abs]
    · simp [y, hjk, hε]
  have hyA : y ∈ A := interior_subset (hb1 (Metric.ball_subset_ball (min_le_left _ _) hy_ball))
  have hsum : (∑ j : Fin 3, a j * y j) + c = ((∑ j : Fin 3, a j * x j) + c) + a k * δ := by
    have hdiff : ∑ j : Fin 3, a j * y j - ∑ j : Fin 3, a j * x j = a k * δ := by
      rw [← Finset.sum_sub_distrib]
      have : ∀ j : Fin 3, a j * y j - a j * x j = if j = k then a k * δ else 0 := by
        intro j; by_cases hjk : j = k
        · subst hjk; simp [y]; ring
        · simp [y, hjk]
      simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hpos : 0 < a k * δ := by
    dsimp only [δ]; split_ifs with h
    · exact mul_pos h (half_pos hε)
    · have hlt : a k < 0 := lt_of_le_of_ne (not_lt.mp h) hak
      exact mul_pos_of_neg_of_neg hlt (neg_lt_zero.mpr (half_pos hε))
  linarith [hA y hyA]

lemma canonBox_add (V1 V2 : AlgReal) (h1 : 0 ≤ (V1 : ℝ)) (h2 : 0 ≤ (V2 : ℝ)) :
    let b : R3 := ![0, 0, (V1 : ℝ)]
    have hb : IsAlgIso 1 b := isAlgIso_trans b (fun i => by fin_cases i <;> simp [b, AlgReal.zero_mem, V1.2])
    ScissorsEq (canonBox (V1 + V2) (add_nonneg h1 h2))
      (canonBox V1 h1 ++ (canonBox V2 h2).map (algIsoAct 1 b hb)) := by
  intro b hb
  by_cases h1p : 0 < (V1 : ℝ)
  · by_cases h2p : 0 < (V2 : ℝ)
    · have h12 : 0 < ((V1 + V2 : AlgReal) : ℝ) := add_pos h1p h2p
      have hpw12 := (canonBox_props (V1 + V2) h12.le).1
      have hpw1 := (canonBox_props V1 h1).1
      have hpw2 := pw_map_iso hb (canonBox_props V2 h2).1
      have hdj12 : ∀ a ∈ canonBox V1 h1, ∀ c ∈ (canonBox V2 h2).map (algIsoAct 1 b hb),
          dj (tetSet a.1) (tetSet c.1) := by
        intro a ha c hc
        have ha_sub : tetSet a.1 ⊆ boxSet 1 1 V1 := by
          rw [← canonBox_polyU_pos V1 h1p]; exact Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) ha
        have hc_sub : tetSet c.1 ⊆ applyIso 1 b '' boxSet 1 1 V2 := by
          rw [← canonBox_polyU_pos V2 h2p, ← polyU_map_iso hb]
          exact Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hc
        refine dj_subset ha_sub hc_sub ?_
        refine dj_of_linear_sep ![0, 0, 1] (-(V1 : ℝ)) 2 one_ne_zero ?_ ?_
        · intro x hx; simp [Fin.sum_univ_three, hx.2.2.2.2.2]
        · rintro y ⟨z, hz, rfl⟩
          have hy2 : applyIso 1 b z 2 = z 2 + V1 := by simp [applyIso, Matrix.one_apply, b]
          simp [Fin.sum_univ_three, hy2]; linarith [hz.2.2.2.2.1]
      have hpwR : pw (canonBox V1 h1 ++ (canonBox V2 h2).map (algIsoAct 1 b hb)) :=
        pw_append hpw1 hpw2 hdj12
      apply scissorsEq_of_union_eq hpw12
      rw [polyU_append, polyU_map_iso, canonBox_polyU_pos (V1 + V2) h12,
          canonBox_polyU_pos V1 h1p, canonBox_polyU_pos V2 h2p]
      ext x; simp only [Set.mem_union, Set.mem_image, boxSet, Set.mem_ofPred_eq]
      have h12_coe : ((V1 + V2 : AlgReal) : ℝ) = (V1 : ℝ) + (V2 : ℝ) := rfl
      rw [h12_coe]
      constructor
      · rintro ⟨a0, a1, b0, b1, c0, c1⟩
        rcases le_total (x 2) (V1 : ℝ) with hle | hge
        · exact Or.inl ⟨a0, a1, b0, b1, c0, hle⟩
        · refine Or.inr ⟨![x 0, x 1, x 2 - V1], ⟨a0, a1, b0, b1, by simp; linarith, by simp; linarith⟩, ?_⟩
          ext j; fin_cases j <;> simp [applyIso, Matrix.one_apply, b]
      · rintro (⟨a0,a1,b0,b1,c0,c1⟩ | ⟨y, ⟨a0,a1,b0,b1,c0,c1⟩, rfl⟩)
        · exact ⟨a0, a1, b0, b1, c0, by linarith⟩
        · have hy : ∀ j, applyIso 1 b y j = y j + b j := fun j => by simp [applyIso, Matrix.one_apply]
          exact ⟨by rw [hy]; simp [b]; linarith, by rw [hy]; simp [b]; linarith,
                 by rw [hy]; simp [b]; linarith, by rw [hy]; simp [b]; linarith,
                 by rw [hy]; simp [b]; linarith, by rw [hy]; simp [b]; linarith⟩
    · have h20 : (V2 : ℝ) = 0 := le_antisymm (not_lt.mp h2p) h2
      have hVeq : V1 + V2 = V1 := Subtype.ext (by simp [h20])
      have hnil : canonBox V2 h2 = [] := by unfold canonBox; rw [dif_neg h2p]
      simp only [hnil, List.map_nil, List.append_nil, hVeq]
      exact scissorsEq_refl (canonBox_props V1 h1).1
  · have h10 : (V1 : ℝ) = 0 := le_antisymm (not_lt.mp h1p) h1
    have hVeq : V1 + V2 = V2 := Subtype.ext (by simp [h10])
    have hnil : canonBox V1 h1 = [] := by unfold canonBox; rw [dif_neg h1p]
    have hb0 : b = 0 := by ext i; fin_cases i <;> simp [b, h10]
    simp only [hnil, List.nil_append, hVeq]
    exact scissorsEq_iso hb (canonBox_props V2 h2).1

lemma isOrth_fin3 (R : Matrix (Fin 3) (Fin 3) ℝ)
    (h00 : R 0 0 * R 0 0 + R 1 0 * R 1 0 + R 2 0 * R 2 0 = 1)
    (h11 : R 0 1 * R 0 1 + R 1 1 * R 1 1 + R 2 1 * R 2 1 = 1)
    (h22 : R 0 2 * R 0 2 + R 1 2 * R 1 2 + R 2 2 * R 2 2 = 1)
    (h01 : R 0 0 * R 0 1 + R 1 0 * R 1 1 + R 2 0 * R 2 1 = 0)
    (h02 : R 0 0 * R 0 2 + R 1 0 * R 1 2 + R 2 0 * R 2 2 = 0)
    (h12 : R 0 1 * R 0 2 + R 1 1 * R 1 2 + R 2 1 * R 2 2 = 0) :
    IsOrthogonal R := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

lemma rectBox_swap01 (a b c : AlgReal) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hc : 0 < (c : ℝ)) :
    ScissorsEq (rectBox a b c ha hb hc) (rectBox b a c hb ha hc) := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hiso : IsAlgIso R 0 := ⟨isOrth_fin3 R (by simp [R]) (by simp [R]) (by simp [R])
    (by simp [R]) (by simp [R]) (by simp [R]),
    fun i j => by fin_cases i <;> fin_cases j <;> simp [R, AlgReal.zero_mem, AlgReal.one_mem],
    fun _ => AlgReal.zero_mem⟩
  have h1 := scissorsEq_iso hiso (rectBox_props a b c ha hb hc).1
  refine scissorsEq_trans h1 (scissorsEq_of_union_eq (pw_map_iso hiso (rectBox_props a b c ha hb hc).1) ?_)
  rw [polyU_map_iso, (rectBox_props a b c ha hb hc).2.1, (rectBox_props b a c hb ha hc).2.1]
  ext y; simp only [Set.mem_image, boxSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨a0,a1,b0,b1,c0,c1⟩, rfl⟩
    simp [applyIso, R, Fin.sum_univ_three]; exact ⟨b0, b1, a0, a1, c0, c1⟩
  · rintro ⟨a0,a1,b0,b1,c0,c1⟩
    refine ⟨![y 1, y 0, y 2], ⟨b0, b1, a0, a1, c0, c1⟩, ?_⟩
    ext j; fin_cases j <;> simp [applyIso, R, Fin.sum_univ_three]

lemma rectBox_swap12 (a b c : AlgReal) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hc : 0 < (c : ℝ)) :
    ScissorsEq (rectBox a b c ha hb hc) (rectBox a c b ha hc hb) := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  have hiso : IsAlgIso R 0 := ⟨isOrth_fin3 R (by simp [R]) (by simp [R]) (by simp [R])
    (by simp [R]) (by simp [R]) (by simp [R]),
    fun i j => by fin_cases i <;> fin_cases j <;> simp [R, AlgReal.zero_mem, AlgReal.one_mem],
    fun _ => AlgReal.zero_mem⟩
  have h1 := scissorsEq_iso hiso (rectBox_props a b c ha hb hc).1
  refine scissorsEq_trans h1 (scissorsEq_of_union_eq (pw_map_iso hiso (rectBox_props a b c ha hb hc).1) ?_)
  rw [polyU_map_iso, (rectBox_props a b c ha hb hc).2.1, (rectBox_props a c b ha hc hb).2.1]
  ext y; simp only [Set.mem_image, boxSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨a0,a1,b0,b1,c0,c1⟩, rfl⟩
    simp [applyIso, R, Fin.sum_univ_three]; exact ⟨a0, a1, c0, c1, b0, b1⟩
  · rintro ⟨a0,a1,b0,b1,c0,c1⟩
    refine ⟨![y 0, y 2, y 1], ⟨a0, a1, c0, c1, b0, b1⟩, ?_⟩
    ext j; fin_cases j <;> simp [applyIso, R, Fin.sum_univ_three]

lemma alg_coe_two : ((2 : AlgReal) : ℝ) = 2 := by
  have h : (2 : AlgReal) = 1 + 1 := by norm_num
  rw [h]; change ((1 : AlgReal) : ℝ) + ((1 : AlgReal) : ℝ) = 2; norm_num

lemma rectBox_double (a b c : AlgReal) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hc : 0 < (c : ℝ)) :
    ScissorsEq (rectBox (2 * a) b c (by change ((2 : AlgReal) : ℝ) * a > 0; rw [alg_coe_two]; linarith) hb hc)
               (rectBox a (2 * b) c ha (by change ((2 : AlgReal) : ℝ) * b > 0; rw [alg_coe_two]; linarith) hc) := by
  have h2a_eq : ((2 * a : AlgReal) : ℝ) = 2 * (a : ℝ) := by
    change ((2 : AlgReal) : ℝ) * (a : ℝ) = 2 * (a : ℝ); rw [alg_coe_two]
  have h2b_eq : ((2 * b : AlgReal) : ℝ) = 2 * (b : ℝ) := by
    change ((2 : AlgReal) : ℝ) * (b : ℝ) = 2 * (b : ℝ); rw [alg_coe_two]
  have h2a : 0 < ((2 * a : AlgReal) : ℝ) := by rw [h2a_eq]; linarith
  have h2b : 0 < ((2 * b : AlgReal) : ℝ) := by rw [h2b_eq]; linarith
  let L : AlgAffFun := ⟨![1, 0, 0], -a⟩
  let b1 : R3 := ![-(a : ℝ), (b : ℝ), 0]
  have h1 : IsAlgIso 1 b1 := isAlgIso_trans b1 (fun i => by fin_cases i <;> simp [b1, AlgReal.neg_mem, a.2, b.2, AlgReal.zero_mem])
  apply scissorsEq_of_cut (rectBox_props (2*a) b c h2a hb hc).1 (rectBox_props a (2*b) c ha h2b hc).1 L h1 isAlgIso_id
  · rw [(rectBox_props (2*a) b c h2a hb hc).2.2, (rectBox_props a (2*b) c ha h2b hc).2.2, h2a_eq, h2b_eq]; ring
  · rw [(rectBox_props (2*a) b c h2a hb hc).2.1]
    apply dj_symm
    refine dj_of_linear_sep ![0, 1, 0] (-(b : ℝ)) 1 one_ne_zero ?_ ?_
    · rintro y ⟨x, ⟨hx, _⟩, rfl⟩; simp [applyIso, Matrix.one_apply, Fin.sum_univ_three]; linarith [hx.2.2.2.1]
    · rintro y ⟨x, ⟨hx, _⟩, rfl⟩; simp [applyIso, Matrix.one_apply, b1, Fin.sum_univ_three]; linarith [hx.2.2.1]
  · rw [(rectBox_props (2*a) b c h2a hb hc).2.1, (rectBox_props a (2*b) c ha h2b hc).2.1]
    rintro y ⟨x, ⟨⟨a0,a1,b0,b1',c0,c1⟩, hL⟩, rfl⟩
    simp [L, AlgAffFun.eval, Fin.sum_univ_three] at hL
    rw [h2a_eq] at a1; rw [boxSet, h2b_eq]; simp only [Set.mem_ofPred_eq]
    have hy : ∀ j, applyIso 1 b1 x j = x j + b1 j := fun j => by simp [applyIso, Matrix.one_apply]
    exact ⟨by rw [hy]; simp [b1]; linarith, by rw [hy]; simp [b1]; linarith,
           by rw [hy]; simp [b1]; linarith, by rw [hy]; simp [b1]; linarith,
           by rw [hy]; simp [b1]; linarith, by rw [hy]; simp [b1]; linarith⟩
  · rw [(rectBox_props (2*a) b c h2a hb hc).2.1, (rectBox_props a (2*b) c ha h2b hc).2.1]
    rintro y ⟨x, ⟨⟨a0,a1,b0,b1',c0,c1⟩, hL⟩, rfl⟩
    simp [L, AlgAffFun.eval, Fin.sum_univ_three] at hL
    rw [boxSet, h2b_eq]; simp only [applyIso_id, Set.mem_ofPred_eq]
    exact ⟨a0, by linarith, b0, by linarith, c0, c1⟩

lemma rectBox_staircase (a b a' b' c : AlgReal)
    (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (ha' : 0 < (a' : ℝ)) (hb' : 0 < (b' : ℝ)) (hc : 0 < (c : ℝ))
    (harea : (a : ℝ) * b = a' * b') (hlo : (a : ℝ) < a') (hhi : (a' : ℝ) ≤ 2 * a) :
    ScissorsEq (rectBox a b c ha hb hc) (rectBox a' b' c ha' hb' hc) := by
  have hb'_lt : (b' : ℝ) < b := by nlinarith
  have hb'_ge : (b : ℝ) ≤ 2 * b' := by nlinarith
  let P := rectBox a b c ha hb hc
  let Q := rectBox a' b' c ha' hb' hc
  have hP := rectBox_props a b c ha hb hc
  have hQ := rectBox_props a' b' c ha' hb' hc
  let L2 : AlgAffFun := ⟨![a'⁻¹, b⁻¹, 0], -1⟩
  obtain ⟨S3, S12, hpw312, hU312, hS3, hS12⟩ := sliceList L2 P hP.1
  have hsp312 := List.pairwise_append.mp hpw312
  let L1 : AlgAffFun := ⟨![0, 1, 0], -b'⟩
  obtain ⟨S2, S1, hpw21, hU21, hS2, hS1⟩ := sliceList L1 S12 hsp312.2.1
  have hsp21 := List.pairwise_append.mp hpw21
  let v2 : R3 := ![(a : ℝ), -(b' : ℝ), 0]
  let v3 : R3 := ![(a' : ℝ) - a, (b' : ℝ) - b, 0]
  have hi2 : IsAlgIso 1 v2 := isAlgIso_trans v2 (fun i => by fin_cases i <;> simp [v2, a.2, b'.2, AlgReal.neg_mem, AlgReal.zero_mem])
  have hi3 : IsAlgIso 1 v3 := isAlgIso_trans v3 (fun i => by fin_cases i <;> simp [v3, a.2, a'.2, b.2, b'.2, AlgReal.sub_mem, AlgReal.zero_mem])
  let S2' := S2.map (algIsoAct 1 v2 hi2)
  let S3' := S3.map (algIsoAct 1 v3 hi3)
  have hS1_sub : ∀ s ∈ S1, ∀ x ∈ tetSet s.1,
      x ∈ boxSet a b c ∧ x 0 / a' + x 1 / b ≤ 1 ∧ x 1 ≤ b' := by
    intro s hs x hx
    have hx12 : x ∈ polyU S12 := by rw [← hU21]; exact Set.mem_biUnion (List.mem_append_right _ hs) hx
    simp only [polyU, Set.mem_iUnion, exists_prop] at hx12
    obtain ⟨u, hu, hxu⟩ := hx12
    have hxP : x ∈ polyU P := by rw [← hU312]; exact Set.mem_biUnion (List.mem_append_right _ hu) hxu
    have hL2x : L2.eval x ≤ 0 := hS12 u hu x hxu
    have hL1x : L1.eval x ≤ 0 := hS1 s hs x hx
    rw [hP.2.1] at hxP
    simp [L2, L1, AlgAffFun.eval, Fin.sum_univ_three] at hL2x hL1x
    exact ⟨hxP, by rw [div_eq_inv_mul, div_eq_inv_mul]; linarith, by linarith⟩
  have hS2_sub : ∀ s ∈ S2, ∀ x ∈ tetSet s.1,
      x ∈ boxSet a b c ∧ x 0 / a' + x 1 / b ≤ 1 ∧ (b' : ℝ) ≤ x 1 := by
    intro s hs x hx
    have hx12 : x ∈ polyU S12 := by rw [← hU21]; exact Set.mem_biUnion (List.mem_append_left _ hs) hx
    simp only [polyU, Set.mem_iUnion, exists_prop] at hx12
    obtain ⟨u, hu, hxu⟩ := hx12
    have hxP : x ∈ polyU P := by rw [← hU312]; exact Set.mem_biUnion (List.mem_append_right _ hu) hxu
    have hL2x : L2.eval x ≤ 0 := hS12 u hu x hxu
    have hL1x : 0 ≤ L1.eval x := hS2 s hs x hx
    rw [hP.2.1] at hxP
    simp [L2, L1, AlgAffFun.eval, Fin.sum_univ_three] at hL2x hL1x
    exact ⟨hxP, by rw [div_eq_inv_mul, div_eq_inv_mul]; linarith, by linarith⟩
  have hS3_sub : ∀ s ∈ S3, ∀ x ∈ tetSet s.1,
      x ∈ boxSet a b c ∧ 1 ≤ x 0 / a' + x 1 / b := by
    intro s hs x hx
    have hxP : x ∈ polyU P := by rw [← hU312]; exact Set.mem_biUnion (List.mem_append_left _ hs) hx
    have hL2x : 0 ≤ L2.eval x := hS3 s hs x hx
    rw [hP.2.1] at hxP
    simp [L2, AlgAffFun.eval, Fin.sum_univ_three] at hL2x
    exact ⟨hxP, by rw [div_eq_inv_mul, div_eq_inv_mul]; linarith⟩
  have htr : ∀ (v x : R3) (j : Fin 3), applyIso 1 v x j = x j + v j := fun v x j => by
    simp [applyIso, Matrix.one_apply]
  have hdj12' : ∀ u ∈ S1, ∀ w ∈ S2', dj (tetSet u.1) (tetSet w.1) := by
    intro u hu w hw
    rcases List.mem_map.mp hw with ⟨s, hs, rfl⟩
    refine dj_of_linear_sep ![1, 0, 0] (-(a : ℝ)) 0 one_ne_zero ?_ ?_
    · intro x hx; simp [Fin.sum_univ_three]; linarith [(hS1_sub u hu x hx).1.2.1]
    · intro y hy; change y ∈ tetSet (applyIsoTet 1 v2 s.1) at hy
      rw [← iso_image_tetSet hi2.1 v2 s.1] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simp [Fin.sum_univ_three, htr, v2]; linarith [(hS2_sub s hs x hx).1.1]
  have hdj13' : ∀ u ∈ S1, ∀ w ∈ S3', dj (tetSet u.1) (tetSet w.1) := by
    intro u hu w hw
    rcases List.mem_map.mp hw with ⟨s, hs, rfl⟩
    refine dj_of_linear_sep ![(a' : ℝ)⁻¹, (b : ℝ)⁻¹, 0] (-1) 0 (inv_ne_zero ha'.ne') ?_ ?_
    · intro x hx; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
      have := (hS1_sub u hu x hx).2.1; rw [div_eq_inv_mul, div_eq_inv_mul] at this; linarith
    · intro y hy; change y ∈ tetSet (applyIsoTet 1 v3 s.1) at hy
      rw [← iso_image_tetSet hi3.1 v3 s.1] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [Fin.sum_univ_three, htr, v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
      have h1 := (hS3_sub s hs x hx).2
      have hkey : ((a' : ℝ)⁻¹ * (x 0 + ((a' : ℝ) - a)) + (b : ℝ)⁻¹ * (x 1 + ((b' : ℝ) - b))) =
          (x 0 / a' + x 1 / b) := by
        field_simp [ha'.ne', hb.ne']; linarith [harea]
      linarith
  have hdj23' : ∀ u ∈ S2', ∀ w ∈ S3', dj (tetSet u.1) (tetSet w.1) := by
    intro u hu w hw
    rcases List.mem_map.mp hu with ⟨s2, hs2, rfl⟩
    rcases List.mem_map.mp hw with ⟨s3, hs3, rfl⟩
    refine dj_of_linear_sep ![(a' : ℝ)⁻¹, (b : ℝ)⁻¹, 0] (-1) 0 (inv_ne_zero ha'.ne') ?_ ?_
    · intro y hy; change y ∈ tetSet (applyIsoTet 1 v2 s2.1) at hy
      rw [← iso_image_tetSet hi2.1 v2 s2.1] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [Fin.sum_univ_three, htr, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
      have h1 := (hS2_sub s2 hs2 x hx).2.1
      have hkey : ((a' : ℝ)⁻¹ * (x 0 + (a : ℝ)) + (b : ℝ)⁻¹ * (x 1 + -(b' : ℝ))) =
          (x 0 / a' + x 1 / b) := by
        field_simp [ha'.ne', hb.ne']; linarith [harea]
      linarith
    · intro y hy; change y ∈ tetSet (applyIsoTet 1 v3 s3.1) at hy
      rw [← iso_image_tetSet hi3.1 v3 s3.1] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [Fin.sum_univ_three, htr, v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
      have h1 := (hS3_sub s3 hs3 x hx).2
      have hkey : ((a' : ℝ)⁻¹ * (x 0 + ((a' : ℝ) - a)) + (b : ℝ)⁻¹ * (x 1 + ((b' : ℝ) - b))) =
          (x 0 / a' + x 1 / b) := by
        field_simp [ha'.ne', hb.ne']; linarith [harea]
      linarith
  have hdj_3_21 : ∀ u ∈ S3, ∀ w ∈ S2 ++ S1, dj (tetSet u.1) (tetSet w.1) := by
    intro u hu w hw
    unfold dj; rw [Set.disjoint_left]; intro x hxu hxw
    have hx12 : x ∈ polyU S12 := by rw [← hU21]; exact Set.mem_biUnion hw (interior_subset hxw)
    simp only [polyU, Set.mem_iUnion, exists_prop] at hx12
    obtain ⟨v, hv, hxv⟩ := hx12
    exact Set.disjoint_left.mp (disjoint_tetSet_of_dj v.2.2 (hsp312.2.2 u hu v hv)) hxu hxv
  have hpw_dom : pw (S3 ++ (S2 ++ S1)) := pw_append hsp312.1 hpw21 hdj_3_21
  have hU_dom : polyU P = polyU (S3 ++ (S2 ++ S1)) := by
    rw [polyU_append, hU21, ← polyU_append, hU312]
  have hpw_img : pw (S3' ++ (S2' ++ S1)) := by
    refine pw_append (pw_map_iso hi3 hsp312.1) (pw_append (pw_map_iso hi2 hsp21.1) hsp21.2.1
      (fun a ha b hb => dj_symm (hdj12' b hb a ha))) ?_
    intro u hu w hw
    rcases List.mem_append.mp hw with h2 | h1
    · exact dj_symm (hdj23' w h2 u hu)
    · exact dj_symm (hdj13' w h1 u hu)
  have hstep1 : ScissorsEq P (S3 ++ (S2 ++ S1)) := scissorsEq_of_union_eq hP.1 hU_dom
  have hstep2 : ScissorsEq (S3 ++ (S2 ++ S1)) (S3' ++ (S2' ++ S1)) := by
    refine scissorsEq_append (scissorsEq_iso hi3 hsp312.1)
      (scissorsEq_append (scissorsEq_iso hi2 hsp21.1) (scissorsEq_refl hsp21.2.1) hsp21.2.2
        (fun a ha b hb => dj_symm (hdj12' b hb a ha)))
      hdj_3_21 ?_
    intro u hu w hw
    rcases List.mem_append.mp hw with h2 | h1
    · exact dj_symm (hdj23' w h2 u hu)
    · exact dj_symm (hdj13' w h1 u hu)
  have hsubQ : polyU (S3' ++ (S2' ++ S1)) ⊆ polyU Q := by
    rw [hQ.2.1, polyU_append, polyU_append]
    refine Set.union_subset ?_ (Set.union_subset ?_ ?_)
    · intro y hy; simp only [polyU, Set.mem_iUnion, exists_prop] at hy
      obtain ⟨w, hw, hyw⟩ := hy; rcases List.mem_map.mp hw with ⟨s, hs, rfl⟩
      change y ∈ tetSet (applyIsoTet 1 v3 s.1) at hyw
      rw [← iso_image_tetSet hi3.1 v3 s.1] at hyw; obtain ⟨x, hx, rfl⟩ := hyw
      obtain ⟨⟨a0,a1,b0,b1,c0,c1⟩, hL⟩ := hS3_sub s hs x hx
      have hxb : x 0 * b + x 1 * a' ≥ a' * b := by
        have := mul_le_mul_of_nonneg_right hL (mul_pos ha' hb).le
        field_simp [ha'.ne', hb.ne'] at this; linarith
      simp only [boxSet, Set.mem_ofPred_eq, htr, v3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact ⟨by nlinarith, by linarith, by nlinarith, by linarith, by linarith, by linarith⟩
    · intro y hy; simp only [polyU, Set.mem_iUnion, exists_prop] at hy
      obtain ⟨w, hw, hyw⟩ := hy; rcases List.mem_map.mp hw with ⟨s, hs, rfl⟩
      change y ∈ tetSet (applyIsoTet 1 v2 s.1) at hyw
      rw [← iso_image_tetSet hi2.1 v2 s.1] at hyw; obtain ⟨x, hx, rfl⟩ := hyw
      obtain ⟨⟨a0,a1,b0,b1,c0,c1⟩, hL, hxb'⟩ := hS2_sub s hs x hx
      have hxb : x 0 * b + x 1 * a' ≤ a' * b := by
        have := mul_le_mul_of_nonneg_right hL (mul_pos ha' hb).le
        field_simp [ha'.ne', hb.ne'] at this; linarith
      simp only [boxSet, Set.mem_ofPred_eq, htr, v2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact ⟨by linarith, by nlinarith, by linarith, by linarith, by linarith, by linarith⟩
    · intro x hx; simp only [polyU, Set.mem_iUnion, exists_prop] at hx
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨⟨a0,a1,b0,b1,c0,c1⟩, _, hxb'⟩ := hS1_sub s hs x hxs
      exact ⟨a0, by linarith, b0, hxb', c0, c1⟩
  have hvol_eq : polyDetVol (S3' ++ (S2' ++ S1)) = polyDetVol Q := by
    have h1 := scissorsEq_vol hP.1 hpw_dom hstep1
    have h2 := scissorsEq_vol hpw_dom hpw_img hstep2
    rw [← h2, ← h1, hP.2.2, hQ.2.2]; nlinarith [harea]
  exact scissorsEq_trans hstep1 (scissorsEq_trans hstep2
    (scissorsEq_of_union_eq hpw_img (polyU_eq_of_subset_of_vol_eq hpw_img hQ.1 hsubQ hvol_eq)))

lemma rectBox_scale2D (a b a' b' c : AlgReal)
    (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (ha' : 0 < (a' : ℝ)) (hb' : 0 < (b' : ℝ)) (hc : 0 < (c : ℝ))
    (harea : (a : ℝ) * b = a' * b') :
    ScissorsEq (rectBox a b c ha hb hc) (rectBox a' b' c ha' hb' hc) := by
  have hle_case : ∀ (x y x' y' : AlgReal) (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ))
      (hx' : 0 < (x' : ℝ)) (hy' : 0 < (y' : ℝ)), (x : ℝ) * y = x' * y' → (x : ℝ) ≤ x' →
      ScissorsEq (rectBox x y c hx hy hc) (rectBox x' y' c hx' hy' hc) := by
    intro x y x' y' hx hy hx' hy' har hle
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (x' : ℝ) ≤ (2 : ℝ)^k * x := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((x' : ℝ) / x)
      refine ⟨n, ?_⟩
      have h2n : (n : ℝ) ≤ (2 : ℝ)^n := by
        have := Nat.lt_two_pow_self (n := n); exact_mod_cast this.le
      exact (div_le_iff₀ hx).mp (le_trans hn.le h2n)
    revert x y x' y'
    induction k with
    | zero =>
      intro x y x' y' hx hy hx' hy' har hle hk
      simp only [pow_zero, one_mul] at hk
      have hxx : x = x' := Subtype.ext (le_antisymm hle hk)
      have hyy : y = y' := Subtype.ext (by subst hxx; exact mul_left_cancel₀ hx.ne' har)
      subst hxx; subst hyy; exact scissorsEq_refl (rectBox_props x y c hx hy hc).1
    | succ k ih =>
      intro x y x' y' hx hy hx' hy' har hle hk
      by_cases hmid : (x' : ℝ) ≤ 2 * x
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact rectBox_staircase x y x' y' c hx hy hx' hy' hc har hlt hmid
        · have hxx : x = x' := Subtype.ext heq
          have hyy : y = y' := Subtype.ext (by subst hxx; exact mul_left_cancel₀ hx.ne' har)
          subst hxx; subst hyy; exact scissorsEq_refl (rectBox_props x y c hx hy hc).1
      · push Not at hmid
        have h2x_eq : ((2 * x : AlgReal) : ℝ) = 2 * (x : ℝ) := by change ((2 : AlgReal) : ℝ) * x = _; rw [alg_coe_two]
        have hy2_eq : ((y / 2 : AlgReal) : ℝ) = (y : ℝ) / 2 := by change (y : ℝ) / ((2 : AlgReal) : ℝ) = _; rw [alg_coe_two]
        have h2x : 0 < ((2 * x : AlgReal) : ℝ) := by rw [h2x_eq]; linarith
        have hy2 : 0 < ((y / 2 : AlgReal) : ℝ) := by rw [hy2_eq]; linarith
        have hstep := scissorsEq_symm (rectBox_double x (y / 2) c hx hy2 hc)
        have h2y2 : (2 : AlgReal) * (y / 2) = y := by ring
        have hstep' : ScissorsEq (rectBox x y c hx hy hc) (rectBox (2 * x) (y / 2) c h2x hy2 hc) := by
          convert hstep using 2; exact h2y2.symm
        refine scissorsEq_trans hstep' (ih (2 * x) (y / 2) x' y' h2x hy2 hx' hy' ?_ (by rw [h2x_eq]; linarith) ?_)
        · rw [h2x_eq, hy2_eq]; linarith
        · rw [h2x_eq]; rw [pow_succ'] at hk; linarith
  rcases le_total (a : ℝ) (a' : ℝ) with hle | hge
  · exact hle_case a b a' b' ha hb ha' hb' harea hle
  · exact scissorsEq_symm (hle_case a' b' a b ha' hb' ha hb harea.symm hge)

lemma rectBox_to_canonBox (a b c : AlgReal) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hc : 0 < (c : ℝ)) :
    ScissorsEq (rectBox a b c ha hb hc) (canonBox (a * b * c) (mul_pos (mul_pos ha hb) hc).le) := by
  have hab : 0 < ((a * b : AlgReal) : ℝ) := mul_pos ha hb
  have habc : 0 < ((a * b * c : AlgReal) : ℝ) := mul_pos hab hc
  have s1 : ScissorsEq (rectBox a b c ha hb hc) (rectBox 1 (a * b) c one_pos hab hc) :=
    rectBox_scale2D a b 1 (a * b) c ha hb one_pos hab hc (by simp)
  have s2 : ScissorsEq (rectBox 1 (a * b) c one_pos hab hc) (rectBox 1 c (a * b) one_pos hc hab) :=
    rectBox_swap12 1 (a * b) c one_pos hab hc
  have s3 : ScissorsEq (rectBox 1 c (a * b) one_pos hc hab) (rectBox c 1 (a * b) hc one_pos hab) :=
    rectBox_swap01 1 c (a * b) one_pos hc hab
  have s4 : ScissorsEq (rectBox c 1 (a * b) hc one_pos hab) (rectBox 1 (a * b * c) 1 one_pos habc one_pos) := by
    refine scissorsEq_trans (rectBox_swap12 c 1 (a * b) hc one_pos hab) ?_
    exact rectBox_scale2D c (a * b) 1 (a * b * c) 1 hc hab one_pos habc one_pos (by simp; ring)
  have s5 : ScissorsEq (rectBox 1 (a * b * c) 1 one_pos habc one_pos) (rectBox 1 1 (a * b * c) one_pos one_pos habc) :=
    rectBox_swap12 1 (a * b * c) 1 one_pos habc one_pos
  have hcb : canonBox (a * b * c) habc.le = rectBox 1 1 (a * b * c) one_pos one_pos habc := by
    unfold canonBox; rw [dif_pos habc]
  rw [hcb]
  exact scissorsEq_trans s1 (scissorsEq_trans s2 (scissorsEq_trans s3 (scissorsEq_trans s4 s5)))

/-! #### Section 4b: Oblique Prisms -> Canonical Boxes -/

def unitPrismList : List AlgTetR := [mkUnitBoxTet 0, mkUnitBoxTet 1, mkUnitBoxTet 2]
def unitPrismSet : Set R3 := { x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 }

lemma unitPrismList_props :
    pw unitPrismList ∧ polyU unitPrismList = unitPrismSet ∧ polyDetVol unitPrismList = 3 := by
  have h0 := unitBoxTet_set 0; have h1 := unitBoxTet_set 1; have h2 := unitBoxTet_set 2
  dsimp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0 h1 h2
  simp only [Fin.isValue, ite_true, ite_false, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide,
    show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · have hu := unitBoxList_props.1
    unfold pw unitBoxList at hu
    have c0 := List.pairwise_cons.mp hu
    have c1 := List.pairwise_cons.mp c0.2
    refine List.pairwise_cons.mpr ⟨fun b hb => c0.1 b (by simp at hb; rcases hb with rfl | rfl <;> simp),
      List.pairwise_cons.mpr ⟨fun b hb => c1.1 b (by simp at hb; subst hb; simp), List.pairwise_singleton _ _⟩⟩
  · ext x; unfold polyU unitPrismList unitPrismSet
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, rfl | rfl | rfl, hx⟩
      · change x ∈ tetSet (unitBoxTet 0) at hx; rw [h0.1] at hx; exact ⟨by linarith [hx.1, hx.2.1], hx.2.2.1, hx.2.2.2, hx.1, by linarith [hx.2.1, hx.2.2.1, hx.2.2.2]⟩
      · change x ∈ tetSet (unitBoxTet 1) at hx; rw [h1.1] at hx; exact ⟨hx.1, by linarith [hx.2.1, hx.2.2.1], hx.2.2.2, by linarith [hx.1, hx.2.1], by linarith [hx.2.2.1, hx.2.2.2]⟩
      · change x ∈ tetSet (unitBoxTet 2) at hx; rw [h2.1] at hx; exact ⟨hx.1, hx.2.1, by linarith [hx.2.2.1, hx.2.2.2], by linarith [hx.1, hx.2.1, hx.2.2.1], hx.2.2.2⟩
    · rintro ⟨a, b, c, d, e⟩
      rcases le_total (x 2) (x 1) with h21 | h12
      · exact ⟨mkUnitBoxTet 0, Or.inl rfl, by change x ∈ tetSet (unitBoxTet 0); rw [h0.1]; exact ⟨d, h21, b, c⟩⟩
      · rcases le_total (x 2) (x 0) with h20 | h02
        · exact ⟨mkUnitBoxTet 1, Or.inr (Or.inl rfl), by change x ∈ tetSet (unitBoxTet 1); rw [h1.1]; exact ⟨a, h12, h20, c⟩⟩
        · exact ⟨mkUnitBoxTet 2, Or.inr (Or.inr rfl), by change x ∈ tetSet (unitBoxTet 2); rw [h2.1]; exact ⟨a, b, h02, e⟩⟩
  · change |tetDet (unitBoxTet 0)| + (|tetDet (unitBoxTet 1)| + (|tetDet (unitBoxTet 2)| + 0)) = 3
    simp only [unitBoxTet_det]; norm_num

lemma prism_push_unit (A B C w : R3) (hdet : tetDet (prismTet1 A B C w) ≠ 0) :
    let e := tetAffEquiv (prismTet1 A B C w) hdet
    (fun i => e (unitBoxTet 0 i)) = prismTet1 A B C w ∧
    (fun i => e (unitBoxTet 1 i)) = prismTet2 A B C w ∧
    (fun i => e (unitBoxTet 2 i)) = prismTet3 A B C w := by
  intro e
  have he : ∀ x : R3, e x = fun j => (B j - A j) * x 0 + (C j - B j) * x 1 + w j * x 2 + A j := by
    intro x; rw [tetAffEquiv_apply]; ext j
    simp [prismTet1, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;> (funext i; ext j; rw [he]; fin_cases i <;> (simp [unitBoxTet, prismTet1, prismTet2, prismTet3]; try ring))

lemma prismList_props (A B C w : R3) (t1 t2 t3 : AlgTetR)
    (h1 : t1.1 = prismTet1 A B C w) (h2 : t2.1 = prismTet2 A B C w) (h3 : t3.1 = prismTet3 A B C w) :
    have hdet : tetDet (prismTet1 A B C w) ≠ 0 := by rw [← h1]; exact t1.2.2
    let e := tetAffEquiv (prismTet1 A B C w) hdet
    pw [t1, t2, t3] ∧
    polyU [t1, t2, t3] = e '' unitPrismSet ∧
    polyDetVol [t1, t2, t3] = 3 * |tetDet (prismTet1 A B C w)| := by
  intro hdet e
  obtain ⟨e0, e1, e2⟩ := prism_push_unit A B C w hdet
  have hts : tetSet t1.1 = e '' tetSet (unitBoxTet 0) ∧
             tetSet t2.1 = e '' tetSet (unitBoxTet 1) ∧
             tetSet t3.1 = e '' tetSet (unitBoxTet 2) := by
    rw [h1, h2, h3, ← e0, ← e1, ← e2, image_tetSet_affEquiv, image_tetSet_affEquiv, image_tetSet_affEquiv]
    exact ⟨rfl, rfl, rfl⟩
  have hu := unitPrismList_props
  refine ⟨?_, ?_, ?_⟩
  · have hupw := hu.1; unfold pw unitPrismList at hupw
    have c0 := List.pairwise_cons.mp hupw
    have c1 := List.pairwise_cons.mp c0.2
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · rw [hts.1, hts.2.1]; exact affEquiv_preserves_dj e (c0.1 (mkUnitBoxTet 1) (by simp))
      · rw [hts.1, hts.2.2]; exact affEquiv_preserves_dj e (c0.1 (mkUnitBoxTet 2) (by simp))
    · intro b hb; simp only [List.mem_singleton] at hb; subst hb
      rw [hts.2.1, hts.2.2]; exact affEquiv_preserves_dj e (c1.1 (mkUnitBoxTet 2) (by simp))
  · rw [← hu.2.1]
    have hU1 : polyU [t1, t2, t3] = tetSet t1.1 ∪ tetSet t2.1 ∪ tetSet t3.1 := by
      ext x; simp [polyU, or_assoc]
    have hU2 : polyU unitPrismList = tetSet (unitBoxTet 0) ∪ tetSet (unitBoxTet 1) ∪ tetSet (unitBoxTet 2) := by
      ext x; simp [polyU, unitPrismList, mkUnitBoxTet, or_assoc]
    rw [hU1, hU2, hts.1, hts.2.1, hts.2.2, Set.image_union, Set.image_union]
  · have hd2 : |tetDet (prismTet2 A B C w)| = |tetDet (prismTet1 A B C w)| := by
      have heq : tetDet (prismTet2 A B C w) = -tetDet (prismTet1 A B C w) := by
        unfold tetDet prismTet1 prismTet2; rw [Matrix.det_fin_three, Matrix.det_fin_three]
        simp [Matrix.of_apply]; ring
      rw [heq, abs_neg]
    have hd3 : |tetDet (prismTet3 A B C w)| = |tetDet (prismTet1 A B C w)| := by
      have heq : tetDet (prismTet3 A B C w) = tetDet (prismTet1 A B C w) := by
        unfold tetDet prismTet1 prismTet3; rw [Matrix.det_fin_three, Matrix.det_fin_three]
        simp [Matrix.of_apply]; ring
      rw [heq]
    unfold polyDetVol; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1, h2, h3, hd2, hd3]
    ring

def mkPrismList (A B C w : R3) (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal)
    (hC : ∀ j, C j ∈ AlgReal) (hw : ∀ j, w j ∈ AlgReal) (hdet : tetDet (prismTet1 A B C w) ≠ 0) : List AlgTetR :=
  have hd2 : tetDet (prismTet2 A B C w) ≠ 0 := by
    have : tetDet (prismTet2 A B C w) = -tetDet (prismTet1 A B C w) := by
      unfold tetDet prismTet1 prismTet2; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply]; ring
    rw [this]; exact neg_ne_zero.mpr hdet
  have hd3 : tetDet (prismTet3 A B C w) ≠ 0 := by
    have : tetDet (prismTet3 A B C w) = tetDet (prismTet1 A B C w) := by
      unfold tetDet prismTet1 prismTet3; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply]; ring
    rw [this]; exact hdet
  [⟨prismTet1 A B C w, fun i j => by fin_cases i <;> simp [prismTet1, hA, hB, hC, hw, AlgReal.add_mem], hdet⟩,
   ⟨prismTet2 A B C w, fun i j => by fin_cases i <;> simp [prismTet2, hA, hB, hC, hw, AlgReal.add_mem], hd2⟩,
   ⟨prismTet3 A B C w, fun i j => by fin_cases i <;> simp [prismTet3, hA, hB, hC, hw, AlgReal.add_mem], hd3⟩]

lemma mkPrismList_props (A B C w : R3) (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal)
    (hC : ∀ j, C j ∈ AlgReal) (hw : ∀ j, w j ∈ AlgReal) (hdet : tetDet (prismTet1 A B C w) ≠ 0) :
    let P := mkPrismList A B C w hA hB hC hw hdet
    pw P ∧
    polyU P = tetAffEquiv (prismTet1 A B C w) hdet '' unitPrismSet ∧
    polyDetVol P = 3 * |tetDet (prismTet1 A B C w)| :=
  prismList_props A B C w _ _ _ rfl rfl rfl

lemma rightTriPrism_to_rectBox (a b h : AlgReal) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hh : 0 < (h : ℝ)) :
    let A : R3 := ![0, 0, 0]; let B : R3 := ![(a : ℝ), 0, 0]
    let C : R3 := ![(a : ℝ), (b : ℝ), 0]; let w : R3 := ![0, 0, (h : ℝ)]
    have hdet : tetDet (prismTet1 A B C w) ≠ 0 := by
      have : tetDet (prismTet1 A B C w) = (a : ℝ) * b * h := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [A, B, C, w, Matrix.of_apply]
      rw [this]; positivity
    let P := mkPrismList A B C w (fun j => by fin_cases j <;> simp [A, AlgReal.zero_mem])
      (fun j => by fin_cases j <;> simp [B, a.2, AlgReal.zero_mem])
      (fun j => by fin_cases j <;> simp [C, a.2, b.2, AlgReal.zero_mem])
      (fun j => by fin_cases j <;> simp [w, h.2, AlgReal.zero_mem]) hdet
    ScissorsEq P (rectBox a (b / 2) h ha (by change 0 < (b : ℝ) / ((2 : AlgReal) : ℝ); rw [alg_coe_two]; linarith) hh) := by
  intro A B C w hdet P
  have hb2_eq : ((b / 2 : AlgReal) : ℝ) = (b : ℝ) / 2 := by change (b : ℝ) / ((2 : AlgReal) : ℝ) = _; rw [alg_coe_two]
  have hb2 : 0 < ((b / 2 : AlgReal) : ℝ) := by rw [hb2_eq]; linarith
  have hP : pw P ∧ polyU P = tetAffEquiv (prismTet1 A B C w) hdet '' unitPrismSet ∧
      polyDetVol P = 3 * |tetDet (prismTet1 A B C w)| :=
    prismList_props A B C w _ _ _ rfl rfl rfl
  have hP_U : polyU P = { x : R3 | 0 ≤ x 1 ∧ x 1 / b ≤ x 0 / a ∧ x 0 ≤ a ∧ 0 ≤ x 2 ∧ x 2 ≤ h } := by
    rw [hP.2.1]; ext x; simp only [Set.mem_image, unitPrismSet, Set.mem_ofPred_eq]
    have he : ∀ y : R3, tetAffEquiv (prismTet1 A B C w) hdet y = ![(a:ℝ)*y 0, (b:ℝ)*y 1, (h:ℝ)*y 2] := by
      intro y; rw [tetAffEquiv_apply]; ext j; fin_cases j <;>
        simp [prismTet1, A, B, C, w, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    constructor
    · rintro ⟨y, ⟨h0, h1, h2, h3, h4⟩, rfl⟩
      rw [he]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨mul_nonneg hb.le h0, ?_, by nlinarith, mul_nonneg hh.le h3, by nlinarith⟩
      rw [mul_div_cancel_left₀ _ hb.ne', mul_div_cancel_left₀ _ ha.ne']; exact h1
    · rintro ⟨h0, h1, h2, h3, h4⟩
      refine ⟨![x 0 / a, x 1 / b, x 2 / h], ⟨div_nonneg h0 hb.le, h1, (div_le_one ha).mpr h2,
        div_nonneg h3 hh.le, (div_le_one hh).mpr h4⟩, ?_⟩
      rw [he]; ext j; fin_cases j <;> simp [mul_div_cancel₀, ha.ne', hb.ne', hh.ne']
  have hP_vol : polyDetVol P = 3 * (a : ℝ) * b * h := by
    have h1 : tetDet (prismTet1 A B C w) = (a : ℝ) * b * h := by
      unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [A, B, C, w, Matrix.of_apply]
    rw [hP.2.2, h1, abs_of_pos (by positivity)]; ring
  let L : AlgAffFun := ⟨![0, 1, 0], -(b / 2)⟩
  let R1 : Matrix (Fin 3) (Fin 3) ℝ := ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
  let b1 : R3 := ![(a : ℝ), (b : ℝ), 0]
  have h1 : IsAlgIso R1 b1 := ⟨isOrth_fin3 R1 (by simp [R1]) (by simp [R1]) (by simp [R1])
    (by simp [R1]) (by simp [R1]) (by simp [R1]),
    fun i j => by fin_cases i <;> fin_cases j <;> simp [R1, AlgReal.zero_mem, AlgReal.one_mem, AlgReal.neg_mem],
    fun i => by fin_cases i <;> simp [b1, a.2, b.2, AlgReal.zero_mem]⟩
  have happ1 : ∀ x : R3, applyIso R1 b1 x = ![(a:ℝ) - x 0, (b:ℝ) - x 1, x 2] := by
    intro x; ext j; fin_cases j <;> simp [applyIso, R1, b1, Fin.sum_univ_three] <;> ring
  have hQ := rectBox_props a (b / 2) h ha hb2 hh
  apply scissorsEq_of_cut hP.1 hQ.1 L h1 isAlgIso_id
  · rw [hP_vol, hQ.2.2, hb2_eq]; ring
  · rw [hP_U]
    apply dj_symm
    refine dj_of_linear_sep ![-(a : ℝ)⁻¹, (b : ℝ)⁻¹, 0] 0 1 (inv_ne_zero hb.ne') ?_ ?_
    · rintro y ⟨x, ⟨hx, _⟩, rfl⟩
      simp only [applyIso_id, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, neg_mul]
      have := hx.2.1; rw [div_eq_inv_mul, div_eq_inv_mul] at this; linarith
    · rintro y ⟨x, ⟨hx, _⟩, rfl⟩
      rw [happ1]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, neg_mul]
      have := hx.2.1
      have hkey : -((a:ℝ)⁻¹ * ((a:ℝ) - x 0)) + (b:ℝ)⁻¹ * ((b:ℝ) - x 1) = x 0 / a - x 1 / b := by
        field_simp [ha.ne', hb.ne']; ring
      linarith
  · rw [hP_U, hQ.2.1]
    rintro y ⟨x, ⟨⟨h0, h1', h2, h3, h4⟩, hL⟩, rfl⟩
    simp [L, AlgAffFun.eval, Fin.sum_univ_three] at hL
    rw [happ1]; simp only [boxSet, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hb2_eq]
    have hL' : (b : ℝ) / 2 ≤ x 1 := by rw [alg_coe_two] at hL; linarith
    have hx0 : 0 ≤ x 0 := by
      have := mul_le_mul_of_nonneg_right h1' ha.le; rw [div_mul_cancel₀ _ ha.ne'] at this
      exact le_trans (mul_nonneg (div_nonneg h0 hb.le) ha.le) this
    have hxb : x 1 ≤ b := by
      have hle : x 1 / b ≤ 1 := le_trans h1' ((div_le_one ha).mpr h2)
      exact (div_le_one hb).mp hle
    exact ⟨by linarith, by linarith, by linarith, by linarith, h3, h4⟩
  · rw [hP_U, hQ.2.1]
    rintro y ⟨x, ⟨⟨h0, h1', h2, h3, h4⟩, hL⟩, rfl⟩
    simp [L, AlgAffFun.eval, Fin.sum_univ_three] at hL
    have hL' : x 1 ≤ (b : ℝ) / 2 := by rw [alg_coe_two] at hL; linarith
    simp only [applyIso_id, boxSet, Set.mem_ofPred_eq, hb2_eq]
    have hx0 : 0 ≤ x 0 := by
      have := mul_le_mul_of_nonneg_right h1' ha.le; rw [div_mul_cancel₀ _ ha.ne'] at this
      exact le_trans (mul_nonneg (div_nonneg h0 hb.le) ha.le) this
    exact ⟨hx0, h2, h0, hL', h3, h4⟩

lemma rightTriPrism_to_canonBox (a b h : AlgReal) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hh : 0 < (h : ℝ)) :
    let A : R3 := ![0, 0, 0]; let B : R3 := ![(a : ℝ), 0, 0]
    let C : R3 := ![(a : ℝ), (b : ℝ), 0]; let w : R3 := ![0, 0, (h : ℝ)]
    have hdet : tetDet (prismTet1 A B C w) ≠ 0 := by
      have : tetDet (prismTet1 A B C w) = (a : ℝ) * b * h := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [A, B, C, w, Matrix.of_apply]
      rw [this]; positivity
    let P := mkPrismList A B C w (fun j => by fin_cases j <;> simp [A, AlgReal.zero_mem])
      (fun j => by fin_cases j <;> simp [B, a.2, AlgReal.zero_mem])
      (fun j => by fin_cases j <;> simp [C, a.2, b.2, AlgReal.zero_mem])
      (fun j => by fin_cases j <;> simp [w, h.2, AlgReal.zero_mem]) hdet
    ∃ (V : AlgReal) (hV : 0 ≤ (V : ℝ)), ScissorsEq P (canonBox V hV) := by
  intro A B C w hdet P
  have hb2 : 0 < ((b / 2 : AlgReal) : ℝ) := by change 0 < (b : ℝ) / ((2 : AlgReal) : ℝ); rw [alg_coe_two]; linarith
  exact ⟨a * (b / 2) * h, (mul_pos (mul_pos ha hb2) hh).le,
    scissorsEq_trans (rightTriPrism_to_rectBox a b h ha hb hh) (rectBox_to_canonBox a (b / 2) h ha hb2 hh)⟩

lemma prismU_eq_bary (A B C w : R3) (hdet : tetDet (prismTet1 A B C w) ≠ 0) :
    tetAffEquiv (prismTet1 A B C w) hdet '' unitPrismSet =
    { x : R3 | ∃ u v r : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
      x = fun j => (1 - u - v) * A j + u * B j + v * C j + r * w j } := by
  have he : ∀ y : R3, tetAffEquiv (prismTet1 A B C w) hdet y =
      fun j => (1 - y 0) * A j + (y 0 - y 1) * B j + y 1 * C j + y 2 * w j := by
    intro y; rw [tetAffEquiv_apply]; ext j
    simp [prismTet1, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  ext x; simp only [Set.mem_image, unitPrismSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨h0, h1, h2, h3, h4⟩, rfl⟩
    exact ⟨y 0 - y 1, y 1, y 2, by linarith, h0, by linarith, h3, h4, by rw [he]; ext j; ring⟩
  · rintro ⟨u, v, r, hu, hv, huv, hr0, hr1, hx⟩
    subst hx
    refine ⟨![u + v, v, r], ⟨by simpa using hv, by simp; linarith, by simp; linarith, by simpa using hr0, by simpa using hr1⟩, ?_⟩
    rw [he]; ext j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring


def pdot3 (u v : R3) : ℝ := ∑ j : Fin 3, u j * v j
def pcross3 (u v : R3) : R3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

lemma rightPrism_base_to_canonBox (L cx H h : AlgReal)
    (hL : 0 < (L : ℝ)) (hcx0 : 0 < (cx : ℝ)) (hcxL : (cx : ℝ) < L) (hH : 0 < (H : ℝ)) (hh : 0 < (h : ℝ)) :
    let A : R3 := ![0, 0, 0]; let B : R3 := ![(L : ℝ), 0, 0]
    let C : R3 := ![(cx : ℝ), (H : ℝ), 0]; let w : R3 := ![0, 0, (h : ℝ)]
    have hdet : tetDet (prismTet1 A B C w) ≠ 0 := by
      have : tetDet (prismTet1 A B C w) = (L : ℝ) * H * h := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [A, B, C, w, Matrix.of_apply]
      rw [this]; positivity
    let P := mkPrismList A B C w (fun j => by fin_cases j <;> simp [A, AlgReal.zero_mem])
      (fun j => by fin_cases j <;> simp [B, L.2, AlgReal.zero_mem])
      (fun j => by fin_cases j <;> simp [C, cx.2, H.2, AlgReal.zero_mem])
      (fun j => by fin_cases j <;> simp [w, h.2, AlgReal.zero_mem]) hdet
    ∃ (V : AlgReal) (hV : 0 ≤ (V : ℝ)), ScissorsEq P (canonBox V hV) := by
  intro A B C w hdet P
  have hP : pw P ∧ polyU P = tetAffEquiv (prismTet1 A B C w) hdet '' unitPrismSet ∧
      polyDetVol P = 3 * |tetDet (prismTet1 A B C w)| :=
    prismList_props A B C w _ _ _ rfl rfl rfl
  -- Split P at x 0 = cx into left rightTriPrism(cx, H, h) and right (reflection of rightTriPrism(L-cx, H, h))!
  let a1 : AlgReal := cx; let a2 : AlgReal := L - cx
  have ha1 : 0 < (a1 : ℝ) := hcx0
  have ha2 : 0 < (a2 : ℝ) := by change 0 < (L : ℝ) - (cx : ℝ); linarith
  let Q1 := mkPrismList ![0,0,0] ![(a1:ℝ),0,0] ![(a1:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)]
    (fun j => by fin_cases j <;> simp [AlgReal.zero_mem])
    (fun j => by fin_cases j <;> simp [a1.2, AlgReal.zero_mem])
    (fun j => by fin_cases j <;> simp [a1.2, H.2, AlgReal.zero_mem])
    (fun j => by fin_cases j <;> simp [h.2, AlgReal.zero_mem])
    (by have : tetDet (prismTet1 ![0,0,0] ![(a1:ℝ),0,0] ![(a1:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)]) = (a1:ℝ)*H*h := by
          unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
        rw [this]; positivity)
  let Q20 := mkPrismList ![0,0,0] ![(a2:ℝ),0,0] ![(a2:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)]
    (fun j => by fin_cases j <;> simp [AlgReal.zero_mem])
    (fun j => by fin_cases j <;> simp [a2.2, AlgReal.zero_mem])
    (fun j => by fin_cases j <;> simp [a2.2, H.2, AlgReal.zero_mem])
    (fun j => by fin_cases j <;> simp [h.2, AlgReal.zero_mem])
    (by have : tetDet (prismTet1 ![0,0,0] ![(a2:ℝ),0,0] ![(a2:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)]) = (a2:ℝ)*H*h := by
          unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
        rw [this]; positivity)
  let Rref : Matrix (Fin 3) (Fin 3) ℝ := ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  let bref : R3 := ![(L : ℝ), 0, 0]
  have href : IsAlgIso Rref bref := ⟨isOrth_fin3 Rref (by simp [Rref]) (by simp [Rref]) (by simp [Rref])
    (by simp [Rref]) (by simp [Rref]) (by simp [Rref]),
    fun i j => by fin_cases i <;> fin_cases j <;> simp [Rref, AlgReal.zero_mem, AlgReal.one_mem, AlgReal.neg_mem],
    fun i => by fin_cases i <;> simp [bref, L.2, AlgReal.zero_mem]⟩
  let Q2 := Q20.map (algIsoAct Rref bref href)
  have hQ1 : pw Q1 ∧ polyU Q1 = tetAffEquiv (prismTet1 ![0,0,0] ![(a1:ℝ),0,0] ![(a1:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)]) _ '' unitPrismSet ∧
      polyDetVol Q1 = 3 * |tetDet (prismTet1 ![0,0,0] ![(a1:ℝ),0,0] ![(a1:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)])| :=
    prismList_props ![0,0,0] ![(a1:ℝ),0,0] ![(a1:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)] _ _ _ rfl rfl rfl
  have hQ20 : pw Q20 ∧ polyU Q20 = tetAffEquiv (prismTet1 ![0,0,0] ![(a2:ℝ),0,0] ![(a2:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)]) _ '' unitPrismSet ∧
      polyDetVol Q20 = 3 * |tetDet (prismTet1 ![0,0,0] ![(a2:ℝ),0,0] ![(a2:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)])| :=
    prismList_props ![0,0,0] ![(a2:ℝ),0,0] ![(a2:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)] _ _ _ rfl rfl rfl
  have hdj12 : ∀ u ∈ Q1, ∀ v ∈ Q2, dj (tetSet u.1) (tetSet v.1) := by
    intro u hu v hv
    have hu_sub : tetSet u.1 ⊆ polyU Q1 := Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hu
    have hv_sub : tetSet v.1 ⊆ polyU Q2 := Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hv
    refine dj_subset hu_sub hv_sub (dj_of_linear_sep ![1, 0, 0] (-(cx : ℝ)) 0 one_ne_zero ?_ ?_)
    · intro x hx; rw [hQ1.2.1, prismU_eq_bary] at hx
      obtain ⟨u', v', r', hu', hv', huv', _, _, rfl⟩ := hx
      simp [Fin.sum_univ_three, a1]; nlinarith
    · intro y hy; rw [polyU_map_iso, hQ20.2.1, prismU_eq_bary] at hy
      obtain ⟨x, ⟨u', v', r', hu', hv', huv', _, _, rfl⟩, rfl⟩ := hy
      simp [Fin.sum_univ_three, applyIso, Rref, bref, a2]; nlinarith
  have hpwQ : pw (Q1 ++ Q2) := pw_append hQ1.1 (pw_map_iso href hQ20.1) hdj12
  have hsubQ : polyU (Q1 ++ Q2) ⊆ polyU P := by
    rw [polyU_append, hP.2.1, prismU_eq_bary]
    refine Set.union_subset ?_ ?_
    · intro x hx; rw [hQ1.2.1, prismU_eq_bary] at hx
      obtain ⟨u', v', r', hu', hv', huv', hr0, hr1, rfl⟩ := hx
      refine ⟨u' * cx / L, v', r', by positivity, hv', ?_, hr0, hr1, ?_⟩
      · have : u' * cx / L ≤ u' := by rw [div_le_iff₀ hL]; nlinarith
        linarith
      · ext j; fin_cases j <;> simp [A, B, C, w, a1]
        field_simp [hL.ne']
    · intro y hy; rw [polyU_map_iso, hQ20.2.1, prismU_eq_bary] at hy
      obtain ⟨x, ⟨u', v', r', hu', hv', huv', hr0, hr1, rfl⟩, rfl⟩ := hy
      refine ⟨(1 - u' - v') + u' * cx / L, v', r', ?_, hv', ?_, hr0, hr1, ?_⟩
      · have : 0 ≤ u' * cx / L := by positivity
        linarith
      · have : u' * cx / L ≤ u' := by rw [div_le_iff₀ hL]; nlinarith
        linarith
      · ext j; fin_cases j <;> simp [applyIso, Rref, bref, A, B, C, w, a2, Fin.sum_univ_three]
        field_simp [hL.ne']; ring
  have hvolQ : polyDetVol (Q1 ++ Q2) = polyDetVol P := by
    rw [polyDetVol_append, polyDetVol_map_iso, hQ1.2.2, hQ20.2.2, hP.2.2]
    have hdP : tetDet (prismTet1 A B C w) = (L : ℝ) * H * h := by
      unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [A, B, C, w, Matrix.of_apply]
    have hd1 : tetDet (prismTet1 ![0,0,0] ![(a1:ℝ),0,0] ![(a1:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)]) = (a1:ℝ)*H*h := by
      unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
    have hd2 : tetDet (prismTet1 ![0,0,0] ![(a2:ℝ),0,0] ![(a2:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)]) = (a2:ℝ)*H*h := by
      unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
    rw [hdP, hd1, hd2, abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hsub : ((a2 : AlgReal) : ℝ) = (L : ℝ) - (cx : ℝ) := rfl
    rw [hsub]; simp only [a1]; ring
  have hUeq : polyU P = polyU (Q1 ++ Q2) := (polyU_eq_of_subset_of_vol_eq hpwQ hP.1 hsubQ hvolQ).symm
  obtain ⟨V1, hV1, hsc1⟩ := rightTriPrism_to_canonBox a1 H h ha1 hH hh
  obtain ⟨V2, hV2, hsc20⟩ := rightTriPrism_to_canonBox a2 H h ha2 hH hh
  have hsc2 : ScissorsEq Q2 (canonBox V2 hV2) :=
    scissorsEq_trans (scissorsEq_symm (scissorsEq_iso href hQ20.1)) hsc20
  let bsh : R3 := ![0, 0, (V1 : ℝ)]
  have hbsh : IsAlgIso 1 bsh := isAlgIso_trans bsh (fun i => by fin_cases i <;> simp [bsh, V1.2, AlgReal.zero_mem])
  have hsc2_sh : ScissorsEq Q2 ((canonBox V2 hV2).map (algIsoAct 1 bsh hbsh)) :=
    scissorsEq_trans hsc2 (scissorsEq_iso hbsh (canonBox_props V2 hV2).1)
  have hdj_box : ∀ u ∈ canonBox V1 hV1, ∀ v ∈ (canonBox V2 hV2).map (algIsoAct 1 bsh hbsh),
      dj (tetSet u.1) (tetSet v.1) := by
    intro u hu v hv
    by_cases h1p : 0 < (V1 : ℝ)
    · by_cases h2p : 0 < (V2 : ℝ)
      · have hu_s : tetSet u.1 ⊆ boxSet 1 1 V1 := by
          rw [← canonBox_polyU_pos V1 h1p]; exact Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hu
        have hv_s : tetSet v.1 ⊆ applyIso 1 bsh '' boxSet 1 1 V2 := by
          rw [← canonBox_polyU_pos V2 h2p, ← polyU_map_iso hbsh]
          exact Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hv
        refine dj_subset hu_s hv_s (dj_of_linear_sep ![0, 0, 1] (-(V1 : ℝ)) 2 one_ne_zero ?_ ?_)
        · intro x hx; simp [Fin.sum_univ_three]; linarith [hx.2.2.2.2.2]
        · rintro y ⟨z, hz, rfl⟩; have hy2 : applyIso 1 bsh z 2 = z 2 + V1 := by simp [applyIso, Matrix.one_apply, bsh]
          simp [Fin.sum_univ_three, hy2]; linarith [hz.2.2.2.2.1]
      · have : canonBox V2 hV2 = [] := by unfold canonBox; rw [dif_neg h2p]
        rw [this] at hv; simp at hv
    · have : canonBox V1 hV1 = [] := by unfold canonBox; rw [dif_neg h1p]
      rw [this] at hu; simp at hu
  refine ⟨V1 + V2, add_nonneg hV1 hV2, ?_⟩
  exact scissorsEq_trans (scissorsEq_of_union_eq hP.1 hUeq)
    (scissorsEq_trans (scissorsEq_append hsc1 hsc2_sh hdj12 hdj_box) (scissorsEq_symm (canonBox_add V1 V2 hV1 hV2)))

lemma rightPrism_to_canonBox (A B C w : R3)
    (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal) (hC : ∀ j, C j ∈ AlgReal) (hw : ∀ j, w j ∈ AlgReal)
    (hdet : tetDet (prismTet1 A B C w) ≠ 0)
    (hBw : pdot3 (fun j => B j - A j) w = 0) (hCw : pdot3 (fun j => C j - A j) w = 0) :
    ∃ (V : AlgReal) (hV : 0 ≤ (V : ℝ)),
      ScissorsEq (mkPrismList A B C w hA hB hC hw hdet) (canonBox V hV) := by
  -- Helper: given A' B' C' with longest side B'-A', construct K-isometry to rightPrism_base!
  have hmain : ∀ (A' B' C' : R3)
      (hA' : ∀ j, A' j ∈ AlgReal) (hB' : ∀ j, B' j ∈ AlgReal) (hC' : ∀ j, C' j ∈ AlgReal)
      (hd' : tetDet (prismTet1 A' B' C' w) ≠ 0)
      (hB'w : pdot3 (fun j => B' j - A' j) w = 0) (hC'w : pdot3 (fun j => C' j - A' j) w = 0),
      pdot3 (fun j => C' j - A' j) (fun j => C' j - A' j) ≤ pdot3 (fun j => B' j - A' j) (fun j => B' j - A' j) →
      pdot3 (fun j => C' j - B' j) (fun j => C' j - B' j) ≤ pdot3 (fun j => B' j - A' j) (fun j => B' j - A' j) →
      ∃ (V : AlgReal) (hV : 0 ≤ (V : ℝ)),
        ScissorsEq (mkPrismList A' B' C' w hA' hB' hC' hw hd') (canonBox V hV) := by
    intro A' B' C' hA' hB' hC' hd' hB'w hC'w hmax1 hmax2
    let u : R3 := fun j => B' j - A' j
    let v : R3 := fun j => C' j - A' j
    have hu_nz : 0 < pdot3 u u := by
      have hnn : 0 ≤ pdot3 u u := Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
      refine lt_of_le_of_ne hnn fun h0 => hd' ?_
      have hu0 : ∀ j, u j = 0 := fun j => by
        have hle : u j * u j ≤ 0 := by
          have := Finset.single_le_sum (f := fun k : Fin 3 => u k * u k) (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ j)
          dsimp only [pdot3] at h0; linarith
        nlinarith [mul_self_nonneg (u j)]
      unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [Matrix.of_apply, hu0 0, hu0 1, hu0 2, show ∀ j, B' j - A' j = u j from fun _ => rfl]
    have hv_nz : 0 < pdot3 v v := by
      have hnn : 0 ≤ pdot3 v v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
      refine lt_of_le_of_ne hnn fun h0 => hd' ?_
      have hv0 : ∀ j, v j = 0 := fun j => by
        have hle : v j * v j ≤ 0 := by
          have := Finset.single_le_sum (f := fun k : Fin 3 => v k * v k) (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ j)
          dsimp only [pdot3] at h0; linarith
        nlinarith [mul_self_nonneg (v j)]
      unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [Matrix.of_apply, hv0 0, hv0 1, hv0 2, show ∀ j, C' j - A' j = v j from fun _ => rfl]
    have hcb_nz : 0 < pdot3 (fun j => C' j - B' j) (fun j => C' j - B' j) := by
      have hnn : 0 ≤ pdot3 (fun j => C' j - B' j) (fun j => C' j - B' j) := Finset.sum_nonneg fun j _ => mul_self_nonneg _
      refine lt_of_le_of_ne hnn fun h0 => hd' ?_
      have hcb0 : ∀ j, C' j = B' j := fun j => by
        have hle : (C' j - B' j) * (C' j - B' j) ≤ 0 := by
          have := Finset.single_le_sum (f := fun k : Fin 3 => (C' k - B' k) * (C' k - B' k)) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
          dsimp only [pdot3] at h0; linarith
        nlinarith [mul_self_nonneg (C' j - B' j)]
      unfold tetDet prismTet1; rw [Matrix.det_fin_three]
      simp [Matrix.of_apply, hcb0 0, hcb0 1, hcb0 2]; ring
    have hw_nz : 0 < pdot3 w w := by
      have hnn : 0 ≤ pdot3 w w := Finset.sum_nonneg fun j _ => mul_self_nonneg (w j)
      refine lt_of_le_of_ne hnn fun h0 => hd' ?_
      have hw0 : ∀ j, w j = 0 := fun j => by
        have hle : w j * w j ≤ 0 := by
          have := Finset.single_le_sum (f := fun k : Fin 3 => w k * w k) (fun k _ => mul_self_nonneg (w k)) (Finset.mem_univ j)
          dsimp only [pdot3] at h0; linarith
        nlinarith [mul_self_nonneg (w j)]
      unfold tetDet prismTet1; rw [Matrix.det_fin_three]
      simp [Matrix.of_apply, hw0 0, hw0 1, hw0 2]; ring
    have hu_alg : ∀ j, u j ∈ AlgReal := fun j => AlgReal.sub_mem (hB' j) (hA' j)
    have hv_alg : ∀ j, v j ∈ AlgReal := fun j => AlgReal.sub_mem (hC' j) (hA' j)
    let Lsq : AlgReal := ⟨pdot3 u u, AlgReal.sum_mem fun j _ => AlgReal.mul_mem (hu_alg j) (hu_alg j)⟩
    let hsq : AlgReal := ⟨pdot3 w w, AlgReal.sum_mem fun j _ => AlgReal.mul_mem (hw j) (hw j)⟩
    let L : AlgReal := ⟨Real.sqrt (Lsq : ℝ), sqrt_mem_algReal hu_nz.le⟩
    let h : AlgReal := ⟨Real.sqrt (hsq : ℝ), sqrt_mem_algReal hw_nz.le⟩
    have hL : 0 < (L : ℝ) := Real.sqrt_pos.mpr hu_nz
    have hh : 0 < (h : ℝ) := Real.sqrt_pos.mpr hw_nz
    have hL2 : (L : ℝ) ^ 2 = pdot3 u u := Real.sq_sqrt hu_nz.le
    have hh2 : (h : ℝ) ^ 2 = pdot3 w w := Real.sq_sqrt hw_nz.le
    let e1 : R3 := fun j => u j / L
    let e3 : R3 := fun j => w j / h
    let e20 : R3 := pcross3 e3 e1
    have he1_1 : pdot3 e1 e1 = 1 := by
      simp only [pdot3, e1, Fin.sum_univ_three]; field_simp [hL.ne']
      simp only [pdot3, Fin.sum_univ_three] at hL2; linarith
    have he3_1 : pdot3 e3 e3 = 1 := by
      simp only [pdot3, e3, Fin.sum_univ_three]; field_simp [hh.ne']
      simp only [pdot3, Fin.sum_univ_three] at hh2; linarith
    have he13 : pdot3 e1 e3 = 0 := by
      simp only [pdot3, e1, e3, Fin.sum_univ_three]; field_simp [hL.ne', hh.ne']
      simp only [pdot3, Fin.sum_univ_three] at hB'w; linarith
    have he20_1 : pdot3 e20 e20 = 1 := by
      have hlag : pdot3 e20 e20 = pdot3 e3 e3 * pdot3 e1 e1 - (pdot3 e1 e3) ^ 2 := by
        simp only [pdot3, e20, pcross3, Fin.sum_univ_three]; ring
      rw [hlag, he3_1, he1_1, he13]; norm_num
    have he120 : pdot3 e1 e20 = 0 := by simp only [pdot3, e20, pcross3, Fin.sum_univ_three]; ring
    have he320 : pdot3 e3 e20 = 0 := by simp only [pdot3, e20, pcross3, Fin.sum_univ_three]; ring
    let H0 : ℝ := pdot3 v e20
    have hH0_ne : H0 ≠ 0 := by
      intro h0
      have hv_eq : v = fun j => pdot3 v e1 * e1 j := by
        -- e1, e20, e3 is an orthonormal basis so v = (v·e1)e1 + (v·e20)e20 + (v·e3)e3!
        -- Actually check directly: pdot3 v e3 = 0, pdot3 v e20 = 0, and det(e1, e20, e3) = 1!
        have hv3 : pdot3 v e3 = 0 := by
          simp only [pdot3, e3, Fin.sum_univ_three]; field_simp [hh.ne']
          simp only [pdot3, Fin.sum_univ_three] at hC'w; linarith
        let Qm : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e1, e20, e3]
        have hQorth : IsOrthogonal Qm.transpose := by
          apply isOrth_fin3 Qm.transpose
          all_goals simp only [Qm, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          · simpa [pdot3, Fin.sum_univ_three] using he1_1
          · simpa [pdot3, Fin.sum_univ_three] using he20_1
          · simpa [pdot3, Fin.sum_univ_three] using he3_1
          · simpa [pdot3, Fin.sum_univ_three] using he120
          · simpa [pdot3, Fin.sum_univ_three] using he13
          · have : e20 0 * e3 0 + e20 1 * e3 1 + e20 2 * e3 2 = pdot3 e3 e20 := by simp [pdot3, Fin.sum_univ_three]; ring
            rw [this, he320]
        have hQmul : Qm.transpose * Qm = 1 := isOrth_transpose hQorth
        have hQv : Qm.mulVec v = ![pdot3 v e1, 0, 0] := by
          ext i; fin_cases i
          · simp [Qm, Matrix.mulVec, dotProduct, pdot3, Fin.sum_univ_three]; ring
          · simp [Qm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp only [H0, pdot3, Fin.sum_univ_three] at h0; linarith
          · simp [Qm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp only [pdot3, Fin.sum_univ_three] at hv3; linarith
        have h1 : Qm.transpose.mulVec (Qm.mulVec v) = v := by rw [Matrix.mulVec_mulVec, hQmul, Matrix.one_mulVec]
        rw [hQv] at h1; conv_lhs => rw [← h1]
        ext j; simp [Qm, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      apply hd'
      unfold tetDet prismTet1; rw [Matrix.det_fin_three]
      have hB'eq : ∀ j, B' j - A' j = (L : ℝ) * e1 j := fun j => by simp [e1, u, mul_div_cancel₀ _ hL.ne']
      have hC'eq : ∀ j, C' j - A' j = pdot3 v e1 * e1 j := fun j => congrFun hv_eq j
      have hweq : ∀ j, C' j + w j - A' j = pdot3 v e1 * e1 j + w j := fun j => by linarith [hC'eq j]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, hB'eq, hC'eq, hweq]; ring
    let sgn : ℝ := if 0 < H0 then 1 else -1
    have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    let e2 : R3 := fun j => sgn * e20 j
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e1, e2, e3]
    let b : R3 := fun i => -(∑ j : Fin 3, R i j * A' j)
    have he1_alg : ∀ j, e1 j ∈ AlgReal := fun j => AlgReal.div_mem (hu_alg j) L.2
    have he3_alg : ∀ j, e3 j ∈ AlgReal := fun j => AlgReal.div_mem (hw j) h.2
    have he2_alg : ∀ j, e2 j ∈ AlgReal := fun j => by
      have hs : sgn ∈ AlgReal := by dsimp only [sgn]; split_ifs; exact AlgReal.one_mem; exact AlgReal.neg_mem AlgReal.one_mem
      have h20 : e20 j ∈ AlgReal := by
        fin_cases j <;> simp [e20, pcross3] <;>
          exact AlgReal.sub_mem (AlgReal.mul_mem (he3_alg _) (he1_alg _)) (AlgReal.mul_mem (he3_alg _) (he1_alg _))
      exact AlgReal.mul_mem hs h20
    have hRorth : IsOrthogonal R := by
      have hRt : IsOrthogonal R.transpose := by
        apply isOrth_fin3 R.transpose
        all_goals simp only [R, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e2]
        · simpa [pdot3, Fin.sum_univ_three] using he1_1
        · have : sgn * e20 0 * (sgn * e20 0) + sgn * e20 1 * (sgn * e20 1) + sgn * e20 2 * (sgn * e20 2) =
              (sgn * sgn) * pdot3 e20 e20 := by simp [pdot3, Fin.sum_univ_three]; ring
          rw [this, hsgn2, he20_1, mul_one]
        · simpa [pdot3, Fin.sum_univ_three] using he3_1
        · have : e1 0 * (sgn * e20 0) + e1 1 * (sgn * e20 1) + e1 2 * (sgn * e20 2) = sgn * pdot3 e1 e20 := by
            simp [pdot3, Fin.sum_univ_three]; ring
          rw [this, he120, mul_zero]
        · simpa [pdot3, Fin.sum_univ_three] using he13
        · have : sgn * e20 0 * e3 0 + sgn * e20 1 * e3 1 + sgn * e20 2 * e3 2 = sgn * pdot3 e3 e20 := by
            simp [pdot3, Fin.sum_univ_three]; ring
          rw [this, he320, mul_zero]
      exact isOrth_transpose hRt
    have hiso : IsAlgIso R b := ⟨hRorth,
      fun i j => by fin_cases i <;> simp [R, he1_alg, he2_alg, he3_alg],
      fun i => AlgReal.neg_mem (AlgReal.sum_mem fun j _ => AlgReal.mul_mem
        (by fin_cases i <;> simp [R, he1_alg, he2_alg, he3_alg]) (hA' j))⟩
    let cx : AlgReal := ⟨pdot3 v e1, AlgReal.sum_mem fun j _ => AlgReal.mul_mem (hv_alg j) (he1_alg j)⟩
    let H : AlgReal := ⟨pdot3 v e2, AlgReal.sum_mem fun j _ => AlgReal.mul_mem (hv_alg j) (he2_alg j)⟩
    have hH : 0 < (H : ℝ) := by
      have hHeq : (H : ℝ) = sgn * H0 := by simp [H, e2, H0, pdot3, Fin.sum_univ_three]; ring
      rw [hHeq]; dsimp only [sgn]; split_ifs with hpos
      · linarith
      · have hneg : H0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hH0_ne
        linarith
    have hcx0 : 0 < (cx : ℝ) := by
      have hdot : 2 * pdot3 v u = pdot3 u u + pdot3 v v - pdot3 (fun j => C' j - B' j) (fun j => C' j - B' j) := by
        simp [pdot3, u, v, Fin.sum_univ_three]; ring
      have hpos_vu : 0 < pdot3 v u := by linarith [hv_nz, hmax2]
      have hcxeq : (cx : ℝ) = pdot3 v u / L := by simp [cx, e1, pdot3, Fin.sum_univ_three]; field_simp [hL.ne']
      rw [hcxeq]; exact div_pos hpos_vu hL
    have hcxL : (cx : ℝ) < L := by
      have hdot : 2 * (pdot3 u u - pdot3 v u) = pdot3 u u + pdot3 (fun j => C' j - B' j) (fun j => C' j - B' j) - pdot3 v v := by
        simp [pdot3, u, v, Fin.sum_univ_three]; ring
      have hpos_d : 0 < pdot3 u u - pdot3 v u := by linarith [hcb_nz, hmax1]
      have hcxeq : (L : ℝ) - cx = (pdot3 u u - pdot3 v u) / L := by
        simp only [cx, e1, pdot3, Fin.sum_univ_three]; field_simp [hL.ne']; simp only [pdot3, Fin.sum_univ_three] at hL2; linarith
      have : 0 < (L : ℝ) - cx := by rw [hcxeq]; exact div_pos hpos_d hL
      linarith
    -- Check iso images of A', B', C', A'+w, B'+w, C'+w!
    have hiso_A : applyIso R b A' = ![0, 0, 0] := by ext i; fin_cases i <;> simp [applyIso, b]
    have hiso_diff : ∀ x : R3, applyIso R b x = fun i => pdot3 (fun j => x j - A' j) (![e1, e2, e3] i) := by
      intro x; ext i; simp [applyIso, b, R, pdot3, Fin.sum_univ_three]; ring
    have hiso_B : applyIso R b B' = ![(L : ℝ), 0, 0] := by
      rw [hiso_diff]; ext i; fin_cases i
      · change pdot3 u e1 = L
        simp only [pdot3, e1, Fin.sum_univ_three]; field_simp [hL.ne']
        simp only [pdot3, Fin.sum_univ_three] at hL2; linarith
      · change pdot3 u e2 = 0
        have : pdot3 u e2 = (L : ℝ) * pdot3 e1 e2 := by simp [pdot3, e1, Fin.sum_univ_three]; field_simp [hL.ne']
        have h12 : pdot3 e1 e2 = 0 := by
          have : pdot3 e1 e2 = sgn * pdot3 e1 e20 := by simp [pdot3, e2, Fin.sum_univ_three]; ring
          rw [this, he120, mul_zero]
        rw [this, h12, mul_zero]
      · change pdot3 u e3 = 0
        simp only [pdot3, e3, Fin.sum_univ_three]; field_simp [hh.ne']
        simp only [pdot3, Fin.sum_univ_three] at hB'w; linarith
    have hiso_C : applyIso R b C' = ![(cx : ℝ), (H : ℝ), 0] := by
      rw [hiso_diff]; ext i; fin_cases i
      · rfl
      · rfl
      · change pdot3 v e3 = 0
        simp only [pdot3, e3, Fin.sum_univ_three]; field_simp [hh.ne']
        simp only [pdot3, Fin.sum_univ_three] at hC'w; linarith
    have hiso_w : ∀ x : R3, applyIso R b (fun j => x j + w j) = fun i => applyIso R b x i + (![0, 0, (h : ℝ)] : R3) i := by
      intro x; ext i
      have hlin : applyIso R b (fun j => x j + w j) i - applyIso R b x i = pdot3 w (![e1, e2, e3] i) := by
        simp [applyIso, b, R, pdot3, Fin.sum_univ_three]; ring
      have hw_dot : pdot3 w (![e1, e2, e3] i) = (![0, 0, (h : ℝ)] : R3) i := by
        fin_cases i
        · change pdot3 w e1 = 0
          simp only [pdot3, e1, u, Fin.sum_univ_three]; field_simp [hL.ne']
          simp only [pdot3, Fin.sum_univ_three] at hB'w; ring_nf at hB'w ⊢; linarith
        · change pdot3 w e2 = 0
          have : pdot3 w e2 = sgn * (h : ℝ) * pdot3 e3 e20 := by
            simp [pdot3, e2, e3, Fin.sum_univ_three]; field_simp [hh.ne']
          rw [this, he320, mul_zero]
        · change pdot3 w e3 = (h : ℝ)
          simp only [pdot3, e3, Fin.sum_univ_three]; field_simp [hh.ne']
          simp only [pdot3, Fin.sum_univ_three] at hh2; ring_nf at hh2 ⊢; linarith
      linarith
    -- Therefore (mkPrismList A' B' C' w).map (algIsoAct R b hiso) has the EXACT same tets as rightPrism_base!
    obtain ⟨V, hV, hsc_base⟩ := rightPrism_base_to_canonBox L cx H h hL hcx0 hcxL hH hh
    refine ⟨V, hV, ?_⟩
    have hP' := mkPrismList_props A' B' C' w hA' hB' hC' hw hd'
    refine scissorsEq_trans (scissorsEq_iso hiso hP'.1) (scissorsEq_trans ?_ hsc_base)
    apply scissorsEq_of_union_eq (pw_map_iso hiso hP'.1)
    have hmap_eq : ∀ t1 t2 t3, (mkPrismList A' B' C' w hA' hB' hC' hw hd' = [t1, t2, t3]) →
        ((mkPrismList A' B' C' w hA' hB' hC' hw hd').map (algIsoAct R b hiso)).map Subtype.val =
        (mkPrismList ![0,0,0] ![(L:ℝ),0,0] ![(cx:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)]
          (fun j => by fin_cases j <;> simp [AlgReal.zero_mem])
          (fun j => by fin_cases j <;> simp [L.2, AlgReal.zero_mem])
          (fun j => by fin_cases j <;> simp [cx.2, H.2, AlgReal.zero_mem])
          (fun j => by fin_cases j <;> simp [h.2, AlgReal.zero_mem])
          (by have : tetDet (prismTet1 ![0,0,0] ![(L:ℝ),0,0] ![(cx:ℝ),(H:ℝ),0] ![0,0,(h:ℝ)]) = (L:ℝ)*H*h := by
                unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
              rw [this]; positivity)).map Subtype.val := by
      intro _ _ _ _
      simp only [mkPrismList, List.map_cons, List.map_nil, algIsoAct]
      refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))
      · funext i; fin_cases i <;> simp [applyIsoTet, prismTet1, hiso_A, hiso_B, hiso_C, hiso_w]
      · funext i; fin_cases i <;> simp [applyIsoTet, prismTet2, hiso_A, hiso_B, hiso_C, hiso_w]
      · funext i; fin_cases i <;> simp [applyIsoTet, prismTet3, hiso_A, hiso_B, hiso_C, hiso_w]
    have hmeq := hmap_eq _ _ _ rfl
    ext x; simp only [polyU, Set.mem_iUnion, exists_prop]
    have hiff : ∀ (L1 L2 : List AlgTetR), L1.map Subtype.val = L2.map Subtype.val →
        ((∃ t ∈ L1, x ∈ tetSet t.1) ↔ (∃ t ∈ L2, x ∈ tetSet t.1)) := by
      intro L1 L2 hL12; constructor
      · rintro ⟨t, ht, hx⟩
        have : t.1 ∈ L2.map Subtype.val := hL12 ▸ List.mem_map_of_mem ht
        rcases List.mem_map.mp this with ⟨s, hs, hst⟩; exact ⟨s, hs, hst ▸ hx⟩
      · rintro ⟨t, ht, hx⟩
        have : t.1 ∈ L1.map Subtype.val := hL12.symm ▸ List.mem_map_of_mem ht
        rcases List.mem_map.mp this with ⟨s, hs, hst⟩; exact ⟨s, hs, hst ▸ hx⟩
    exact hiff _ _ hmeq
  -- Choose permutation of (A, B, C) with longest first side!
  let dAB := pdot3 (fun j => B j - A j) (fun j => B j - A j)
  let dBC := pdot3 (fun j => C j - B j) (fun j => C j - B j)
  let dCA := pdot3 (fun j => A j - C j) (fun j => A j - C j)
  have hsym : ∀ u v : R3, pdot3 (fun j => u j - v j) (fun j => u j - v j) =
      pdot3 (fun j => v j - u j) (fun j => v j - u j) := fun u v => by
    simp [pdot3, Fin.sum_univ_three]; ring
  have hP := mkPrismList_props A B C w hA hB hC hw hdet
  by_cases h1 : dCA ≤ dAB ∧ dBC ≤ dAB
  · exact hmain A B C hA hB hC hdet hBw hCw (by have := h1.1; dsimp only [dCA, dAB] at this; rwa [hsym] at this) h1.2
  · by_cases h2 : dAB ≤ dBC ∧ dCA ≤ dBC
    · have hd' : tetDet (prismTet1 B C A w) ≠ 0 := by
        have : tetDet (prismTet1 B C A w) = tetDet (prismTet1 A B C w) := by
          unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply]; ring
        rw [this]; exact hdet
      have h1w : pdot3 (fun j => C j - B j) w = 0 := by
        have : pdot3 (fun j => C j - B j) w = pdot3 (fun j => C j - A j) w - pdot3 (fun j => B j - A j) w := by
          simp [pdot3, Fin.sum_univ_three]; ring
        linarith
      have h2w : pdot3 (fun j => A j - B j) w = 0 := by
        have : pdot3 (fun j => A j - B j) w = -pdot3 (fun j => B j - A j) w := by simp [pdot3, Fin.sum_univ_three]; ring
        linarith
      obtain ⟨V, hV, hsc⟩ := hmain B C A hB hC hA hd' h1w h2w (by have := h2.1; dsimp only [dAB, dBC] at this; rwa [hsym] at this) h2.2
      have hP2 := mkPrismList_props B C A w hB hC hA hw hd'
      refine ⟨V, hV, scissorsEq_trans (scissorsEq_of_union_eq hP.1 ?_) hsc⟩
      rw [hP.2.1, hP2.2.1, prismU_eq_bary, prismU_eq_bary]; ext x; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨u,v,r,hu,hv,huv,hr0,hr1,hx⟩ => ⟨v, 1-u-v, r, hv, by linarith, by linarith, hr0, hr1, by rw [hx]; ext j; ring⟩,
             fun ⟨u,v,r,hu,hv,huv,hr0,hr1,hx⟩ => ⟨1-u-v, u, r, by linarith, hu, by linarith, hr0, hr1, by rw [hx]; ext j; ring⟩⟩
    · have h3 : dAB ≤ dCA ∧ dBC ≤ dCA := by
        have h1' : dAB < dCA ∨ dAB < dBC := by by_contra hc; push Not at hc; exact h1 ⟨hc.1, hc.2⟩
        have h2' : dBC < dAB ∨ dBC < dCA := by by_contra hc; push Not at hc; exact h2 ⟨hc.1, hc.2⟩
        rcases h1' with h | h <;> rcases h2' with h' | h' <;> exact ⟨by linarith, by linarith⟩
      have hd' : tetDet (prismTet1 C A B w) ≠ 0 := by
        have : tetDet (prismTet1 C A B w) = tetDet (prismTet1 A B C w) := by
          unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply]; ring
        rw [this]; exact hdet
      have h1w : pdot3 (fun j => A j - C j) w = 0 := by
        have : pdot3 (fun j => A j - C j) w = -pdot3 (fun j => C j - A j) w := by simp [pdot3, Fin.sum_univ_three]; ring
        linarith
      have h2w : pdot3 (fun j => B j - C j) w = 0 := by
        have : pdot3 (fun j => B j - C j) w = pdot3 (fun j => B j - A j) w - pdot3 (fun j => C j - A j) w := by
          simp [pdot3, Fin.sum_univ_three]; ring
        linarith
      obtain ⟨V, hV, hsc⟩ := hmain C A B hC hA hB hd' h1w h2w
        (by have := h3.2; dsimp only [dBC, dCA] at this; rwa [hsym] at this)
        h3.1
      have hP2 := mkPrismList_props C A B w hC hA hB hw hd'
      refine ⟨V, hV, scissorsEq_trans (scissorsEq_of_union_eq hP.1 ?_) hsc⟩
      rw [hP.2.1, hP2.2.1, prismU_eq_bary, prismU_eq_bary]; ext x; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨u,v,r,hu,hv,huv,hr0,hr1,hx⟩ => ⟨1-u-v, u, r, by linarith, hu, by linarith, hr0, hr1, by rw [hx]; ext j; ring⟩,
             fun ⟨u,v,r,hu,hv,huv,hr0,hr1,hx⟩ => ⟨v, 1-u-v, r, hv, by linarith, by linarith, hr0, hr1, by rw [hx]; ext j; ring⟩⟩

/-! ### Section 4c: Oblique prisms to canonical boxes -/

def prismSpread (A B C w : R3) : ℝ :=
  max (pdot3 A w) (max (pdot3 B w) (pdot3 C w)) - min (pdot3 A w) (min (pdot3 B w) (pdot3 C w))

lemma pdot3_w_pos_of_prismDet {A B C w : R3} (hdet : tetDet (prismTet1 A B C w) ≠ 0) :
    0 < pdot3 w w := by
  have hnn : 0 ≤ pdot3 w w := Finset.sum_nonneg fun j _ => mul_self_nonneg (w j)
  refine lt_of_le_of_ne hnn fun h0 => hdet ?_
  have hw0 : ∀ j, w j = 0 := fun j => by
    have hle : w j * w j ≤ 0 := by
      have := Finset.single_le_sum (f := fun k : Fin 3 => w k * w k) (fun k _ => mul_self_nonneg (w k)) (Finset.mem_univ j)
      dsimp only [pdot3] at h0; linarith
    nlinarith [mul_self_nonneg (w j)]
  unfold tetDet prismTet1; rw [Matrix.det_fin_three]; simp [Matrix.of_apply, hw0 0, hw0 1, hw0 2]; ring

lemma alg_max_mem {x y : ℝ} (hx : x ∈ AlgReal) (hy : y ∈ AlgReal) : max x y ∈ AlgReal := by
  by_cases h : x ≤ y
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left (le_of_not_ge h)]; exact hx

lemma obliquePrism_small_spread_to_right (A B C w : R3)
    (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal) (hC : ∀ j, C j ∈ AlgReal) (hw : ∀ j, w j ∈ AlgReal)
    (hdet : tetDet (prismTet1 A B C w) ≠ 0)
    (hsp : prismSpread A B C w < pdot3 w w) :
    ∃ (V : AlgReal) (hV : 0 ≤ (V : ℝ)),
      ScissorsEq (mkPrismList A B C w hA hB hC hw hdet) (canonBox V hV) := by
  have hww : 0 < pdot3 w w := pdot3_w_pos_of_prismDet hdet
  have hww_alg : pdot3 w w ∈ AlgReal := AlgReal.sum_mem fun j _ => AlgReal.mul_mem (hw j) (hw j)
  have hAw_alg : pdot3 A w ∈ AlgReal := AlgReal.sum_mem fun j _ => AlgReal.mul_mem (hA j) (hw j)
  have hBw_alg : pdot3 B w ∈ AlgReal := AlgReal.sum_mem fun j _ => AlgReal.mul_mem (hB j) (hw j)
  have hCw_alg : pdot3 C w ∈ AlgReal := AlgReal.sum_mem fun j _ => AlgReal.mul_mem (hC j) (hw j)
  let c0 : ℝ := max (pdot3 A w) (max (pdot3 B w) (pdot3 C w))
  have hc0_alg : c0 ∈ AlgReal := alg_max_mem hAw_alg (alg_max_mem hBw_alg hCw_alg)
  let proj : R3 → R3 := fun X j => X j + ((c0 - pdot3 X w) / pdot3 w w) * w j
  let A' := proj A; let B' := proj B; let C' := proj C
  have hproj_alg : ∀ X : R3, (∀ j, X j ∈ AlgReal) → ∀ j, proj X j ∈ AlgReal := fun X hX j =>
    AlgReal.add_mem (hX j) (AlgReal.mul_mem
      (AlgReal.div_mem (AlgReal.sub_mem hc0_alg (AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hX k) (hw k))) hww_alg)
      (hw j))
  have hA' := hproj_alg A hA; have hB' := hproj_alg B hB; have hC' := hproj_alg C hC
  have hproj_dot : ∀ X : R3, pdot3 (proj X) w = c0 := fun X => by
    have : pdot3 (proj X) w = pdot3 X w + ((c0 - pdot3 X w) / pdot3 w w) * pdot3 w w := by
      simp [proj, pdot3, Fin.sum_univ_three]; ring
    rw [this, div_mul_cancel₀ _ hww.ne']; ring
  have hB'w : pdot3 (fun j => B' j - A' j) w = 0 := by
    have : pdot3 (fun j => B' j - A' j) w = pdot3 B' w - pdot3 A' w := by simp [pdot3, Fin.sum_univ_three]; ring
    rw [this, hproj_dot B, hproj_dot A, sub_self]
  have hC'w : pdot3 (fun j => C' j - A' j) w = 0 := by
    have : pdot3 (fun j => C' j - A' j) w = pdot3 C' w - pdot3 A' w := by simp [pdot3, Fin.sum_univ_three]; ring
    rw [this, hproj_dot C, hproj_dot A, sub_self]
  have hdet_eq : tetDet (prismTet1 A' B' C' w) = tetDet (prismTet1 A B C w) := by
    unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, A', B', C', proj]; ring
  have hd' : tetDet (prismTet1 A' B' C' w) ≠ 0 := by rw [hdet_eq]; exact hdet
  let P := mkPrismList A B C w hA hB hC hw hdet
  let Q := mkPrismList A' B' C' w hA' hB' hC' hw hd'
  have hP : pw P ∧ polyU P = tetAffEquiv (prismTet1 A B C w) hdet '' unitPrismSet ∧
      polyDetVol P = 3 * |tetDet (prismTet1 A B C w)| := prismList_props A B C w _ _ _ rfl rfl rfl
  have hQ : pw Q ∧ polyU Q = tetAffEquiv (prismTet1 A' B' C' w) hd' '' unitPrismSet ∧
      polyDetVol Q = 3 * |tetDet (prismTet1 A' B' C' w)| := prismList_props A' B' C' w _ _ _ rfl rfl rfl
  let L : AlgAffFun := ⟨fun j => ⟨w j, hw j⟩, ⟨-c0, AlgReal.neg_mem hc0_alg⟩⟩
  have hL_eval : ∀ x : R3, L.eval x = pdot3 x w - c0 := fun x => by
    simp [L, AlgAffFun.eval, pdot3, Fin.sum_univ_three]; ring
  have hw_iso : IsAlgIso 1 w := isAlgIso_trans w hw
  have hsc_PQ : ScissorsEq P Q := by
    apply scissorsEq_of_cut hP.1 hQ.1 L isAlgIso_id hw_iso
    · rw [hP.2.2, hQ.2.2, hdet_eq]
    · -- Disjointness via the 2nd coordinate of (tetAffEquiv (prismTet1 A B C w) hdet).symm!
      let M := tetStepMat (prismTet1 A B C w)
      have hdetM : M.det ≠ 0 := by rw [det_tetStepMat]; exact hdet
      have hrow_ne : ∃ k : Fin 3, M⁻¹ 2 k ≠ 0 := by
        by_contra hall; push Not at hall
        have hmul : (M⁻¹ * M) 2 2 = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
        have h1 : (M⁻¹ * M) 2 2 = 1 := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM)]; simp
        linarith
      obtain ⟨k0, hk0⟩ := hrow_ne
      have hinv2 : ∀ x : R3, (tetAffEquiv (prismTet1 A B C w) hdet).symm x 2 =
          (∑ j : Fin 3, M⁻¹ 2 j * x j) - (∑ j : Fin 3, M⁻¹ 2 j * A j) := by
        intro x
        have heq : M.mulVec ((tetAffEquiv (prismTet1 A B C w) hdet).symm x) = fun j => x j - A j := by
          have := (tetAffEquiv (prismTet1 A B C w) hdet).apply_symm_apply x
          rw [tetAffEquiv_apply] at this
          ext j; have hj := congrFun this j
          change M.mulVec ((tetAffEquiv (prismTet1 A B C w) hdet).symm x) j + A j = x j at hj; linarith
        have h2 := congrArg (fun v => (M⁻¹.mulVec v) 2) heq
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM), Matrix.one_mulVec] at h2
        rw [h2]; simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      refine dj_of_linear_sep (fun j => M⁻¹ 2 j) (-(∑ j : Fin 3, M⁻¹ 2 j * A j) - 1) k0 hk0 ?_ ?_
      · rintro y ⟨x, ⟨hx, _⟩, rfl⟩
        rw [applyIso_id]; rw [hP.2.1] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        have h2 := hinv2 (tetAffEquiv (prismTet1 A B C w) hdet z)
        rw [AffineEquiv.symm_apply_apply] at h2
        linarith [hz.2.2.2.2]
      · rintro y ⟨x, ⟨hx, _⟩, rfl⟩
        rw [hP.2.1] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        have htr : applyIso 1 w (tetAffEquiv (prismTet1 A B C w) hdet z) =
            tetAffEquiv (prismTet1 A B C w) hdet (fun j => z j + (![0, 0, 1] : R3) j) := by
          rw [tetAffEquiv_apply, tetAffEquiv_apply]; ext j
          simp [applyIso, Matrix.one_apply, prismTet1, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        have h2 : (∑ j : Fin 3, M⁻¹ 2 j * applyIso 1 w (tetAffEquiv (prismTet1 A B C w) hdet z) j) -
            (∑ j : Fin 3, M⁻¹ 2 j * A j) = z 2 + 1 := by
          rw [← hinv2, htr, AffineEquiv.symm_apply_apply]; simp
        linarith [hz.2.2.2.1]
    · -- L.eval x ≥ 0 half maps into Q by id
      rintro y ⟨x, ⟨hx, hLx⟩, rfl⟩
      rw [applyIso_id, hQ.2.1, prismU_eq_bary]
      rw [hP.2.1, prismU_eq_bary] at hx
      obtain ⟨u, v, r, hu, hv, huv, hr0, hr1, rfl⟩ := hx
      let baseDot := (1 - u - v) * pdot3 A w + u * pdot3 B w + v * pdot3 C w
      let s := (c0 - baseDot) / pdot3 w w
      have hbase_le : baseDot ≤ c0 := by
        have hA_le : pdot3 A w ≤ c0 := le_max_left _ _
        have hB_le : pdot3 B w ≤ c0 := le_trans (le_max_left _ _) (le_max_right _ _)
        have hC_le : pdot3 C w ≤ c0 := le_trans (le_max_right _ _) (le_max_right _ _)
        dsimp only [baseDot]; nlinarith
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hww.le
      have hdot_x : pdot3 (fun j => (1 - u - v) * A j + u * B j + v * C j + r * w j) w =
          baseDot + r * pdot3 w w := by simp [baseDot, pdot3, Fin.sum_univ_three]; ring
      simp only [Set.mem_ofPred_eq] at hLx
      rw [hL_eval, hdot_x] at hLx
      have hrs0 : 0 ≤ r - s := by
        dsimp only [s]; rw [sub_nonneg, div_le_iff₀ hww]; linarith
      refine ⟨u, v, r - s, hu, hv, huv, hrs0, by linarith, ?_⟩
      ext j; simp only [A', B', C', proj, s, baseDot]; field_simp [hww.ne']; ring
    · -- L.eval x ≤ 0 half maps into Q by +w
      rintro y ⟨x, ⟨hx, hLx⟩, rfl⟩
      rw [hQ.2.1, prismU_eq_bary]
      rw [hP.2.1, prismU_eq_bary] at hx
      obtain ⟨u, v, r, hu, hv, huv, hr0, hr1, rfl⟩ := hx
      let baseDot := (1 - u - v) * pdot3 A w + u * pdot3 B w + v * pdot3 C w
      let s := (c0 - baseDot) / pdot3 w w
      let m0 := min (pdot3 A w) (min (pdot3 B w) (pdot3 C w))
      have hbase_ge : m0 ≤ baseDot := by
        have hA_ge : m0 ≤ pdot3 A w := min_le_left _ _
        have hB_ge : m0 ≤ pdot3 B w := le_trans (min_le_right _ _) (min_le_left _ _)
        have hC_ge : m0 ≤ pdot3 C w := le_trans (min_le_right _ _) (min_le_right _ _)
        dsimp only [baseDot]; nlinarith
      have hs1 : s < 1 := by
        dsimp only [s]; rw [div_lt_one hww]
        have : c0 - m0 < pdot3 w w := hsp
        linarith
      have hdot_x : pdot3 (fun j => (1 - u - v) * A j + u * B j + v * C j + r * w j) w =
          baseDot + r * pdot3 w w := by simp [baseDot, pdot3, Fin.sum_univ_three]; ring
      simp only [Set.mem_ofPred_eq] at hLx
      rw [hL_eval, hdot_x] at hLx
      have hrs0 : r - s ≤ 0 := by
        dsimp only [s]; rw [sub_nonpos, le_div_iff₀ hww]; linarith
      refine ⟨u, v, r - s + 1, hu, hv, huv, by linarith, by linarith, ?_⟩
      ext j; simp only [applyIso, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, A', B', C', proj, s, baseDot]
      field_simp [hww.ne']; ring
  obtain ⟨V, hV, hsc_Q⟩ := rightPrism_to_canonBox A' B' C' w hA' hB' hC' hw hd' hB'w hC'w
  exact ⟨V, hV, scissorsEq_trans hsc_PQ hsc_Q⟩

lemma obliquePrism_halve (A B C w : R3)
    (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal) (hC : ∀ j, C j ∈ AlgReal) (hw : ∀ j, w j ∈ AlgReal)
    (hdet : tetDet (prismTet1 A B C w) ≠ 0) :
    let mAB : R3 := fun j => (A j + B j) / 2
    let mBC : R3 := fun j => (B j + C j) / 2
    let mCA : R3 := fun j => (C j + A j) / 2
    have hAB : ∀ j, mAB j ∈ AlgReal := fun j => AlgReal.div_mem (AlgReal.add_mem (hA j) (hB j)) (by rw [← alg_coe_two]; exact (2 : AlgReal).2)
    have hBC : ∀ j, mBC j ∈ AlgReal := fun j => AlgReal.div_mem (AlgReal.add_mem (hB j) (hC j)) (by rw [← alg_coe_two]; exact (2 : AlgReal).2)
    have hCA : ∀ j, mCA j ∈ AlgReal := fun j => AlgReal.div_mem (AlgReal.add_mem (hC j) (hA j)) (by rw [← alg_coe_two]; exact (2 : AlgReal).2)
    have hd1 : tetDet (prismTet1 A mAB mCA w) ≠ 0 := by
      have : tetDet (prismTet1 A mAB mCA w) = tetDet (prismTet1 A B C w) / 4 := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mAB, mCA]; ring
      rw [this]; exact div_ne_zero hdet (by norm_num)
    have hd2 : tetDet (prismTet1 mAB B mBC w) ≠ 0 := by
      have : tetDet (prismTet1 mAB B mBC w) = tetDet (prismTet1 A B C w) / 4 := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mAB, mBC]; ring
      rw [this]; exact div_ne_zero hdet (by norm_num)
    have hd3 : tetDet (prismTet1 mCA mBC C w) ≠ 0 := by
      have : tetDet (prismTet1 mCA mBC C w) = tetDet (prismTet1 A B C w) / 4 := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mCA, mBC]; ring
      rw [this]; exact div_ne_zero hdet (by norm_num)
    have hd4 : tetDet (prismTet1 mBC mCA mAB w) ≠ 0 := by
      have : tetDet (prismTet1 mBC mCA mAB w) = tetDet (prismTet1 A B C w) / 4 := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mAB, mBC, mCA]; ring
      rw [this]; exact div_ne_zero hdet (by norm_num)
    let P1 := mkPrismList A mAB mCA w hA hAB hCA hw hd1
    let P2 := mkPrismList mAB B mBC w hAB hB hBC hw hd2
    let P3 := mkPrismList mCA mBC C w hCA hBC hC hw hd3
    let P4 := mkPrismList mBC mCA mAB w hBC hCA hAB hw hd4
    (∀ u ∈ P1, ∀ v ∈ P2, dj (tetSet u.1) (tetSet v.1)) ∧
    (∀ u ∈ P1, ∀ v ∈ P3, dj (tetSet u.1) (tetSet v.1)) ∧
    (∀ u ∈ P1, ∀ v ∈ P4, dj (tetSet u.1) (tetSet v.1)) ∧
    (∀ u ∈ P2, ∀ v ∈ P3, dj (tetSet u.1) (tetSet v.1)) ∧
    (∀ u ∈ P2, ∀ v ∈ P4, dj (tetSet u.1) (tetSet v.1)) ∧
    (∀ u ∈ P3, ∀ v ∈ P4, dj (tetSet u.1) (tetSet v.1)) ∧
    ScissorsEq (mkPrismList A B C w hA hB hC hw hdet) ((P1 ++ P2) ++ (P3 ++ P4)) ∧
    prismSpread A mAB mCA w ≤ prismSpread A B C w / 2 ∧
    prismSpread mAB B mBC w ≤ prismSpread A B C w / 2 ∧
    prismSpread mCA mBC C w ≤ prismSpread A B C w / 2 ∧
    prismSpread mBC mCA mAB w ≤ prismSpread A B C w / 2 := by
  intro mAB mBC mCA hAB hBC hCA hd1 hd2 hd3 hd4 P1 P2 P3 P4
  let P := mkPrismList A B C w hA hB hC hw hdet
  have hP : pw P ∧ polyU P = tetAffEquiv (prismTet1 A B C w) hdet '' unitPrismSet ∧
      polyDetVol P = 3 * |tetDet (prismTet1 A B C w)| := prismList_props A B C w _ _ _ rfl rfl rfl
  have hP1 : pw P1 ∧ polyU P1 = tetAffEquiv (prismTet1 A mAB mCA w) hd1 '' unitPrismSet ∧
      polyDetVol P1 = 3 * |tetDet (prismTet1 A mAB mCA w)| := prismList_props A mAB mCA w _ _ _ rfl rfl rfl
  have hP2 : pw P2 ∧ polyU P2 = tetAffEquiv (prismTet1 mAB B mBC w) hd2 '' unitPrismSet ∧
      polyDetVol P2 = 3 * |tetDet (prismTet1 mAB B mBC w)| := prismList_props mAB B mBC w _ _ _ rfl rfl rfl
  have hP3 : pw P3 ∧ polyU P3 = tetAffEquiv (prismTet1 mCA mBC C w) hd3 '' unitPrismSet ∧
      polyDetVol P3 = 3 * |tetDet (prismTet1 mCA mBC C w)| := prismList_props mCA mBC C w _ _ _ rfl rfl rfl
  have hP4 : pw P4 ∧ polyU P4 = tetAffEquiv (prismTet1 mBC mCA mAB w) hd4 '' unitPrismSet ∧
      polyDetVol P4 = 3 * |tetDet (prismTet1 mBC mCA mAB w)| := prismList_props mBC mCA mAB w _ _ _ rfl rfl rfl
  -- Linear coordinates u+v = e.symm x 0, v = e.symm x 1, u = e.symm x 0 - e.symm x 1
  let e := tetAffEquiv (prismTet1 A B C w) hdet
  let M := tetStepMat (prismTet1 A B C w)
  have hdetM : M.det ≠ 0 := by rw [det_tetStepMat]; exact hdet
  have hinv : ∀ (i : Fin 3) (x : R3), e.symm x i = (∑ j : Fin 3, M⁻¹ i j * x j) - (∑ j : Fin 3, M⁻¹ i j * A j) := by
    intro i x
    have heq : M.mulVec (e.symm x) = fun j => x j - A j := by
      have := e.apply_symm_apply x; rw [tetAffEquiv_apply] at this
      ext j; have hj := congrFun this j
      change M.mulVec (e.symm x) j + A j = x j at hj; linarith
    have h2 := congrArg (fun v => (M⁻¹.mulVec v) i) heq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM), Matrix.one_mulVec] at h2
    rw [h2]; simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hrow0 : ∃ k : Fin 3, M⁻¹ 0 k ≠ 0 := by
    by_contra hall; push Not at hall
    have hmul : (M⁻¹ * M) 0 0 = 0 := by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
    have h1 : (M⁻¹ * M) 0 0 = 1 := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM)]; simp
    linarith
  have hrow1 : ∃ k : Fin 3, M⁻¹ 1 k ≠ 0 := by
    by_contra hall; push Not at hall
    have hmul : (M⁻¹ * M) 1 1 = 0 := by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
    have h1 : (M⁻¹ * M) 1 1 = 1 := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM)]; simp
    linarith
  have hrow01 : ∃ k : Fin 3, M⁻¹ 0 k - M⁻¹ 1 k ≠ 0 := by
    by_contra hall; push Not at hall
    have hmul : (M⁻¹ * M) 0 0 - (M⁻¹ * M) 1 0 = 0 := by
      simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun k _ => by rw [← sub_mul, hall k, zero_mul]
    have h1 : (M⁻¹ * M) 0 0 = 1 := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM)]; simp
    have h2 : (M⁻¹ * M) 1 0 = 0 := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM)]; simp
    linarith
  -- Barycentric coords of x in each P1..P4 mapped into (u, v, r) of P
  have hbary_eval : ∀ u v r : ℝ,
      let x : R3 := fun j => (1 - u - v) * A j + u * B j + v * C j + r * w j
      e.symm x 0 = u + v ∧ e.symm x 1 = v := by
    intro u v r x
    have hx : x = e ![u + v, v, r] := by
      rw [tetAffEquiv_apply]; ext j
      simp [x, prismTet1, tetStepMat]; ring
    rw [hx, AffineEquiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
  have hP1_coord : ∀ x ∈ polyU P1, e.symm x 0 ≤ 1 / 2 ∧ 0 ≤ e.symm x 1 ∧ e.symm x 1 ≤ e.symm x 0 := by
    intro x hx; rw [hP1.2.1, prismU_eq_bary] at hx
    obtain ⟨u, v, r, hu, hv, huv, _, _, rfl⟩ := hx
    have hxe : (fun j => (1 - u - v) * A j + u * mAB j + v * mCA j + r * w j) =
        fun j => (1 - u/2 - v/2) * A j + (u/2) * B j + (v/2) * C j + r * w j := by ext j; simp [mAB, mCA]; ring
    rw [hxe]; obtain ⟨h0, h1⟩ := hbary_eval (u/2) (v/2) r
    exact ⟨by linarith, by linarith, by linarith⟩
  have hP2_coord : ∀ x ∈ polyU P2, 1 / 2 ≤ e.symm x 0 - e.symm x 1 ∧ e.symm x 1 ≤ 1 / 2 ∧ 1 / 2 ≤ e.symm x 0 := by
    intro x hx; rw [hP2.2.1, prismU_eq_bary] at hx
    obtain ⟨u, v, r, hu, hv, huv, _, _, rfl⟩ := hx
    have hxe : (fun j => (1 - u - v) * mAB j + u * B j + v * mBC j + r * w j) =
        fun j => (1 - (1/2 + u/2) - v/2) * A j + (1/2 + u/2) * B j + (v/2) * C j + r * w j := by ext j; simp [mAB, mBC]; ring
    rw [hxe]; obtain ⟨h0, h1⟩ := hbary_eval (1/2 + u/2) (v/2) r
    exact ⟨by linarith, by linarith, by linarith⟩
  have hP3_coord : ∀ x ∈ polyU P3, 1 / 2 ≤ e.symm x 1 ∧ e.symm x 0 - e.symm x 1 ≤ 1 / 2 ∧ 1 / 2 ≤ e.symm x 0 := by
    intro x hx; rw [hP3.2.1, prismU_eq_bary] at hx
    obtain ⟨u, v, r, hu, hv, huv, _, _, rfl⟩ := hx
    have hxe : (fun j => (1 - u - v) * mCA j + u * mBC j + v * C j + r * w j) =
        fun j => (1 - u/2 - (1/2 + v/2)) * A j + (u/2) * B j + (1/2 + v/2) * C j + r * w j := by ext j; simp [mCA, mBC]; ring
    rw [hxe]; obtain ⟨h0, h1⟩ := hbary_eval (u/2) (1/2 + v/2) r
    exact ⟨by linarith, by linarith, by linarith⟩
  have hP4_coord : ∀ x ∈ polyU P4, 1 / 2 ≤ e.symm x 0 ∧ e.symm x 1 ≤ 1 / 2 ∧ e.symm x 0 - e.symm x 1 ≤ 1 / 2 := by
    intro x hx; rw [hP4.2.1, prismU_eq_bary] at hx
    obtain ⟨u, v, r, hu, hv, huv, _, _, rfl⟩ := hx
    have hxe : (fun j => (1 - u - v) * mBC j + u * mCA j + v * mAB j + r * w j) =
        fun j => (1 - (1/2 - u/2) - (1/2 - v/2)) * A j + (1/2 - u/2) * B j + (1/2 - v/2) * C j + r * w j := by
      ext j; simp [mAB, mBC, mCA]; ring
    rw [hxe]; obtain ⟨h0, h1⟩ := hbary_eval (1/2 - u/2) (1/2 - v/2) r
    exact ⟨by linarith, by linarith, by linarith⟩
  have hsep0 : ∀ {S1 S2 : Set R3}, (∀ x ∈ S1, e.symm x 0 ≤ 1 / 2) → (∀ x ∈ S2, 1 / 2 ≤ e.symm x 0) → dj S1 S2 := by
    intro S1 S2 h1 h2; obtain ⟨k, hk⟩ := hrow0
    refine dj_of_linear_sep (fun j => M⁻¹ 0 j) (-(∑ j : Fin 3, M⁻¹ 0 j * A j) - 1 / 2) k hk
      (fun x hx => by linarith [h1 x hx, hinv 0 x]) (fun x hx => by linarith [h2 x hx, hinv 0 x])
  have hsep1 : ∀ {S1 S2 : Set R3}, (∀ x ∈ S1, e.symm x 1 ≤ 1 / 2) → (∀ x ∈ S2, 1 / 2 ≤ e.symm x 1) → dj S1 S2 := by
    intro S1 S2 h1 h2; obtain ⟨k, hk⟩ := hrow1
    refine dj_of_linear_sep (fun j => M⁻¹ 1 j) (-(∑ j : Fin 3, M⁻¹ 1 j * A j) - 1 / 2) k hk
      (fun x hx => by linarith [h1 x hx, hinv 1 x]) (fun x hx => by linarith [h2 x hx, hinv 1 x])
  have hsep01 : ∀ {S1 S2 : Set R3}, (∀ x ∈ S1, e.symm x 0 - e.symm x 1 ≤ 1 / 2) → (∀ x ∈ S2, 1 / 2 ≤ e.symm x 0 - e.symm x 1) → dj S1 S2 := by
    intro S1 S2 h1 h2; obtain ⟨k, hk⟩ := hrow01
    refine dj_of_linear_sep (fun j => M⁻¹ 0 j - M⁻¹ 1 j)
      (-((∑ j : Fin 3, M⁻¹ 0 j * A j) - (∑ j : Fin 3, M⁻¹ 1 j * A j)) - 1 / 2) k hk
      (fun x hx => by
        have hsum : (∑ j : Fin 3, (M⁻¹ 0 j - M⁻¹ 1 j) * x j) = (∑ j : Fin 3, M⁻¹ 0 j * x j) - (∑ j : Fin 3, M⁻¹ 1 j * x j) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        linarith [h1 x hx, hinv 0 x, hinv 1 x, hsum])
      (fun x hx => by
        have hsum : (∑ j : Fin 3, (M⁻¹ 0 j - M⁻¹ 1 j) * x j) = (∑ j : Fin 3, M⁻¹ 0 j * x j) - (∑ j : Fin 3, M⁻¹ 1 j * x j) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        linarith [h2 x hx, hinv 0 x, hinv 1 x, hsum])
  have hdj12 : ∀ u ∈ P1, ∀ v ∈ P2, dj (tetSet u.1) (tetSet v.1) := fun u hu v hv =>
    dj_subset (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hu)
      (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hv)
      (hsep0 (fun x hx => (hP1_coord x hx).1) (fun x hx => (hP2_coord x hx).2.2))
  have hdj13 : ∀ u ∈ P1, ∀ v ∈ P3, dj (tetSet u.1) (tetSet v.1) := fun u hu v hv =>
    dj_subset (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hu)
      (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hv)
      (hsep0 (fun x hx => (hP1_coord x hx).1) (fun x hx => (hP3_coord x hx).2.2))
  have hdj14 : ∀ u ∈ P1, ∀ v ∈ P4, dj (tetSet u.1) (tetSet v.1) := fun u hu v hv =>
    dj_subset (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hu)
      (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hv)
      (hsep0 (fun x hx => (hP1_coord x hx).1) (fun x hx => (hP4_coord x hx).1))
  have hdj23 : ∀ u ∈ P2, ∀ v ∈ P3, dj (tetSet u.1) (tetSet v.1) := fun u hu v hv =>
    dj_subset (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hu)
      (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hv)
      (hsep1 (fun x hx => (hP2_coord x hx).2.1) (fun x hx => (hP3_coord x hx).1))
  have hdj24 : ∀ u ∈ P2, ∀ v ∈ P4, dj (tetSet u.1) (tetSet v.1) := fun u hu v hv =>
    dj_subset (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hu)
      (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hv)
      (dj_symm (hsep01 (fun x hx => (hP4_coord x hx).2.2) (fun x hx => (hP2_coord x hx).1)))
  have hdj34 : ∀ u ∈ P3, ∀ v ∈ P4, dj (tetSet u.1) (tetSet v.1) := fun u hu v hv =>
    dj_subset (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hu)
      (Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hv)
      (dj_symm (hsep1 (fun x hx => (hP4_coord x hx).2.1) (fun x hx => (hP3_coord x hx).1)))
  have hpw12 := pw_append hP1.1 hP2.1 hdj12
  have hpw34 := pw_append hP3.1 hP4.1 hdj34
  have hpw1234 : pw ((P1 ++ P2) ++ (P3 ++ P4)) := pw_append hpw12 hpw34 fun u hu v hv => by
    rcases List.mem_append.mp hu with h1 | h2 <;> rcases List.mem_append.mp hv with h3 | h4
    · exact hdj13 u h1 v h3
    · exact hdj14 u h1 v h4
    · exact hdj23 u h2 v h3
    · exact hdj24 u h2 v h4
  have hsub1234 : polyU ((P1 ++ P2) ++ (P3 ++ P4)) ⊆ polyU P := by
    rw [polyU_append, polyU_append, polyU_append, hP.2.1, prismU_eq_bary]
    refine Set.union_subset (Set.union_subset ?_ ?_) (Set.union_subset ?_ ?_)
    · intro x hx; rw [hP1.2.1, prismU_eq_bary] at hx; obtain ⟨u, v, r, hu, hv, huv, hr0, hr1, rfl⟩ := hx
      exact ⟨u/2, v/2, r, by linarith, by linarith, by linarith, hr0, hr1, by ext j; simp [mAB, mCA]; ring⟩
    · intro x hx; rw [hP2.2.1, prismU_eq_bary] at hx; obtain ⟨u, v, r, hu, hv, huv, hr0, hr1, rfl⟩ := hx
      exact ⟨1/2 + u/2, v/2, r, by linarith, by linarith, by linarith, hr0, hr1, by ext j; simp [mAB, mBC]; ring⟩
    · intro x hx; rw [hP3.2.1, prismU_eq_bary] at hx; obtain ⟨u, v, r, hu, hv, huv, hr0, hr1, rfl⟩ := hx
      exact ⟨u/2, 1/2 + v/2, r, by linarith, by linarith, by linarith, hr0, hr1, by ext j; simp [mCA, mBC]; ring⟩
    · intro x hx; rw [hP4.2.1, prismU_eq_bary] at hx; obtain ⟨u, v, r, hu, hv, huv, hr0, hr1, rfl⟩ := hx
      exact ⟨1/2 - u/2, 1/2 - v/2, r, by linarith, by linarith, by linarith, hr0, hr1, by ext j; simp [mAB, mBC, mCA]; ring⟩
  have hvol1234 : polyDetVol ((P1 ++ P2) ++ (P3 ++ P4)) = polyDetVol P := by
    rw [polyDetVol_append, polyDetVol_append, polyDetVol_append, hP1.2.2, hP2.2.2, hP3.2.2, hP4.2.2, hP.2.2]
    have h1 : tetDet (prismTet1 A mAB mCA w) = tetDet (prismTet1 A B C w) / 4 := by
      unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mAB, mCA]; ring
    have h2 : tetDet (prismTet1 mAB B mBC w) = tetDet (prismTet1 A B C w) / 4 := by
      unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mAB, mBC]; ring
    have h3 : tetDet (prismTet1 mCA mBC C w) = tetDet (prismTet1 A B C w) / 4 := by
      unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mCA, mBC]; ring
    have h4 : tetDet (prismTet1 mBC mCA mAB w) = tetDet (prismTet1 A B C w) / 4 := by
      unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mAB, mBC, mCA]; ring
    rw [h1, h2, h3, h4, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
  have hUeq : polyU P = polyU ((P1 ++ P2) ++ (P3 ++ P4)) := (polyU_eq_of_subset_of_vol_eq hpw1234 hP.1 hsub1234 hvol1234).symm
  -- Spread bounds
  have hmAB_dot : pdot3 mAB w = (pdot3 A w + pdot3 B w) / 2 := by simp [mAB, pdot3, Fin.sum_univ_three]; ring
  have hmBC_dot : pdot3 mBC w = (pdot3 B w + pdot3 C w) / 2 := by simp [mBC, pdot3, Fin.sum_univ_three]; ring
  have hmCA_dot : pdot3 mCA w = (pdot3 C w + pdot3 A w) / 2 := by simp [mCA, pdot3, Fin.sum_univ_three]; ring
  have hsp_pair : ∀ x y z : ℝ, (max x (max ((x+y)/2) ((z+x)/2)) - min x (min ((x+y)/2) ((z+x)/2))) ≤
      (max x (max y z) - min x (min y z)) / 2 := by
    intro x y z
    have hM := le_max_left x (max y z)
    have hMy := le_trans (le_max_left y z) (le_max_right x (max y z))
    have hMz := le_trans (le_max_right y z) (le_max_right x (max y z))
    have hm := min_le_left x (min y z)
    have hmy := le_trans (min_le_right x (min y z)) (min_le_left y z)
    have hmz := le_trans (min_le_right x (min y z)) (min_le_right y z)
    have hmax : max x (max ((x+y)/2) ((z+x)/2)) ≤ (x + max x (max y z)) / 2 :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    have hmin : (x + min x (min y z)) / 2 ≤ min x (min ((x+y)/2) ((z+x)/2)) :=
      le_min (by linarith) (le_min (by linarith) (by linarith))
    linarith
  refine ⟨hdj12, hdj13, hdj14, hdj23, hdj24, hdj34, scissorsEq_of_union_eq hP.1 hUeq, ?_, ?_, ?_, ?_⟩
  · unfold prismSpread; rw [hmAB_dot, hmCA_dot]; exact hsp_pair (pdot3 A w) (pdot3 B w) (pdot3 C w)
  · unfold prismSpread; rw [hmAB_dot, hmBC_dot]
    have h := hsp_pair (pdot3 B w) (pdot3 C w) (pdot3 A w)
    have h1 : max (pdot3 A w) (max (pdot3 B w) (pdot3 C w)) = max (pdot3 B w) (max (pdot3 C w) (pdot3 A w)) := by
      simp [max_comm, max_left_comm]
    have h2 : min (pdot3 A w) (min (pdot3 B w) (pdot3 C w)) = min (pdot3 B w) (min (pdot3 C w) (pdot3 A w)) := by
      simp [min_comm, min_left_comm]
    have h3 : max ((pdot3 A w + pdot3 B w) / 2) (max (pdot3 B w) ((pdot3 B w + pdot3 C w) / 2)) =
        max (pdot3 B w) (max ((pdot3 B w + pdot3 C w) / 2) ((pdot3 A w + pdot3 B w) / 2)) := by
      simp [max_comm, max_left_comm]
    have h4 : min ((pdot3 A w + pdot3 B w) / 2) (min (pdot3 B w) ((pdot3 B w + pdot3 C w) / 2)) =
        min (pdot3 B w) (min ((pdot3 B w + pdot3 C w) / 2) ((pdot3 A w + pdot3 B w) / 2)) := by
      simp [min_comm, min_left_comm]
    rw [h1, h2, h3, h4]; exact h
  · unfold prismSpread; rw [hmCA_dot, hmBC_dot]
    have h := hsp_pair (pdot3 C w) (pdot3 A w) (pdot3 B w)
    have h1 : max (pdot3 A w) (max (pdot3 B w) (pdot3 C w)) = max (pdot3 C w) (max (pdot3 A w) (pdot3 B w)) := by ac_rfl
    have h2 : min (pdot3 A w) (min (pdot3 B w) (pdot3 C w)) = min (pdot3 C w) (min (pdot3 A w) (pdot3 B w)) := by ac_rfl
    have h3 : max ((pdot3 C w + pdot3 A w) / 2) (max ((pdot3 B w + pdot3 C w) / 2) (pdot3 C w)) =
        max (pdot3 C w) (max ((pdot3 C w + pdot3 A w) / 2) ((pdot3 B w + pdot3 C w) / 2)) := by ac_rfl
    have h4 : min ((pdot3 C w + pdot3 A w) / 2) (min ((pdot3 B w + pdot3 C w) / 2) (pdot3 C w)) =
        min (pdot3 C w) (min ((pdot3 C w + pdot3 A w) / 2) ((pdot3 B w + pdot3 C w) / 2)) := by ac_rfl
    rw [h1, h2, h3, h4]; exact h
  · unfold prismSpread; rw [hmAB_dot, hmBC_dot, hmCA_dot]
    let a := pdot3 A w; let b := pdot3 B w; let c := pdot3 C w
    have hMa : a ≤ max a (max b c) := le_max_left _ _
    have hMb : b ≤ max a (max b c) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hMc : c ≤ max a (max b c) := le_trans (le_max_right _ _) (le_max_right _ _)
    have hma : min a (min b c) ≤ a := min_le_left _ _
    have hmb : min a (min b c) ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
    have hmc : min a (min b c) ≤ c := le_trans (min_le_right _ _) (min_le_right _ _)
    have hmax : max ((b + c) / 2) (max ((c + a) / 2) ((a + b) / 2)) ≤ (a + b + c - min a (min b c)) / 2 :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    have hmin : (a + b + c - max a (max b c)) / 2 ≤ min ((b + c) / 2) (min ((c + a) / 2) ((a + b) / 2)) :=
      le_min (by linarith) (le_min (by linarith) (by linarith))
    change max ((b + c) / 2) (max ((c + a) / 2) ((a + b) / 2)) -
      min ((b + c) / 2) (min ((c + a) / 2) ((a + b) / 2)) ≤ (max a (max b c) - min a (min b c)) / 2
    linarith

lemma canonBox_combine_two {P1 P2 : List AlgTetR} {V1 V2 : AlgReal} {hV1 : 0 ≤ (V1 : ℝ)} {hV2 : 0 ≤ (V2 : ℝ)}
    (h1 : ScissorsEq P1 (canonBox V1 hV1)) (h2 : ScissorsEq P2 (canonBox V2 hV2))
    (hdj : ∀ u ∈ P1, ∀ v ∈ P2, dj (tetSet u.1) (tetSet v.1)) :
    ScissorsEq (P1 ++ P2) (canonBox (V1 + V2) (add_nonneg hV1 hV2)) := by
  let bsh : R3 := ![0, 0, (V1 : ℝ)]
  have hbsh : IsAlgIso 1 bsh := isAlgIso_trans bsh (fun i => by fin_cases i <;> simp [bsh, V1.2, AlgReal.zero_mem])
  have h2' : ScissorsEq P2 ((canonBox V2 hV2).map (algIsoAct 1 bsh hbsh)) :=
    scissorsEq_trans h2 (scissorsEq_iso hbsh (canonBox_props V2 hV2).1)
  have hdj_box : ∀ u ∈ canonBox V1 hV1, ∀ v ∈ (canonBox V2 hV2).map (algIsoAct 1 bsh hbsh),
      dj (tetSet u.1) (tetSet v.1) := by
    intro u hu v hv
    by_cases h1p : 0 < (V1 : ℝ)
    · by_cases h2p : 0 < (V2 : ℝ)
      · have hu_s : tetSet u.1 ⊆ boxSet 1 1 V1 := by
          rw [← canonBox_polyU_pos V1 h1p]; exact Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hu
        have hv_s : tetSet v.1 ⊆ applyIso 1 bsh '' boxSet 1 1 V2 := by
          rw [← canonBox_polyU_pos V2 h2p, ← polyU_map_iso hbsh]
          exact Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hv
        refine dj_subset hu_s hv_s (dj_of_linear_sep ![0, 0, 1] (-(V1 : ℝ)) 2 one_ne_zero ?_ ?_)
        · intro x hx; simp [Fin.sum_univ_three]; linarith [hx.2.2.2.2.2]
        · rintro y ⟨z, hz, rfl⟩; have hy2 : applyIso 1 bsh z 2 = z 2 + V1 := by simp [applyIso, Matrix.one_apply, bsh]
          simp [Fin.sum_univ_three, hy2]; linarith [hz.2.2.2.2.1]
      · have : canonBox V2 hV2 = [] := by unfold canonBox; rw [dif_neg h2p]
        rw [this] at hv; simp at hv
    · have : canonBox V1 hV1 = [] := by unfold canonBox; rw [dif_neg h1p]
      rw [this] at hu; simp at hu
  exact scissorsEq_trans (scissorsEq_append h1 h2' hdj hdj_box) (scissorsEq_symm (canonBox_add V1 V2 hV1 hV2))

lemma obliquePrism_to_canonBox_aux : ∀ (k : ℕ) (A B C w : R3)
    (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal) (hC : ∀ j, C j ∈ AlgReal) (hw : ∀ j, w j ∈ AlgReal)
    (hdet : tetDet (prismTet1 A B C w) ≠ 0),
    prismSpread A B C w < (2 : ℝ) ^ k * pdot3 w w →
    ∃ (V : AlgReal) (hV : 0 ≤ (V : ℝ)),
      ScissorsEq (mkPrismList A B C w hA hB hC hw hdet) (canonBox V hV)
  | 0, A, B, C, w, hA, hB, hC, hw, hdet, hsp => by
    simp at hsp; exact obliquePrism_small_spread_to_right A B C w hA hB hC hw hdet hsp
  | k + 1, A, B, C, w, hA, hB, hC, hw, hdet, hsp => by
    let mAB : R3 := fun j => (A j + B j) / 2
    let mBC : R3 := fun j => (B j + C j) / 2
    let mCA : R3 := fun j => (C j + A j) / 2
    have hAB : ∀ j, mAB j ∈ AlgReal := fun j => AlgReal.div_mem (AlgReal.add_mem (hA j) (hB j)) (by rw [← alg_coe_two]; exact (2 : AlgReal).2)
    have hBC : ∀ j, mBC j ∈ AlgReal := fun j => AlgReal.div_mem (AlgReal.add_mem (hB j) (hC j)) (by rw [← alg_coe_two]; exact (2 : AlgReal).2)
    have hCA : ∀ j, mCA j ∈ AlgReal := fun j => AlgReal.div_mem (AlgReal.add_mem (hC j) (hA j)) (by rw [← alg_coe_two]; exact (2 : AlgReal).2)
    have hd1 : tetDet (prismTet1 A mAB mCA w) ≠ 0 := by
      have : tetDet (prismTet1 A mAB mCA w) = tetDet (prismTet1 A B C w) / 4 := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mAB, mCA]; ring
      rw [this]; exact div_ne_zero hdet (by norm_num)
    have hd2 : tetDet (prismTet1 mAB B mBC w) ≠ 0 := by
      have : tetDet (prismTet1 mAB B mBC w) = tetDet (prismTet1 A B C w) / 4 := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mAB, mBC]; ring
      rw [this]; exact div_ne_zero hdet (by norm_num)
    have hd3 : tetDet (prismTet1 mCA mBC C w) ≠ 0 := by
      have : tetDet (prismTet1 mCA mBC C w) = tetDet (prismTet1 A B C w) / 4 := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mCA, mBC]; ring
      rw [this]; exact div_ne_zero hdet (by norm_num)
    have hd4 : tetDet (prismTet1 mBC mCA mAB w) ≠ 0 := by
      have : tetDet (prismTet1 mBC mCA mAB w) = tetDet (prismTet1 A B C w) / 4 := by
        unfold tetDet prismTet1; rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp [Matrix.of_apply, mAB, mBC, mCA]; ring
      rw [this]; exact div_ne_zero hdet (by norm_num)
    let P1 := mkPrismList A mAB mCA w hA hAB hCA hw hd1
    let P2 := mkPrismList mAB B mBC w hAB hB hBC hw hd2
    let P3 := mkPrismList mCA mBC C w hCA hBC hC hw hd3
    let P4 := mkPrismList mBC mCA mAB w hBC hCA hAB hw hd4
    obtain ⟨hdj12, hdj13, hdj14, hdj23, hdj24, hdj34, hsc_split, hs1, hs2, hs3, hs4⟩ :=
      obliquePrism_halve A B C w hA hB hC hw hdet
    have hpow : (2 : ℝ) ^ (k + 1) * pdot3 w w / 2 = (2 : ℝ) ^ k * pdot3 w w := by rw [pow_succ]; ring
    obtain ⟨V1, hV1, hsc1⟩ := obliquePrism_to_canonBox_aux k A mAB mCA w hA hAB hCA hw hd1 (by linarith)
    obtain ⟨V2, hV2, hsc2⟩ := obliquePrism_to_canonBox_aux k mAB B mBC w hAB hB hBC hw hd2 (by linarith)
    obtain ⟨V3, hV3, hsc3⟩ := obliquePrism_to_canonBox_aux k mCA mBC C w hCA hBC hC hw hd3 (by linarith)
    obtain ⟨V4, hV4, hsc4⟩ := obliquePrism_to_canonBox_aux k mBC mCA mAB w hBC hCA hAB hw hd4 (by linarith)
    have hsc12 : ScissorsEq (P1 ++ P2) (canonBox (V1 + V2) (add_nonneg hV1 hV2)) :=
      canonBox_combine_two hsc1 hsc2 hdj12
    have hsc34 : ScissorsEq (P3 ++ P4) (canonBox (V3 + V4) (add_nonneg hV3 hV4)) :=
      canonBox_combine_two hsc3 hsc4 hdj34
    have hdj1234 : ∀ u ∈ P1 ++ P2, ∀ v ∈ P3 ++ P4, dj (tetSet u.1) (tetSet v.1) := fun u hu v hv => by
      rcases List.mem_append.mp hu with h1 | h2 <;> rcases List.mem_append.mp hv with h3 | h4
      · exact hdj13 u h1 v h3
      · exact hdj14 u h1 v h4
      · exact hdj23 u h2 v h3
      · exact hdj24 u h2 v h4
    exact ⟨(V1 + V2) + (V3 + V4), add_nonneg (add_nonneg hV1 hV2) (add_nonneg hV3 hV4),
      scissorsEq_trans hsc_split (canonBox_combine_two hsc12 hsc34 hdj1234)⟩

lemma obliquePrism_to_canonBox (A B C w : R3)
    (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal) (hC : ∀ j, C j ∈ AlgReal) (hw : ∀ j, w j ∈ AlgReal)
    (hdet : tetDet (prismTet1 A B C w) ≠ 0) :
    ∃ (V : AlgReal) (hV : 0 ≤ (V : ℝ)),
      ScissorsEq (mkPrismList A B C w hA hB hC hw hdet) (canonBox V hV) := by
  have hww : 0 < pdot3 w w := pdot3_w_pos_of_prismDet hdet
  obtain ⟨k, hk⟩ := exists_nat_gt (prismSpread A B C w / pdot3 w w)
  have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hsp : prismSpread A B C w < (2 : ℝ) ^ k * pdot3 w w := (div_lt_iff₀ hww).mp (lt_trans hk h2k)
  exact obliquePrism_to_canonBox_aux k A B C w hA hB hC hw hdet hsp

/-! ### Section 5: Disjoint polyhedra algebra, box complement, and homothety dissection -/

abbrev Poly : Type := { P : List AlgTetR // pw P }

noncomputable def algAbs (x : AlgReal) : AlgReal :=
  ⟨|(x : ℝ)|, by
    by_cases h : 0 ≤ (x : ℝ)
    · rw [abs_of_nonneg h]; exact x.2
    · rw [abs_of_neg (not_le.mp h)]; exact AlgReal.neg_mem x.2⟩

noncomputable def algMax (x y : AlgReal) : AlgReal :=
  ⟨max (x : ℝ) (y : ℝ), alg_max_mem x.2 y.2⟩

noncomputable def tetBound (t : AlgTetR) : AlgReal :=
  Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ (fun p : Fin 4 × Fin 3 =>
    ⟨|t.1 p.1 p.2|, (algAbs ⟨t.1 p.1 p.2, t.2.1 p.1 p.2⟩).2⟩)

noncomputable def polyBound : List AlgTetR → AlgReal
  | [] => 0
  | t :: ts => algMax (tetBound t) (polyBound ts)

lemma polyBound_nonneg (L : List AlgTetR) : 0 ≤ (polyBound L : ℝ) := by
  induction L with
  | nil => simp [polyBound]
  | cons t ts ih =>
    change 0 ≤ max (tetBound t : ℝ) (polyBound ts : ℝ)
    exact le_trans ih (le_max_right _ _)

lemma tetSet_bounded (t : AlgTetR) {M : ℝ} (hM : ∀ i j, |t.1 i j| ≤ M) :
    ∀ x ∈ tetSet t.1, ∀ j : Fin 3, -M ≤ x j ∧ x j ≤ M := by
  intro x hx j
  rw [← tetAffEquiv_image_stdSet t.1 t.2.2] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [tetAffEquiv_apply]; simp only [Pi.add_apply]
  have hcomb : (tetStepMat t.1).mulVec y j + t.1 0 j =
      (1 - y 0) * t.1 0 j + (y 0 - y 1) * t.1 1 j + (y 1 - y 2) * t.1 2 j + y 2 * t.1 3 j := by
    simp [tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  rw [hcomb]
  have h0 := abs_le.mp (hM 0 j); have h1 := abs_le.mp (hM 1 j)
  have h2 := abs_le.mp (hM 2 j); have h3 := abs_le.mp (hM 3 j)
  have hy0 : 0 ≤ 1 - y 0 := by linarith [hy.2.2.2]
  have hy1 : 0 ≤ y 0 - y 1 := by linarith [hy.2.2.1]
  have hy2 : 0 ≤ y 1 - y 2 := by linarith [hy.2.1]
  have hy3 : 0 ≤ y 2 := hy.1
  constructor <;> nlinarith

lemma polyU_bounded (L : List AlgTetR) :
    ∀ x ∈ polyU L, ∀ j : Fin 3, -(polyBound L : ℝ) ≤ x j ∧ x j ≤ (polyBound L : ℝ) := by
  intro x hx j
  simp only [polyU, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, ht, hxt⟩ := hx
  have hle : ∀ i k, |t.1 i k| ≤ (polyBound L : ℝ) := by
    intro i k
    have htb : |t.1 i k| ≤ (tetBound t : ℝ) := by
      have h1 : (⟨|t.1 i k|, (algAbs ⟨t.1 i k, t.2.1 i k⟩).2⟩ : AlgReal) ≤ tetBound t :=
        Finset.le_sup' (f := fun p : Fin 4 × Fin 3 => (⟨|t.1 p.1 p.2|, (algAbs ⟨t.1 p.1 p.2, t.2.1 p.1 p.2⟩).2⟩ : AlgReal))
          (Finset.mem_univ (i, k))
      exact h1
    have hmem : (tetBound t : ℝ) ≤ (polyBound L : ℝ) := by
      induction L with
      | nil => cases ht
      | cons a as ih =>
        rcases List.mem_cons.mp ht with rfl | htail
        · exact le_max_left _ _
        · exact le_trans (ih htail) (le_max_right _ _)
    linarith
  exact tetSet_bounded t hle x hxt j

noncomputable def disjShift (P Q : Poly) : R3 :=
  ![2 * ((polyBound P.1 : ℝ) + (polyBound Q.1 : ℝ) + 1), 0, 0]

lemma disjShift_iso (P Q : Poly) : IsAlgIso 1 (disjShift P Q) :=
  isAlgIso_trans (disjShift P Q) fun i => by
    fin_cases i <;> simp [disjShift, AlgReal.zero_mem]
    exact AlgReal.mul_mem (by rw [← alg_coe_two]; exact (2 : AlgReal).2)
      (AlgReal.add_mem (AlgReal.add_mem (polyBound P.1).2 (polyBound Q.1).2) AlgReal.one_mem)

lemma disjShift_dj (P Q : Poly) :
    ∀ u ∈ P.1, ∀ v ∈ Q.1.map (algIsoAct 1 (disjShift P Q) (disjShift_iso P Q)),
      dj (tetSet u.1) (tetSet v.1) := by
  intro u hu v hv
  let M : ℝ := (polyBound P.1 : ℝ) + (polyBound Q.1 : ℝ) + 1
  have hu_s : tetSet u.1 ⊆ polyU P.1 := Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hu
  have hv_s : tetSet v.1 ⊆ applyIso 1 (disjShift P Q) '' polyU Q.1 := by
    rw [← polyU_map_iso (disjShift_iso P Q)]
    exact Set.subset_biUnion_of_mem (u := fun s : AlgTetR => tetSet s.1) hv
  refine dj_subset hu_s hv_s (dj_of_linear_sep ![1, 0, 0] (-M) 0 one_ne_zero ?_ ?_)
  · intro x hx
    have h1 := (polyU_bounded P.1 x hx 0).2
    have h2 := polyBound_nonneg Q.1
    simp [Fin.sum_univ_three, M]; linarith
  · rintro y ⟨z, hz, rfl⟩
    have h1 := (polyU_bounded Q.1 z hz 0).1
    have h2 := polyBound_nonneg P.1
    simp [Fin.sum_univ_three, applyIso, Matrix.one_apply, disjShift, M]; linarith

noncomputable def disjAdd (P Q : Poly) : Poly :=
  ⟨P.1 ++ Q.1.map (algIsoAct 1 (disjShift P Q) (disjShift_iso P Q)),
   pw_append P.2 (pw_map_iso (disjShift_iso P Q) Q.2) (disjShift_dj P Q)⟩

def zeroPoly : Poly := ⟨[], by simp [pw]⟩

noncomputable def canonPoly (V : AlgReal) (hV : 0 ≤ (V : ℝ)) : Poly :=
  ⟨canonBox V hV, (canonBox_props V hV).1⟩

lemma scissorsEq_disjAdd_congr {P1 P2 Q1 Q2 : Poly}
    (hP : ScissorsEq P1.1 P2.1) (hQ : ScissorsEq Q1.1 Q2.1) :
    ScissorsEq (disjAdd P1 Q1).1 (disjAdd P2 Q2).1 := by
  have hQ' : ScissorsEq (Q1.1.map (algIsoAct 1 (disjShift P1 Q1) (disjShift_iso P1 Q1)))
      (Q2.1.map (algIsoAct 1 (disjShift P2 Q2) (disjShift_iso P2 Q2))) :=
    scissorsEq_trans (scissorsEq_symm (scissorsEq_iso (disjShift_iso P1 Q1) Q1.2))
      (scissorsEq_trans hQ (scissorsEq_iso (disjShift_iso P2 Q2) Q2.2))
  exact scissorsEq_append hP hQ' (disjShift_dj P1 Q1) (disjShift_dj P2 Q2)

lemma scissorsEq_disjAdd_comm (P Q : Poly) :
    ScissorsEq (disjAdd P Q).1 (disjAdd Q P).1 := by
  have h1 := scissorsEq_iso (disjShift_iso Q P) P.2
  have h2 := scissorsEq_symm (scissorsEq_iso (disjShift_iso P Q) Q.2)
  have hsw : ScissorsEq (disjAdd P Q).1 (Q.1 ++ P.1.map (algIsoAct 1 (disjShift Q P) (disjShift_iso Q P))) := by
    have hsw1 : ScissorsEq (disjAdd P Q).1 (P.1.map (algIsoAct 1 (disjShift Q P) (disjShift_iso Q P)) ++ Q.1) :=
      scissorsEq_append h1 h2 (disjShift_dj P Q) (fun u hu v hv => dj_symm (disjShift_dj Q P v hv u hu))
    refine scissorsEq_trans hsw1 (scissorsEq_of_union_eq (pw_append (pw_map_iso (disjShift_iso Q P) P.2) Q.2
      (fun u hu v hv => dj_symm (disjShift_dj Q P v hv u hu))) ?_)
    rw [polyU_append, polyU_append, Set.union_comm]
  exact hsw

lemma scissorsEq_disjAdd_assoc (P Q R : Poly) :
    ScissorsEq (disjAdd (disjAdd P Q) R).1 (disjAdd P (disjAdd Q R)).1 := by
  -- Use two consecutive shifts: Q shifted past P, R shifted past P and Q!
  let h1 := disjShift_iso P Q; let v1 := disjShift P Q
  let h2 := disjShift_iso (disjAdd P Q) R; let v2 := disjShift (disjAdd P Q) R
  let h3 := disjShift_iso Q R; let v3 := disjShift Q R
  let h4 := disjShift_iso P (disjAdd Q R); let v4 := disjShift P (disjAdd Q R)
  have hcomp : IsAlgIso (1 * 1) (applyIso 1 v4 v3) := isAlgIso_comp h4 h3
  have hR_to : ScissorsEq (R.1.map (algIsoAct 1 v2 h2))
      ((R.1.map (algIsoAct 1 v3 h3)).map (algIsoAct 1 v4 h4)) :=
    scissorsEq_trans (scissorsEq_symm (scissorsEq_iso h2 R.2))
      (scissorsEq_trans (scissorsEq_iso h3 R.2) (scissorsEq_iso h4 (pw_map_iso h3 R.2)))
  have hQ_to : ScissorsEq (Q.1.map (algIsoAct 1 v1 h1)) (Q.1.map (algIsoAct 1 v4 h4)) :=
    scissorsEq_trans (scissorsEq_symm (scissorsEq_iso h1 Q.2)) (scissorsEq_iso h4 Q.2)
  have hQR_rhs : (disjAdd Q R).1.map (algIsoAct 1 v4 h4) =
      Q.1.map (algIsoAct 1 v4 h4) ++ (R.1.map (algIsoAct 1 v3 h3)).map (algIsoAct 1 v4 h4) := by
    simp only [disjAdd, List.map_append]; rfl
  have hdj_QR_rhs : ∀ u ∈ Q.1.map (algIsoAct 1 v4 h4), ∀ v ∈ (R.1.map (algIsoAct 1 v3 h3)).map (algIsoAct 1 v4 h4),
      dj (tetSet u.1) (tetSet v.1) := by
    intro u hu v hv
    rcases List.mem_map.mp hu with ⟨u0, hu0, rfl⟩
    rcases List.mem_map.mp hv with ⟨v0, hv0, rfl⟩
    change dj (tetSet (applyIsoTet 1 v4 u0.1)) (tetSet (applyIsoTet 1 v4 v0.1))
    rw [← iso_image_tetSet h4.1 v4 u0.1, ← iso_image_tetSet h4.1 v4 v0.1]
    exact iso_preserves_dj h4.1 v4 (disjShift_dj Q R u0 hu0 v0 hv0)
  have hdj_P_QR : ∀ u ∈ P.1, ∀ v ∈ Q.1.map (algIsoAct 1 v4 h4) ++ (R.1.map (algIsoAct 1 v3 h3)).map (algIsoAct 1 v4 h4),
      dj (tetSet u.1) (tetSet v.1) := by
    rw [← hQR_rhs]; exact disjShift_dj P (disjAdd Q R)
  have hstep1 : ScissorsEq ((P.1 ++ Q.1.map (algIsoAct 1 v1 h1)) ++ R.1.map (algIsoAct 1 v2 h2))
      (P.1 ++ (Q.1.map (algIsoAct 1 v1 h1) ++ R.1.map (algIsoAct 1 v2 h2))) := by
    apply scissorsEq_of_union_eq (disjAdd (disjAdd P Q) R).2
    change polyU ((P.1 ++ Q.1.map (algIsoAct 1 v1 h1)) ++ R.1.map (algIsoAct 1 v2 h2)) = _
    rw [List.append_assoc]
  have hdj_Q1_R2 : ∀ u ∈ Q.1.map (algIsoAct 1 v1 h1), ∀ v ∈ R.1.map (algIsoAct 1 v2 h2),
      dj (tetSet u.1) (tetSet v.1) := fun u hu v hv =>
    disjShift_dj (disjAdd P Q) R u (List.mem_append_right _ hu) v hv
  have hdj_P_Q1R2 : ∀ u ∈ P.1, ∀ v ∈ Q.1.map (algIsoAct 1 v1 h1) ++ R.1.map (algIsoAct 1 v2 h2),
      dj (tetSet u.1) (tetSet v.1) := fun u hu v hv => by
    rcases List.mem_append.mp hv with h | h
    · exact disjShift_dj P Q u hu v h
    · exact disjShift_dj (disjAdd P Q) R u (List.mem_append_left _ hu) v h
  have hstep2 : ScissorsEq (Q.1.map (algIsoAct 1 v1 h1) ++ R.1.map (algIsoAct 1 v2 h2))
      (Q.1.map (algIsoAct 1 v4 h4) ++ (R.1.map (algIsoAct 1 v3 h3)).map (algIsoAct 1 v4 h4)) :=
    scissorsEq_append hQ_to hR_to hdj_Q1_R2 hdj_QR_rhs
  have hstep3 : ScissorsEq (P.1 ++ (Q.1.map (algIsoAct 1 v1 h1) ++ R.1.map (algIsoAct 1 v2 h2)))
      (P.1 ++ (Q.1.map (algIsoAct 1 v4 h4) ++ (R.1.map (algIsoAct 1 v3 h3)).map (algIsoAct 1 v4 h4))) :=
    scissorsEq_append (scissorsEq_refl P.2) hstep2 hdj_P_Q1R2 hdj_P_QR
  have hgoal : (disjAdd P (disjAdd Q R)).1 =
      P.1 ++ (Q.1.map (algIsoAct 1 v4 h4) ++ (R.1.map (algIsoAct 1 v3 h3)).map (algIsoAct 1 v4 h4)) := by
    simp only [disjAdd, List.map_append]; rfl
  rw [hgoal]
  exact scissorsEq_trans hstep1 hstep3

lemma seq_refl (P : Poly) : ScissorsEq P.1 P.1 := scissorsEq_refl P.2

lemma canonPoly_zero : canonPoly 0 (le_refl _) = zeroPoly :=
  Subtype.ext (by simp [canonPoly, zeroPoly, canonBox])

lemma scissorsEq_disjAdd_zero (P : Poly) : ScissorsEq (disjAdd P zeroPoly).1 P.1 := by
  have heq : (disjAdd P zeroPoly).1 = P.1 := by simp [disjAdd, zeroPoly]
  rw [heq]; exact scissorsEq_refl P.2

lemma scissorsEq_append_disjAdd {P Q : List AlgTetR} (hP : pw P) (hQ : pw Q)
    (hdj : ∀ u ∈ P, ∀ v ∈ Q, dj (tetSet u.1) (tetSet v.1)) :
    ScissorsEq (P ++ Q) (disjAdd ⟨P, hP⟩ ⟨Q, hQ⟩).1 :=
  scissorsEq_append (scissorsEq_refl hP) (scissorsEq_iso (disjShift_iso ⟨P, hP⟩ ⟨Q, hQ⟩) hQ)
    hdj (disjShift_dj ⟨P, hP⟩ ⟨Q, hQ⟩)

lemma scissorsEq_canonPoly_add (V1 V2 : AlgReal) (h1 : 0 ≤ (V1 : ℝ)) (h2 : 0 ≤ (V2 : ℝ)) :
    ScissorsEq (disjAdd (canonPoly V1 h1) (canonPoly V2 h2)).1 (canonBox (V1 + V2) (add_nonneg h1 h2)) :=
  @canonBox_combine_two _ _ V1 V2 h1 h2 (scissorsEq_refl (canonBox_props V1 h1).1)
    (scissorsEq_symm (scissorsEq_iso (disjShift_iso (canonPoly V1 h1) (canonPoly V2 h2)) (canonBox_props V2 h2).1))
    (disjShift_dj (canonPoly V1 h1) (canonPoly V2 h2))

lemma polyDetVol_disjAdd (P Q : Poly) :
    polyDetVol (disjAdd P Q).1 = polyDetVol P.1 + polyDetVol Q.1 := by
  simp [disjAdd, polyDetVol_append, polyDetVol_map_iso]

lemma scissorsEq_scale_disjAdd (c : AlgReal) (hc : (c : ℝ) ≠ 0) (P Q : Poly) :
    ScissorsEq (scalePoly c hc (disjAdd P Q).1)
      (disjAdd ⟨scalePoly c hc P.1, pw_scalePoly c hc P.2⟩ ⟨scalePoly c hc Q.1, pw_scalePoly c hc Q.2⟩).1 := by
  have heq : scalePoly c hc (disjAdd P Q).1 =
      scalePoly c hc P.1 ++ scalePoly c hc (Q.1.map (algIsoAct 1 (disjShift P Q) (disjShift_iso P Q))) := by
    simp [disjAdd, scalePoly, List.map_append]
  rw [heq]
  have hQsc : ScissorsEq (scalePoly c hc (Q.1.map (algIsoAct 1 (disjShift P Q) (disjShift_iso P Q))))
      (scalePoly c hc Q.1) :=
    scissorsEq_scale c hc (scissorsEq_symm (scissorsEq_iso (disjShift_iso P Q) Q.2))
  have hdjL : ∀ u ∈ scalePoly c hc P.1,
      ∀ v ∈ scalePoly c hc (Q.1.map (algIsoAct 1 (disjShift P Q) (disjShift_iso P Q))),
      dj (tetSet u.1) (tetSet v.1) := by
    intro u hu v hv
    rcases List.mem_map.mp hu with ⟨u0, hu0, rfl⟩
    rcases List.mem_map.mp hv with ⟨v0, hv0, rfl⟩
    change dj (tetSet (scaleTet c u0.1)) (tetSet (scaleTet c v0.1))
    rw [scaleTet_tetSet c hc, scaleTet_tetSet c hc]
    exact affEquiv_preserves_dj (scaleAffEquiv c hc) (disjShift_dj P Q u0 hu0 v0 hv0)
  have hR := scissorsEq_iso (disjShift_iso ⟨scalePoly c hc P.1, pw_scalePoly c hc P.2⟩
    ⟨scalePoly c hc Q.1, pw_scalePoly c hc Q.2⟩) (pw_scalePoly c hc Q.2)
  exact scissorsEq_append (scissorsEq_refl (pw_scalePoly c hc P.2)) (scissorsEq_trans hQsc hR)
    hdjL (disjShift_dj _ _)

/-- Every disjoint polyhedron `C` has a complement `D` whose union with `C` is a canonical box! -/
lemma box_complement_aux (C : List AlgTetR) :
    ∀ (B : List AlgTetR), pw C → pw B → polyU C ⊆ polyU B →
    ∃ D : List AlgTetR, pw D ∧ (∀ u ∈ C, ∀ v ∈ D, dj (tetSet u.1) (tetSet v.1)) ∧
      polyU (C ++ D) = polyU B := by
  induction C with
  | nil => intro B _ hB _; exact ⟨B, hB, by simp, by simp⟩
  | cons t ts ih =>
    intro B hC hB hsub
    have hCc := List.pairwise_cons.mp hC
    obtain ⟨Lin, Lout, hpw_io, hU_io, hLin, hLout⟩ := sliceListByTet t B hB
    have hpw_split := List.pairwise_append.mp hpw_io
    have ht_sub : tetSet t.1 ⊆ polyU B := fun x hx => hsub (Set.mem_biUnion (List.mem_cons_self ..) hx)
    have hts_sub : polyU ts ⊆ polyU Lout := by
      intro x hx; simp only [polyU, Set.mem_iUnion, exists_prop] at hx
      obtain ⟨r, hr, hxr⟩ := hx
      have hcl : tetSet r.1 ⊆ polyU Lout := by
        rw [← closure_interior_tetSet r.2.2]
        apply closure_minimal _ (isClosed_polyU Lout)
        intro y hy
        have hyB : y ∈ polyU B := hsub (Set.mem_biUnion (List.mem_cons_of_mem _ hr) (interior_subset hy))
        rw [← hU_io, polyU_append] at hyB
        rcases hyB with hyIn | hyOut
        · simp only [polyU, Set.mem_iUnion, exists_prop] at hyIn
          obtain ⟨s, hs, hys⟩ := hyIn
          have hyt : y ∈ tetSet t.1 := hLin s hs hys
          exact absurd hyt (Set.disjoint_left.mp (disjoint_tetSet_of_dj t.2.2 (dj_symm (hCc.1 r hr))) hy)
        · exact hyOut
      exact hcl hxr
    obtain ⟨D, hD, hdj_ts_D, hU_tsD⟩ := ih Lout hCc.2 hpw_split.2.1 hts_sub
    have hdj_t_D : ∀ v ∈ D, dj (tetSet t.1) (tetSet v.1) := by
      intro v hv
      unfold dj; rw [Set.disjoint_left]; intro x hxt hxv
      have hxout : x ∈ polyU Lout := by
        rw [← hU_tsD]; exact Set.mem_biUnion (List.mem_append_right _ hv) (interior_subset hxv)
      simp only [polyU, Set.mem_iUnion, exists_prop] at hxout
      obtain ⟨s, hs, hxs⟩ := hxout
      exact Set.disjoint_left.mp (disjoint_tetSet_of_dj s.2.2 (dj_symm (hLout s hs))) hxt hxs
    refine ⟨D, hD, fun u hu v hv => ?_, ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hts
      · exact hdj_t_D v hv
      · exact hdj_ts_D u hts v hv
    · have hU1 : polyU ((t :: ts) ++ D) = tetSet t.1 ∪ polyU (ts ++ D) := by ext x; simp [polyU]
      rw [hU1, hU_tsD]
      apply Set.Subset.antisymm
      · exact Set.union_subset ht_sub (by rw [← hU_io, polyU_append]; exact Set.subset_union_right)
      · rw [← hU_io, polyU_append]
        refine Set.union_subset (fun x hx => ?_) Set.subset_union_right
        simp only [polyU, Set.mem_iUnion, exists_prop] at hx
        obtain ⟨s, hs, hxs⟩ := hx
        exact Or.inl (hLin s hs hxs)

lemma box_complement (C : Poly) :
    ∃ (D : Poly) (V : AlgReal) (hV : 0 ≤ (V : ℝ)),
      ScissorsEq (disjAdd C D).1 (canonBox V hV) := by
  let M : AlgReal := polyBound C.1 + 1
  have hM : 0 < (M : ℝ) := by change 0 < (polyBound C.1 : ℝ) + 1; linarith [polyBound_nonneg C.1]
  have h2M : 0 < ((2 * M : AlgReal) : ℝ) := by
    change 0 < ((2 : AlgReal) : ℝ) * (M : ℝ); rw [alg_coe_two]; linarith
  let vsh : R3 := ![-(M : ℝ), -(M : ℝ), -(M : ℝ)]
  have hvsh : IsAlgIso 1 vsh := isAlgIso_trans vsh fun i => by fin_cases i <;> simp [vsh, AlgReal.neg_mem M.2]
  let B0 := rectBox (2 * M) (2 * M) (2 * M) h2M h2M h2M
  let B := B0.map (algIsoAct 1 vsh hvsh)
  have hB0 := rectBox_props (2 * M) (2 * M) (2 * M) h2M h2M h2M
  have hB_pw : pw B := pw_map_iso hvsh hB0.1
  have hsub : polyU C.1 ⊆ polyU B := by
    intro x hx; rw [polyU_map_iso, hB0.2.1]
    refine ⟨fun j => x j + M, ?_, ?_⟩
    · have h2Meq : ((2 * M : AlgReal) : ℝ) = 2 * (M : ℝ) := by
        change ((2 : AlgReal) : ℝ) * (M : ℝ) = _; rw [alg_coe_two]
      simp only [boxSet, Set.mem_ofPred_eq, h2Meq]
      have h0 := polyU_bounded C.1 x hx 0
      have h1 := polyU_bounded C.1 x hx 1
      have h2 := polyU_bounded C.1 x hx 2
      have hMeq : (M : ℝ) = (polyBound C.1 : ℝ) + 1 := rfl
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · ext j; fin_cases j <;> simp [applyIso, Matrix.one_apply, vsh]
  obtain ⟨D, hD, hdj, hU⟩ := box_complement_aux C.1 B C.2 hB_pw hsub
  have hsc_B : ScissorsEq B (canonBox ((2 * M) * (2 * M) * (2 * M)) (mul_pos (mul_pos h2M h2M) h2M).le) :=
    scissorsEq_trans (scissorsEq_symm (scissorsEq_iso hvsh hB0.1))
      (rectBox_to_canonBox (2 * M) (2 * M) (2 * M) h2M h2M h2M)
  refine ⟨⟨D, hD⟩, (2 * M) * (2 * M) * (2 * M), (mul_pos (mul_pos h2M h2M) h2M).le, ?_⟩
  exact scissorsEq_trans (scissorsEq_symm (scissorsEq_append_disjAdd C.2 hD hdj))
    (scissorsEq_trans (scissorsEq_of_union_eq (pw_append C.2 hD hdj) hU) hsc_B)

/-- Standard 8-piece homothety dissection of `(a+b)t` into `a·t`, `b·t`, and two oblique prisms! -/
lemma tetDet_ot (x y z : ℝ) : tetDet (ot x y z) = x * y * z := by
  unfold tetDet ot; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]

lemma tetSet_ot_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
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
        simp [ot, tetStepMat, hx.ne', hy.ne', hz.ne']
    rw [hinv]; simp [stdSet, stdOpen]

lemma tetSet_stdPrism1 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let A : R3 := ![a, 0, 0]; let B : R3 := ![a, a, 0]; let C : R3 := ![a, a, a]; let w : R3 := ![b, 0, 0]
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
          simp [prismTet1, A, B, C, w, tetStepMat]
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
          simp [prismTet2, A, B, C, w, tetStepMat]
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
          simp [prismTet3, A, B, C, w, tetStepMat]
        · field_simp [hb.ne']; ring
        · field_simp [ha.ne']
        · field_simp [ha.ne']
      rw [hinv]; simp [stdSet, stdOpen]

lemma tetSet_stdPrism2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let A : R3 := ![a, a, 0]; let B : R3 := ![a + b, a, 0]; let C : R3 := ![a + b, a + b, 0]; let w : R3 := ![0, 0, a]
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
          simp [prismTet1, A, B, C, w, tetStepMat]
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
          simp [prismTet2, A, B, C, w, tetStepMat]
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
          simp [prismTet3, A, B, C, w, tetStepMat]
        · rw [div_mul_cancel₀ _ hb.ne']; ring
        · rw [div_mul_cancel₀ _ hb.ne']; ring
        · rw [div_mul_cancel₀ _ ha.ne']
      rw [hinv]; simp [stdSet, stdOpen]

lemma tetSet_ot_shift (a b : ℝ) (hb : 0 < b) :
    tetSet (fun i j => ot b b b i j + a) = { p : R3 | a ≤ p 2 ∧ p 2 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 0 ≤ a + b } ∧
    interior (tetSet (fun i j => ot b b b i j + a)) = { p : R3 | a < p 2 ∧ p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < a + b } := by
  let t : RTet := fun i j => ot b b b i j + a
  change tetSet t = _ ∧ interior (tetSet t) = _
  have hdet : tetDet t ≠ 0 := by
    have heq : tetDet t = b * b * b := by unfold tetDet; rw [Matrix.det_fin_three]; simp [t, ot, Matrix.of_apply]
    rw [heq]; positivity
  have hinv_eq : ∀ p : R3, (tetAffEquiv t hdet).symm p = ![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] := by
    intro p; apply (tetAffEquiv t hdet).injective
    rw [AffineEquiv.apply_symm_apply, tetAffEquiv_apply]
    ext j; fin_cases j <;> simp [t, ot, tetStepMat] <;>
      (field_simp [hb.ne']; ring)
  apply tetSet_and_interior_of_mem hdet
  · intro p; rw [hinv_eq]
    have h0 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 0 = (p 0 - a) / b := rfl
    have h1 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 1 = (p 1 - a) / b := rfl
    have h2 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 2 = (p 2 - a) / b := rfl
    simp only [stdSet, Set.mem_ofPred_eq, h0, h1, h2]
    constructor
    · intro h
      refine ⟨div_nonneg (by linarith [h.1]) hb.le, div_le_div_of_nonneg_right (by linarith [h.2.1]) hb.le,
        div_le_div_of_nonneg_right (by linarith [h.2.2.1]) hb.le, (div_le_one hb).mpr (by linarith [h.2.2.2])⟩
    · intro h
      have k1 : 0 ≤ p 2 - a := (div_nonneg_iff.mp h.1).elim (fun x => x.1) (fun x => by linarith [x.2])
      have k2 : p 2 - a ≤ p 1 - a := by
        have := mul_le_mul_of_nonneg_right h.2.1 hb.le; rwa [div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne'] at this
      have k3 : p 1 - a ≤ p 0 - a := by
        have := mul_le_mul_of_nonneg_right h.2.2.1 hb.le; rwa [div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne'] at this
      have k4 : p 0 - a ≤ b := (div_le_one hb).mp h.2.2.2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro p; rw [hinv_eq]
    have h0 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 0 = (p 0 - a) / b := rfl
    have h1 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 1 = (p 1 - a) / b := rfl
    have h2 : (![(p 0 - a) / b, (p 1 - a) / b, (p 2 - a) / b] : R3) 2 = (p 2 - a) / b := rfl
    simp only [stdOpen, Set.mem_ofPred_eq, h0, h1, h2]
    constructor
    · intro h
      refine ⟨div_pos (by linarith [h.1]) hb, div_lt_div_of_pos_right (by linarith [h.2.1]) hb,
        div_lt_div_of_pos_right (by linarith [h.2.2.1]) hb, (div_lt_one hb).mpr (by linarith [h.2.2.2])⟩
    · intro h
      have k1 : 0 < p 2 - a := (div_pos_iff.mp h.1).elim (fun x => x.1) (fun x => by linarith [x.2])
      have k2 : p 2 - a < p 1 - a := by
        have := mul_lt_mul_of_pos_right h.2.1 hb; rwa [div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne'] at this
      have k3 : p 1 - a < p 0 - a := by
        have := mul_lt_mul_of_pos_right h.2.2.1 hb; rwa [div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne'] at this
      have k4 : p 0 - a < b := (div_lt_one hb).mp h.2.2.2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma homPos_add_single_scissors (c1 c2 : AlgReal) (h1 : 0 < (c1 : ℝ)) (h2 : 0 < (c2 : ℝ)) (t : AlgTetR) :
    ∃ (V : AlgReal) (hV : 0 ≤ (V : ℝ)),
      ScissorsEq [scaleAlgTet (c1 + c2) (add_pos h1 h2).ne' t]
        (disjAdd (disjAdd ⟨[scaleAlgTet c1 h1.ne' t], by simp [pw]⟩ ⟨[scaleAlgTet c2 h2.ne' t], by simp [pw]⟩)
          (canonPoly V hV)).1 := by
  let a : ℝ := c1; let b : ℝ := c2
  have ha : 0 < a := h1; have hb : 0 < b := h2; have hab : 0 < a + b := add_pos ha hb
  let M := tetStepMat t.1
  have hdetM : M.det ≠ 0 := by rw [det_tetStepMat]; exact t.2.2
  let L : R3 ≃ₗ[ℝ] R3 := Matrix.toLin' M |>.equivOfDetNeZero (by simpa [LinearMap.det_toLin'] using hdetM)
  let e : R3 ≃ᵃ[ℝ] R3 := L.toAffineEquiv
  have he_apply : ∀ x : R3, e x = M.mulVec x := fun _ => rfl
  have hM_alg : ∀ i j, M i j ∈ AlgReal := fun i j => by
    fin_cases j <;> simp [M, tetStepMat] <;> exact AlgReal.sub_mem (t.2.1 _ _) (t.2.1 _ _)
  have he_alg : ∀ x : R3, (∀ j, x j ∈ AlgReal) → ∀ j, e x j ∈ AlgReal := fun x hx j => by
    rw [he_apply]; simp only [Matrix.mulVec, dotProduct]
    exact AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hM_alg j k) (hx k)
  have he_det : ∀ s : RTet, tetDet s ≠ 0 → tetDet (fun i => e (s i)) ≠ 0 := by
    intro s hs
    have hmat : (Matrix.of fun i j : Fin 3 => e (s i.succ) j - e (s 0) j) =
        (Matrix.of fun i j : Fin 3 => s i.succ j - s 0 j) * M.transpose := by
      ext i j; simp only [he_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    unfold tetDet; rw [hmat, Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hs hdetM
  let mkT : (s : RTet) → (∀ i j, s i j ∈ AlgReal) → tetDet s ≠ 0 → AlgTetR :=
    fun s hs1 hs2 => ⟨fun i => e (s i), fun i => he_alg (s i) (hs1 i), he_det s hs2⟩
  let sBig : RTet := ot (a + b) (a + b) (a + b)
  let sA : RTet := ot a a a
  let sB : RTet := fun i j => ot b b b i j + a
  let A1 : R3 := ![a, 0, 0]; let B1 : R3 := ![a, a, 0]; let C1 : R3 := ![a, a, a]; let w1 : R3 := ![b, 0, 0]
  let A2 : R3 := ![a, a, 0]; let B2 : R3 := ![a + b, a, 0]; let C2 : R3 := ![a + b, a + b, 0]; let w2 : R3 := ![0, 0, a]
  let sP11 := prismTet1 A1 B1 C1 w1; let sP12 := prismTet2 A1 B1 C1 w1; let sP13 := prismTet3 A1 B1 C1 w1
  let sP21 := prismTet1 A2 B2 C2 w2; let sP22 := prismTet2 A2 B2 C2 w2; let sP23 := prismTet3 A2 B2 C2 w2
  have hc1 : a ∈ AlgReal := c1.2; have hc2 : b ∈ AlgReal := c2.2
  have hcab : a + b ∈ AlgReal := AlgReal.add_mem hc1 hc2; have h0 : (0 : ℝ) ∈ AlgReal := AlgReal.zero_mem
  have hBig1 : ∀ i j, sBig i j ∈ AlgReal := fun i j => by fin_cases i <;> fin_cases j <;> simp [sBig, ot, h0, hcab]
  have hBig2 : tetDet sBig ≠ 0 := by rw [tetDet_ot]; positivity
  have hA1 : ∀ i j, sA i j ∈ AlgReal := fun i j => by fin_cases i <;> fin_cases j <;> simp [sA, ot, h0, hc1]
  have hA2 : tetDet sA ≠ 0 := by rw [tetDet_ot]; positivity
  have hB1 : ∀ i j, sB i j ∈ AlgReal := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [sB, ot, hc1]
    all_goals exact AlgReal.add_mem hc2 hc1
  have hB2 : tetDet sB ≠ 0 := by
    have : tetDet sB = b * b * b := by unfold tetDet sB; rw [Matrix.det_fin_three]; simp [ot, Matrix.of_apply]
    rw [this]; positivity
  have haab : 0 < a * a * b := by positivity
  have habb : 0 < a * b * b := by positivity
  have hP11_1 : ∀ i j, sP11 i j ∈ AlgReal := fun i j => by fin_cases i <;> fin_cases j <;> simp [sP11, prismTet1, A1, B1, C1, w1, h0, hc1, hcab]
  have hP11_2 : tetDet sP11 ≠ 0 := by
    have : tetDet sP11 = a * a * b := by unfold tetDet sP11 prismTet1; rw [Matrix.det_fin_three]; simp [A1, B1, C1, w1, Matrix.of_apply]
    rw [this]; positivity
  have hP12_1 : ∀ i j, sP12 i j ∈ AlgReal := fun i j => by fin_cases i <;> fin_cases j <;> simp [sP12, prismTet2, A1, B1, C1, w1, h0, hc1, hcab]
  have hP12_2 : tetDet sP12 ≠ 0 := by
    have : tetDet sP12 = -(a * a * b) := by unfold tetDet sP12 prismTet2; rw [Matrix.det_fin_three]; simp [A1, B1, C1, w1, Matrix.of_apply]; ring
    rw [this]; linarith
  have hP13_1 : ∀ i j, sP13 i j ∈ AlgReal := fun i j => by fin_cases i <;> fin_cases j <;> simp [sP13, prismTet3, A1, B1, C1, w1, h0, hc1, hcab]
  have hP13_2 : tetDet sP13 ≠ 0 := by
    have : tetDet sP13 = a * a * b := by unfold tetDet sP13 prismTet3; rw [Matrix.det_fin_three]; simp [A1, B1, C1, w1, Matrix.of_apply]; ring
    rw [this]; positivity
  have hP21_1 : ∀ i j, sP21 i j ∈ AlgReal := fun i j => by fin_cases i <;> fin_cases j <;> simp [sP21, prismTet1, A2, B2, C2, w2, h0, hc1, hcab]
  have hP21_2 : tetDet sP21 ≠ 0 := by
    have : tetDet sP21 = a * b * b := by unfold tetDet sP21 prismTet1; rw [Matrix.det_fin_three]; simp [A2, B2, C2, w2, Matrix.of_apply]; ring
    rw [this]; positivity
  have hP22_1 : ∀ i j, sP22 i j ∈ AlgReal := fun i j => by fin_cases i <;> fin_cases j <;> simp [sP22, prismTet2, A2, B2, C2, w2, h0, hc1, hcab]
  have hP22_2 : tetDet sP22 ≠ 0 := by
    have : tetDet sP22 = -(a * b * b) := by
      unfold tetDet sP22 prismTet2; rw [Matrix.det_fin_three]
      simp only [A2, B2, C2, w2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    rw [this]; exact neg_ne_zero.mpr habb.ne'
  have hP23_1 : ∀ i j, sP23 i j ∈ AlgReal := fun i j => by fin_cases i <;> fin_cases j <;> simp [sP23, prismTet3, A2, B2, C2, w2, h0, hc1, hcab]
  have hP23_2 : tetDet sP23 ≠ 0 := by
    have : tetDet sP23 = a * b * b := by unfold tetDet sP23 prismTet3; rw [Matrix.det_fin_three]; simp [A2, B2, C2, w2, Matrix.of_apply]
    rw [this]; positivity
  obtain ⟨hSBig, _⟩ := tetSet_ot_pos hab hab hab
  obtain ⟨hSA, hOA⟩ := tetSet_ot_pos ha ha ha
  obtain ⟨hSB, hOB⟩ := tetSet_ot_shift a b hb
  obtain ⟨⟨hSP11, hOP11⟩, ⟨hSP12, hOP12⟩, ⟨hSP13, hOP13⟩⟩ := tetSet_stdPrism1 a b ha hb
  obtain ⟨⟨hSP21, hOP21⟩, ⟨hSP22, hOP22⟩, ⟨hSP23, hOP23⟩⟩ := tetSet_stdPrism2 a b ha hb
  let stdList : List RTet := [sA, sB, sP11, sP12, sP13, sP21, sP22, sP23]
  have hStdU : (⋃ s ∈ stdList, tetSet s) = tetSet sBig := by
    ext p
    simp only [stdList, List.mem_cons, List.not_mem_nil, or_false, Set.iUnion_iUnion_eq_or_left,
      Set.iUnion_iUnion_eq_left, Set.mem_union]
    rw [hSBig, hSA, hSB, hSP11, hSP12, hSP13, hSP21, hSP22, hSP23]
    simp only [Set.mem_ofPred_eq]
    have hdiv : ∀ {u v d : ℝ}, 0 < d → (u / d ≤ v / d ↔ u ≤ v) := fun hd =>
      ⟨fun h => by have := mul_le_mul_of_nonneg_right h hd.le; rwa [div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne'] at this,
       fun h => div_le_div_of_nonneg_right h hd.le⟩
    have hdiv0 : ∀ {u d : ℝ}, 0 < d → (0 ≤ u / d ↔ 0 ≤ u) := fun {u _} hd => by simpa using hdiv (u := 0) (v := u) hd
    have hdiv1 : ∀ {u d : ℝ}, 0 < d → (u / d ≤ 1 ↔ u ≤ d) := fun hd => div_le_one hd
    simp only [hdiv0 hab, hdiv0 ha, hdiv0 hb, hdiv hab, hdiv ha, hdiv hb, hdiv1 hab, hdiv1 ha, hdiv1 hb]
    constructor
    · rintro (⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ |
              ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩)
      · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have hlt : (p 0 - a) * a ≤ p 2 * b := by
          have := mul_le_mul_of_nonneg_right h2 (mul_pos ha hb).le; field_simp [ha.ne', hb.ne'] at this; linarith
        exact ⟨by nlinarith, by linarith, by linarith, by nlinarith⟩
      · have hlt1 : p 2 * b ≤ (p 0 - a) * a := by
          have := mul_le_mul_of_nonneg_right h2 (mul_pos ha hb).le; field_simp [ha.ne', hb.ne'] at this; linarith
        have hlt2 : (p 0 - a) * a ≤ p 1 * b := by
          have := mul_le_mul_of_nonneg_right h3 (mul_pos ha hb).le; field_simp [ha.ne', hb.ne'] at this; linarith
        exact ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩
      · have hlt : p 1 * b ≤ (p 0 - a) * a := by
          have := mul_le_mul_of_nonneg_right h3 (mul_pos ha hb).le; field_simp [ha.ne', hb.ne'] at this; linarith
        have hp1a : p 1 ≤ a := by nlinarith
        have hap0 : a ≤ p 0 := by nlinarith
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have hlt : p 2 * b ≤ (p 1 - a) * a := by
          have := mul_le_mul_of_nonneg_right h2 (mul_pos ha hb).le; field_simp [ha.ne', hb.ne'] at this; linarith
        have hp2a : p 2 ≤ a := by nlinarith
        have hap1 : a ≤ p 1 := by nlinarith
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have hlt1 : (p 1 - a) * a ≤ p 2 * b := by
          have := mul_le_mul_of_nonneg_right h2 (mul_pos ha hb).le; field_simp [ha.ne', hb.ne'] at this; linarith
        have hlt2 : p 2 * b ≤ (p 0 - a) * a := by
          have := mul_le_mul_of_nonneg_right h3 (mul_pos ha hb).le; field_simp [ha.ne', hb.ne'] at this; linarith
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by linarith⟩
      · have hlt : (p 0 - a) * a ≤ p 2 * b := by
          have := mul_le_mul_of_nonneg_right h3 (mul_pos ha hb).le; field_simp [ha.ne', hb.ne'] at this; linarith
        have hp0ab : p 0 ≤ a + b := by nlinarith
        exact ⟨by nlinarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      by_cases hx0 : p 0 ≤ a
      · exact Or.inl ⟨h0, h1, h2, hx0⟩
      · push Not at hx0
        by_cases hx1 : p 1 ≤ a
        · rcases le_total ((p 0 - a) / b) (p 2 / a) with hc | hc
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hc, h1, hx1⟩))
          · rcases le_total ((p 0 - a) / b) (p 1 / a) with hd | hd
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hc, hd, hx1⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, hd, by linarith⟩))))
        · push Not at hx1
          by_cases hx2 : p 2 ≤ a
          · rcases le_total (p 2 / a) ((p 1 - a) / b) with hc | hc
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hc, by linarith, by linarith⟩)))))
            · rcases le_total (p 2 / a) ((p 0 - a) / b) with hd | hd
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, hc, hd, by linarith⟩))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, hd, hx2⟩))))))
          · push Not at hx2; exact Or.inr (Or.inl ⟨hx2.le, h1, h2, h3⟩)
  have hStdDj : stdList.Pairwise (fun u v => dj (tetSet u) (tetSet v)) := by
    have hlt_a : ∀ {u : ℝ}, u / a < 1 → u < a := fun h => (div_lt_one ha).mp h
    have hgt_a : ∀ {u : ℝ}, 0 < (u - a) / b → a < u := fun h => by have := (div_pos_iff_of_pos_right hb).mp h; linarith
    have hA_box : ∀ p ∈ interior (tetSet sA), p 0 < a := fun p hp => by rw [show sA = ot a a a from rfl, hOA] at hp; exact hlt_a hp.2.2.2
    have hB_box : ∀ p ∈ interior (tetSet sB), a < p 2 ∧ a < p 1 ∧ a < p 0 := fun p hp => by
      rw [show sB = (fun i j => ot b b b i j + a) from rfl, hOB] at hp
      exact ⟨hp.1, by linarith [hp.1, hp.2.1], by linarith [hp.1, hp.2.1, hp.2.2.1]⟩
    have hP11_box : ∀ p ∈ interior (tetSet sP11), a < p 0 ∧ p 1 < a ∧ (p 0 - a) / b < p 2 / a := fun p hp => by
      rw [show sP11 = prismTet1 A1 B1 C1 w1 from rfl, hOP11] at hp; exact ⟨hgt_a hp.1, hlt_a hp.2.2.2, hp.2.1⟩
    have hP12_box : ∀ p ∈ interior (tetSet sP12), a < p 0 ∧ p 1 < a ∧ p 2 / a < (p 0 - a) / b ∧ (p 0 - a) / b < p 1 / a := fun p hp => by
      rw [show sP12 = prismTet2 A1 B1 C1 w1 from rfl, hOP12] at hp; exact ⟨hgt_a (lt_trans hp.1 hp.2.1), hlt_a hp.2.2.2, hp.2.1, hp.2.2.1⟩
    have hP13_box : ∀ p ∈ interior (tetSet sP13), a < p 0 ∧ p 1 < a ∧ p 1 / a < (p 0 - a) / b := fun p hp => by
      rw [show sP13 = prismTet3 A1 B1 C1 w1 from rfl, hOP13] at hp
      exact ⟨hgt_a (lt_trans (lt_trans hp.1 hp.2.1) hp.2.2.1), hlt_a (lt_trans hp.2.2.1 hp.2.2.2), hp.2.2.1⟩
    have hP21_box : ∀ p ∈ interior (tetSet sP21), a < p 1 ∧ p 2 < a ∧ p 2 / a < (p 1 - a) / b := fun p hp => by
      rw [show sP21 = prismTet1 A2 B2 C2 w2 from rfl, hOP21] at hp
      exact ⟨hgt_a (lt_trans hp.1 hp.2.1), hlt_a (lt_trans (lt_trans hp.2.1 hp.2.2.1) hp.2.2.2), hp.2.1⟩
    have hP22_box : ∀ p ∈ interior (tetSet sP22), a < p 1 ∧ p 2 < a ∧ (p 1 - a) / b < p 2 / a ∧ p 2 / a < (p 0 - a) / b := fun p hp => by
      rw [show sP22 = prismTet2 A2 B2 C2 w2 from rfl, hOP22] at hp
      exact ⟨hgt_a hp.1, hlt_a (lt_trans hp.2.2.1 hp.2.2.2), hp.2.1, hp.2.2.1⟩
    have hP23_box : ∀ p ∈ interior (tetSet sP23), a < p 1 ∧ p 2 < a ∧ (p 0 - a) / b < p 2 / a := fun p hp => by
      rw [show sP23 = prismTet3 A2 B2 C2 w2 from rfl, hOP23] at hp; exact ⟨hgt_a hp.1, hlt_a hp.2.2.2, hp.2.2.1⟩
    have hA_full : ∀ p ∈ interior (tetSet sA), p 2 < a ∧ p 1 < a ∧ p 0 < a := fun p hp => by
      rw [show sA = ot a a a from rfl, hOA] at hp
      exact ⟨hlt_a (lt_trans hp.2.1 (lt_trans hp.2.2.1 hp.2.2.2)), hlt_a (lt_trans hp.2.2.1 hp.2.2.2), hlt_a hp.2.2.2⟩
    simp only [stdList, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true, dj, Set.disjoint_left]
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
    · intro p h1 h2; rw [show sP11 = prismTet1 A1 B1 C1 w1 from rfl, hOP11] at h1; linarith [h1.2.1, h1.2.2.1, (hP13_box p h2).2.2]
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
    · intro p h1 h2; rw [show sP21 = prismTet1 A2 B2 C2 w2 from rfl, hOP21] at h1; linarith [h1.2.1, h1.2.2.1, (hP23_box p h2).2.2]
    · intro p h1 h2; linarith [(hP22_box p h1).2.2.2, (hP23_box p h2).2.2]
  let tBig := mkT sBig hBig1 hBig2
  let tA := mkT sA hA1 hA2; let tB := mkT sB hB1 hB2
  let tP11 := mkT sP11 hP11_1 hP11_2; let tP12 := mkT sP12 hP12_1 hP12_2; let tP13 := mkT sP13 hP13_1 hP13_2
  let tP21 := mkT sP21 hP21_1 hP21_2; let tP22 := mkT sP22 hP22_1 hP22_2; let tP23 := mkT sP23 hP23_1 hP23_2
  let L8 : List AlgTetR := [tA, tB, tP11, tP12, tP13, tP21, tP22, tP23]
  have hL8_pw : pw L8 := by
    have hmap : ∀ {u v : RTet}, dj (tetSet u) (tetSet v) → dj (tetSet (fun i => e (u i))) (tetSet (fun i => e (v i))) := fun huv => by
      rw [← image_tetSet_affEquiv, ← image_tetSet_affEquiv]; exact affEquiv_preserves_dj e huv
    have h1 : (stdList.map (fun s i => e (s i))).Pairwise (fun u v => dj (tetSet u) (tetSet v)) :=
      List.pairwise_map.mpr (hStdDj.imp fun h => hmap h)
    have h2 : (L8.map Subtype.val).Pairwise (fun u v => dj (tetSet u) (tetSet v)) := h1
    exact (List.pairwise_map (R := fun u v => dj (tetSet u) (tetSet v)) (f := Subtype.val)).mp h2
  have hL8_U : polyU [tBig] = polyU L8 := by
    have he1 : polyU [tBig] = e '' tetSet sBig := by
      simp only [polyU, List.mem_singleton, Set.iUnion_iUnion_eq_left, tBig, mkT]
      exact (image_tetSet_affEquiv e sBig).symm
    have he2 : polyU L8 = e '' (⋃ s ∈ stdList, tetSet s) := by
      simp only [polyU, L8, stdList, List.mem_cons, List.not_mem_nil, or_false,
        Set.iUnion_iUnion_eq_or_left, Set.iUnion_iUnion_eq_left,
        Set.image_union, tA, tB, tP11, tP12, tP13, tP21, tP22, tP23, mkT, image_tetSet_affEquiv]
    rw [he1, he2, hStdU]
  -- Translate tBig, tA, tB to scaleAlgTet!
  have hsc_Big : ScissorsEq [scaleAlgTet (c1 + c2) (add_pos h1 h2).ne' t] [tBig] := by
    let v : R3 := fun j => -((a + b) * t.1 0 j)
    have hv : IsAlgIso 1 v := isAlgIso_trans v fun j => AlgReal.neg_mem (AlgReal.mul_mem hcab (t.2.1 0 j))
    have heq : algIsoAct 1 v hv (scaleAlgTet (c1 + c2) (add_pos h1 h2).ne' t) = tBig := by
      apply Subtype.ext; funext i; ext j
      have hsub : M.mulVec (sBig i) j = (a + b) * (t.1 i j - t.1 0 j) := by
        fin_cases i <;> simp [M, sBig, ot, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      simp only [algIsoAct, applyIsoTet, applyIso, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, scaleAlgTet, scaleTet, IntermediateField.coe_add, v, tBig, mkT, he_apply, hsub]
      dsimp only [a, b]; ring
    simpa [heq] using scissorsEq_iso hv (by simp [pw] : pw [scaleAlgTet (c1 + c2) (add_pos h1 h2).ne' t])
  have hsc_A : ScissorsEq [tA] [scaleAlgTet c1 h1.ne' t] := by
    let v : R3 := fun j => a * t.1 0 j
    have hv : IsAlgIso 1 v := isAlgIso_trans v fun j => AlgReal.mul_mem hc1 (t.2.1 0 j)
    have heq : algIsoAct 1 v hv tA = scaleAlgTet c1 h1.ne' t := by
      apply Subtype.ext; funext i; ext j
      have hsub : M.mulVec (sA i) j = a * (t.1 i j - t.1 0 j) := by
        fin_cases i <;> simp [M, sA, ot, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      simp only [algIsoAct, applyIsoTet, applyIso, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, scaleAlgTet, scaleTet, v, tA, mkT, he_apply, hsub]; dsimp only [a]; ring
    simpa [heq] using scissorsEq_iso hv (by simp [pw] : pw [tA])
  have hsc_B : ScissorsEq [tB] [scaleAlgTet c2 h2.ne' t] := by
    let v : R3 := fun j => b * t.1 0 j - a * (t.1 3 j - t.1 0 j)
    have hv : IsAlgIso 1 v := isAlgIso_trans v fun j =>
      AlgReal.sub_mem (AlgReal.mul_mem hc2 (t.2.1 0 j)) (AlgReal.mul_mem hc1 (AlgReal.sub_mem (t.2.1 3 j) (t.2.1 0 j)))
    have heq : algIsoAct 1 v hv tB = scaleAlgTet c2 h2.ne' t := by
      apply Subtype.ext; funext i; ext j
      have hsub : M.mulVec (sB i) j = b * (t.1 i j - t.1 0 j) + a * (t.1 3 j - t.1 0 j) := by
        fin_cases i <;> simp [M, sB, ot, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      simp only [algIsoAct, applyIsoTet, applyIso, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, scaleAlgTet, scaleTet, v, tB, mkT, he_apply, hsub]; dsimp only [a, b]; ring
    simpa [heq] using scissorsEq_iso hv (by simp [pw] : pw [tB])
  -- The two prisms [tP11, tP12, tP13] and [tP21, tP22, tP23] are mkPrismList!
  have hlin_add : ∀ x y : R3, e (fun j => x j + y j) = fun j => e x j + e y j := fun x y => by
    ext j; simp only [he_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  have heA1 := he_alg A1 (fun j => by fin_cases j <;> simp [A1, hc1, h0])
  have heB1 := he_alg B1 (fun j => by fin_cases j <;> simp [B1, hc1, h0])
  have heC1 := he_alg C1 (fun j => by fin_cases j <;> simp [C1, hc1])
  have hew1 := he_alg w1 (fun j => by fin_cases j <;> simp [w1, hc2, h0])
  have hed1 : tetDet (prismTet1 (e A1) (e B1) (e C1) (e w1)) ≠ 0 := by
    have : prismTet1 (e A1) (e B1) (e C1) (e w1) = fun i => e (sP11 i) := by
      funext i; fin_cases i <;> simp [prismTet1, sP11, hlin_add]
    rw [this]; exact he_det sP11 hP11_2
  have heA2 := he_alg A2 (fun j => by fin_cases j <;> simp [A2, hc1, h0])
  have heB2 := he_alg B2 (fun j => by fin_cases j <;> simp [B2, hc1, hcab, h0])
  have heC2 := he_alg C2 (fun j => by fin_cases j <;> simp [C2, hcab, h0])
  have hew2 := he_alg w2 (fun j => by fin_cases j <;> simp [w2, hc1, h0])
  have hed2 : tetDet (prismTet1 (e A2) (e B2) (e C2) (e w2)) ≠ 0 := by
    have : prismTet1 (e A2) (e B2) (e C2) (e w2) = fun i => e (sP21 i) := by
      funext i; fin_cases i <;> simp [prismTet1, sP21, hlin_add]
    rw [this]; exact he_det sP21 hP21_2
  have hP1_eq : [tP11, tP12, tP13] = mkPrismList (e A1) (e B1) (e C1) (e w1) heA1 heB1 heC1 hew1 hed1 := by
    simp only [mkPrismList]; refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))
    · apply Subtype.ext; funext i; fin_cases i <;> simp [tP11, mkT, sP11, prismTet1, hlin_add]
    · apply Subtype.ext; funext i; fin_cases i <;> simp [tP12, mkT, sP12, prismTet2, hlin_add]
    · apply Subtype.ext; funext i; fin_cases i <;> simp [tP13, mkT, sP13, prismTet3, hlin_add]
  have hP2_eq : [tP21, tP22, tP23] = mkPrismList (e A2) (e B2) (e C2) (e w2) heA2 heB2 heC2 hew2 hed2 := by
    simp only [mkPrismList]; refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))
    · apply Subtype.ext; funext i; fin_cases i <;> simp [tP21, mkT, sP21, prismTet1, hlin_add]
    · apply Subtype.ext; funext i; fin_cases i <;> simp [tP22, mkT, sP22, prismTet2, hlin_add]
    · apply Subtype.ext; funext i; fin_cases i <;> simp [tP23, mkT, sP23, prismTet3, hlin_add]
  obtain ⟨V1, hV1, hscP1⟩ := obliquePrism_to_canonBox (e A1) (e B1) (e C1) (e w1) heA1 heB1 heC1 hew1 hed1
  obtain ⟨V2, hV2, hscP2⟩ := obliquePrism_to_canonBox (e A2) (e B2) (e C2) (e w2) heA2 heB2 heC2 hew2 hed2
  rw [← hP1_eq] at hscP1; rw [← hP2_eq] at hscP2
  -- Assemble L8 = ([tA] ++ [tB]) ++ ([tP11,tP12,tP13] ++ [tP21,tP22,tP23])
  have hL8_split : L8 = ([tA] ++ [tB]) ++ ([tP11, tP12, tP13] ++ [tP21, tP22, tP23]) := rfl
  rw [hL8_split] at hL8_pw
  have hsp1 := List.pairwise_append.mp hL8_pw
  have hspAB := List.pairwise_append.mp hsp1.1
  have hspP := List.pairwise_append.mp hsp1.2.1
  have hscAB : ScissorsEq ([tA] ++ [tB]) (disjAdd ⟨[scaleAlgTet c1 ha.ne' t], by simp [pw]⟩ ⟨[scaleAlgTet c2 hb.ne' t], by simp [pw]⟩).1 :=
    scissorsEq_trans (scissorsEq_append_disjAdd hspAB.1 hspAB.2.1 hspAB.2.2)
      (scissorsEq_disjAdd_congr hsc_A hsc_B)
  have hscPP : ScissorsEq ([tP11, tP12, tP13] ++ [tP21, tP22, tP23]) (canonBox (V1 + V2) (add_nonneg hV1 hV2)) :=
    canonBox_combine_two hscP1 hscP2 hspP.2.2
  refine ⟨V1 + V2, add_nonneg hV1 hV2, ?_⟩
  refine scissorsEq_trans hsc_Big (scissorsEq_trans (scissorsEq_of_union_eq (by simp [pw]) hL8_U) ?_)
  rw [hL8_split]
  exact scissorsEq_trans (scissorsEq_append_disjAdd hsp1.1 hsp1.2.1 hsp1.2.2)
    (scissorsEq_disjAdd_congr hscAB hscPP)

noncomputable def natMulPoly : ℕ → Poly → Poly
  | 0, _ => zeroPoly
  | n + 1, P => disjAdd P (natMulPoly n P)

lemma homPos_add_poly (c1 c2 : AlgReal) (h1 : 0 < (c1 : ℝ)) (h2 : 0 < (c2 : ℝ)) :
    ∀ (L : List AlgTetR) (hL : pw L),
    ∃ (V : AlgReal) (hV : 0 ≤ (V : ℝ)),
      ScissorsEq (scalePoly (c1 + c2) (add_pos h1 h2).ne' L)
        (disjAdd (disjAdd ⟨scalePoly c1 h1.ne' L, pw_scalePoly c1 h1.ne' hL⟩
                          ⟨scalePoly c2 h2.ne' L, pw_scalePoly c2 h2.ne' hL⟩)
          (canonPoly V hV)).1
  | [], _ => ⟨0, le_refl _, by
      have h0 : (disjAdd (disjAdd ⟨[], by simp [pw]⟩ ⟨[], by simp [pw]⟩) (canonPoly 0 (le_refl _))).1 = [] := by
        simp [disjAdd, canonPoly, canonBox]
      simp [scalePoly, h0]; exact scissorsEq_refl (by simp [pw])⟩
  | t :: ts, hL => by
    have hcons := List.pairwise_cons.mp hL
    have hab : 0 < ((c1 + c2 : AlgReal) : ℝ) := add_pos h1 h2
    obtain ⟨V1, hV1, ht1⟩ := homPos_add_single_scissors c1 c2 h1 h2 t
    obtain ⟨V2, hV2, hts⟩ := homPos_add_poly c1 c2 h1 h2 ts hcons.2
    have hsplit : ∀ (c : AlgReal) (hc : (c : ℝ) ≠ 0),
        ScissorsEq (scalePoly c hc (t :: ts))
          (disjAdd ⟨[scaleAlgTet c hc t], by simp [pw]⟩ ⟨scalePoly c hc ts, pw_scalePoly c hc hcons.2⟩).1 := fun c hc => by
      have heq : scalePoly c hc (t :: ts) = [scaleAlgTet c hc t] ++ scalePoly c hc ts := rfl
      rw [heq]
      apply scissorsEq_append_disjAdd (by simp [pw]) (pw_scalePoly c hc hcons.2)
      intro u hu v hv; simp only [List.mem_singleton] at hu; subst hu
      rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
      change dj (tetSet (scaleTet c t.1)) (tetSet (scaleTet c s.1))
      rw [scaleTet_tetSet c hc, scaleTet_tetSet c hc]
      exact affEquiv_preserves_dj (scaleAffEquiv c hc) (hcons.1 s hs)
    -- Rearrange ((A1 ⊔ B1) ⊔ C1) ⊔ ((A2 ⊔ B2) ⊔ C2) ~ ((A1 ⊔ A2) ⊔ (B1 ⊔ B2)) ⊔ (C1 ⊔ C2)
    let A1 : Poly := ⟨[scaleAlgTet c1 h1.ne' t], by simp [pw]⟩
    let A2 : Poly := ⟨scalePoly c1 h1.ne' ts, pw_scalePoly c1 h1.ne' hcons.2⟩
    let B1 : Poly := ⟨[scaleAlgTet c2 h2.ne' t], by simp [pw]⟩
    let B2 : Poly := ⟨scalePoly c2 h2.ne' ts, pw_scalePoly c2 h2.ne' hcons.2⟩
    let C1 := canonPoly V1 hV1; let C2 := canonPoly V2 hV2
    have hrearr : ScissorsEq (disjAdd (disjAdd (disjAdd A1 B1) C1) (disjAdd (disjAdd A2 B2) C2)).1
        (disjAdd (disjAdd (disjAdd A1 A2) (disjAdd B1 B2)) (disjAdd C1 C2)).1 := by
      have h4 : ∀ X Y Z W : Poly,
          ScissorsEq (disjAdd (disjAdd X Y) (disjAdd Z W)).1 (disjAdd (disjAdd X Z) (disjAdd Y W)).1 := fun X Y Z W =>
        scissorsEq_trans (scissorsEq_disjAdd_assoc X Y (disjAdd Z W))
          (scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_refl X.2)
            (scissorsEq_trans (scissorsEq_symm (scissorsEq_disjAdd_assoc Y Z W))
              (scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_comm Y Z) (scissorsEq_refl W.2))
                (scissorsEq_disjAdd_assoc Z Y W))))
            (scissorsEq_symm (scissorsEq_disjAdd_assoc X Z (disjAdd Y W))))
      exact scissorsEq_trans (h4 (disjAdd A1 B1) C1 (disjAdd A2 B2) C2)
        (scissorsEq_disjAdd_congr (h4 A1 B1 A2 B2) (scissorsEq_refl (disjAdd C1 C2).2))
    refine ⟨V1 + V2, add_nonneg hV1 hV2, ?_⟩
    refine scissorsEq_trans (hsplit (c1 + c2) hab.ne')
      (scissorsEq_trans (scissorsEq_disjAdd_congr ht1 hts)
        (scissorsEq_trans hrearr (scissorsEq_disjAdd_congr
          (scissorsEq_disjAdd_congr (scissorsEq_symm (hsplit c1 h1.ne')) (scissorsEq_symm (hsplit c2 h2.ne')))
          (scissorsEq_canonPoly_add V1 V2 hV1 hV2))))

lemma homPos_nat_scissors (P : Poly) : ∀ (n : ℕ) (hn : 0 < n),
    ∃ (V : AlgReal) (hV : 0 ≤ (V : ℝ)),
      ScissorsEq (scalePoly (n : AlgReal) (by exact_mod_cast hn.ne') P.1)
        (disjAdd (natMulPoly n P) (canonPoly V hV)).1
  | 0, hn => absurd hn (lt_irrefl 0)
  | 1, _ => ⟨0, le_refl _, by
      have hsc1 : scalePoly ((1 : ℕ) : AlgReal) (by exact_mod_cast (Nat.succ_pos 0).ne') P.1 = P.1 := by
        unfold scalePoly; conv_rhs => rw [← List.map_id P.1]
        congr 1; funext t; apply Subtype.ext; funext i; ext j; simp [scaleAlgTet, scaleTet]
      rw [hsc1, canonPoly_zero]
      exact scissorsEq_symm (scissorsEq_trans (scissorsEq_disjAdd_zero _) (scissorsEq_disjAdd_zero P))⟩
  | n + 2, _ => by
    have hn1 : 0 < n + 1 := Nat.succ_pos n
    have hc1 : (0 : ℝ) < ((1 : AlgReal) : ℝ) := one_pos
    have hc2 : (0 : ℝ) < (((n + 1 : ℕ) : AlgReal) : ℝ) := by
      have : (((n + 1 : ℕ) : AlgReal) : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
      rw [this]; positivity
    have hcoe : (((n + 2 : ℕ) : AlgReal)) = (1 : AlgReal) + ((n + 1 : ℕ) : AlgReal) := by
      push_cast; ring
    obtain ⟨V1, hV1, hadd⟩ := homPos_add_poly 1 ((n + 1 : ℕ) : AlgReal) hc1 hc2 P.1 P.2
    obtain ⟨V2, hV2, hih⟩ := homPos_nat_scissors P (n + 1) hn1
    have hsc1 : scalePoly (1 : AlgReal) hc1.ne' P.1 = P.1 := by
      unfold scalePoly; conv_rhs => rw [← List.map_id P.1]
      congr 1; funext t; apply Subtype.ext; funext i; ext j; simp [scaleAlgTet, scaleTet]
    have hstep1 : ScissorsEq (scalePoly ((n + 2 : ℕ) : AlgReal) (by exact_mod_cast (Nat.succ_pos (n + 1)).ne') P.1)
        (disjAdd (disjAdd P ⟨scalePoly ((n + 1 : ℕ) : AlgReal) hc2.ne' P.1, pw_scalePoly _ hc2.ne' P.2⟩)
          (canonPoly V1 hV1)).1 := by
      have heq : scalePoly ((n + 2 : ℕ) : AlgReal) (by exact_mod_cast (Nat.succ_pos (n + 1)).ne') P.1 =
          scalePoly ((1 : AlgReal) + ((n + 1 : ℕ) : AlgReal)) (add_pos hc1 hc2).ne' P.1 := by
        simp only [hcoe]
      rw [heq]
      have heq1 : (⟨scalePoly (1 : AlgReal) hc1.ne' P.1, pw_scalePoly (1 : AlgReal) hc1.ne' P.2⟩ : Poly) = P :=
        Subtype.ext hsc1
      simpa only [heq1] using hadd
    refine ⟨V2 + V1, add_nonneg hV2 hV1, ?_⟩
    refine scissorsEq_trans hstep1 ?_
    refine scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_congr (scissorsEq_refl P.2) hih) (scissorsEq_refl (canonPoly V1 hV1).2)) ?_
    -- ((P ⊔ (natMulPoly (n+1) P ⊔ V2)) ⊔ V1) ~ ((P ⊔ natMulPoly (n+1) P) ⊔ (V2 ⊔ V1))
    refine scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_symm (scissorsEq_disjAdd_assoc P (natMulPoly (n+1) P) (canonPoly V2 hV2))) (seq_refl _)) ?_
    refine scissorsEq_trans (scissorsEq_disjAdd_assoc (natMulPoly (n+2) P) (canonPoly V2 hV2) (canonPoly V1 hV1)) ?_
    exact scissorsEq_disjAdd_congr (seq_refl _) (scissorsEq_canonPoly_add V2 V1 hV2 hV1)

/-! ### Section 6: Grothendieck quotient Y, Zylev cancellation, and Completeness (H2) -/

lemma map_attach_fn {α β : Type*} (L : List α) (f : α → β) :
    L.attach.map (fun x => f x.1) = L.map f := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [List.attach_cons]

def polyRel (x y : Poly × Poly) : Prop :=
  ∃ (C : Poly) (V1 V2 : AlgReal) (hV1 : 0 ≤ (V1 : ℝ)) (hV2 : 0 ≤ (V2 : ℝ)),
    ScissorsEq (disjAdd (disjAdd x.1 y.2) (disjAdd C (canonPoly V1 hV1))).1
               (disjAdd (disjAdd y.1 x.2) (disjAdd C (canonPoly V2 hV2))).1

lemma polyRel_refl (x : Poly × Poly) : polyRel x x :=
  ⟨zeroPoly, 0, 0, le_refl _, le_refl _, seq_refl _⟩

lemma polyRel_symm {x y : Poly × Poly} (h : polyRel x y) : polyRel y x := by
  obtain ⟨C, V1, V2, hV1, hV2, hsc⟩ := h
  exact ⟨C, V2, V1, hV2, hV1, scissorsEq_symm hsc⟩

lemma polyRel_trans {x y z : Poly × Poly} (h1 : polyRel x y) (h2 : polyRel y z) : polyRel x z := by
  obtain ⟨C1, V1, V2, hV1, hV2, hsc1⟩ := h1
  obtain ⟨C2, W1, W2, hW1, hW2, hsc2⟩ := h2
  let C := disjAdd (disjAdd y.1 y.2) (disjAdd C1 C2)
  refine ⟨C, V1 + W1, V2 + W2, add_nonneg hV1 hW1, add_nonneg hV2 hW2, ?_⟩
  have h4 : ∀ A B E F : Poly,
      ScissorsEq (disjAdd (disjAdd A B) (disjAdd E F)).1 (disjAdd (disjAdd A E) (disjAdd B F)).1 := fun A B E F =>
    scissorsEq_trans (scissorsEq_disjAdd_assoc A B (disjAdd E F))
      (scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl A)
        (scissorsEq_trans (scissorsEq_symm (scissorsEq_disjAdd_assoc B E F))
          (scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_comm B E) (seq_refl F))
            (scissorsEq_disjAdd_assoc E B F))))
        (scissorsEq_symm (scissorsEq_disjAdd_assoc A E (disjAdd B F))))
  have hLHS : ScissorsEq (disjAdd (disjAdd x.1 z.2) (disjAdd C (canonPoly (V1 + W1) (add_nonneg hV1 hW1)))).1
      (disjAdd (disjAdd (disjAdd x.1 y.2) (disjAdd C1 (canonPoly V1 hV1)))
               (disjAdd (disjAdd y.1 z.2) (disjAdd C2 (canonPoly W1 hW1)))).1 := by
    have hV := scissorsEq_symm (scissorsEq_canonPoly_add V1 W1 hV1 hW1)
    have hs1 : ScissorsEq (disjAdd (disjAdd x.1 z.2) (disjAdd C (canonPoly (V1 + W1) (add_nonneg hV1 hW1)))).1
        (disjAdd (disjAdd (disjAdd x.1 z.2) (disjAdd y.1 y.2))
                 (disjAdd (disjAdd C1 C2) (disjAdd (canonPoly V1 hV1) (canonPoly W1 hW1)))).1 :=
      scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl _) (scissorsEq_disjAdd_congr (seq_refl _) hV))
        (scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl _) (scissorsEq_disjAdd_assoc (disjAdd y.1 y.2) (disjAdd C1 C2) _))
          (scissorsEq_symm (scissorsEq_disjAdd_assoc (disjAdd x.1 z.2) (disjAdd y.1 y.2) _)))
    have hs2 : ScissorsEq (disjAdd (disjAdd x.1 z.2) (disjAdd y.1 y.2)).1
        (disjAdd (disjAdd x.1 y.2) (disjAdd y.1 z.2)).1 :=
      scissorsEq_trans (h4 x.1 z.2 y.1 y.2)
        (scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl _) (scissorsEq_disjAdd_comm z.2 y.2))
          (h4 x.1 y.1 y.2 z.2))
    exact scissorsEq_trans hs1
      (scissorsEq_trans (scissorsEq_disjAdd_congr hs2 (h4 C1 C2 (canonPoly V1 hV1) (canonPoly W1 hW1)))
        (h4 (disjAdd x.1 y.2) (disjAdd y.1 z.2) (disjAdd C1 (canonPoly V1 hV1)) (disjAdd C2 (canonPoly W1 hW1))))
  have hRHS : ScissorsEq (disjAdd (disjAdd (disjAdd y.1 x.2) (disjAdd C1 (canonPoly V2 hV2)))
                                  (disjAdd (disjAdd z.1 y.2) (disjAdd C2 (canonPoly W2 hW2)))).1
      (disjAdd (disjAdd z.1 x.2) (disjAdd C (canonPoly (V2 + W2) (add_nonneg hV2 hW2)))).1 := by
    have hV := scissorsEq_canonPoly_add V2 W2 hV2 hW2
    have hs1 : ScissorsEq (disjAdd (disjAdd (disjAdd y.1 x.2) (disjAdd C1 (canonPoly V2 hV2)))
                                   (disjAdd (disjAdd z.1 y.2) (disjAdd C2 (canonPoly W2 hW2)))).1
        (disjAdd (disjAdd (disjAdd y.1 x.2) (disjAdd z.1 y.2))
                 (disjAdd (disjAdd C1 (canonPoly V2 hV2)) (disjAdd C2 (canonPoly W2 hW2)))).1 :=
      h4 (disjAdd y.1 x.2) (disjAdd C1 (canonPoly V2 hV2)) (disjAdd z.1 y.2) (disjAdd C2 (canonPoly W2 hW2))
    have hs2 : ScissorsEq (disjAdd (disjAdd y.1 x.2) (disjAdd z.1 y.2)).1
        (disjAdd (disjAdd z.1 x.2) (disjAdd y.1 y.2)).1 :=
      scissorsEq_trans (h4 y.1 x.2 z.1 y.2)
        (scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_comm y.1 z.1) (seq_refl _))
          (h4 z.1 y.1 x.2 y.2))
    have hs3 : ScissorsEq (disjAdd (disjAdd C1 (canonPoly V2 hV2)) (disjAdd C2 (canonPoly W2 hW2))).1
        (disjAdd (disjAdd C1 C2) (canonPoly (V2 + W2) (add_nonneg hV2 hW2))).1 :=
      scissorsEq_trans (h4 C1 (canonPoly V2 hV2) C2 (canonPoly W2 hW2))
        (scissorsEq_disjAdd_congr (seq_refl _) hV)
    exact scissorsEq_trans hs1
      (scissorsEq_trans (scissorsEq_disjAdd_congr hs2 hs3)
        (scissorsEq_trans (scissorsEq_disjAdd_assoc (disjAdd z.1 x.2) (disjAdd y.1 y.2) _)
          (scissorsEq_disjAdd_congr (seq_refl _) (scissorsEq_symm (scissorsEq_disjAdd_assoc (disjAdd y.1 y.2) (disjAdd C1 C2) _)))))
  exact scissorsEq_trans hLHS (scissorsEq_trans (scissorsEq_disjAdd_congr hsc1 hsc2) hRHS)

def polySetoid : Setoid (Poly × Poly) where
  r := polyRel
  iseqv := ⟨polyRel_refl, polyRel_symm, polyRel_trans⟩

def YGrp : Type := Quotient polySetoid

noncomputable def mkY (A B : Poly) : YGrp := Quotient.mk polySetoid (A, B)

lemma polyRel_add_congr {a1 b1 a2 b2 : Poly × Poly} (h1 : polyRel a1 b1) (h2 : polyRel a2 b2) :
    polyRel (disjAdd a1.1 a2.1, disjAdd a1.2 a2.2) (disjAdd b1.1 b2.1, disjAdd b1.2 b2.2) := by
  obtain ⟨C1, V1, V2, hV1, hV2, hsc1⟩ := h1
  obtain ⟨C2, W1, W2, hW1, hW2, hsc2⟩ := h2
  have h4 : ∀ A B E F : Poly,
      ScissorsEq (disjAdd (disjAdd A B) (disjAdd E F)).1 (disjAdd (disjAdd A E) (disjAdd B F)).1 := fun A B E F =>
    scissorsEq_trans (scissorsEq_disjAdd_assoc A B (disjAdd E F))
      (scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl A)
        (scissorsEq_trans (scissorsEq_symm (scissorsEq_disjAdd_assoc B E F))
          (scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_comm B E) (seq_refl F))
            (scissorsEq_disjAdd_assoc E B F))))
        (scissorsEq_symm (scissorsEq_disjAdd_assoc A E (disjAdd B F))))
  refine ⟨disjAdd C1 C2, V1 + W1, V2 + W2, add_nonneg hV1 hW1, add_nonneg hV2 hW2, ?_⟩
  have hL : ScissorsEq (disjAdd (disjAdd (disjAdd a1.1 a2.1) (disjAdd b1.2 b2.2))
      (disjAdd (disjAdd C1 C2) (canonPoly (V1 + W1) (add_nonneg hV1 hW1)))).1
      (disjAdd (disjAdd (disjAdd a1.1 b1.2) (disjAdd C1 (canonPoly V1 hV1)))
               (disjAdd (disjAdd a2.1 b2.2) (disjAdd C2 (canonPoly W1 hW1)))).1 :=
    scissorsEq_trans (scissorsEq_disjAdd_congr (h4 a1.1 a2.1 b1.2 b2.2)
      (scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl _) (scissorsEq_symm (scissorsEq_canonPoly_add V1 W1 hV1 hW1)))
        (h4 C1 C2 (canonPoly V1 hV1) (canonPoly W1 hW1))))
      (h4 (disjAdd a1.1 b1.2) (disjAdd a2.1 b2.2) (disjAdd C1 (canonPoly V1 hV1)) (disjAdd C2 (canonPoly W1 hW1)))
  have hR : ScissorsEq (disjAdd (disjAdd (disjAdd b1.1 a1.2) (disjAdd C1 (canonPoly V2 hV2)))
                                (disjAdd (disjAdd b2.1 a2.2) (disjAdd C2 (canonPoly W2 hW2)))).1
      (disjAdd (disjAdd (disjAdd b1.1 b2.1) (disjAdd a1.2 a2.2))
               (disjAdd (disjAdd C1 C2) (canonPoly (V2 + W2) (add_nonneg hV2 hW2)))).1 :=
    scissorsEq_trans (h4 (disjAdd b1.1 a1.2) (disjAdd C1 (canonPoly V2 hV2)) (disjAdd b2.1 a2.2) (disjAdd C2 (canonPoly W2 hW2)))
      (scissorsEq_disjAdd_congr (h4 b1.1 a1.2 b2.1 a2.2)
        (scissorsEq_trans (h4 C1 (canonPoly V2 hV2) C2 (canonPoly W2 hW2))
          (scissorsEq_disjAdd_congr (seq_refl _) (scissorsEq_canonPoly_add V2 W2 hV2 hW2))))
  exact scissorsEq_trans hL (scissorsEq_trans (scissorsEq_disjAdd_congr hsc1 hsc2) hR)

noncomputable instance : Zero YGrp := ⟨mkY zeroPoly zeroPoly⟩

noncomputable instance : Add YGrp :=
  ⟨Quotient.lift₂ (fun x y => mkY (disjAdd x.1 y.1) (disjAdd x.2 y.2))
    (fun _ _ _ _ h1 h2 => Quotient.sound (polyRel_add_congr h1 h2))⟩

noncomputable instance : Neg YGrp :=
  ⟨Quotient.lift (fun x => mkY x.2 x.1) (fun x y h => Quotient.sound (by
    obtain ⟨C, V1, V2, hV1, hV2, hsc⟩ := h
    exact ⟨C, V2, V1, hV2, hV1, scissorsEq_trans
      (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_comm x.2 y.1) (seq_refl _))
      (scissorsEq_trans (scissorsEq_symm hsc)
        (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_comm x.1 y.2) (seq_refl _)))⟩))⟩

noncomputable instance : AddCommGroup YGrp where
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ⟨zeroPoly, 0, 0, le_refl _, le_refl _,
    scissorsEq_disjAdd_congr (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_assoc x.1 y.1 z.1)
      (scissorsEq_symm (scissorsEq_disjAdd_assoc x.2 y.2 z.2))) (seq_refl _)⟩
  zero_add := fun a => Quotient.inductionOn a fun x => Quotient.sound ⟨zeroPoly, 0, 0, le_refl _, le_refl _,
    scissorsEq_disjAdd_congr (scissorsEq_disjAdd_congr
      (scissorsEq_trans (scissorsEq_disjAdd_comm zeroPoly x.1) (scissorsEq_disjAdd_zero x.1))
      (scissorsEq_symm (scissorsEq_trans (scissorsEq_disjAdd_comm zeroPoly x.2) (scissorsEq_disjAdd_zero x.2))))
      (seq_refl _)⟩
  add_zero := fun a => Quotient.inductionOn a fun x => Quotient.sound ⟨zeroPoly, 0, 0, le_refl _, le_refl _,
    scissorsEq_disjAdd_congr (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_zero x.1)
      (scissorsEq_symm (scissorsEq_disjAdd_zero x.2))) (seq_refl _)⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun a => Quotient.inductionOn a fun x => Quotient.sound ⟨zeroPoly, 0, 0, le_refl _, le_refl _,
    scissorsEq_disjAdd_congr
      (scissorsEq_trans (scissorsEq_disjAdd_zero (disjAdd x.2 x.1))
        (scissorsEq_trans (scissorsEq_disjAdd_comm x.2 x.1)
          (scissorsEq_symm (scissorsEq_trans (scissorsEq_disjAdd_comm zeroPoly _) (scissorsEq_disjAdd_zero _)))))
      (seq_refl _)⟩
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound ⟨zeroPoly, 0, 0, le_refl _, le_refl _,
    scissorsEq_disjAdd_congr (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_comm x.1 y.1)
      (scissorsEq_disjAdd_comm y.2 x.2)) (seq_refl _)⟩

lemma mkY_eq_of_scissors {P Q : Poly} (h : ScissorsEq P.1 Q.1) : mkY P zeroPoly = mkY Q zeroPoly :=
  Quotient.sound ⟨zeroPoly, 0, 0, le_refl _, le_refl _,
    scissorsEq_disjAdd_congr (scissorsEq_disjAdd_congr h (seq_refl _)) (seq_refl _)⟩

lemma mkY_canonBox_eq_zero (V : AlgReal) (hV : 0 ≤ (V : ℝ)) : mkY (canonPoly V hV) zeroPoly = 0 := by
  refine Quotient.sound ⟨zeroPoly, 0, V, le_refl _, hV, ?_⟩
  rw [canonPoly_zero]
  have hL : ScissorsEq (disjAdd (disjAdd (canonPoly V hV) zeroPoly) (disjAdd zeroPoly zeroPoly)).1 (canonPoly V hV).1 :=
    scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_zero _) (scissorsEq_disjAdd_zero _))
      (scissorsEq_disjAdd_zero _)
  have hR : ScissorsEq (disjAdd (disjAdd zeroPoly zeroPoly) (disjAdd zeroPoly (canonPoly V hV))).1 (canonPoly V hV).1 :=
    scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_zero _)
      (scissorsEq_trans (scissorsEq_disjAdd_comm zeroPoly _) (scissorsEq_disjAdd_zero _)))
      (scissorsEq_trans (scissorsEq_disjAdd_comm zeroPoly _) (scissorsEq_disjAdd_zero _))
  exact scissorsEq_trans hL (scissorsEq_symm hR)

open Classical in
noncomputable def fUniv (t : RTet) : YGrp :=
  if h : (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0 then
    mkY ⟨[⟨t, h⟩], by simp [pw]⟩ zeroPoly
  else 0

lemma fUniv_sum_eq_mkY : ∀ (L : List AlgTetR) (hL : pw L),
    (L.map fun t => fUniv t.1).sum = mkY ⟨L, hL⟩ zeroPoly
  | [], _ => by simp [zeroPoly]; rfl
  | t :: ts, hL => by
    have hc := List.pairwise_cons.mp hL
    simp only [List.map_cons, List.sum_cons, fUniv_sum_eq_mkY ts hc.2]
    have hft : fUniv t.1 = mkY ⟨[t], by simp [pw]⟩ zeroPoly := by simp only [fUniv, dif_pos t.2]
    rw [hft]
    change mkY (disjAdd ⟨[t], by simp [pw]⟩ ⟨ts, hc.2⟩) (disjAdd zeroPoly zeroPoly) = mkY ⟨t :: ts, hL⟩ zeroPoly
    have hz : disjAdd zeroPoly zeroPoly = zeroPoly := Subtype.ext (by simp [disjAdd, zeroPoly])
    rw [hz]
    exact mkY_eq_of_scissors (scissorsEq_symm (scissorsEq_append_disjAdd (by simp [pw] : pw [t]) hc.2
      fun u hu v hv => by simp only [List.mem_singleton] at hu; subst hu; exact hc.1 v hv))

lemma fUniv_gd :
    (∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ AlgReal) → (∀ i, b i ∈ AlgReal) →
      ((∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) → fUniv (fun i => applyIso R b (t i)) = fUniv t) ∧
    (∀ P Q : List RTet, (∀ t ∈ P, (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) →
      (∀ t ∈ Q, (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) →
      P.Pairwise (fun a b => dj (tetSet a) (tetSet b)) → Q.Pairwise (fun a b => dj (tetSet a) (tetSet b)) →
      (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t) → (P.map fUniv).sum = (Q.map fUniv).sum) ∧
    (∀ A B C w : R3, let t1 : RTet := ![A, B, C, fun j => C j + w j];
      let t2 : RTet := ![A, B, fun j => B j + w j, fun j => C j + w j];
      let t3 : RTet := ![A, fun j => A j + w j, fun j => B j + w j, fun j => C j + w j];
      ((∀ i j, t1 i j ∈ AlgReal) ∧ tetDet t1 ≠ 0) →
      ((∀ i j, t2 i j ∈ AlgReal) ∧ tetDet t2 ≠ 0) →
      ((∀ i j, t3 i j ∈ AlgReal) ∧ tetDet t3 ≠ 0) →
      fUniv t1 + fUniv t2 + fUniv t3 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R b t hR hRa hba ht
    have hiso : IsAlgIso R b := ⟨hR, hRa, hba⟩
    let t0 : AlgTetR := ⟨t, ht⟩
    let t1 := algIsoAct R b hiso t0
    have hft0 : fUniv t = mkY ⟨[t0], by simp [pw]⟩ zeroPoly := by simp only [fUniv, dif_pos ht]; rfl
    have ht1 : (∀ i j, (fun i => applyIso R b (t i)) i j ∈ AlgReal) ∧ tetDet (fun i => applyIso R b (t i)) ≠ 0 := t1.2
    have hft1 : fUniv (fun i => applyIso R b (t i)) = mkY ⟨[t1], by simp [pw]⟩ zeroPoly := by
      simp only [fUniv, dif_pos ht1]; rfl
    rw [hft0, hft1]
    exact mkY_eq_of_scissors (scissorsEq_symm (scissorsEq_iso hiso (by simp [pw] : pw [t0])))
  · intro P Q hPok hQok hPpw hQpw hU
    let P' : List AlgTetR := P.attach.map fun x => ⟨x.1, hPok x.1 x.2⟩
    let Q' : List AlgTetR := Q.attach.map fun x => ⟨x.1, hQok x.1 x.2⟩
    have hP'_pw : pw P' := by
      unfold pw P'; rw [List.pairwise_map]; exact pairwise_attach hPpw
    have hQ'_pw : pw Q' := by
      unfold pw Q'; rw [List.pairwise_map]; exact pairwise_attach hQpw
    have hP'_sum : (P.map fUniv).sum = (P'.map fun t => fUniv t.1).sum := by
      congr 1; simp only [P', List.map_map, Function.comp_def]; exact (map_attach_fn P fUniv).symm
    have hQ'_sum : (Q.map fUniv).sum = (Q'.map fun t => fUniv t.1).sum := by
      congr 1; simp only [Q', List.map_map, Function.comp_def]; exact (map_attach_fn Q fUniv).symm
    have hU' : polyU P' = polyU Q' := by
      have hUP : polyU P' = ⋃ t ∈ P, tetSet t := by
        ext x; simp only [polyU, P', List.mem_map, List.mem_attach, true_and, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨_, ⟨t, rfl⟩, hx⟩ => ⟨t.1, t.2, hx⟩, fun ⟨t, ht, hx⟩ => ⟨⟨t, hPok t ht⟩, ⟨⟨t, ht⟩, rfl⟩, hx⟩⟩
      have hUQ : polyU Q' = ⋃ t ∈ Q, tetSet t := by
        ext x; simp only [polyU, Q', List.mem_map, List.mem_attach, true_and, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨_, ⟨t, rfl⟩, hx⟩ => ⟨t.1, t.2, hx⟩, fun ⟨t, ht, hx⟩ => ⟨⟨t, hQok t ht⟩, ⟨⟨t, ht⟩, rfl⟩, hx⟩⟩
      rw [hUP, hUQ, hU]
    rw [hP'_sum, hQ'_sum, fUniv_sum_eq_mkY P' hP'_pw, fUniv_sum_eq_mkY Q' hQ'_pw]
    exact mkY_eq_of_scissors (scissorsEq_of_union_eq hP'_pw hU')
  · intro A B C w t1 t2 t3 h1 h2 h3
    have hA : ∀ j, A j ∈ AlgReal := fun j => h1.1 0 j
    have hB : ∀ j, B j ∈ AlgReal := fun j => h1.1 1 j
    have hC : ∀ j, C j ∈ AlgReal := fun j => h1.1 2 j
    have hw : ∀ j, w j ∈ AlgReal := fun j => by
      have hc := h1.1 2 j; have hcw := h1.1 3 j
      have heq : w j = t1 3 j - t1 2 j := by simp [t1]
      rw [heq]; exact AlgReal.sub_mem hcw hc
    have hdet : tetDet (prismTet1 A B C w) ≠ 0 := h1.2
    let L := mkPrismList A B C w hA hB hC hw hdet
    have hL_pw : pw L := (mkPrismList_props A B C w hA hB hC hw hdet).1
    have hsum : fUniv t1 + fUniv t2 + fUniv t3 = (L.map fun t => fUniv t.1).sum := by
      simp only [L, mkPrismList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change fUniv t1 + fUniv t2 + fUniv t3 = fUniv t1 + (fUniv t2 + fUniv t3)
      rw [add_assoc]
    rw [hsum, fUniv_sum_eq_mkY L hL_pw]
    obtain ⟨V, hV, hsc⟩ := obliquePrism_to_canonBox A B C w hA hB hC hw hdet
    rw [mkY_eq_of_scissors (Q := canonPoly V hV) hsc, mkY_canonBox_eq_zero]

lemma zylev_cancel_box {P Q : Poly} {V : AlgReal} {hV : 0 ≤ (V : ℝ)}
    (h : ScissorsEq (disjAdd P (canonPoly V hV)).1 (disjAdd Q (canonPoly V hV)).1) :
    ScissorsEq P.1 Q.1 := by
  by_cases hP0 : P.1 = []
  · have hvol : polyDetVol P.1 = polyDetVol Q.1 := by
      have hv := scissorsEq_vol (disjAdd P (canonPoly V hV)).2 (disjAdd Q (canonPoly V hV)).2 h
      rw [polyDetVol_disjAdd, polyDetVol_disjAdd] at hv; linarith
    have hQ0 : Q.1 = [] := by
      cases hq : Q.1 with
      | nil => rfl
      | cons t ts =>
        rw [hP0, hq] at hvol
        simp only [polyDetVol, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at hvol
        have htpos : 0 < |tetDet t.1| := abs_pos.mpr t.2.2
        have htsnn : 0 ≤ (ts.map fun s : AlgTetR => |tetDet s.1|).sum :=
          List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨s, _, rfl⟩; exact abs_nonneg _
        linarith
    have hU : polyU P.1 = polyU Q.1 := by rw [hP0, hQ0]
    exact scissorsEq_of_union_eq P.2 hU
  · -- P is nonempty, so polyDetVol P > 0!
    have hvol_eq : polyDetVol P.1 = polyDetVol Q.1 := by
      have hv := scissorsEq_vol (disjAdd P (canonPoly V hV)).2 (disjAdd Q (canonPoly V hV)).2 h
      rw [polyDetVol_disjAdd, polyDetVol_disjAdd] at hv; linarith
    have hvol_pos : 0 < polyDetVol P.1 := by
      cases hp : P.1 with
      | nil => exact absurd hp hP0
      | cons t ts =>
        simp only [polyDetVol, List.map_cons, List.sum_cons]
        have htpos : 0 < |tetDet t.1| := abs_pos.mpr t.2.2
        have htsnn : 0 ≤ (ts.map fun s : AlgTetR => |tetDet s.1|).sum :=
          List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨s, _, rfl⟩; exact abs_nonneg _
        linarith
    -- Step 1: telescoping induction gives natMulPoly m P ⊔ Box(V) ~ natMulPoly m Q ⊔ Box(V)
    have htel : ∀ m : ℕ,
        ScissorsEq (disjAdd (natMulPoly m P) (canonPoly V hV)).1
                   (disjAdd (natMulPoly m Q) (canonPoly V hV)).1 := by
      intro m; induction m with
      | zero => exact seq_refl _
      | succ m ih =>
        refine scissorsEq_trans (scissorsEq_disjAdd_assoc P (natMulPoly m P) (canonPoly V hV)) ?_
        refine scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl P) ih) ?_
        refine scissorsEq_trans (scissorsEq_symm (scissorsEq_disjAdd_assoc P (natMulPoly m Q) (canonPoly V hV))) ?_
        refine scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_comm P (natMulPoly m Q)) (seq_refl _)) ?_
        refine scissorsEq_trans (scissorsEq_disjAdd_assoc (natMulPoly m Q) P (canonPoly V hV)) ?_
        refine scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl _) h) ?_
        refine scissorsEq_trans (scissorsEq_symm (scissorsEq_disjAdd_assoc (natMulPoly m Q) Q (canonPoly V hV))) ?_
        exact scissorsEq_disjAdd_congr (scissorsEq_disjAdd_comm (natMulPoly m Q) Q) (seq_refl _)
    -- Step 2: pick n ≥ 2 large enough that (n^3 - n) * (polyDetVol P / 6) ≥ V!
    obtain ⟨m0, hm0⟩ := exists_nat_gt (6 * (V : ℝ) / polyDetVol P.1)
    let n : ℕ := m0 + 2
    have hn : 0 < n := by positivity
    have hn_ne : ((n : AlgReal) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hnatVol : ∀ (X : Poly) (m : ℕ), polyDetVol (natMulPoly m X).1 = (m : ℝ) * polyDetVol X.1 := by
      intro X m; induction m with
      | zero => simp [natMulPoly, zeroPoly, polyDetVol]
      | succ m ih => rw [natMulPoly, polyDetVol_disjAdd, ih]; push_cast; ring
    have hscVol : ∀ (X : Poly), polyDetVol (scalePoly (n : AlgReal) hn_ne X.1) = (n : ℝ) ^ 3 * polyDetVol X.1 := by
      intro X
      have hne : ((n : AlgReal) : ℝ) = (n : ℝ) := by simp
      unfold polyDetVol scalePoly; rw [List.map_map]
      have hfn : (fun t : AlgTetR => |tetDet (scaleAlgTet (n : AlgReal) hn_ne t).1|) =
          fun t : AlgTetR => (n : ℝ) ^ 3 * |tetDet t.1| := by
        funext t; change |tetDet (scaleTet ((n : AlgReal) : ℝ) t.1)| = _
        rw [tetDet_scaleTet, abs_mul, hne, abs_of_pos (by positivity)]
      rw [Function.comp_def]; simp_rw [show ∀ t : AlgTetR, |tetDet (scaleAlgTet (n : AlgReal) hn_ne t).1| = (n : ℝ) ^ 3 * |tetDet t.1| from fun t => congrFun hfn t]
      rw [List.sum_map_mul_left]
    obtain ⟨WP, hWP, hPsc⟩ := homPos_nat_scissors P n hn
    obtain ⟨WQ, hWQ, hQsc⟩ := homPos_nat_scissors Q n hn
    have hWP_eq : 6 * (WP : ℝ) = ((n : ℝ) ^ 3 - (n : ℝ)) * polyDetVol P.1 := by
      have hv := scissorsEq_vol (pw_scalePoly _ hn_ne P.2) (disjAdd (natMulPoly n P) (canonPoly WP hWP)).2 hPsc
      rw [hscVol P, polyDetVol_disjAdd, hnatVol P n] at hv; dsimp only [canonPoly] at hv
      rw [(canonBox_props WP hWP).2] at hv; linarith
    have hWQ_eq : 6 * (WQ : ℝ) = ((n : ℝ) ^ 3 - (n : ℝ)) * polyDetVol Q.1 := by
      have hv := scissorsEq_vol (pw_scalePoly _ hn_ne Q.2) (disjAdd (natMulPoly n Q) (canonPoly WQ hWQ)).2 hQsc
      rw [hscVol Q, polyDetVol_disjAdd, hnatVol Q n] at hv; dsimp only [canonPoly] at hv
      rw [(canonBox_props WQ hWQ).2] at hv; linarith
    have hW_same : WP = WQ := by rw [hvol_eq] at hWP_eq; exact Subtype.ext (by linarith [hWP_eq, hWQ_eq])
    subst hW_same
    have hV_le_W : (V : ℝ) ≤ (WP : ℝ) := by
      have h1 : 6 * (V : ℝ) < (m0 : ℝ) * polyDetVol P.1 := (div_lt_iff₀ hvol_pos).mp hm0
      have h2 : (m0 : ℝ) ≤ (n : ℝ) ^ 3 - (n : ℝ) := by
        have hn_eq : (n : ℝ) = (m0 : ℝ) + 2 := by simp [n]
        have hm0_nn : (0 : ℝ) ≤ (m0 : ℝ) := Nat.cast_nonneg m0
        have hexp : ((m0 : ℝ) + 2) ^ 3 - ((m0 : ℝ) + 2) =
            (m0 : ℝ) + ((m0 : ℝ) ^ 3 + 6 * (m0 : ℝ) ^ 2 + 10 * (m0 : ℝ) + 6) := by ring
        rw [hn_eq, hexp]
        have hpos : (0 : ℝ) ≤ (m0 : ℝ) ^ 3 + 6 * (m0 : ℝ) ^ 2 + 10 * (m0 : ℝ) + 6 := by positivity
        linarith
      nlinarith
    let U : AlgReal := WP - V
    have hU : 0 ≤ (U : ℝ) := by change 0 ≤ (WP : ℝ) - (V : ℝ); linarith
    have hW_split : WP = U + V := by apply Subtype.ext; change (WP : ℝ) = ((WP : ℝ) - (V : ℝ)) + (V : ℝ); ring
    have hbox_split : ScissorsEq (canonPoly WP hWP).1 (disjAdd (canonPoly U hU) (canonPoly V hV)).1 := by
      have heq : canonPoly WP hWP = canonPoly (U + V) (add_nonneg hU hV) := by
        apply Subtype.ext; simp only [canonPoly, hW_split]
      rw [heq]; exact scissorsEq_symm (scissorsEq_canonPoly_add U V hU hV)
    -- Step 3: scalePoly n P ~ scalePoly n Q!
    have hsc_n : ScissorsEq (scalePoly (n : AlgReal) hn_ne P.1) (scalePoly (n : AlgReal) hn_ne Q.1) := by
      have hmid : ScissorsEq (disjAdd (natMulPoly n P) (disjAdd (canonPoly U hU) (canonPoly V hV))).1
                             (disjAdd (natMulPoly n Q) (disjAdd (canonPoly U hU) (canonPoly V hV))).1 := by
        have hstep : ∀ X : Poly,
            ScissorsEq (disjAdd X (disjAdd (canonPoly U hU) (canonPoly V hV))).1
                       (disjAdd (canonPoly U hU) (disjAdd X (canonPoly V hV))).1 := fun X =>
          scissorsEq_trans (scissorsEq_symm (scissorsEq_disjAdd_assoc X (canonPoly U hU) (canonPoly V hV)))
            (scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_comm X (canonPoly U hU)) (seq_refl _))
              (scissorsEq_disjAdd_assoc (canonPoly U hU) X (canonPoly V hV)))
        exact scissorsEq_trans (hstep (natMulPoly n P))
          (scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl _) (htel n))
            (scissorsEq_symm (hstep (natMulPoly n Q))))
      exact scissorsEq_trans hPsc
        (scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl _) hbox_split)
          (scissorsEq_trans hmid
            (scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl _) (scissorsEq_symm hbox_split))
              (scissorsEq_symm hQsc))))
    -- Step 4: scale both sides by 1/n!
    let invn : AlgReal := (n : AlgReal)⁻¹
    have hinvn : (invn : ℝ) ≠ 0 := inv_ne_zero hn_ne
    have hback : ∀ (L : List AlgTetR), scalePoly invn hinvn (scalePoly (n : AlgReal) hn_ne L) = L := by
      intro L; unfold scalePoly; rw [List.map_map]
      conv_rhs => rw [← List.map_id L]
      congr 1; funext t; apply Subtype.ext; funext i; ext j
      simp only [Function.comp_apply, id_eq, scaleAlgTet, scaleTet, invn, IntermediateField.coe_inv]
      rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
    have hfin := scissorsEq_scale invn hinvn hsc_n
    rwa [hback P.1, hback Q.1] at hfin

lemma evalQ_mem_algReal (q : QEnc) : evalQ q ∈ AlgReal := by
  unfold evalQ
  exact AlgReal.div_mem (AlgReal.intCast_mem q.1) (AlgReal.add_mem (AlgReal.natCast_mem q.2) AlgReal.one_mem)

lemma evalQTet_mem_algReal (q : QTet) (i : Fin 4) (j : Fin 3) : evalQTet q i j ∈ AlgReal :=
  evalQ_mem_algReal (q i j)

lemma H2_core (P' Q' : Poly) (hvol : polyDetVol P'.1 = polyDetVol Q'.1)
    (heqY : mkY P' zeroPoly = mkY Q' zeroPoly) : ScissorsEq P'.1 Q'.1 := by
  obtain ⟨C, V1, V2, hV1, hV2, hsc_raw⟩ := Quotient.exact heqY
  obtain ⟨D, Vc, hVc, hCD⟩ := box_complement C
  have hsc_box : ScissorsEq (disjAdd P' (canonPoly (Vc + V1) (add_nonneg hVc hV1))).1
                            (disjAdd Q' (canonPoly (Vc + V2) (add_nonneg hVc hV2))).1 := by
    have haddD := scissorsEq_disjAdd_congr hsc_raw (seq_refl D)
    have hsim : ∀ (X : Poly) (V : AlgReal) (hV : 0 ≤ (V : ℝ)),
        ScissorsEq (disjAdd (disjAdd (disjAdd X zeroPoly) (disjAdd C (canonPoly V hV))) D).1
                   (disjAdd X (canonPoly (Vc + V) (add_nonneg hVc hV))).1 := fun X V hV => by
      refine scissorsEq_trans (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_congr (scissorsEq_disjAdd_zero X) (seq_refl _)) (seq_refl D)) ?_
      refine scissorsEq_trans (scissorsEq_disjAdd_assoc X (disjAdd C (canonPoly V hV)) D) ?_
      refine scissorsEq_disjAdd_congr (seq_refl X) ?_
      refine scissorsEq_trans (scissorsEq_disjAdd_assoc C (canonPoly V hV) D) ?_
      refine scissorsEq_trans (scissorsEq_disjAdd_congr (seq_refl C) (scissorsEq_disjAdd_comm (canonPoly V hV) D)) ?_
      refine scissorsEq_trans (scissorsEq_symm (scissorsEq_disjAdd_assoc C D (canonPoly V hV))) ?_
      exact scissorsEq_trans (scissorsEq_disjAdd_congr hCD (seq_refl _)) (scissorsEq_canonPoly_add Vc V hVc hV)
    exact scissorsEq_trans (scissorsEq_symm (hsim P' V1 hV1))
      (scissorsEq_trans haddD (hsim Q' V2 hV2))
  have hV_eq : Vc + V1 = Vc + V2 := by
    have hv := scissorsEq_vol (disjAdd P' (canonPoly (Vc + V1) (add_nonneg hVc hV1))).2
      (disjAdd Q' (canonPoly (Vc + V2) (add_nonneg hVc hV2))).2 hsc_box
    rw [polyDetVol_disjAdd, polyDetVol_disjAdd, hvol] at hv
    dsimp only [canonPoly] at hv
    rw [(canonBox_props (Vc + V1) (add_nonneg hVc hV1)).2,
        (canonBox_props (Vc + V2) (add_nonneg hVc hV2)).2] at hv
    exact Subtype.ext (by linarith)
  have hsc_same : ScissorsEq (disjAdd P' (canonPoly (Vc + V1) (add_nonneg hVc hV1))).1
                             (disjAdd Q' (canonPoly (Vc + V1) (add_nonneg hVc hV1))).1 := by
    have heq : canonPoly (Vc + V2) (add_nonneg hVc hV2) = canonPoly (Vc + V1) (add_nonneg hVc hV1) := by
      apply Subtype.ext; simp only [canonPoly, hV_eq]
    rwa [heq] at hsc_box
  exact zylev_cancel_box hsc_same

noncomputable def mkQAlgTet (q : QTet) (h : tetDet (evalQTet q) ≠ 0) : AlgTetR :=
  ⟨evalQTet q, ⟨evalQTet_mem_algReal q, h⟩⟩

lemma mkQAlgTet_val (q : QTet) (h : tetDet (evalQTet q) ≠ 0) : (mkQAlgTet q h).1 = evalQTet q := rfl

noncomputable def qListToAlg : (P : List QTet) → (∀ t ∈ P, tetDet (evalQTet t) ≠ 0) → List AlgTetR
  | [], _ => []
  | q :: qs, h => mkQAlgTet q (h q (List.mem_cons_self ..)) :: qListToAlg qs (fun t ht => h t (List.mem_cons_of_mem _ ht))

lemma qListToAlg_map_val : ∀ (P : List QTet) (h1 : ∀ t ∈ P, tetDet (evalQTet t) ≠ 0),
    (qListToAlg P h1).map Subtype.val = P.map evalQTet
  | [], _ => rfl
  | q :: qs, h1 => by
    simp only [qListToAlg, List.map_cons, mkQAlgTet_val, qListToAlg_map_val qs]

lemma qListToAlg_pw : ∀ (P : List QTet) (h1 : ∀ t ∈ P, tetDet (evalQTet t) ≠ 0)
    (_h2 : P.Pairwise fun t₁ t₂ => Disjoint (interior (tetSet (evalQTet t₁))) (interior (tetSet (evalQTet t₂)))),
    pw (qListToAlg P h1)
  | [], _, _ => List.Pairwise.nil
  | q :: qs, h1, h2 => by
    have hc := List.pairwise_cons.mp h2
    refine List.pairwise_cons.mpr ⟨?_, qListToAlg_pw qs _ hc.2⟩
    intro b hb
    have hb_map : b.1 ∈ (qListToAlg qs _).map Subtype.val := List.mem_map_of_mem hb
    rw [qListToAlg_map_val] at hb_map
    rcases List.mem_map.mp hb_map with ⟨r, hr, hbr⟩
    rw [mkQAlgTet_val, ← hbr]; exact hc.1 r hr

noncomputable def qPolyToAlg (P : List QTet) (hP : ValidPoly P) : Poly :=
  ⟨qListToAlg P hP.1, qListToAlg_pw P hP.1 hP.2⟩

lemma qPolyToAlg_U (P : List QTet) (hP : ValidPoly P) :
    polyU (qPolyToAlg P hP).1 = polyUnion P := by
  ext x; simp only [polyU, polyUnion, qPolyToAlg, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hx⟩
    have hm : t.1 ∈ (qListToAlg P hP.1).map Subtype.val := List.mem_map_of_mem ht
    rw [qListToAlg_map_val] at hm
    rcases List.mem_map.mp hm with ⟨q, hq, hqt⟩
    exact ⟨q, hq, hqt ▸ hx⟩
  · rintro ⟨q, hq, hx⟩
    have hm : evalQTet q ∈ (qListToAlg P hP.1).map Subtype.val := by
      rw [qListToAlg_map_val]; exact List.mem_map_of_mem hq
    rcases List.mem_map.mp hm with ⟨t, ht, hqt⟩
    exact ⟨t, ht, hqt.symm ▸ hx⟩

lemma qPolyToAlg_vol (P : List QTet) (hP : ValidPoly P) :
    polyDetVol (qPolyToAlg P hP).1 = 6 * polyVol P := by
  unfold polyDetVol polyVol tetVol qPolyToAlg
  have hm : ((qListToAlg P hP.1).map fun t : AlgTetR => |tetDet t.1|) =
      ((qListToAlg P hP.1).map Subtype.val).map fun r : RTet => |tetDet r| := by
    rw [List.map_map]; rfl
  rw [hm, qListToAlg_map_val, List.map_map]
  have h6 : (P.map ((fun r => |tetDet r|) ∘ evalQTet)) = (P.map fun q => |tetDet (evalQTet q)| / 6).map (6 * ·) := by
    rw [List.map_map]; congr 1; funext q; simp only [Function.comp_apply]; ring
  rw [h6, List.sum_map_mul_left]; simp; rfl

lemma qPolyToAlg_sum (P : List QTet) (hP : ValidPoly P) :
    (P.map fun q => fUniv (evalQTet q)).sum = mkY (qPolyToAlg P hP) zeroPoly := by
  have hs : (P.map fun q => fUniv (evalQTet q)).sum = ((qPolyToAlg P hP).1.map fun t => fUniv t.1).sum := by
    congr 1
    have h1 : (P.map fun q => fUniv (evalQTet q)) = (P.map evalQTet).map fUniv := by rw [List.map_map]; rfl
    rw [h1, ← qListToAlg_map_val P hP.1, List.map_map]; rfl
  rw [hs, fUniv_sum_eq_mkY (qPolyToAlg P hP).1 (qPolyToAlg P hP).2]

theorem H2_proved :
    ∀ P Q : List QTet, ValidPoly P → ValidPoly Q → polyVol P = polyVol Q →
    (∀ (Y : Type) [AddCommGroup Y] (f : RTet → Y),
      ((∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ AlgReal) → (∀ i, b i ∈ AlgReal) →
          ((∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) → f (fun i => applyIso R b (t i)) = f t) ∧
       (∀ P1 Q1 : List RTet, (∀ t ∈ P1, (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) →
          (∀ t ∈ Q1, (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0) →
          P1.Pairwise (fun a b => dj (tetSet a) (tetSet b)) → Q1.Pairwise (fun a b => dj (tetSet a) (tetSet b)) →
          (⋃ t ∈ P1, tetSet t) = (⋃ t ∈ Q1, tetSet t) → (P1.map f).sum = (Q1.map f).sum) ∧
       (∀ A B C w : R3, let t1 : RTet := ![A, B, C, fun j => C j + w j];
          let t2 : RTet := ![A, B, fun j => B j + w j, fun j => C j + w j];
          let t3 : RTet := ![A, fun j => A j + w j, fun j => B j + w j, fun j => C j + w j];
          ((∀ i j, t1 i j ∈ AlgReal) ∧ tetDet t1 ≠ 0) →
          ((∀ i j, t2 i j ∈ AlgReal) ∧ tetDet t2 ≠ 0) →
          ((∀ i j, t3 i j ∈ AlgReal) ∧ tetDet t3 ≠ 0) →
          f t1 + f t2 + f t3 = 0)) →
      (P.map fun q => f (evalQTet q)).sum = (Q.map fun q => f (evalQTet q)).sum) →
    ∃ ps : List P3, (∀ p ∈ ps, (∀ i j, p.1 i j ∈ AlgReal) ∧ (∀ i j, p.2.1 i j ∈ AlgReal) ∧ (∀ i, p.2.2 i ∈ AlgReal)) ∧
      (∀ p ∈ ps, tetDet p.1 ≠ 0 ∧ IsOrthogonal p.2.1) ∧
      ps.Pairwise (fun a b => dj (tetSet a.1) (tetSet b.1)) ∧ ps.Pairwise (fun a b => dj (img a) (img b)) ∧
      (⋃ p ∈ ps, tetSet p.1) = polyUnion P ∧ (⋃ p ∈ ps, img p) = polyUnion Q := by
  intro P Q hP hQ hvol hinv
  have h1 := hinv YGrp fUniv fUniv_gd
  rw [qPolyToAlg_sum P hP, qPolyToAlg_sum Q hQ] at h1
  have hv : polyDetVol (qPolyToAlg P hP).1 = polyDetVol (qPolyToAlg Q hQ).1 := by
    rw [qPolyToAlg_vol P hP, qPolyToAlg_vol Q hQ, hvol]
  obtain ⟨ps, hok, hdom, himg, hUP, hUQ⟩ := H2_core (qPolyToAlg P hP) (qPolyToAlg Q hQ) hv h1
  refine ⟨ps, fun p hp => ⟨(hok p hp).1.1, (hok p hp).2.2.1, (hok p hp).2.2.2⟩,
    fun p hp => ⟨(hok p hp).1.2, (hok p hp).2.1⟩, hdom, himg, ?_, ?_⟩
  · rw [hUP, qPolyToAlg_U P hP]
  · rw [hUQ, qPolyToAlg_U Q hQ]

end OMA.P_mo_370516_R1_H2_R1_H3_R1_H3_R1_H2


theorem OMA.solution : OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mo_370516_R1_H2_R1_H3_R1_H3_R1_H2.H2_proved
