import OMAStatements.S_mo_184377_c3
import Mathlib

open OMA.S_mo_184377_c3

namespace OMA.P_mo_184377_c3
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped MatrixOrder ENNReal NNReal Topology

variable {n : ℕ}

/-! Part 1: the matrix update. -/

theorem psd {X : Mat n} (h : 0 ≤ X) : X.PosSemidef := nonneg_iff_posSemidef.1 h

theorem tpsd {X : Mat n} (h : 0 ≤ X) : Xᵀ = X := by
  have := (psd h).isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem conj_nonneg {X : Mat n} (h : 0 ≤ X) (K : Mat n) : 0 ≤ K * X * Kᵀ := by
  have := (psd h).mul_mul_conjTranspose_same K
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact this.nonneg

theorem conj_mono {X Y : Mat n} (h : X ≤ Y) (K : Mat n) : K * X * Kᵀ ≤ K * Y * Kᵀ := by
  have := conj_nonneg (sub_nonneg.2 h) K
  rw [Matrix.mul_sub, Matrix.sub_mul] at this
  exact sub_nonneg.1 this

theorem S_pd {X Z : Mat n} (h : 0 ≤ X) (hZ : Z.PosDef) (H : Mat n) :
    (H * X * Hᵀ + Z).PosDef := by
  exact Matrix.PosDef.posSemidef_add (psd (conj_nonneg h H)) hZ

theorem S_unit {X Z : Mat n} (h : 0 ≤ X) (hZ : Z.PosDef) (H : Mat n) :
    IsUnit (H * X * Hᵀ + Z).det := (Matrix.isUnit_iff_isUnit_det _).1 (S_pd h hZ H).isUnit

/-- Joseph form. -/
noncomputable def J (Z H K X : Mat n) : Mat n :=
  (1 - K * H) * X * (1 - K * H)ᵀ + K * Z * Kᵀ

noncomputable def R (Z H X : Mat n) : Mat n :=
  X - X * Hᵀ * (H * X * Hᵀ + Z)⁻¹ * H * X

noncomputable def gain (Z H X : Mat n) : Mat n := X * Hᵀ * (H * X * Hᵀ + Z)⁻¹

theorem J_eq {Z H X : Mat n} (hX : 0 ≤ X) (hZ : Z.PosDef) (K : Mat n) :
    J Z H K X = R Z H X + (K - gain Z H X) * (H * X * Hᵀ + Z) * (K - gain Z H X)ᵀ := by
  have hS := S_unit hX hZ H
  have hSt : (H * X * Hᵀ + Z)ᵀ = H * X * Hᵀ + Z := tpsd (S_pd hX hZ H).posSemidef.nonneg
  have hXt := tpsd hX
  have h1 := Matrix.mul_nonsing_inv _ hS
  have h2 := Matrix.nonsing_inv_mul _ hS
  have hgt : (gain Z H X)ᵀ = (H * X * Hᵀ + Z)⁻¹ * H * X := by
    rw [gain, transpose_mul, transpose_nonsing_inv, hSt, transpose_mul, transpose_transpose, hXt,
      ← Matrix.mul_assoc]
  have e1 : gain Z H X * (H * X * Hᵀ + Z) = X * Hᵀ := by
    rw [gain, Matrix.mul_assoc, h2, Matrix.mul_one]
  have e2 : (H * X * Hᵀ + Z) * (gain Z H X)ᵀ = H * X := by
    rw [hgt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have e3 : (K - gain Z H X) * (H * X * Hᵀ + Z) * (K - gain Z H X)ᵀ =
      K * (H * X * Hᵀ + Z) * Kᵀ - K * (H * X) - X * Hᵀ * Kᵀ + X * Hᵀ * (gain Z H X)ᵀ := by
    rw [Matrix.sub_mul, e1, transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc K _ (gain Z H X)ᵀ, e2]
    abel
  rw [e3, hgt, J, R]
  simp only [transpose_sub, transpose_mul, transpose_one]
  noncomm_ring

theorem R_le_J {Z H X : Mat n} (hX : 0 ≤ X) (hZ : Z.PosDef) (K : Mat n) :
    R Z H X ≤ J Z H K X := by
  rw [J_eq hX hZ K]
  exact le_add_of_nonneg_right (conj_nonneg (S_pd hX hZ H).posSemidef.nonneg _)

theorem R_eq_J {Z H X : Mat n} (hX : 0 ≤ X) (hZ : Z.PosDef) :
    R Z H X = J Z H (gain Z H X) X := by
  rw [J_eq hX hZ]; simp

theorem J_mono {Z H K X Y : Mat n} (h : X ≤ Y) : J Z H K X ≤ J Z H K Y := by
  unfold J; exact add_le_add_left (conj_mono h _) _

theorem R_mono {Z H X Y : Mat n} (hX : 0 ≤ X) (h : X ≤ Y) (hZ : Z.PosDef) :
    R Z H X ≤ R Z H Y := by
  rw [R_eq_J (hX.trans h) hZ]
  exact (R_le_J hX hZ _).trans (J_mono h)

theorem R_nonneg {Z H X : Mat n} (hX : 0 ≤ X) (hZ : Z.PosDef) : 0 ≤ R Z H X := by
  rw [R_eq_J hX hZ]
  exact add_nonneg (conj_nonneg hX _) (conj_nonneg hZ.posSemidef.nonneg _)

theorem R_le {Z H X : Mat n} (hX : 0 ≤ X) (hZ : Z.PosDef) : R Z H X ≤ X := by
  simpa [J] using R_le_J (H := H) hX hZ 0

theorem smul_nn {X : Mat n} (h : 0 ≤ X) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ a • X :=
  ((psd h).smul ha).nonneg

theorem smul_mono {X Y : Mat n} (h : X ≤ Y) {a : ℝ} (ha : 0 ≤ a) : a • X ≤ a • Y := by
  have := smul_nn (sub_nonneg.2 h) ha
  rw [smul_sub] at this
  exact sub_nonneg.1 this

theorem R_concave {Z H X Y : Mat n} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : Z.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • R Z H X + b • R Z H Y ≤ R Z H (a • X + b • Y) := by
  rw [R_eq_J (add_nonneg (smul_nn hX ha) (smul_nn hY hb)) hZ]
  set K := gain Z H (a • X + b • Y)
  have e : J Z H K (a • X + b • Y) = a • J Z H K X + b • J Z H K Y := by
    have : K * Z * Kᵀ = a • (K * Z * Kᵀ) + b • (K * Z * Kᵀ) := by
      rw [← add_smul, hab, one_smul]
    unfold J
    rw [Matrix.mul_add, Matrix.add_mul, smul_add, smul_add]
    conv_lhs => rw [this]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    abel
  rw [e]
  exact add_le_add (smul_mono (R_le_J hX hZ K) ha) (smul_mono (R_le_J hY hZ K) hb)

theorem step_eq (A Z W H X : Mat n) : step A Z W H X = A * R Z H X * Aᵀ + W := rfl

variable (D : Model n)

theorem W0 : 0 ≤ D.W := D.hw.posSemidef.nonneg

theorem up_ge {X : Mat n} (hX : 0 ≤ X) (y : Noise n) : D.W ≤ update D X y :=
  le_add_of_nonneg_left (conj_nonneg (R_nonneg hX D.hz) _)

theorem up_nn {X : Mat n} (hX : 0 ≤ X) (y : Noise n) : 0 ≤ update D X y :=
  (W0 D).trans (up_ge D hX y)

theorem up_zero (y : Noise n) : update D 0 y = D.W := by
  simp [update, step]

theorem up_mono {X Y : Mat n} (hX : 0 ≤ X) (h : X ≤ Y) (y : Noise n) :
    update D X y ≤ update D Y y :=
  add_le_add_left (conj_mono (R_mono hX h D.hz) _) _

theorem up_concave {X Y : Mat n} (hX : 0 ≤ X) (hY : 0 ≤ Y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (y : Noise n) :
    a • update D X y + b • update D Y y ≤ update D (a • X + b • Y) y := by
  have h := add_le_add_left (conj_mono (R_concave (H := matrixOf y) hX hY D.hz ha hb hab) D.A) D.W
  refine le_trans (le_of_eq ?_) h
  have : D.W = a • D.W + b • D.W := by rw [← add_smul, hab, one_smul]
  simp only [update, step_eq]
  conv_rhs => rw [this]
  simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul]
  abel

theorem tr_mono {X Y : Mat n} (h : X ≤ Y) : X.trace ≤ Y.trace := by
  have := (psd (sub_nonneg.2 h)).trace_nonneg
  rw [trace_sub] at this; linarith

theorem tr_nn {X : Mat n} (h : 0 ≤ X) : 0 ≤ X.trace := (psd h).trace_nonneg

theorem le_tr {X : Mat n} (h : 0 ≤ X) : X ≤ X.trace • (1 : Mat n) := by
  classical
  have hX := psd h
  refine le_iff.2 (PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_)
  · exact ((PosSemidef.one.smul (tr_nn h)).isHermitian).sub hX.isHermitian
  intro v
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h
  have e1 : star v ⬝ᵥ (X *ᵥ v) = ∑ i, (∑ j, C i j * v j) ^ 2 := by
    rw [hC, star_eq_conjTranspose, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    simp [dotProduct, mulVec, sq]
  have e2 : X.trace = ∑ i, ∑ j, C i j ^ 2 := by
    rw [hC, star_eq_conjTranspose, Finset.sum_comm]
    simp [trace, Matrix.mul_apply, sq]
  have e3 : star v ⬝ᵥ ((X.trace • (1 : Mat n)) *ᵥ v) = X.trace * ∑ j, v j ^ 2 := by
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    simp [dotProduct, sq]
  rw [sub_mulVec, dotProduct_sub, e3, e1, e2, Finset.sum_mul, sub_nonneg]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem ent_le {X : Mat n} (h : 0 ≤ X) (i j : Fin n) : |X i j| ≤ X.trace := by
  have hX := psd h
  have hs : X j i = X i j := congrFun (congrFun (tpsd h) i) j
  have hd : ∀ k, 0 ≤ X k k := fun k => hX.diag_nonneg
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg (hd i)]
    exact Finset.single_le_sum (f := fun k => X k k) (fun k _ => hd k) (Finset.mem_univ i)
  have h2 : X i i + X j j ≤ X.trace := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => X k k)
      (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun k _ _ => hd k)
    rwa [Finset.sum_pair hij] at this
  have key : ∀ e : ℝ, 0 ≤ X i i + e * X i j + e * X i j + e * e * X j j := by
    intro e
    have := hX.dotProduct_mulVec_nonneg (Pi.single i 1 + e • Pi.single j 1)
    simp [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, hs] at this
    linarith
  have a := key 1
  have b := key (-1)
  have := hd i
  have := hd j
  rw [abs_le]; constructor <;> nlinarith

/-- A deterministic growth bound. -/
theorem up_tr : ∃ a : ℝ, 0 ≤ a ∧ ∀ X : Mat n, 0 ≤ X → ∀ y,
    (update D X y).trace ≤ a * X.trace + D.W.trace := by
  refine ⟨(D.A * 1 * D.Aᵀ).trace, tr_nn (conj_nonneg PosSemidef.one.nonneg _), fun X hX y => ?_⟩
  have h1 : update D X y ≤ D.A * (X.trace • (1 : Mat n)) * D.Aᵀ + D.W :=
    add_le_add_left (conj_mono ((R_le hX D.hz).trans (le_tr hX)) _) _
  refine (tr_mono h1).trans (le_of_eq ?_)
  rw [trace_add, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_comm]

/-- For an invertible observation the update is bounded. -/
theorem up_bdd (y : Noise n) (hy : (matrixOf y).det ≠ 0) {X : Mat n} (hX : 0 ≤ X) :
    (update D X y).trace ≤
      (D.A * ((matrixOf y)⁻¹ * D.Z * ((matrixOf y)⁻¹)ᵀ) * D.Aᵀ + D.W).trace := by
  refine tr_mono (add_le_add_left (conj_mono ?_ _) _)
  refine (R_le_J (H := matrixOf y) hX D.hz (matrixOf y)⁻¹).trans (le_of_eq ?_)
  simp [J, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hy)]

theorem exists_w : ∃ w : ℝ, 0 < w ∧ w • (1 : Mat n) ≤ D.W := by
  have hi := le_tr D.hw.inv.posSemidef.nonneg
  set t := (D.W⁻¹).trace
  have ht : 0 ≤ t := tr_nn D.hw.inv.posSemidef.nonneg
  have hu : IsUnit D.W.det := (Matrix.isUnit_iff_isUnit_det _).1 D.hw.isUnit
  have hi2 : D.W⁻¹ ≤ (t + 1) • (1 : Mat n) := by
    rw [add_smul, one_smul]; exact hi.trans (le_add_of_nonneg_right PosSemidef.one.nonneg)
  refine ⟨(t + 1)⁻¹, by positivity, ?_⟩
  set c := (t + 1)⁻¹
  have hc : 0 ≤ c := by positivity
  have hWt := tpsd D.hw.posSemidef.nonneg
  have h3 := conj_nonneg D.hw.inv.posSemidef.nonneg (D.W - c • (1 : Mat n))
  have h4 : (D.W - c • (1 : Mat n)) * D.W⁻¹ * (D.W - c • (1 : Mat n))ᵀ =
      D.W - c • (1 : Mat n) - c • (1 : Mat n) + (c * c) • D.W⁻¹ := by
    rw [transpose_sub, hWt, transpose_smul, transpose_one, Matrix.sub_mul,
      Matrix.mul_nonsing_inv _ hu, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    abel
  rw [h4] at h3
  have h5 := smul_mono hi2 (mul_nonneg hc hc)
  rw [smul_smul, show c * c * (t + 1) = c by simp only [c]; field_simp] at h5
  have h6 := h3.trans (add_le_add_right h5 _)
  rw [sub_add_cancel] at h6
  exact sub_nonneg.1 h6

/-! Part 2: a Gaussian matrix is almost surely invertible. The next theorem is adapted from the
merged proof of arxiv-2606.14687 by NOELOO6 in this repository. -/

theorem polynomial_nonzero_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (P : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) (hv : MvPolynomial.eval v P ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), MvPolynomial.eval x P ≠ 0 := by
  classical
  induction n with
  | zero =>
    exact Filter.Eventually.of_forall fun x => Subsingleton.elim x v ▸ hv
  | succ n ih =>
    let F := MvPolynomial.finSuccEquiv ℝ n P
    let t := Fin.tail v
    have ep (x : Fin n → ℝ) (a : ℝ) :
        MvPolynomial.eval (Fin.cons a x) P = ((F.map (MvPolynomial.eval x)).eval a) := MvPolynomial.eval_eq_eval_mv_eval' x a P
    have hf : F.map (MvPolynomial.eval t) ≠ 0 := by
      intro h
      apply hv
      rw [← Fin.cons_self_tail v,ep,h,Polynomial.eval_zero]
    obtain ⟨k,hk⟩ : ∃ k, (F.map (MvPolynomial.eval t)).coeff k ≠ 0 := by
      by_contra! h
      exact hf (Polynomial.ext fun k => by simp [h])
    rw [Polynomial.coeff_map] at hk
    have htail := ih (F.coeff k) t hk
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
    let ok := fun a (x : Fin n → ℝ) => MvPolynomial.eval (Fin.cons a x) P ≠ 0
    have meas : MeasurableSet {z : ℝ × (Fin n → ℝ) | ok z.1 z.2} := by
      have mc : Measurable (fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
        apply measurable_pi_iff.mpr
        intro i
        cases i using Fin.cases with
        | zero => simpa using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
        | succ j => simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_snd : Measurable (Prod.snd : ℝ × (Fin n → ℝ) → _))
      exact (measurableSet_eq_fun (P.continuous_eval.measurable.comp mc) measurable_const).compl
    have tailFirst : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ᵐ a ∂μ, ok a x := by
      filter_upwards [htail] with x h
      have hn : F.map (MvPolynomial.eval x) ≠ 0 := by
        intro z
        apply h
        simpa only [Polynomial.coeff_map,Polynomial.coeff_zero] using congrArg (fun p : Polynomial ℝ => p.coeff k) z
      have hnull := (Polynomial.finite_setOfPred_isRoot hn).measure_zero (μ := μ)
      simpa only [ok,ep,Polynomial.IsRoot] using (show ∀ᵐ a ∂μ, ¬ (F.map (MvPolynomial.eval x)).IsRoot a from
        ae_iff.mpr (by simpa using hnull))
    have hprod := (Measure.ae_prod_iff_ae_ae meas).mpr ((Measure.ae_ae_comm meas).mpr tailFirst)
    have h := mp.quasiMeasurePreserving.ae hprod
    filter_upwards [h] with x hx
    change MvPolynomial.eval (Fin.cons (x 0) (fun i : Fin n => x ((0 : Fin (n+1)).succAbove i))) P ≠ 0 at hx
    simp only [Fin.zero_succAbove] at hx
    change MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x)) P ≠ 0 at hx
    rwa [Fin.cons_self_tail] at hx

theorem det_ae : ∀ᵐ y ∂law n, (matrixOf y).det ≠ 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (e (i, j))
  have hA : ∀ x : Fin (n * n) → ℝ, MvPolynomial.eval x A.det =
      (matrixOf (fun p => x (e p))).det := by
    intro x
    rw [(MvPolynomial.eval x).map_det A]
    congr 1
    ext i j
    simp [A, matrixOf]
  have h := polynomial_nonzero_ae (gaussianReal 0 1) (n * n) A.det
    (fun k => if (e.symm k).1 = (e.symm k).2 then 1 else 0) (by
      rw [hA]
      have : (matrixOf (fun p : Fin n × Fin n =>
          if (e.symm (e p)).1 = (e.symm (e p)).2 then (1:ℝ) else 0)) = 1 := by
        ext i j
        simp [matrixOf, Matrix.one_apply]
      rw [this]; simp)
  have mp := measurePreserving_piCongrLeft (fun _ : Fin (n * n) => gaussianReal 0 1) e
  have h2 := mp.quasiMeasurePreserving.ae h
  filter_upwards [h2] with y hy
  rw [hA] at hy
  convert hy using 3
  ext p
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e y p).symm

/-! Part 3: the Markov operator. -/

instance lawProb : IsProbabilityMeasure (law n) := by unfold law; infer_instance
instance histProb (k : ℕ) : IsProbabilityMeasure (histories n k) := by
  unfold histories; infer_instance

theorem up_cont : Continuous (fun p : Cone n × Noise n => update D p.1.1 p.2) := by
  have hH : Continuous (fun p : Cone n × Noise n => matrixOf p.2) :=
    continuous_matrix fun i j => (continuous_apply (i, j)).comp continuous_snd
  have hX : Continuous (fun p : Cone n × Noise n => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hS : Continuous (fun p : Cone n × Noise n =>
      matrixOf p.2 * p.1.1 * (matrixOf p.2)ᵀ + D.Z) :=
    ((hH.matrix_mul hX).matrix_mul hH.matrix_transpose).add continuous_const
  have hI : Continuous (fun p : Cone n × Noise n =>
      (matrixOf p.2 * p.1.1 * (matrixOf p.2)ᵀ + D.Z)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hS.matrix_det.inv₀ fun p => (S_unit p.1.2 D.hz _).ne_zero).smul hS.matrix_adjugate
  unfold update step
  exact ((continuous_const.matrix_mul (hX.sub
    ((((hX.matrix_mul hH.matrix_transpose).matrix_mul hI).matrix_mul hH).matrix_mul hX))).matrix_mul
      continuous_const).add continuous_const

/-- The update as a map on the cone. -/
noncomputable def F (p : Cone n × Noise n) : Cone n := ⟨update D p.1.1 p.2, up_nn D p.1.2 p.2⟩

theorem F_cont : Continuous (F D) := (up_cont D).subtype_mk _

theorem F_meas : Measurable (F D) := (F_cont D).measurable

theorem adm_meas {f : Mat n → ℝ} (hf : admissible f) :
    Measurable (fun p : Cone n × Noise n => f (update D p.1.1 p.2)) :=
  hf.1.comp (F_meas D)

theorem adm_bd {f : Mat n → ℝ} (hf : admissible f) :
    ∃ K, 0 ≤ K ∧ ∀ X : Mat n, 0 ≤ X → ∀ y, |f (update D X y)| ≤ K * (1 + X.trace) := by
  obtain ⟨K, hK, h⟩ := hf.2
  obtain ⟨a, ha, hb⟩ := up_tr D
  have hw := tr_nn (W0 D)
  refine ⟨K * (1 + a + D.W.trace), by positivity, fun X hX y => ?_⟩
  refine (h _ (up_nn D hX y)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have := hb X hX y
  have := tr_nn hX
  nlinarith [mul_nonneg hw this]

theorem T_int {f : Mat n → ℝ} (hf : admissible f) {X : Mat n} (hX : 0 ≤ X) :
    Integrable (fun y => f (update D X y)) (law n) := by
  obtain ⟨K, hK, h⟩ := adm_bd D hf
  refine Integrable.of_bound (C := K * (1 + X.trace)) ?_ (Eventually.of_forall fun y => h X hX y)
  exact ((adm_meas D hf).comp
    (measurable_prodMk_left (x := (⟨X, hX⟩ : Cone n)))).aestronglyMeasurable

theorem T_adm {f : Mat n → ℝ} (hf : admissible f) : admissible (T D f) := by
  constructor
  · exact ((adm_meas D hf).stronglyMeasurable.integral_prod_right' (ν := law n)).measurable
  · obtain ⟨K, hK, h⟩ := adm_bd D hf
    refine ⟨K, hK, fun X hX => ?_⟩
    have := norm_integral_le_of_norm_le_const (μ := law n) (f := fun y => f (update D X y))
      (C := K * (1 + X.trace)) (Eventually.of_forall fun y => h X hX y)
    simpa [T] using this

theorem T_congr {f g : Mat n → ℝ} (h : ∀ X, 0 ≤ X → f X = g X) {X : Mat n} (hX : 0 ≤ X) :
    T D f X = T D g X :=
  integral_congr_ae (Eventually.of_forall fun y => h _ (up_nn D hX y))

theorem T_mono {f g : Mat n → ℝ} (hf : admissible f) (hg : admissible g)
    (h : ∀ X, 0 ≤ X → f X ≤ g X) {X : Mat n} (hX : 0 ≤ X) : T D f X ≤ T D g X :=
  integral_mono (T_int D hf hX) (T_int D hg hX) fun y => h _ (up_nn D hX y)

theorem T_lin {f g : Mat n → ℝ} (hf : admissible f) (hg : admissible g) (a b c : ℝ)
    {X : Mat n} (hX : 0 ≤ X) :
    T D (fun X => a + b * f X + c * g X) X = a + b * T D f X + c * T D g X := by
  have h1 := (T_int D hf hX).const_mul b
  have h2 := (T_int D hg hX).const_mul c
  have h3 : Integrable (fun _ : Noise n => a) (law n) := integrable_const a
  have h4 : Integrable (fun y => a + b * f (update D X y)) (law n) := h3.add h1
  have e1 : T D (fun X => a + b * f X + c * g X) X =
      ∫ y, (a + b * f (update D X y)) + c * g (update D X y) ∂law n := rfl
  rw [e1, integral_add h4 h2, integral_add h3 h1, integral_const_mul, integral_const_mul]
  simp [T]

theorem adm_lin {f g : Mat n → ℝ} (hf : admissible f) (hg : admissible g) (a b c : ℝ) :
    admissible (fun X => a + b * f X + c * g X) := by
  refine ⟨(measurable_const.add (hf.1.const_mul b)).add (hg.1.const_mul c), ?_⟩
  obtain ⟨K, hK, h⟩ := hf.2
  obtain ⟨L, hL, h'⟩ := hg.2
  refine ⟨|a| + |b| * K + |c| * L, by positivity, fun X hX => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (h X hX) (abs_nonneg b)
  have h2 := mul_le_mul_of_nonneg_left (h' X hX) (abs_nonneg c)
  have h3 := abs_add_le (a + b * f X) (c * g X)
  have h4 := abs_add_le a (b * f X)
  rw [abs_mul] at h3 h4
  have := mul_nonneg (abs_nonneg a) (tr_nn hX)
  nlinarith

theorem I_adm {f : Mat n → ℝ} (hf : admissible f) (k : ℕ) : admissible ((T D)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_adm D ih

theorem I_mono {f g : Mat n → ℝ} (hf : admissible f) (hg : admissible g)
    (h : ∀ X, 0 ≤ X → f X ≤ g X) (k : ℕ) :
    ∀ X : Mat n, 0 ≤ X → (T D)^[k] f X ≤ (T D)^[k] g X := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro X hX
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact T_mono D (I_adm D hf k) (I_adm D hg k) ih hX

theorem I_lin {f g : Mat n → ℝ} (hf : admissible f) (hg : admissible g) (a b c : ℝ) (k : ℕ) :
    ∀ X : Mat n, 0 ≤ X → (T D)^[k] (fun X => a + b * f X + c * g X) X =
      a + b * (T D)^[k] f X + c * (T D)^[k] g X := by
  induction k with
  | zero => intro X _; rfl
  | succ k ih =>
    intro X hX
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      T_congr D ih hX, T_lin D (I_adm D hf k) (I_adm D hg k) a b c hX]

/-- Admissible, monotone and concave on the cone. -/
def Good (f : Mat n → ℝ) : Prop :=
  admissible f ∧ (∀ X Y : Mat n, 0 ≤ X → X ≤ Y → f X ≤ f Y) ∧
    ∀ (X Y : Mat n) (a b : ℝ), 0 ≤ X → 0 ≤ Y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * f X + b * f Y ≤ f (a • X + b • Y)

theorem T_good {f : Mat n → ℝ} (hf : Good f) : Good (T D f) := by
  refine ⟨T_adm D hf.1, fun X Y hX h => ?_, fun X Y a b hX hY ha hb hab => ?_⟩
  · exact integral_mono (T_int D hf.1 hX) (T_int D hf.1 (hX.trans h)) fun y =>
      hf.2.1 _ _ (up_nn D hX y) (up_mono D hX h y)
  · have i1 := (T_int D hf.1 hX).const_mul a
    have i2 := (T_int D hf.1 hY).const_mul b
    have hXY := add_nonneg (smul_nn hX ha) (smul_nn hY hb)
    unfold T
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono (i1.add i2) (T_int D hf.1 hXY) fun y => ?_
    have hx := up_nn D hX y
    have hy := up_nn D hY y
    exact (hf.2.2 _ _ a b hx hy ha hb hab).trans
      (hf.2.1 _ _ (add_nonneg (smul_nn hx ha) (smul_nn hy hb)) (up_concave D hX hY ha hb hab y))

theorem I_good {f : Mat n → ℝ} (hf : Good f) (k : ℕ) : Good ((T D)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_good D ih

theorem ent_adm (i j : Fin n) : admissible (fun X : Mat n => X i j) := by
  refine ⟨((continuous_subtype_val (p := fun X : Mat n => 0 ≤ X)).matrix_elem i j).measurable,
    1, zero_le_one, fun X hX => ?_⟩
  have := ent_le hX i j
  linarith

theorem tr_adm : admissible (fun X : Mat n => X.trace) := by
  refine ⟨((continuous_subtype_val (p := fun X : Mat n => 0 ≤ X)).matrix_trace).measurable,
    1, zero_le_one, fun X hX => ?_⟩
  rw [abs_of_nonneg (tr_nn hX)]; linarith

/-- The test functions trace + c * entry. -/
def tst (c : ℝ) (i j : Fin n) (X : Mat n) : ℝ := 0 + 1 * X.trace + c * X i j

theorem tst_good {c : ℝ} (hc : |c| ≤ 1) (i j : Fin n) : Good (tst c i j) := by
  refine ⟨adm_lin tr_adm (ent_adm i j) 0 1 c, fun X Y hX h => ?_, fun X Y a b _ _ _ _ _ => ?_⟩
  · have h1 := ent_le (sub_nonneg.2 h) i j
    rw [trace_sub, Matrix.sub_apply] at h1
    have h2 : |c * (Y i j - X i j)| ≤ Y.trace - X.trace := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h1
    have := (abs_le.1 h2).1
    unfold tst; linarith
  · apply le_of_eq
    simp only [tst, trace_add, trace_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem tr_good : Good (fun X : Mat n => X.trace) := by
  refine ⟨tr_adm, fun X Y _ h => tr_mono h, fun X Y a b _ _ _ _ _ => ?_⟩
  simp [trace_add, trace_smul]

/-! Part 4: histories. -/

theorem path_nn (k : ℕ) : ∀ {X : Mat n}, 0 ≤ X → ∀ ω, 0 ≤ path D k X ω := by
  induction k with
  | zero => intro X hX _; exact hX
  | succ k ih => intro X hX ω; exact ih (up_nn D hX _) _

theorem path_tr (k : ℕ) : ∀ C : ℝ, ∃ C' : ℝ, ∀ X : Mat n, 0 ≤ X → X.trace ≤ C →
    ∀ ω, (path D k X ω).trace ≤ C' := by
  obtain ⟨a, ha, hb⟩ := up_tr D
  induction k with
  | zero => intro C; exact ⟨C, fun X _ h _ => h⟩
  | succ k ih =>
    intro C
    obtain ⟨C', h⟩ := ih (a * C + D.W.trace)
    refine ⟨C', fun X hX hC ω => h _ (up_nn D hX _) ((hb X hX _).trans ?_) _⟩
    have := mul_le_mul_of_nonneg_left hC ha
    linarith

theorem path_cont (k : ℕ) :
    Continuous (fun p : Cone n × History n k => path D k p.1.1 p.2) := by
  induction k with
  | zero => exact continuous_subtype_val.comp continuous_fst
  | succ k ih =>
    have h1 : Continuous (fun p : Cone n × History n (k+1) => (F D (p.1, p.2 0),
        (fun i => p.2 i.succ : History n k))) := by
      refine ((F_cont D).comp (continuous_fst.prodMk
        ((continuous_apply 0).comp continuous_snd))).prodMk ?_
      exact continuous_pi fun i => (continuous_apply _).comp continuous_snd
    exact ih.comp h1

theorem path_meas {f : Mat n → ℝ} (hf : admissible f) (k : ℕ) :
    Measurable (fun p : Cone n × History n k => f (path D k p.1.1 p.2)) := by
  have h : Continuous (fun p : Cone n × History n k =>
      (⟨path D k p.1.1 p.2, path_nn D k p.1.2 p.2⟩ : Cone n)) := (path_cont D k).subtype_mk _
  exact hf.1.comp h.measurable

theorem path_bd {f : Mat n → ℝ} (hf : admissible f) (k : ℕ) (C : ℝ) :
    ∃ C' : ℝ, ∀ X : Mat n, 0 ≤ X → X.trace ≤ C → ∀ ω, ‖f (path D k X ω)‖ ≤ C' := by
  obtain ⟨K, hK, h⟩ := hf.2
  obtain ⟨C', h'⟩ := path_tr D k C
  refine ⟨K * (1 + C'), fun X hX hC ω => (h _ (path_nn D k hX ω)).trans ?_⟩
  have := h' X hX hC ω
  gcongr

theorem path_int {f : Mat n → ℝ} (hf : admissible f) (k : ℕ) {X : Mat n} (hX : 0 ≤ X) :
    Integrable (fun ω => f (path D k X ω)) (histories n k) := by
  obtain ⟨C, h⟩ := path_bd D hf k X.trace
  exact Integrable.of_bound ((path_meas D hf k).comp
    (measurable_prodMk_left (x := (⟨X, hX⟩ : Cone n)))).aestronglyMeasurable
    C (Eventually.of_forall (h X hX le_rfl))

theorem hist_mp (k : ℕ) : MeasurePreserving
    (fun ω : History n (k+1) => (ω 0, (fun i => ω i.succ : History n k)))
    (histories n (k+1)) ((law n).prod (histories n k)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => law n) 0
  exact h

theorem path_T {f : Mat n → ℝ} (hf : admissible f) (k : ℕ) : ∀ X : Mat n, 0 ≤ X →
    ∫ ω, f (path D k X ω) ∂histories n k = (T D)^[k] f X := by
  induction k with
  | zero => intro X _; simp [path]
  | succ k ih =>
    intro X hX
    have hm : Measurable (fun p : Noise n × History n k => f (path D k (update D X p.1) p.2)) := by
      have h1 : Measurable (fun p : Noise n × History n k =>
          ((F D ((⟨X, hX⟩ : Cone n), p.1)), p.2)) :=
        ((F_meas D).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
      exact (path_meas D hf k).comp h1
    have hi : Integrable (fun p : Noise n × History n k => f (path D k (update D X p.1) p.2))
        ((law n).prod (histories n k)) := by
      obtain ⟨a, ha, hb⟩ := up_tr D
      obtain ⟨C, h⟩ := path_bd D hf k (a * X.trace + D.W.trace)
      exact Integrable.of_bound hm.aestronglyMeasurable C
        (Eventually.of_forall fun p => h _ (up_nn D hX _) (hb X hX _) _)
    have h1 := integral_map (μ := histories n (k+1)) (hist_mp (n := n) k).measurable.aemeasurable
      (f := fun p : Noise n × History n k => f (path D k (update D X p.1) p.2))
      hm.aestronglyMeasurable
    rw [(hist_mp (n := n) k).map_eq, integral_prod _ hi] at h1
    rw [Function.iterate_succ_apply']
    refine h1.symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun y => ih _ (up_nn D hX y))

theorem moment_eq {f : Mat n → ℝ} (hf : admissible f) (k : ℕ) :
    moment D k f = (T D)^[k] f 0 := path_T D hf k 0 le_rfl

/-! Part 5: a large multiple of W gives a drift condition. -/

theorem exists_s {w : ℝ} (hw : 0 < w) :
    ∃ s : ℕ, 0 < s ∧ T D Matrix.trace ((s:ℝ) • D.W) ≤ s*w/2 := by
  obtain ⟨a, ha, hb⟩ := up_tr D
  have hW := tr_nn (W0 D)
  have hs : ∀ s : ℕ, 0 ≤ (s:ℝ) • D.W := fun s => smul_nn (W0 D) s.cast_nonneg
  have lim : Tendsto (fun s : ℕ => ∫ y, (update D ((s:ℝ) • D.W) y).trace / s ∂law n) atTop
      (𝓝 (∫ _, (0:ℝ) ∂law n)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => a * D.W.trace + D.W.trace)
      (fun s => ((T_int D tr_adm (hs s)).div_const _).aestronglyMeasurable)
      (integrable_const _) (fun s => Eventually.of_forall fun y => ?_) ?_
    · have h0 := tr_nn (up_nn D (hs s) y)
      rw [Real.norm_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos s with rfl | hp
      · simp only [Nat.cast_zero, div_zero]; positivity
      have h1 : (1:ℝ) ≤ s := by exact_mod_cast hp
      have h2 := hb _ (hs s) y
      rw [trace_smul, smul_eq_mul] at h2
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · filter_upwards [det_ae] with y hy
      refine squeeze_zero (fun s => div_nonneg (tr_nn (up_nn D (hs s) y)) s.cast_nonneg)
        (fun s => div_le_div_of_nonneg_right (up_bdd D y hy (hs s)) s.cast_nonneg) ?_
      exact tendsto_const_div_atTop_nhds_zero_nat _
  rw [integral_zero] at lim
  obtain ⟨s, h1, h2⟩ := ((lim.eventually (gt_mem_nhds (half_pos hw))).and
    (eventually_gt_atTop 0)).exists
  refine ⟨s, h2, ?_⟩
  have h3 : (0:ℝ) < s := by exact_mod_cast h2
  rw [integral_div, div_lt_iff₀ h3] at h1
  unfold T
  linarith

/-! Part 6: the contraction estimates. -/

/-- The k-th value from the zero start. -/
noncomputable def u (f : Mat n → ℝ) (k : ℕ) : ℝ := (T D)^[k] f 0

noncomputable def tau (k : ℕ) : ℝ := u D (fun X => X.trace) k

noncomputable def ent (i j : Fin n) (k : ℕ) : ℝ := u D (fun X => X i j) k

theorem good_star {f : Mat n → ℝ} (hf : Good f) {c : ℝ} (hc : 1 ≤ c) {Y : Mat n} (hY : 0 ≤ Y) :
    f (c • Y) - f 0 ≤ c * (f Y - f 0) := by
  have h0 : 0 < c := by linarith
  have hi : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have h := hf.2.2 (c • Y) 0 c⁻¹ (1 - c⁻¹) (smul_nn hY h0.le) le_rfl (by positivity)
    (by linarith) (by ring)
  rw [smul_zero, add_zero, smul_smul, inv_mul_cancel₀ h0.ne', one_smul] at h
  have h2 := mul_le_mul_of_nonneg_left h h0.le
  have e : c * (c⁻¹ * f (c • Y) + (1 - c⁻¹) * f 0) = f (c • Y) + c * f 0 - f 0 := by
    field_simp; ring
  rw [e] at h2
  linarith

theorem le_W {w : ℝ} (hw : 0 < w) (hW : w • (1 : Mat n) ≤ D.W) {X : Mat n} (hX : 0 ≤ X) :
    X ≤ (X.trace / w) • D.W := by
  refine (le_tr hX).trans ?_
  have := smul_mono hW (div_nonneg (tr_nn hX) hw.le)
  rwa [smul_smul, div_mul_cancel₀ _ hw.ne'] at this

theorem good_W {f : Mat n → ℝ} (hf : Good f) {w : ℝ} (hw : 0 < w) (hW : w • (1 : Mat n) ≤ D.W)
    {X : Mat n} (hX : 0 ≤ X) : f X - f 0 ≤ (1 + X.trace / w) * (f D.W - f 0) := by
  have h0 := div_nonneg (tr_nn hX) hw.le
  have h1 : X ≤ (1 + X.trace / w) • D.W := by
    rw [add_smul, one_smul]
    exact (le_W D hw hW hX).trans (le_add_of_nonneg_left (W0 D))
  have h2 := hf.2.1 _ _ hX h1
  have h3 := good_star hf (c := 1 + X.trace / w) (by linarith) (W0 D)
  linarith

theorem u_succ (f : Mat n → ℝ) (k : ℕ) : u D f (k+1) = (T D)^[k] f D.W := by
  unfold u
  rw [Function.iterate_succ_apply']
  simp [T, up_zero]

theorem u_mono {f : Mat n → ℝ} (hf : Good f) : Monotone (u D f) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [u_succ]
  exact (I_good D hf k).2.1 _ _ le_rfl (W0 D)

theorem I_W {f : Mat n → ℝ} (hf : Good f) {w : ℝ} (hw : 0 < w) (hW : w • (1 : Mat n) ≤ D.W)
    (k : ℕ) {X : Mat n} (hX : 0 ≤ X) :
    (T D)^[k] f X - u D f k ≤ (1 + X.trace / w) * (u D f (k+1) - u D f k) := by
  rw [u_succ]
  exact good_W D (I_good D hf k) hw hW hX

theorem u_gap {f : Mat n → ℝ} (hf : Good f) {w : ℝ} (hw : 0 < w) (hW : w • (1 : Mat n) ≤ D.W)
    (k j : ℕ) : u D f (j+k) - u D f k ≤ (1 + tau D j / w) * (u D f (k+1) - u D f k) := by
  set d := u D f (k+1) - u D f k
  have h := I_mono D (I_adm D hf.1 k) (adm_lin tr_adm tr_adm (u D f k + d) (d / w) 0)
    (fun X hX => by
      have := I_W D hf hw hW k hX
      have e : (1 + X.trace / w) * d = d + d / w * X.trace := by ring
      change _ ≤ _ * d at this
      rw [e] at this
      linarith) j 0 le_rfl
  rw [I_lin D tr_adm tr_adm _ _ _ j 0 le_rfl, ← Function.iterate_add_apply] at h
  change u D f (j+k) ≤ u D f k + d + d / w * tau D j + 0 * _ at h
  have e : (1 + tau D j / w) * d = d + d / w * tau D j := by ring
  rw [e]; linarith

theorem tau_zero : tau D 0 = 0 := by simp [tau, u]

theorem tau_mono : Monotone (tau D) := u_mono D tr_good

theorem tau_nn (k : ℕ) : 0 ≤ tau D k := by
  have := tau_mono D (Nat.zero_le k)
  rwa [tau_zero] at this

theorem tau_le {w : ℝ} (hw : 0 < w) (hW : w • (1 : Mat n) ≤ D.W) {s : ℕ} (hs : 0 < s)
    (h : T D Matrix.trace ((s:ℝ) • D.W) ≤ s*w/2) (k : ℕ) : tau D k ≤ s * w := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hg := T_good D (tr_good (n := n))
  have h0 : 0 ≤ T D (fun X => X.trace) 0 :=
    integral_nonneg fun y => tr_nn (up_nn D le_rfl y)
  have key : ∀ X : Mat n, 0 ≤ X →
      T D (fun X => X.trace) X ≤ s * w / 2 + 1 / 2 * X.trace + 0 * X.trace := by
    intro X hX
    have ht := tr_nn hX
    have hp : 0 ≤ X.trace / (s * w) := by positivity
    have h1 : X ≤ (1 + X.trace / (s * w)) • ((s:ℝ) • D.W) := by
      have e : (1 + X.trace / (s * w)) • ((s:ℝ) • D.W) = (s:ℝ) • D.W + (X.trace / w) • D.W := by
        rw [add_smul, one_smul, smul_smul]
        congr 2
        field_simp
      rw [e]
      exact (le_W D hw hW hX).trans (le_add_of_nonneg_left (smul_nn (W0 D) hs'.le))
    have h2 := hg.2.1 _ _ hX h1
    have h3 := good_star hg (c := 1 + X.trace / (s * w)) (by linarith) (smul_nn (W0 D) hs'.le)
    have h4 : (1 + X.trace / (s * w)) * T D (fun X => X.trace) ((s:ℝ) • D.W) ≤
        (1 + X.trace / (s * w)) * (s * w / 2) := mul_le_mul_of_nonneg_left h (by linarith)
    have h5 : (1 + X.trace / (s * w)) * (s * w / 2) = s * w / 2 + 1 / 2 * X.trace := by
      field_simp
    have h6 := mul_nonneg hp h0
    nlinarith
  induction k with
  | zero => rw [tau_zero]; positivity
  | succ k ih =>
    have h1 := I_mono D (T_adm D tr_adm) (adm_lin tr_adm tr_adm (s * w / 2) (1/2) 0) key k 0 le_rfl
    rw [I_lin D tr_adm tr_adm _ _ _ k 0 le_rfl, ← Function.iterate_succ_apply] at h1
    change tau D (k+1) ≤ s * w / 2 + 1/2 * tau D k + 0 * _ at h1
    linarith

theorem u_tst (c : ℝ) (i j : Fin n) (k : ℕ) : u D (tst c i j) k = tau D k + c * ent D i j k := by
  have := I_lin D tr_adm (ent_adm i j) 0 1 c k 0 le_rfl
  change u D (tst c i j) k = 0 + 1 * tau D k + c * ent D i j k at this
  linarith

/-- Entry differences are dominated by trace differences. -/
theorem I_ent {X Y : Mat n} (hX : 0 ≤ X) (h : X ≤ Y) (i j : Fin n) (k : ℕ) :
    |(T D)^[k] (fun X => X i j) Y - (T D)^[k] (fun X => X i j) X| ≤
      (T D)^[k] (fun X => X.trace) Y - (T D)^[k] (fun X => X.trace) X := by
  have a1 := (I_good D (tst_good (c := 1) (by simp) i j) k).2.1 _ _ hX h
  have a2 := (I_good D (tst_good (c := -1) (by simp) i j) k).2.1 _ _ hX h
  have e : ∀ c : ℝ, ∀ X : Mat n, 0 ≤ X → (T D)^[k] (tst c i j) X = 0 +
    1 * (T D)^[k] (fun X => X.trace) X + c * (T D)^[k] (fun X => X i j) X :=
    fun c X hX => I_lin D tr_adm (ent_adm i j) 0 1 c k X hX
  rw [e _ _ hX, e _ _ (hX.trans h)] at a1 a2
  rw [abs_le]; constructor <;> linarith

theorem ent_gap (i j : Fin n) {k l : ℕ} (h : k ≤ l) :
    |ent D i j l - ent D i j k| ≤ tau D l - tau D k := by
  have a1 := u_mono D (tst_good (c := 1) (by simp) i j) h
  have a2 := u_mono D (tst_good (c := -1) (by simp) i j) h
  rw [u_tst, u_tst] at a1 a2
  rw [abs_le]; constructor <;> linarith

theorem ent_zero (i j : Fin n) : ent D i j 0 = 0 := by simp [ent, u]

theorem tau_lim : ∃ t : ℝ, Tendsto (tau D) atTop (𝓝 t) := by
  obtain ⟨w, hw, hW⟩ := exists_w D
  obtain ⟨s, hs, h⟩ := exists_s D hw
  exact ⟨_, tendsto_atTop_ciSup (tau_mono D)
    ⟨s * w, by rintro _ ⟨k, rfl⟩; exact tau_le D hw hW hs h k⟩⟩

theorem ent_lim (i j : Fin n) : ∃ m : ℝ, Tendsto (ent D i j) atTop (𝓝 m) := by
  obtain ⟨t, ht⟩ := tau_lim D
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff']
  intro e he
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff'.1 ht.cauchySeq) e he
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  rw [Real.dist_eq] at h1 ⊢
  exact ((ent_gap D i j hk).trans (le_abs_self _)).trans_lt h1

/-! Part 7: the Poisson equation. -/

theorem uniq {M : Fin n → Fin n → ℝ} (hM : ∀ i j, Tendsto (ent D i j) atTop (𝓝 (M i j)))
    {M' : Mat n} (h : Poisson D M') (i j : Fin n) : M' i j = M i j := by
  obtain ⟨B, hB0, hB, hE⟩ := h
  let b : Mat n → ℝ := fun X => B X i j
  have hb : admissible b := hB i j
  have rec1 : ∀ k, u D b (k+1) = M' i j + u D b k - ent D i j k := by
    intro k
    have h1 : ∀ X : Mat n, 0 ≤ X → T D b X = M' i j + 1 * b X + (-1) * X i j := by
      intro X hX
      have := hE X hX i j
      change M' i j + b X = X i j + T D b X at this
      linarith
    have h2 := I_mono D (T_adm D hb) (adm_lin hb (ent_adm i j) (M' i j) 1 (-1))
      (fun X hX => (h1 X hX).le) k 0 le_rfl
    have h3 := I_mono D (adm_lin hb (ent_adm i j) (M' i j) 1 (-1)) (T_adm D hb)
      (fun X hX => (h1 X hX).ge) k 0 le_rfl
    have h4 := le_antisymm h2 h3
    rw [I_lin D hb (ent_adm i j) _ _ _ k 0 le_rfl, ← Function.iterate_succ_apply] at h4
    change u D b (k+1) = M' i j + 1 * u D b k + (-1) * ent D i j k at h4
    linarith
  have hsum : ∀ N : ℕ, u D b N = N * M' i j - ∑ k ∈ Finset.range N, ent D i j k := by
    intro N
    induction N with
    | zero => simp [u, b, hB0]
    | succ N ih => rw [rec1, ih, Finset.sum_range_succ]; push_cast; ring
  obtain ⟨K, hK, hKb⟩ := hb.2
  obtain ⟨w, hw, hW⟩ := exists_w D
  obtain ⟨s, hs, hT⟩ := exists_s D hw
  have bd : ∀ N, |u D b N| ≤ K * (1 + s * w) := by
    intro N
    have h1 := I_mono D hb (adm_lin tr_adm tr_adm K K 0)
      (fun X hX => by have := (abs_le.1 (hKb X hX)).2; linarith) N 0 le_rfl
    have h2 := I_mono D (adm_lin tr_adm tr_adm (-K) (-K) 0) hb
      (fun X hX => by have := (abs_le.1 (hKb X hX)).1; linarith) N 0 le_rfl
    rw [I_lin D tr_adm tr_adm _ _ _ N 0 le_rfl] at h1 h2
    change u D b N ≤ K + K * tau D N + 0 * _ at h1
    change -K + -K * tau D N + 0 * _ ≤ u D b N at h2
    have h3 := mul_le_mul_of_nonneg_left (tau_le D hw hW hs hT N) hK
    rw [abs_le]; constructor <;> linarith
  have l1 : Tendsto (fun N : ℕ => (N⁻¹ : ℝ) * u D b N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => K * (1 + s * w) / N) (fun N => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (bd N) (by positivity)
  have l2 := l1.add (hM i j).cesaro
  have l3 : Tendsto (fun N : ℕ => (N⁻¹ : ℝ) * u D b N +
      (N⁻¹ : ℝ) * ∑ k ∈ Finset.range N, ent D i j k) atTop (𝓝 (M' i j)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N:ℝ) ≠ 0 := by positivity
    rw [hsum]; field_simp; ring
  have := tendsto_nhds_unique l3 l2
  simpa using this

/-- Terms of the corrector series. -/
noncomputable def g (i j : Fin n) (k : ℕ) (X : Mat n) : ℝ :=
  (T D)^[k] (fun X => X i j) X - ent D i j k

theorem g_adm (i j : Fin n) (k : ℕ) : admissible (g D i j k) := by
  have h := adm_lin (I_adm D (ent_adm i j) k) tr_adm (-ent D i j k) 1 0
  have e : g D i j k = fun X => -ent D i j k + 1 * (T D)^[k] (fun X => X i j) X + 0 * X.trace := by
    funext X; simp only [g]; ring
  rw [e]; exact h

theorem g_bd {w : ℝ} (hw : 0 < w) (hW : w • (1 : Mat n) ≤ D.W) (i j : Fin n) (k : ℕ)
    {X : Mat n} (hX : 0 ≤ X) :
    |g D i j k X| ≤ (1 + X.trace / w) * (tau D (k+1) - tau D k) :=
  (I_ent D le_rfl hX i j k).trans (I_W D tr_good hw hW k hX)

theorem tau_sum {t : ℝ} (ht : Tendsto (tau D) atTop (𝓝 t)) :
    HasSum (fun k => tau D (k+1) - tau D k) t := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.2 (tau_mono D k.le_succ))]
  simp_rw [Finset.sum_range_sub, tau_zero, sub_zero]
  exact ht

noncomputable def corr (X : Mat n) : Mat n := Matrix.of fun i j => ∑' k, g D i j k X

theorem corr_sum {X : Mat n} (hX : 0 ≤ X) (i j : Fin n) :
    HasSum (fun k => g D i j k X) (corr D X i j) := by
  obtain ⟨t, ht⟩ := tau_lim D
  obtain ⟨w, hw, hW⟩ := exists_w D
  exact (Summable.of_norm_bounded (((tau_sum D ht).mul_left (1 + X.trace / w)).summable)
    (fun k => g_bd D hw hW i j k hX)).hasSum

theorem corr_adm (i j : Fin n) : admissible (fun X => corr D X i j) := by
  obtain ⟨t, ht⟩ := tau_lim D
  obtain ⟨w, hw, hW⟩ := exists_w D
  have ht0 : 0 ≤ t := ge_of_tendsto' ht (tau_nn D)
  constructor
  · refine measurable_of_tendsto_metrizable
      (f := fun N (X : Cone n) => ∑ k ∈ Finset.range N, g D i j k X.val)
      (fun N => Finset.measurable_sum _ fun k _ => (g_adm D i j k).1) ?_
    rw [tendsto_pi_nhds]
    intro X
    exact (corr_sum D X.2 i j).tendsto_sum_nat
  · refine ⟨(1 + 1 / w) * t, by positivity, fun X hX => ?_⟩
    have h := tsum_of_norm_bounded (f := fun k => g D i j k X) ((tau_sum D ht).mul_left (1 + X.trace / w))
      (fun k => g_bd D hw hW i j k hX)
    refine h.trans ?_
    have hx := tr_nn hX
    have : 1 + X.trace / w ≤ (1 + 1 / w) * (1 + X.trace) := by
      have e : (1 + 1 / w) * (1 + X.trace) = 1 + X.trace / w + (X.trace + 1 / w) := by ring
      rw [e]; have : 0 < 1 / w := by positivity
      linarith
    calc _ ≤ (1 + 1 / w) * (1 + X.trace) * t := mul_le_mul_of_nonneg_right this ht0
      _ = _ := by ring

theorem exis {M : Mat n} (hM : ∀ i j, Tendsto (ent D i j) atTop (𝓝 (M i j))) : Poisson D M := by
  refine ⟨corr D, ?_, corr_adm D, fun X hX i j => ?_⟩
  · ext i j
    simp [corr, g, ent, u]
  obtain ⟨t, ht⟩ := tau_lim D
  obtain ⟨w, hw, hW⟩ := exists_w D
  have hs := tau_sum D ht
  have bs : ∀ Y : Mat n, HasSum (fun k => (1 + Y.trace / w) * (tau D (k+1) - tau D k))
      ((1 + Y.trace / w) * t) := fun Y => hs.mul_left _
  have h1 : HasSum (fun k => ∫ y, g D i j k (update D X y) ∂law n)
      (T D (fun Y => corr D Y i j) X) := by
    refine hasSum_integral_of_dominated_convergence
      (fun k y => (1 + (update D X y).trace / w) * (tau D (k+1) - tau D k))
      (fun k => (T_int D (g_adm D i j k) hX).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun y => g_bd D hw hW i j k (up_nn D hX y))
      (Eventually.of_forall fun y => (bs _).summable) ?_
      (Eventually.of_forall fun y => corr_sum D (up_nn D hX y) i j)
    simp_rw [fun y => (bs (update D X y)).tsum_eq]
    exact ((integrable_const (1:ℝ)).add ((T_int D tr_adm hX).div_const w)).mul_const t
  have h2 : ∀ k, ∫ y, g D i j k (update D X y) ∂law n =
      g D i j (k+1) X + (ent D i j (k+1) - ent D i j k) := by
    intro k
    unfold g
    rw [integral_sub (T_int D (I_adm D (ent_adm i j) k) hX) (integrable_const _),
      Function.iterate_succ_apply']
    simp [T]
  have h3 := h1.tendsto_sum_nat
  simp_rw [h2, Finset.sum_add_distrib, Finset.sum_range_sub, ent_zero, sub_zero] at h3
  have h4 := ((corr_sum D hX i j).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have e0 : g D i j 0 X = X i j := by simp [g, ent_zero]
  have h5 : Tendsto (fun N => ∑ k ∈ Finset.range N, g D i j (k+1) X + ent D i j N) atTop
      (𝓝 (corr D X i j - X i j + M i j)) := by
    refine Tendsto.add ?_ (hM i j)
    refine (h4.sub_const (X i j)).congr fun N => ?_
    simp only [Function.comp]
    rw [Finset.sum_range_succ', e0]; ring
  have := tendsto_nhds_unique h3 h5
  rw [this]; ring

/-! Part 8: error bounds. -/

theorem err {t m : ℝ} (ht : Tendsto (tau D) atTop (𝓝 t)) {i j : Fin n}
    (hm : Tendsto (ent D i j) atTop (𝓝 m)) (l : ℕ) : |m - ent D i j l| ≤ t - tau D l := by
  refine le_of_tendsto_of_tendsto ((hm.sub_const _).abs) (ht.sub_const _) ?_
  filter_upwards [eventually_ge_atTop l] with k hk
  exact ent_gap D i j hk

theorem err1 {t : ℝ} (ht : Tendsto (tau D) atTop (𝓝 t)) {w : ℝ} (hw : 0 < w)
    (hW : w • (1 : Mat n) ≤ D.W) {s : ℕ} (hs : 0 < s)
    (h : T D Matrix.trace ((s:ℝ) • D.W) ≤ s*w/2) (l : ℕ) :
    t - tau D l ≤ (1 + s) * (tau D (l+1) - tau D l) := by
  refine le_of_tendsto' ((ht.comp (tendsto_add_atTop_nat l)).sub_const _) fun k => ?_
  refine (u_gap D tr_good hw hW l k).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (tau_mono D l.le_succ))
  have := (div_le_iff₀ hw).2 (tau_le D hw hW hs h k)
  linarith

theorem err2 {t : ℝ} (ht : Tendsto (tau D) atTop (𝓝 t)) {w : ℝ} (hw : 0 < w)
    (hW : w • (1 : Mat n) ≤ D.W) {s : ℕ} (hs : 0 < s)
    (h : T D Matrix.trace ((s:ℝ) • D.W) ≤ s*w/2) (l : ℕ) :
    t - tau D l ≤ s*w * ((s:ℝ)/(1+s))^l := by
  have hp : (0:ℝ) < 1 + s := by positivity
  induction l with
  | zero =>
    rw [tau_zero, pow_zero, mul_one, sub_zero]
    exact le_of_tendsto' ht (tau_le D hw hW hs h)
  | succ l ih =>
    have h1 := err1 D ht hw hW hs h l
    have h2 : t - tau D (l+1) ≤ (s:ℝ)/(1+s) * (t - tau D l) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      linarith
    refine h2.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans (le_of_eq ?_))
    rw [pow_succ]; ring

end OMA.P_mo_184377_c3

open OMA.P_mo_184377_c3 MeasureTheory ProbabilityTheory Filter Matrix
open scoped MatrixOrder ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_184377_c3.main := by
  intro n _ D
  have hmean : ∀ l i j, mean D l i j = ent D i j l := fun l i j => moment_eq D (ent_adm i j) l
  have hmt : ∀ l, moment D l Matrix.trace = tau D l := fun l => moment_eq D tr_adm l
  refine ⟨fun l ω H => S_unit (path_nn D l le_rfl ω) D.hz H,
    fun l i j => path_int D (ent_adm i j) l le_rfl, ?_⟩
  choose M hM using ent_lim D
  obtain ⟨t, ht⟩ := tau_lim D
  refine ⟨Matrix.of M, fun M' => ⟨fun h => ?_, ?_⟩, fun i j => ?_, exists_w D, fun w hw hW =>
    ⟨exists_s D hw, fun s hs h l i j => ?_⟩⟩
  · ext i j; exact uniq D hM h i j
  · rintro rfl; exact exis D hM
  · simp_rw [hmean]; exact hM i j
  · rw [hmean, hmt, hmt]
    have h0 := err D ht (hM i j) l
    exact ⟨h0.trans (err1 D ht hw hW hs h l), h0.trans (err2 D ht hw hW hs h l)⟩
