import OMAStatements.S_mo_368780_c3

namespace OMA.P_mo_368780_c3
open OMA.S_mo_368780_c3 Matrix Filter Topology
noncomputable section

/-! Section 1: Frobenius norm (`sq`), trace, and spectral helpers -/

lemma mat_sq_eq_trace_mul_transpose {m n : ℕ} (A : Mat m n) :
    OMA.S_mo_368780_c3.sq A = (A * Aᵀ).trace := by
  simp only [OMA.S_mo_368780_c3.sq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]

lemma mat_sq_eq_trace_transpose_mul {m n : ℕ} (A : Mat m n) :
    OMA.S_mo_368780_c3.sq A = (Aᵀ * A).trace := by
  rw [mat_sq_eq_trace_mul_transpose, Matrix.trace_mul_comm]

lemma mat_sq_nonneg {m n : ℕ} (A : Mat m n) : 0 ≤ OMA.S_mo_368780_c3.sq A := by
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  exact sq_nonneg _

lemma mat_sq_eq_zero_iff {m n : ℕ} (A : Mat m n) : OMA.S_mo_368780_c3.sq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have h1 : ∀ i ∈ Finset.univ, ∑ j, A i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).mp h
    have h2 : ∀ j ∈ Finset.univ, A i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp (h1 i (Finset.mem_univ i))
    have h3 := h2 j (Finset.mem_univ j)
    simpa [Matrix.zero_apply] using sq_eq_zero_iff.mp h3
  · intro h
    subst h
    simp [OMA.S_mo_368780_c3.sq]

lemma mat_sq_pos_of_ne_zero {m n : ℕ} {A : Mat m n} (hA : A ≠ 0) :
    0 < OMA.S_mo_368780_c3.sq A :=
  lt_of_le_of_ne (mat_sq_nonneg A) (Ne.symm (mt (mat_sq_eq_zero_iff A).mp hA))

lemma mat_sq_smul {m n : ℕ} (c : ℝ) (A : Mat m n) :
    OMA.S_mo_368780_c3.sq (c • A) = c ^ 2 * OMA.S_mo_368780_c3.sq A := by
  simp only [OMA.S_mo_368780_c3.sq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma mat_sq_mul_right_orth {m p r : ℕ} (A : Mat m p) (W : Mat p r) (hW : W * Wᵀ = 1) :
    OMA.S_mo_368780_c3.sq (A * W) = OMA.S_mo_368780_c3.sq A := by
  rw [mat_sq_eq_trace_mul_transpose, mat_sq_eq_trace_mul_transpose]
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A W Wᵀ, hW, Matrix.mul_one]

lemma mat_sq_weighted_diag {m p r : ℕ} (L : Mat m p) (P : Mat p p) (d : Fin p → ℝ) (W : Mat p r)
    (hP1 : P * Pᵀ = 1) (hW : W * Wᵀ = 1) :
    OMA.S_mo_368780_c3.sq (L * P * diagonal d * Pᵀ * W) =
      ∑ i, ((L * P)ᵀ * (L * P)) i i * d i ^ 2 := by
  have hPW : (Pᵀ * W) * (Pᵀ * W)ᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc W Wᵀ P, hW, Matrix.one_mul]
    exact mul_eq_one_comm.mp hP1
  calc OMA.S_mo_368780_c3.sq (L * P * diagonal d * Pᵀ * W)
      = OMA.S_mo_368780_c3.sq ((L * P * diagonal d) * (Pᵀ * W)) := by simp only [Matrix.mul_assoc]
    _ = OMA.S_mo_368780_c3.sq (L * P * diagonal d) := mat_sq_mul_right_orth _ _ hPW
    _ = ((L * P * diagonal d)ᵀ * (L * P * diagonal d)).trace := mat_sq_eq_trace_transpose_mul _
    _ = (diagonal d * ((L * P)ᵀ * (L * P)) * diagonal d).trace := by
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
        simp only [Matrix.mul_assoc]
    _ = ∑ i, ((L * P)ᵀ * (L * P)) i i * d i ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
        apply Finset.sum_congr rfl; intro i _; ring

lemma mat_sq_orth_diag {q p r : ℕ} (Q : Mat q p) (P : Mat p p) (d : Fin p → ℝ) (W : Mat p r)
    (hQ : Qᵀ * Q = 1) (hP1 : P * Pᵀ = 1) (hP2 : Pᵀ * P = 1) (hW : W * Wᵀ = 1) :
    OMA.S_mo_368780_c3.sq (Q * P * diagonal d * Pᵀ * W) = ∑ i, d i ^ 2 := by
  rw [mat_sq_weighted_diag Q P d W hP1 hW]
  have hQP : (Q * P)ᵀ * (Q * P) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q P, hQ, Matrix.one_mul, hP2]
  rw [hQP]; simp

lemma smul_diagonal_eq {p : ℕ} (c : ℝ) (d : Fin p → ℝ) :
    c • diagonal d = diagonal (fun i => c * d i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

lemma real_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

lemma exists_spectral_posDef {p : ℕ} {S : Mat p p} (hS : S.PosDef) :
    ∃ (P : Mat p p) (e : Fin p → ℝ),
      P * Pᵀ = 1 ∧ Pᵀ * P = 1 ∧ S = P * diagonal e * Pᵀ ∧ ∀ i, 0 < e i := by
  have hH : S.IsHermitian := hS.isHermitian
  let U := hH.eigenvectorUnitary
  refine ⟨(U : Mat p p), hH.eigenvalues, ?_, ?_, ?_, ?_⟩
  · have h := Unitary.coe_mul_star_self U
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · have h := Unitary.coe_star_mul_self U
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · have h := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  · exact hH.posDef_iff_eigenvalues_pos.mp hS

lemma exists_spectral_posSemidef {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) :
    ∃ (P : Mat p p) (e : Fin p → ℝ),
      P * Pᵀ = 1 ∧ Pᵀ * P = 1 ∧ S = P * diagonal e * Pᵀ ∧ ∀ i, 0 ≤ e i := by
  have hH : S.IsHermitian := hS.isHermitian
  let U := hH.eigenvectorUnitary
  refine ⟨(U : Mat p p), hH.eigenvalues, ?_, ?_, ?_, ?_⟩
  · have h := Unitary.coe_mul_star_self U
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · have h := Unitary.coe_star_mul_self U
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · have h := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  · exact hH.posSemidef_iff_eigenvalues_nonneg.mp hS

lemma dotProduct_mul_transpose_mulVec {m n : ℕ} (A : Mat m n) (v : Fin m → ℝ) :
    v ⬝ᵥ ((A * Aᵀ) *ᵥ v) = ∑ j, (Aᵀ *ᵥ v) j ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h : v ᵥ* A = Aᵀ *ᵥ v := (Matrix.mulVec_transpose A v).symm
  rw [h]
  simp only [dotProduct, pow_two]

lemma posDef_mul_transpose_of_ker {m n : ℕ} (A : Mat m n)
    (hker : ∀ v : Fin m → ℝ, Aᵀ *ᵥ v = 0 → v = 0) :
    (A * Aᵀ).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  · intro v hv
    simp only [star_trivial]
    rw [dotProduct_mul_transpose_mulVec]
    have hne : Aᵀ *ᵥ v ≠ 0 := fun h => hv (hker v h)
    have hge : 0 ≤ ∑ j, (Aᵀ *ᵥ v) j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    refine lt_of_le_of_ne hge (Ne.symm ?_)
    intro h0
    apply hne
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp h0 j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj

lemma matrix_inv_unique_right {m : ℕ} {G U U' : Mat m m}
    (hU : U * G = 1) (hU' : G * U' = 1) : U = U' := by
  calc U = U * 1 := (Matrix.mul_one U).symm
    _ = U * (G * U') := by rw [hU']
    _ = (U * G) * U' := by rw [Matrix.mul_assoc]
    _ = 1 * U' := by rw [hU]
    _ = U' := Matrix.one_mul U'

/-! Section 2: Weighted L2 Minkowski and scalar dynamics -/

lemma weighted_l2_triangle {p : ℕ} (c : Fin p → ℝ) (hc : ∀ i, 0 ≤ c i) (u w : Fin p → ℝ) :
    Real.sqrt (∑ i, c i * (u i + w i) ^ 2) ≤
      Real.sqrt (∑ i, c i * u i ^ 2) + Real.sqrt (∑ i, c i * w i ^ 2) := by
  have hu : 0 ≤ ∑ i, c i * u i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hw : 0 ≤ ∑ i, c i * w i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs : (∑ i, c i * u i * w i) ^ 2 ≤
      (∑ i, c i * u i ^ 2) * (∑ i, c i * w i ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (c i) * u i) (fun i => Real.sqrt (c i) * w i)
    have hL : ∑ i, (Real.sqrt (c i) * u i) * (Real.sqrt (c i) * w i) = ∑ i, c i * u i * w i := by
      apply Finset.sum_congr rfl; intro i _
      calc (Real.sqrt (c i) * u i) * (Real.sqrt (c i) * w i)
          = (Real.sqrt (c i) ^ 2) * u i * w i := by ring
        _ = c i * u i * w i := by rw [Real.sq_sqrt (hc i)]
    have hR1 : ∑ i, (Real.sqrt (c i) * u i) ^ 2 = ∑ i, c i * u i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; rw [mul_pow, Real.sq_sqrt (hc i)]
    have hR2 : ∑ i, (Real.sqrt (c i) * w i) ^ 2 = ∑ i, c i * w i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; rw [mul_pow, Real.sq_sqrt (hc i)]
    rwa [hL, hR1, hR2] at h1
  have hcross : ∑ i, c i * u i * w i ≤
      Real.sqrt (∑ i, c i * u i ^ 2) * Real.sqrt (∑ i, c i * w i ^ 2) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ i, c i * (u i + w i) ^ 2 =
      ∑ i, c i * u i ^ 2 + 2 * ∑ i, c i * u i * w i + ∑ i, c i * w i ^ 2 := by
    calc ∑ i, c i * (u i + w i) ^ 2
        = ∑ i, (c i * u i ^ 2 + 2 * (c i * u i * w i) + c i * w i ^ 2) := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ i, c i * u i ^ 2 + ∑ i, 2 * (c i * u i * w i) + ∑ i, c i * w i ^ 2 := by
          simp only [Finset.sum_add_distrib]
      _ = ∑ i, c i * u i ^ 2 + 2 * ∑ i, c i * u i * w i + ∑ i, c i * w i ^ 2 := by
          rw [← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hw]
  linarith

lemma weighted_l2_abs_sub {p : ℕ} (c : Fin p → ℝ) (hc : ∀ i, 0 ≤ c i) (u v : Fin p → ℝ) :
    |Real.sqrt (∑ i, c i * u i ^ 2) - Real.sqrt (∑ i, c i * v i ^ 2)| ≤
      Real.sqrt (∑ i, c i * (u i - v i) ^ 2) := by
  rw [abs_le]
  constructor
  · have h := weighted_l2_triangle c hc u (fun i => v i - u i)
    have h1 : ∀ i, u i + (v i - u i) = v i := fun i => by ring
    have h2 : ∀ i, (v i - u i) ^ 2 = (u i - v i) ^ 2 := fun i => by ring
    simp_rw [h1, h2] at h
    linarith
  · have h := weighted_l2_triangle c hc v (fun i => u i - v i)
    have h1 : ∀ i, v i + (u i - v i) = u i := fun i => by ring
    simp_rw [h1] at h
    linarith

def gFun (lam : ℝ) (x : ℝ) : ℝ := Real.log (Real.exp x + lam * Real.exp (-x))

lemma hasDerivAt_gFun (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (gFun lam) ((Real.exp (2 * x) - lam) / (Real.exp (2 * x) + lam)) x := by
  have hpos : 0 < Real.exp x + lam * Real.exp (-x) := by positivity
  have h1 : HasDerivAt (fun t => Real.exp t + lam * Real.exp (-t))
      (Real.exp x + lam * (Real.exp (-x) * (-1))) x := by
    apply HasDerivAt.add (Real.hasDerivAt_exp x)
    apply HasDerivAt.const_mul lam
    exact (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h2 := h1.log hpos.ne'
  have hderiv : (Real.exp x + lam * (Real.exp (-x) * -1)) / (Real.exp x + lam * Real.exp (-x)) =
      (Real.exp (2 * x) - lam) / (Real.exp (2 * x) + lam) := by
    have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [two_mul, Real.exp_add]
    have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    rw [h2x, hneg]
    field_simp [hexp]
    ring
  rw [← hderiv]
  exact h2

lemma abs_gDeriv_le {lam L U : ℝ} (hlam : 0 < lam) (hLU : L ≤ U) :
    let θ := max (|(Real.exp (2 * L) - lam) / (Real.exp (2 * L) + lam)|)
                 (|(Real.exp (2 * U) - lam) / (Real.exp (2 * U) + lam)|)
    θ < 1 ∧ ∀ y ∈ Set.Icc L U,
      |(Real.exp (2 * y) - lam) / (Real.exp (2 * y) + lam)| ≤ θ := by
  intro θ
  have hlt1 : ∀ z : ℝ, |(Real.exp (2 * z) - lam) / (Real.exp (2 * z) + lam)| < 1 := by
    intro z
    have hp : 0 < Real.exp (2 * z) := Real.exp_pos _
    have hden : 0 < Real.exp (2 * z) + lam := by linarith
    rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
    constructor <;> linarith
  refine ⟨max_lt (hlt1 L) (hlt1 U), ?_⟩
  intro y hy
  have hmono : ∀ a b : ℝ, a ≤ b →
      (Real.exp (2 * a) - lam) / (Real.exp (2 * a) + lam) ≤
      (Real.exp (2 * b) - lam) / (Real.exp (2 * b) + lam) := by
    intro a b hab
    have ha : 0 < Real.exp (2 * a) + lam := by positivity
    have hb : 0 < Real.exp (2 * b) + lam := by positivity
    rw [div_le_div_iff₀ ha hb]
    have he : Real.exp (2 * a) ≤ Real.exp (2 * b) := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have h1 := hmono L y hy.1
  have h2 := hmono y U hy.2
  rw [abs_le]
  constructor
  · have : -|(Real.exp (2 * L) - lam) / (Real.exp (2 * L) + lam)| ≤
        (Real.exp (2 * L) - lam) / (Real.exp (2 * L) + lam) := neg_abs_le _
    have : -θ ≤ -|(Real.exp (2 * L) - lam) / (Real.exp (2 * L) + lam)| :=
      neg_le_neg (le_max_left _ _)
    linarith
  · have : (Real.exp (2 * U) - lam) / (Real.exp (2 * U) + lam) ≤
        |(Real.exp (2 * U) - lam) / (Real.exp (2 * U) + lam)| := le_abs_self _
    have : |(Real.exp (2 * U) - lam) / (Real.exp (2 * U) + lam)| ≤ θ := le_max_right _ _
    linarith

lemma gFun_lipschitz_on {lam L U θ : ℝ} (hlam : 0 < lam)
    (hθ0 : 0 ≤ θ)
    (hbd : ∀ y ∈ Set.Icc L U, |(Real.exp (2 * y) - lam) / (Real.exp (2 * y) + lam)| ≤ θ)
    {a b : ℝ} (ha : a ∈ Set.Icc L U) (hb : b ∈ Set.Icc L U) :
    |gFun lam a - gFun lam b| ≤ θ * |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hcont : ContinuousOn (gFun lam) (Set.Icc a b) := fun y _ =>
      (hasDerivAt_gFun lam hlam y).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo a b,
        HasDerivAt (gFun lam) ((Real.exp (2 * y) - lam) / (Real.exp (2 * y) + lam)) y :=
      fun y _ => hasDerivAt_gFun lam hlam y
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (gFun lam) _ hab hcont hdiff
    have hcLU : c ∈ Set.Icc L U := ⟨le_trans ha.1 hc.1.le, le_trans hc.2.le hb.2⟩
    have hsub : gFun lam b - gFun lam a =
        ((Real.exp (2 * c) - lam) / (Real.exp (2 * c) + lam)) * (b - a) :=
      (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hslope.symm
    rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hbd c hcLU) (abs_nonneg _)
  · simp
  · have hcont : ContinuousOn (gFun lam) (Set.Icc b a) := fun y _ =>
      (hasDerivAt_gFun lam hlam y).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo b a,
        HasDerivAt (gFun lam) ((Real.exp (2 * y) - lam) / (Real.exp (2 * y) + lam)) y :=
      fun y _ => hasDerivAt_gFun lam hlam y
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (gFun lam) _ hba hcont hdiff
    have hcLU : c ∈ Set.Icc L U := ⟨le_trans hb.1 hc.1.le, le_trans hc.2.le ha.2⟩
    have hsub : gFun lam a - gFun lam b =
        ((Real.exp (2 * c) - lam) / (Real.exp (2 * c) + lam)) * (a - b) :=
      (div_eq_iff (sub_ne_zero.mpr hba.ne')).mp hslope.symm
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd c hcLU) (abs_nonneg _)

lemma gFun_nonexpansive {lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    |gFun lam a - gFun lam b| ≤ |a - b| := by
  have hlt1 : ∀ y : ℝ, |(Real.exp (2 * y) - lam) / (Real.exp (2 * y) + lam)| ≤ 1 := by
    intro y
    have hp : 0 < Real.exp (2 * y) := Real.exp_pos _
    have hden : 0 < Real.exp (2 * y) + lam := by linarith
    rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
    constructor <;> linarith
  have h := gFun_lipschitz_on (L := min a b) (U := max a b) (θ := 1) hlam zero_le_one
    (fun y _ => hlt1 y) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simpa using h

/-- Scalar convergence theorem for the positive weights `c` and iterates `σ`. -/
lemma scalar_dynamics_convergence {p : ℕ} (hp : 0 < p) {lam rho : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho)
    (c : Fin p → ℝ) (hc : ∀ i, 0 < c i)
    (σ : ℕ → Fin p → ℝ) (d : ℕ → ℝ)
    (hσ0_pos : ∀ i, 0 < σ 0 i)
    (hσ0_le : ∑ i, c i * (σ 0 i) ^ 2 ≤ rho)
    (hstep : ∀ k,
      1 ≤ d k ∧
      (∀ i, σ (k + 1) i = (σ k i + lam / σ k i) / d k) ∧
      ∑ i, c i * (σ (k + 1) i) ^ 2 ≤ rho ∧
      (d k = 1 ∨ ∑ i, c i * (σ (k + 1) i) ^ 2 = rho)) :
    let t := ∑ i, c i
    let u_star := Real.sqrt (rho / t)
    (∀ k i, 0 < σ k i) ∧
    (∃ k₀, ∀ k ≥ k₀, ∑ i, c i * (σ k i) ^ 2 = rho) ∧
    (∀ i, Tendsto (fun k => σ k i) atTop (nhds u_star)) ∧
    (∃ (C₀ θ : ℝ), 0 < C₀ ∧ 0 < θ ∧ θ < 1 ∧
      ∀ k, ∑ i, c i * (σ k i - u_star) ^ 2 ≤ C₀ * θ ^ k) := by
  intro t u_star
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have ht : 0 < t := Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
  have hu_pos : 0 < u_star := Real.sqrt_pos.mpr (div_pos hrho ht)
  have hu_sq : u_star ^ 2 = rho / t := Real.sq_sqrt (div_pos hrho ht).le
  have hsum_u : ∑ i, c i * u_star ^ 2 = rho := by
    rw [← Finset.sum_mul, hu_sq, mul_div_cancel₀ _ ht.ne']
  have hσ_pos : ∀ k i, 0 < σ k i := by
    intro k
    induction k with
    | zero => exact hσ0_pos
    | succ k ih =>
      intro i
      obtain ⟨hd1, hrec, _, _⟩ := hstep k
      rw [hrec i]
      have hnum : 0 < σ k i + lam / σ k i := add_pos (ih i) (div_pos hlam (ih i))
      exact div_pos hnum (lt_of_lt_of_le zero_lt_one hd1)
  have hSraw_ge : ∀ k,
      ∑ i, c i * (σ k i) ^ 2 + 2 * lam * t ≤ ∑ i, c i * (σ k i + lam / σ k i) ^ 2 := by
    intro k
    have hterm : ∀ i, c i * (σ k i) ^ 2 + 2 * lam * c i ≤ c i * (σ k i + lam / σ k i) ^ 2 := by
      intro i
      have hpos := hσ_pos k i
      have hdiff : (σ k i + lam / σ k i) ^ 2 - ((σ k i) ^ 2 + 2 * lam) = (lam / σ k i) ^ 2 := by
        field_simp [hpos.ne']
        ring
      have hge : (σ k i) ^ 2 + 2 * lam ≤ (σ k i + lam / σ k i) ^ 2 := by
        nlinarith [sq_nonneg (lam / σ k i)]
      nlinarith [hc i]
    calc ∑ i, c i * (σ k i) ^ 2 + 2 * lam * t
        = ∑ i, (c i * (σ k i) ^ 2 + 2 * lam * c i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ∑ i, c i * (σ k i + lam / σ k i) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
  have h_stay : ∀ k, ∑ i, c i * (σ k i) ^ 2 = rho → ∑ i, c i * (σ (k + 1) i) ^ 2 = rho := by
    intro k hk
    obtain ⟨hd1, hrec, hle, hdisj⟩ := hstep k
    rcases hdisj with hd | heq
    · exfalso
      have h1 : ∑ i, c i * (σ (k + 1) i) ^ 2 = ∑ i, c i * (σ k i + lam / σ k i) ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; rw [hrec i, hd, div_one]
      have h2 := hSraw_ge k
      nlinarith [mul_pos hlam ht]
    · exact heq
  have h_hit : ∃ k₀, ∀ k ≥ k₀, ∑ i, c i * (σ k i) ^ 2 = rho := by
    by_contra hno
    push Not at hno
    have hnever : ∀ k : ℕ, ∑ i, c i * (σ k i) ^ 2 ≠ rho := by
      intro k hk
      have hstay_all : ∀ m : ℕ, ∑ i, c i * (σ (k + m) i) ^ 2 = rho := by
        intro m
        induction m with
        | zero => simpa using hk
        | succ m ih => exact h_stay (k + m) ih
      obtain ⟨n, hn, hne⟩ := hno k
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact hne (hstay_all m)
    have hgrow : ∀ k : ℕ, ∑ i, c i * (σ 0 i) ^ 2 + (k : ℝ) * (2 * lam * t) ≤
        ∑ i, c i * (σ k i) ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨_, hrec, _, hdisj⟩ := hstep k
        have hd : d k = 1 := hdisj.resolve_right (hnever (k + 1))
        have heq : ∑ i, c i * (σ (k + 1) i) ^ 2 = ∑ i, c i * (σ k i + lam / σ k i) ^ 2 := by
          apply Finset.sum_congr rfl; intro i _; rw [hrec i, hd, div_one]
        rw [heq, Nat.cast_succ]
        linarith [hSraw_ge k]
    obtain ⟨K, hK⟩ := exists_nat_gt (rho / (2 * lam * t))
    have h1 := hgrow K
    have h2 : ∑ i, c i * (σ K i) ^ 2 ≤ rho := by
      cases K with
      | zero => exact hσ0_le
      | succ K' => exact (hstep K').2.2.1
    have h0 : 0 ≤ ∑ i, c i * (σ 0 i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)
    have hpos2 : 0 < 2 * lam * t := by positivity
    have hK' : rho < (K : ℝ) * (2 * lam * t) := (div_lt_iff₀ hpos2).mp hK
    linarith
  obtain ⟨k₀, hk₀⟩ := h_hit
  let x : ℕ → Fin p → ℝ := fun k i => Real.log (σ k i)
  let x_star : ℝ := Real.log u_star
  have hx_diff : ∀ k i j, x (k + 1) i - x (k + 1) j = gFun lam (x k i) - gFun lam (x k j) := by
    intro k i j
    obtain ⟨hd1, hrec, _, _⟩ := hstep k
    have hdpos : 0 < d k := lt_of_lt_of_le zero_lt_one hd1
    have hraw : ∀ l, σ k l + lam / σ k l = Real.exp (x k l) + lam * Real.exp (-(x k l)) := by
      intro l
      have hpos := hσ_pos k l
      rw [Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, div_eq_mul_inv]
    have hlog : ∀ l, x (k + 1) l = gFun lam (x k l) - Real.log (d k) := by
      intro l
      simp only [x, gFun]
      rw [hrec l, Real.log_div (add_pos (hσ_pos k l) (div_pos hlam (hσ_pos k l))).ne' hdpos.ne', hraw l]
    rw [hlog i, hlog j]; ring
  let Δ : ℕ → ℝ := fun k =>
    Finset.sup' Finset.univ Finset.univ_nonempty (x k) -
    Finset.inf' Finset.univ Finset.univ_nonempty (x k)
  have hΔ_nonneg : ∀ k, 0 ≤ Δ k := by
    intro k
    have h0 : Finset.inf' Finset.univ Finset.univ_nonempty (x k) ≤
        Finset.sup' Finset.univ Finset.univ_nonempty (x k) :=
      le_trans (Finset.inf'_le (x k) (Finset.mem_univ ⟨0, hp⟩))
               (Finset.le_sup' (x k) (Finset.mem_univ ⟨0, hp⟩))
    dsimp [Δ]; linarith
  have hx_sub_le_Δ : ∀ k i j, |x k i - x k j| ≤ Δ k := by
    intro k i j
    have hi1 := Finset.inf'_le (x k) (Finset.mem_univ i)
    have hi2 := Finset.le_sup' (x k) (Finset.mem_univ i)
    have hj1 := Finset.inf'_le (x k) (Finset.mem_univ j)
    have hj2 := Finset.le_sup' (x k) (Finset.mem_univ j)
    dsimp [Δ]; rw [abs_le]; constructor <;> linarith
  have hΔ_step_le : ∀ k, Δ (k + 1) ≤ Δ k := by
    intro k
    obtain ⟨i_max, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (x (k + 1))
    obtain ⟨i_min, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (x (k + 1))
    calc Δ (k + 1) = x (k + 1) i_max - x (k + 1) i_min := by dsimp [Δ]; rw [himax, himin]
      _ ≤ |x (k + 1) i_max - x (k + 1) i_min| := le_abs_self _
      _ = |gFun lam (x k i_max) - gFun lam (x k i_min)| := by rw [hx_diff]
      _ ≤ |x k i_max - x k i_min| := gFun_nonexpansive hlam _ _
      _ ≤ Δ k := hx_sub_le_Δ k i_max i_min
  have hΔ_antitone : ∀ k ≥ k₀, Δ k ≤ Δ k₀ := by
    have hstep_m : ∀ m : ℕ, Δ (k₀ + m) ≤ Δ k₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => exact le_trans (hΔ_step_le (k₀ + m)) ih
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hstep_m m
  have hx_dist_le_Δ : ∀ k ≥ k₀, ∀ i, |x k i - x_star| ≤ Δ k := by
    intro k hk i
    have hsum := hk₀ k hk
    have hmin_le : Finset.inf' Finset.univ Finset.univ_nonempty (x k) ≤ x_star := by
      by_contra hgt
      push Not at hgt
      have hlt : ∑ j, c j * u_star ^ 2 < ∑ j, c j * (σ k j) ^ 2 := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro j _
        have hj : x_star < x k j := lt_of_lt_of_le hgt (Finset.inf'_le (x k) (Finset.mem_univ j))
        have hσj : u_star < σ k j := by
          have := Real.exp_lt_exp.mpr hj
          rwa [Real.exp_log hu_pos, Real.exp_log (hσ_pos k j)] at this
        have hsq : u_star ^ 2 < (σ k j) ^ 2 := by nlinarith
        exact mul_lt_mul_of_pos_left hsq (hc j)
      linarith [hsum_u]
    have hle_max : x_star ≤ Finset.sup' Finset.univ Finset.univ_nonempty (x k) := by
      by_contra hlt
      push Not at hlt
      have hgt : ∑ j, c j * (σ k j) ^ 2 < ∑ j, c j * u_star ^ 2 := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro j _
        have hj : x k j < x_star := lt_of_le_of_lt (Finset.le_sup' (x k) (Finset.mem_univ j)) hlt
        have hσj : σ k j < u_star := by
          have := Real.exp_lt_exp.mpr hj
          rwa [Real.exp_log (hσ_pos k j), Real.exp_log hu_pos] at this
        have hsq : (σ k j) ^ 2 < u_star ^ 2 := by nlinarith [hσ_pos k j]
        exact mul_lt_mul_of_pos_left hsq (hc j)
      linarith [hsum_u]
    have hi1 := Finset.inf'_le (x k) (Finset.mem_univ i)
    have hi2 := Finset.le_sup' (x k) (Finset.mem_univ i)
    dsimp [Δ]; rw [abs_le]; constructor <;> linarith
  let L := x_star - Δ k₀
  let U := x_star + Δ k₀
  have hLU : L ≤ U := by dsimp [L, U]; linarith [hΔ_nonneg k₀]
  obtain ⟨hθ_lt1, hθ_bd⟩ := abs_gDeriv_le hlam hLU
  set θ := max (|(Real.exp (2 * L) - lam) / (Real.exp (2 * L) + lam)|)
               (|(Real.exp (2 * U) - lam) / (Real.exp (2 * U) + lam)|)
  have hθ_nonneg : 0 ≤ θ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hΔ_contract : ∀ k ≥ k₀, Δ (k + 1) ≤ θ * Δ k := by
    intro k hk
    obtain ⟨i_max, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (x (k + 1))
    obtain ⟨i_min, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (x (k + 1))
    have hmem : ∀ l, x k l ∈ Set.Icc L U := by
      intro l
      have hdist := le_trans (hx_dist_le_Δ k hk l) (hΔ_antitone k hk)
      rw [abs_le] at hdist
      exact ⟨by dsimp [L]; linarith, by dsimp [U]; linarith⟩
    calc Δ (k + 1) = x (k + 1) i_max - x (k + 1) i_min := by dsimp [Δ]; rw [himax, himin]
      _ ≤ |x (k + 1) i_max - x (k + 1) i_min| := le_abs_self _
      _ = |gFun lam (x k i_max) - gFun lam (x k i_min)| := by rw [hx_diff]
      _ ≤ θ * |x k i_max - x k i_min| := gFun_lipschitz_on hlam hθ_nonneg hθ_bd (hmem i_max) (hmem i_min)
      _ ≤ θ * Δ k := mul_le_mul_of_nonneg_left (hx_sub_le_Δ k i_max i_min) hθ_nonneg
  have hΔ_geom : ∀ m, Δ (k₀ + m) ≤ θ ^ m * Δ k₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc Δ (k₀ + (m + 1)) = Δ ((k₀ + m) + 1) := by ring_nf
        _ ≤ θ * Δ (k₀ + m) := hΔ_contract (k₀ + m) (Nat.le_add_right k₀ m)
        _ ≤ θ * (θ ^ m * Δ k₀) := mul_le_mul_of_nonneg_left ih hθ_nonneg
        _ = θ ^ (m + 1) * Δ k₀ := by rw [pow_succ']; ring
  have hexp_lip : ∀ k ≥ k₀, ∀ i, |σ k i - u_star| ≤ Real.exp U * Δ k := by
    intro k hk i
    have hdist := hx_dist_le_Δ k hk i
    have hmem : x k i ∈ Set.Icc L U := by
      have h1 := le_trans hdist (hΔ_antitone k hk)
      rw [abs_le] at h1
      exact ⟨by dsimp [L]; linarith, by dsimp [U]; linarith⟩
    have hxU : x_star ≤ U := by dsimp [U]; linarith [hΔ_nonneg k₀]
    have hlip : |Real.exp (x k i) - Real.exp x_star| ≤ Real.exp U * |x k i - x_star| := by
      rcases lt_trichotomy (x k i) x_star with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
          Real.continuous_exp.continuousOn (fun y _ => Real.hasDerivAt_exp y)
        have hsub : Real.exp x_star - Real.exp (x k i) = Real.exp ξ * (x_star - x k i) := by
          have hne : x_star - x k i ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp [hne] at hslope; linarith
        rw [abs_sub_comm, hsub, abs_mul, abs_of_pos (Real.exp_pos ξ), abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans hξ.2.le hxU)) (abs_nonneg _)
      · simp [heq]
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hgt
          Real.continuous_exp.continuousOn (fun y _ => Real.hasDerivAt_exp y)
        have hsub : Real.exp (x k i) - Real.exp x_star = Real.exp ξ * (x k i - x_star) := by
          have hne : x k i - x_star ≠ 0 := sub_ne_zero.mpr hgt.ne'
          field_simp [hne] at hslope; linarith
        rw [hsub, abs_mul, abs_of_pos (Real.exp_pos ξ)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans hξ.2.le hmem.2)) (abs_nonneg _)
    rw [Real.exp_log (hσ_pos k i), Real.exp_log hu_pos] at hlip
    exact le_trans hlip (mul_le_mul_of_nonneg_left hdist (Real.exp_pos U).le)
  let θ₁ := max θ (1 / 2)
  have hθ₁_pos : 0 < θ₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθ₁_lt1 : θ₁ < 1 := max_lt hθ_lt1 (by norm_num)
  have hθ_le_θ₁ : θ ≤ θ₁ := le_max_left _ _
  have hgeom_tail : ∀ k ≥ k₀,
      ∑ i, c i * (σ k i - u_star) ^ 2 ≤
        (t * (Real.exp U * Δ k₀) ^ 2 / θ₁ ^ k₀) * θ₁ ^ k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hΔm : Δ (k₀ + m) ≤ θ₁ ^ m * Δ k₀ :=
      le_trans (hΔ_geom m) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ_nonneg hθ_le_θ₁ m) (hΔ_nonneg k₀))
    have hterm : ∀ i, c i * (σ (k₀ + m) i - u_star) ^ 2 ≤
        c i * (Real.exp U * Δ k₀) ^ 2 * θ₁ ^ m := by
      intro i
      have h1 := le_trans (hexp_lip (k₀ + m) hk i) (mul_le_mul_of_nonneg_left hΔm (Real.exp_pos U).le)
      have hsq : (σ (k₀ + m) i - u_star) ^ 2 ≤ (Real.exp U * Δ k₀) ^ 2 * (θ₁ ^ m) ^ 2 := by
        have h1' : |σ (k₀ + m) i - u_star| ≤ Real.exp U * Δ k₀ * θ₁ ^ m := by
          linarith [show Real.exp U * (θ₁ ^ m * Δ k₀) = Real.exp U * Δ k₀ * θ₁ ^ m by ring]
        calc (σ (k₀ + m) i - u_star) ^ 2 = |σ (k₀ + m) i - u_star| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.exp U * Δ k₀ * θ₁ ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1' 2
          _ = (Real.exp U * Δ k₀) ^ 2 * (θ₁ ^ m) ^ 2 := by ring
      have hpow : (θ₁ ^ m) ^ 2 ≤ θ₁ ^ m := by
        have hle1 : θ₁ ^ m ≤ 1 := pow_le_one₀ hθ₁_pos.le hθ₁_lt1.le
        nlinarith [pow_nonneg hθ₁_pos.le m]
      have hsq2 : (σ (k₀ + m) i - u_star) ^ 2 ≤ (Real.exp U * Δ k₀) ^ 2 * θ₁ ^ m :=
        le_trans hsq (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))
      nlinarith [hc i]
    calc ∑ i, c i * (σ (k₀ + m) i - u_star) ^ 2
        ≤ ∑ i, c i * (Real.exp U * Δ k₀) ^ 2 * θ₁ ^ m := Finset.sum_le_sum fun i _ => hterm i
      _ = t * (Real.exp U * Δ k₀) ^ 2 * θ₁ ^ m := by
          dsimp [t]; rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = (t * (Real.exp U * Δ k₀) ^ 2 / θ₁ ^ k₀) * θ₁ ^ (k₀ + m) := by
          rw [pow_add]
          have hne : θ₁ ^ k₀ ≠ 0 := (pow_pos hθ₁_pos k₀).ne'
          field_simp [hne]
  let C_tail := max 1 (t * (Real.exp U * Δ k₀) ^ 2 / θ₁ ^ k₀)
  have hgeom_all : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k, ∑ i, c i * (σ k i - u_star) ^ 2 ≤ C₀ * θ₁ ^ k := by
    by_cases hk0 : k₀ = 0
    · refine ⟨C_tail, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
      intro k
      exact le_trans (hgeom_tail k (by omega))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ₁_pos.le k))
    · have hne_range : (Finset.range k₀).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)⟩
      let M_init := (Finset.range k₀).sup' hne_range
        (fun k => (∑ i, c i * (σ k i - u_star) ^ 2) / θ₁ ^ k)
      refine ⟨max C_tail M_init, lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_left _ _), ?_⟩
      intro k
      by_cases hlt : k < k₀
      · have hle : (∑ i, c i * (σ k i - u_star) ^ 2) / θ₁ ^ k ≤ M_init :=
          Finset.le_sup' (f := fun k => (∑ i, c i * (σ k i - u_star) ^ 2) / θ₁ ^ k) (Finset.mem_range.mpr hlt)
        have h1 : ∑ i, c i * (σ k i - u_star) ^ 2 ≤ M_init * θ₁ ^ k :=
          (div_le_iff₀ (pow_pos hθ₁_pos k)).mp hle
        exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ₁_pos.le k))
      · have hkge : k ≥ k₀ := Nat.le_of_not_lt hlt
        exact le_trans (hgeom_tail k hkge)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (pow_nonneg hθ₁_pos.le k))
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hgeom_all
  have hconv : ∀ i, Tendsto (fun k => σ k i) atTop (nhds u_star) := by
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun k => C₀ * θ₁ ^ k) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₁_pos.le hθ₁_lt1).const_mul C₀
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (c i * ε ^ 2) (mul_pos (hc i) (pow_pos hε 2))
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₀_pos.le (pow_nonneg hθ₁_pos.le k))] at h1
    have h2 : c i * (σ k i - u_star) ^ 2 ≤ ∑ j, c j * (σ k j - u_star) ^ 2 :=
      Finset.single_le_sum (f := fun j => c j * (σ k j - u_star) ^ 2)
        (fun j _ => mul_nonneg (hc j).le (sq_nonneg _)) (Finset.mem_univ i)
    have h3 : c i * (σ k i - u_star) ^ 2 < c i * ε ^ 2 := lt_of_le_of_lt (le_trans h2 (hC₀ k)) h1
    have h4 : (σ k i - u_star) ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left h3 (hc i).le
    rw [Real.dist_eq]
    nlinarith [sq_abs (σ k i - u_star), abs_nonneg (σ k i - u_star)]
  exact ⟨hσ_pos, ⟨k₀, hk₀⟩, hconv, ⟨C₀, θ₁, hC₀_pos, hθ₁_pos, hθ₁_lt1, hC₀⟩⟩

/-- Key quadratic error estimate for the one-step scalar recurrence on the sphere. -/
lemma scalar_one_step_quad_err {p : ℕ} (hp : 0 < p) {lam rho : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho)
    (c : Fin p → ℝ) (hc : ∀ i, 0 < c i)
    (σ : ℕ → Fin p → ℝ) (d : ℕ → ℝ)
    (hσ_pos : ∀ k i, 0 < σ k i)
    (hstep : ∀ k,
      1 ≤ d k ∧
      (∀ i, σ (k + 1) i = (σ k i + lam / σ k i) / d k) ∧
      ∑ i, c i * (σ (k + 1) i) ^ 2 ≤ rho ∧
      (d k = 1 ∨ ∑ i, c i * (σ (k + 1) i) ^ 2 = rho))
    (k₀ : ℕ) (hk₀ : ∀ k ≥ k₀, ∑ i, c i * (σ k i) ^ 2 = rho)
    (hconv : ∀ i, Tendsto (fun k => σ k i) atTop (nhds (Real.sqrt (rho / ∑ j, c j)))) :
    let t := ∑ i, c i
    let u_star := Real.sqrt (rho / t)
    let α := (u_star ^ 2 - lam) / (u_star ^ 2 + lam)
    ∃ (K : ℕ) (M : ℝ), 0 < M ∧ ∀ k ≥ K,
      (∀ i, u_star / 2 ≤ σ k i ∧ σ k i ≤ 2 * u_star) ∧
      (∀ i, |(σ (k + 1) i - u_star) - α * (σ k i - u_star)| ≤
        M * ∑ j, c j * (σ k j - u_star) ^ 2) := by
  intro t u_star α
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have ht : 0 < t := Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
  have hu_pos : 0 < u_star := Real.sqrt_pos.mpr (div_pos hrho ht)
  have hu_sq : u_star ^ 2 = rho / t := Real.sq_sqrt (div_pos hrho ht).le
  have hsum_u : ∑ i, c i * u_star ^ 2 = rho := by
    rw [← Finset.sum_mul, hu_sq, mul_div_cancel₀ _ ht.ne']
  let c_min := Finset.inf' Finset.univ Finset.univ_nonempty c
  have hc_min_pos : 0 < c_min := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
    dsimp [c_min]; rw [hi₀]; exact hc i₀
  have hc_min_le : ∀ i, c_min ≤ c i := fun i => Finset.inf'_le c (Finset.mem_univ i)
  have hα_abs : |α| < 1 := by
    have hden : 0 < u_star ^ 2 + lam := by positivity
    rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
    constructor <;> linarith [pow_pos hu_pos 2]
  have hev : ∀ i, ∀ᶠ k in atTop, |σ k i - u_star| < u_star / 2 := by
    intro i
    have := (Metric.tendsto_atTop.mp (hconv i)) (u_star / 2) (by linarith)
    filter_upwards [Filter.eventually_atTop.mpr this] with k hk
    rwa [Real.dist_eq] at hk
  have hev_all : ∀ᶠ k in atTop, ∀ i, |σ k i - u_star| < u_star / 2 :=
    Filter.eventually_all.mpr hev
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hev_all
  let d_star := (u_star ^ 2 + lam) / u_star ^ 2
  have hd_star_pos : 0 < d_star := by positivity
  let C_r : ℝ := 2 / u_star
  let C_γ : ℝ := (1 + 2 * u_star * C_r + 2 * (1 + C_r * (u_star / 2)) ^ 2) / rho
  have hCγ_pos : 0 < C_γ := by positivity
  have hsum_tend : Tendsto (fun k => ∑ j, c j * (σ k j - u_star) ^ 2) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ j : Fin p, c j * (u_star - u_star) ^ 2 := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun j _ =>
      ((hconv j).sub_const u_star).pow 2 |>.const_mul (c j)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hsum_tend) (1 / (2 * C_γ)) (by positivity)
  let K := max (max K₁ k₀) K₂
  let M := 2 * (C_γ * (3 * u_star / 2) + C_r / c_min)
  refine ⟨K, M, by positivity, ?_⟩
  intro k hk
  have hk1 : k ≥ K₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk0 : k ≥ k₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk2 : k ≥ K₂ := le_trans (le_max_right _ _) hk
  have hball : ∀ i, |σ k i - u_star| < u_star / 2 := hK₁ k hk1
  have hrange : ∀ i, u_star / 2 ≤ σ k i ∧ σ k i ≤ 2 * u_star := by
    intro i; have := abs_lt.mp (hball i); constructor <;> linarith
  refine ⟨hrange, ?_⟩
  let v : Fin p → ℝ := fun i => σ k i - u_star
  let Vsq : ℝ := ∑ j, c j * v j ^ 2
  have hVsq_nonneg : 0 ≤ Vsq := Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (sq_nonneg _)
  have hVsq_small : C_γ * Vsq ≤ 1 / 2 := by
    have h := hK₂ k hk2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hVsq_nonneg] at h
    have := (lt_div_iff₀ (by positivity : 0 < 2 * C_γ)).mp h
    linarith
  have horth : 2 * u_star * ∑ j, c j * v j = -Vsq := by
    have hs1 : ∑ j, c j * (u_star + v j) ^ 2 = rho := by
      have : ∀ j, u_star + v j = σ k j := fun j => by dsimp [v]; ring
      simp_rw [this]; exact hk₀ k hk0
    have hexp : ∑ j, c j * (u_star + v j) ^ 2 =
        ∑ j, c j * u_star ^ 2 + 2 * u_star * ∑ j, c j * v j + Vsq := by
      calc ∑ j, c j * (u_star + v j) ^ 2
          = ∑ j, (c j * u_star ^ 2 + 2 * u_star * (c j * v j) + c j * v j ^ 2) := by
            apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ j, c j * u_star ^ 2 + ∑ j, 2 * u_star * (c j * v j) + Vsq := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = ∑ j, c j * u_star ^ 2 + 2 * u_star * ∑ j, c j * v j + Vsq := by
            rw [← Finset.mul_sum]
    linarith [hsum_u]
  let z : Fin p → ℝ := fun i => (σ k i + lam / σ k i) / d_star
  let r : Fin p → ℝ := fun i => (lam / (u_star ^ 2 + lam)) * (v i ^ 2 / σ k i)
  have hz_eq : ∀ i, z i = u_star + α * v i + r i := by
    intro i
    have hsi : σ k i ≠ 0 := (hσ_pos k i).ne'
    have hden : u_star ^ 2 + lam ≠ 0 := by positivity
    dsimp [z, α, r, d_star, v]
    field_simp [hsi, hden, hu_pos.ne']
    ring
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i => by
    dsimp [r]; positivity [hσ_pos k i]
  have hr_le : ∀ i, r i ≤ C_r * v i ^ 2 := by
    intro i
    have hfrac : lam / (u_star ^ 2 + lam) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [sq_nonneg u_star])
    have hinv : 1 / σ k i ≤ C_r := by
      dsimp [C_r]
      rw [div_le_div_iff₀ (hσ_pos k i) hu_pos]
      linarith [(hrange i).1]
    have h1 : v i ^ 2 / σ k i ≤ C_r * v i ^ 2 := by
      rw [div_eq_mul_one_div, mul_comm C_r]
      exact mul_le_mul_of_nonneg_left hinv (sq_nonneg (v i))
    dsimp [r]
    calc (lam / (u_star ^ 2 + lam)) * (v i ^ 2 / σ k i)
        ≤ 1 * (v i ^ 2 / σ k i) := mul_le_mul_of_nonneg_right hfrac (div_nonneg (sq_nonneg _) (hσ_pos k i).le)
      _ = v i ^ 2 / σ k i := one_mul _
      _ ≤ C_r * v i ^ 2 := h1
  let γ : ℝ := d k / d_star
  obtain ⟨hd1, hrec, _, _⟩ := hstep k
  have hγ_pos : 0 < γ := div_pos (lt_of_lt_of_le zero_lt_one hd1) hd_star_pos
  have hσ_next : ∀ i, σ (k + 1) i = z i / γ := by
    intro i
    rw [hrec i]; dsimp [z, γ]
    field_simp [hd_star_pos.ne', (lt_of_lt_of_le zero_lt_one hd1).ne']
  have hγ_sq : γ ^ 2 * rho = ∑ i, c i * z i ^ 2 := by
    have hs := hk₀ (k + 1) (Nat.le_succ_of_le hk0)
    have h1 : ∑ i, c i * (z i / γ) ^ 2 = (∑ i, c i * z i ^ 2) / γ ^ 2 := by
      simp_rw [div_pow, ← mul_div_assoc, ← Finset.sum_div]
    have h2 : ∑ i, c i * (σ (k + 1) i) ^ 2 = (∑ i, c i * z i ^ 2) / γ ^ 2 := by
      simp_rw [hσ_next]; exact h1
    rw [h2] at hs
    have hne : γ ^ 2 ≠ 0 := (pow_pos hγ_pos 2).ne'
    field_simp [hne] at hs
    linarith
  have hγ_sq_err : |γ ^ 2 - 1| ≤ C_γ * Vsq := by
    have hdiff : (γ ^ 2 - 1) * rho =
        -α * Vsq + 2 * u_star * ∑ i, c i * r i + ∑ i, c i * (α * v i + r i) ^ 2 := by
      have hexp : ∑ i, c i * z i ^ 2 =
          ∑ i, c i * u_star ^ 2 + 2 * u_star * α * ∑ i, c i * v i +
          2 * u_star * ∑ i, c i * r i + ∑ i, c i * (α * v i + r i) ^ 2 := by
        calc ∑ i, c i * z i ^ 2
            = ∑ i, (c i * u_star ^ 2 + 2 * u_star * α * (c i * v i) +
                2 * u_star * (c i * r i) + c i * (α * v i + r i) ^ 2) := by
              apply Finset.sum_congr rfl; intro i _; rw [hz_eq i]; ring
          _ = ∑ i, c i * u_star ^ 2 + ∑ i, 2 * u_star * α * (c i * v i) +
              ∑ i, 2 * u_star * (c i * r i) + ∑ i, c i * (α * v i + r i) ^ 2 := by
              simp only [Finset.sum_add_distrib]
          _ = ∑ i, c i * u_star ^ 2 + 2 * u_star * α * ∑ i, c i * v i +
              2 * u_star * ∑ i, c i * r i + ∑ i, c i * (α * v i + r i) ^ 2 := by
              simp only [← Finset.mul_sum]
      have hterm1 : 2 * u_star * α * ∑ i, c i * v i = -α * Vsq := by
        calc 2 * u_star * α * ∑ i, c i * v i
            = α * (2 * u_star * ∑ i, c i * v i) := by ring
          _ = α * (-Vsq) := by rw [horth]
          _ = -α * Vsq := by ring
      linarith [hγ_sq, hsum_u]
    have hsum_r : ∑ i, c i * r i ≤ C_r * Vsq := by
      calc ∑ i, c i * r i ≤ ∑ i, c i * (C_r * v i ^ 2) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr_le i) (hc i).le
        _ = C_r * Vsq := by
            dsimp [Vsq]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    have hsum_sq : ∑ i, c i * (α * v i + r i) ^ 2 ≤ (1 + C_r * (u_star / 2)) ^ 2 * Vsq := by
      have hterm : ∀ i, c i * (α * v i + r i) ^ 2 ≤ c i * ((1 + C_r * (u_star / 2)) ^ 2 * v i ^ 2) := by
        intro i
        have hvi : |v i| ≤ u_star / 2 := (hball i).le
        have habs : |α * v i + r i| ≤ (1 + C_r * (u_star / 2)) * |v i| := by
          calc |α * v i + r i| ≤ |α * v i| + |r i| := abs_add_le _ _
            _ = |α| * |v i| + r i := by rw [abs_mul, abs_of_nonneg (hr_nonneg i)]
            _ ≤ 1 * |v i| + C_r * v i ^ 2 := by
                have h1 : |α| * |v i| ≤ 1 * |v i| := mul_le_mul_of_nonneg_right hα_abs.le (abs_nonneg _)
                linarith [hr_le i]
            _ = |v i| + C_r * |v i| * |v i| := by rw [one_mul, ← sq_abs (v i), pow_two]; ring
            _ ≤ |v i| + C_r * (u_star / 2) * |v i| := by
                have hCr : 0 ≤ C_r := by positivity
                have : C_r * |v i| * |v i| ≤ C_r * (u_star / 2) * |v i| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvi hCr) (abs_nonneg _)
                linarith
            _ = (1 + C_r * (u_star / 2)) * |v i| := by ring
        have hsq : (α * v i + r i) ^ 2 ≤ (1 + C_r * (u_star / 2)) ^ 2 * v i ^ 2 := by
          calc (α * v i + r i) ^ 2 = |α * v i + r i| ^ 2 := (sq_abs _).symm
            _ ≤ ((1 + C_r * (u_star / 2)) * |v i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = (1 + C_r * (u_star / 2)) ^ 2 * v i ^ 2 := by rw [mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left hsq (hc i).le
      calc ∑ i, c i * (α * v i + r i) ^ 2
          ≤ ∑ i, c i * ((1 + C_r * (u_star / 2)) ^ 2 * v i ^ 2) := Finset.sum_le_sum fun i _ => hterm i
        _ = (1 + C_r * (u_star / 2)) ^ 2 * Vsq := by
            dsimp [Vsq]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    have hsum_r_nonneg : 0 ≤ ∑ i, c i * r i := Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (hr_nonneg i)
    have hsum_sq_nonneg : 0 ≤ ∑ i, c i * (α * v i + r i) ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)
    have h2ur_nonneg : 0 ≤ 2 * u_star * ∑ i, c i * r i := by positivity
    have htot : |(γ ^ 2 - 1) * rho| ≤ (1 + 2 * u_star * C_r + 2 * (1 + C_r * (u_star / 2)) ^ 2) * Vsq := by
      rw [hdiff]
      have h1 : |-α * Vsq| ≤ 1 * Vsq := by
        rw [abs_mul, abs_neg, abs_of_nonneg hVsq_nonneg]
        exact mul_le_mul_of_nonneg_right hα_abs.le hVsq_nonneg
      have h2 := abs_add_le (-α * Vsq + 2 * u_star * ∑ i, c i * r i) (∑ i, c i * (α * v i + r i) ^ 2)
      have h3 := abs_add_le (-α * Vsq) (2 * u_star * ∑ i, c i * r i)
      rw [abs_of_nonneg hsum_sq_nonneg] at h2
      rw [abs_of_nonneg h2ur_nonneg] at h3
      have h4 : 2 * u_star * ∑ i, c i * r i ≤ 2 * u_star * (C_r * Vsq) :=
        mul_le_mul_of_nonneg_left hsum_r (by positivity)
      have h5 : (1 + C_r * (u_star / 2)) ^ 2 * Vsq ≤ 2 * (1 + C_r * (u_star / 2)) ^ 2 * Vsq := by
        have hnn : 0 ≤ (1 + C_r * (u_star / 2)) ^ 2 * Vsq := mul_nonneg (sq_nonneg _) hVsq_nonneg
        linarith
      linarith
    rw [abs_mul, abs_of_pos hrho] at htot
    dsimp [C_γ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hrho]
    exact htot
  have hγ_err : |γ - 1| ≤ C_γ * Vsq := by
    have h1 : |γ - 1| * (γ + 1) = |γ ^ 2 - 1| := by
      rw [← abs_of_pos (by linarith : 0 < γ + 1), ← abs_mul]
      congr 1; ring
    have hge1 : 1 ≤ γ + 1 := by linarith
    have hle : |γ - 1| ≤ |γ - 1| * (γ + 1) := le_mul_of_one_le_right (abs_nonneg _) hge1
    linarith
  have hγ_ge : 1 / 2 ≤ γ := by
    have := (abs_le.mp (le_trans hγ_err hVsq_small)).1
    linarith
  intro i
  have hident : (σ (k + 1) i - u_star) - α * v i =
      ((1 - γ) * (u_star + α * v i) + r i) / γ := by
    rw [hσ_next i, hz_eq i]
    field_simp [hγ_pos.ne']
    ring
  rw [hident, abs_div, abs_of_pos hγ_pos]
  have hvi_sq : v i ^ 2 ≤ Vsq / c_min := by
    rw [le_div_iff₀ hc_min_pos]
    calc v i ^ 2 * c_min = c_min * v i ^ 2 := mul_comm _ _
      _ ≤ c i * v i ^ 2 := mul_le_mul_of_nonneg_right (hc_min_le i) (sq_nonneg _)
      _ ≤ Vsq := Finset.single_le_sum (fun j _ => mul_nonneg (hc j).le (sq_nonneg _)) (Finset.mem_univ i)
  have hterm1 : |(1 - γ) * (u_star + α * v i)| ≤ C_γ * (3 * u_star / 2) * Vsq := by
    rw [abs_mul, abs_sub_comm]
    have h2 : |u_star + α * v i| ≤ 3 * u_star / 2 := by
      have hαv : |α * v i| ≤ u_star / 2 := by
        rw [abs_mul]
        calc |α| * |v i| ≤ 1 * (u_star / 2) :=
              mul_le_mul hα_abs.le (hball i).le (abs_nonneg _) zero_le_one
          _ = u_star / 2 := one_mul _
      have := abs_add_le u_star (α * v i)
      rw [abs_of_pos hu_pos] at this
      linarith
    calc |γ - 1| * |u_star + α * v i|
        ≤ (C_γ * Vsq) * (3 * u_star / 2) := mul_le_mul hγ_err h2 (abs_nonneg _) (by positivity)
      _ = C_γ * (3 * u_star / 2) * Vsq := by ring
  have hterm2 : |r i| ≤ (C_r / c_min) * Vsq := by
    rw [abs_of_nonneg (hr_nonneg i)]
    calc r i ≤ C_r * v i ^ 2 := hr_le i
      _ ≤ C_r * (Vsq / c_min) := mul_le_mul_of_nonneg_left hvi_sq (by positivity)
      _ = (C_r / c_min) * Vsq := by ring
  have hnum : |(1 - γ) * (u_star + α * v i) + r i| ≤ (C_γ * (3 * u_star / 2) + C_r / c_min) * Vsq := by
    have := abs_add_le ((1 - γ) * (u_star + α * v i)) (r i)
    linarith
  rw [div_le_iff₀ hγ_pos]
  dsimp [M]
  have hA : 0 ≤ (C_γ * (3 * u_star / 2) + C_r / c_min) * Vsq :=
    mul_nonneg (by positivity) hVsq_nonneg
  calc |(1 - γ) * (u_star + α * v i) + r i|
      ≤ (C_γ * (3 * u_star / 2) + C_r / c_min) * Vsq := hnum
    _ = 2 * ((C_γ * (3 * u_star / 2) + C_r / c_min) * Vsq) * (1 / 2) := by ring
    _ ≤ 2 * ((C_γ * (3 * u_star / 2) + C_r / c_min) * Vsq) * γ :=
        mul_le_mul_of_nonneg_left hγ_ge (by linarith)
    _ = 2 * (C_γ * (3 * u_star / 2) + C_r / c_min) * Vsq * γ := by ring

/-! Section 3: Exact linear and quadratic rates from the one-step estimate -/

/-- Cover a finite prefix `k < K` in a bound `f k ≤ C * g k` when `g k > 0`. -/
lemma cover_prefix_mul {f g : ℕ → ℝ} {K : ℕ} {C_tail : ℝ}
    (hC : 0 < C_tail) (hg : ∀ k, 0 < g k)
    (htail : ∀ k ≥ K, f k ≤ C_tail * g k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, f k ≤ C * g k := by
  by_cases hK : K = 0
  · exact ⟨C_tail, hC, fun k => htail k (by omega)⟩
  · have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)⟩
    let M_init := (Finset.range K).sup' hne (fun k => f k / g k)
    refine ⟨max C_tail M_init, lt_of_lt_of_le hC (le_max_left _ _), fun k => ?_⟩
    by_cases hlt : k < K
    · have hle : f k / g k ≤ M_init := Finset.le_sup' (f := fun k => f k / g k) (Finset.mem_range.mpr hlt)
      have h1 : f k ≤ M_init * g k := (div_le_iff₀ (hg k)).mp hle
      exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg k).le)
    · exact le_trans (htail k (Nat.le_of_not_lt hlt))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg k).le)

set_option maxHeartbeats 600000 in
/-- Linear and quadratic scalar rates (both upper bounds and exact ratios). -/
lemma scalar_rates {p : ℕ} (hp : 0 < p) {lam rho : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho)
    (c : Fin p → ℝ) (hc : ∀ i, 0 < c i)
    (σ : ℕ → Fin p → ℝ) (d : ℕ → ℝ)
    (hσ0_pos : ∀ i, 0 < σ 0 i)
    (hσ0_le : ∑ i, c i * (σ 0 i) ^ 2 ≤ rho)
    (hstep : ∀ k,
      1 ≤ d k ∧
      (∀ i, σ (k + 1) i = (σ k i + lam / σ k i) / d k) ∧
      ∑ i, c i * (σ (k + 1) i) ^ 2 ≤ rho ∧
      (d k = 1 ∨ ∑ i, c i * (σ (k + 1) i) ^ 2 = rho)) :
    let t := ∑ i, c i
    let u_star := Real.sqrt (rho / t)
    let rate := |rho - lam * t| / (rho + lam * t)
    let Vsq := fun k => ∑ i, c i * (σ k i - u_star) ^ 2
    let Bsq := fun k => ∑ i, (σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) ^ 2
    let Cdiff := fun k => ∑ i, (lam / ((σ k i) ^ 2 + lam) - lam / (u_star ^ 2 + lam))
    Tendsto Vsq atTop (nhds 0) ∧
    Tendsto Bsq atTop (nhds 0) ∧
    Tendsto Cdiff atTop (nhds 0) ∧
    (rho ≠ lam * t →
      (∃ C : ℝ, 0 < C ∧ ∀ k,
        Vsq k ≤ C * rate ^ (2 * k) ∧
        Bsq k ≤ C * rate ^ (2 * k) ∧
        |Cdiff k| ≤ C * rate ^ k) ∧
      ((∀ k, Vsq k ≠ 0) →
        Tendsto (fun k => Vsq (k + 1) / Vsq k) atTop (nhds (rate ^ 2)) ∧
        Tendsto (fun k => Bsq (k + 1) / Bsq k) atTop (nhds (rate ^ 2)))) ∧
    (rho = lam * t →
      ∃ C : ℝ, 0 < C ∧ ∀ k,
        Vsq (k + 1) ≤ C * (Vsq k) ^ 2 ∧
        Bsq (k + 1) ≤ C * (Bsq k) ^ 2) := by
  intro t u_star rate Vsq Bsq Cdiff
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have ht : 0 < t := Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
  have hu_pos : 0 < u_star := Real.sqrt_pos.mpr (div_pos hrho ht)
  have hu_sq : u_star ^ 2 = rho / t := Real.sq_sqrt (div_pos hrho ht).le
  obtain ⟨hσ_pos, ⟨k₀, hk₀⟩, hconv, ⟨C₀, θ, hC₀_pos, hθ_pos, hθ_lt1, hC₀⟩⟩ :=
    scalar_dynamics_convergence hp hlam hrho c hc σ d hσ0_pos hσ0_le hstep
  obtain ⟨K, M, hM_pos, hquad⟩ :=
    scalar_one_step_quad_err hp hlam hrho c hc σ d hσ_pos hstep k₀ hk₀ hconv
  let α := (u_star ^ 2 - lam) / (u_star ^ 2 + lam)
  have hrate_eq : |α| = rate := by
    have h1 : α = (rho - lam * t) / (rho + lam * t) := by
      dsimp [α]; rw [hu_sq]; field_simp [ht.ne']
    rw [h1, abs_div, abs_of_pos (by positivity : 0 < rho + lam * t)]
  have hrate_nonneg : 0 ≤ rate := by rw [← hrate_eq]; exact abs_nonneg _
  have hrate_lt1 : rate < 1 := by
    dsimp [rate]
    rw [div_lt_one (by positivity), abs_lt]
    constructor <;> linarith [mul_pos hlam ht]
  let c_min := Finset.inf' Finset.univ Finset.univ_nonempty c
  let c_max := Finset.sup' Finset.univ Finset.univ_nonempty c
  have hc_min_pos : 0 < c_min := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
    dsimp [c_min]; rw [hi₀]; exact hc i₀
  have hc_max_pos : 0 < c_max := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
    dsimp [c_max]; rw [hi₀]; exact hc i₀
  have hc_min_le : ∀ i, c_min ≤ c i := fun i => Finset.inf'_le c (Finset.mem_univ i)
  have hc_le_max : ∀ i, c i ≤ c_max := fun i => Finset.le_sup' c (Finset.mem_univ i)
  let Esq := fun k => ∑ i, (σ k i - u_star) ^ 2
  have hVsq_nonneg : ∀ k, 0 ≤ Vsq k := fun k =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)
  have hEsq_nonneg : ∀ k, 0 ≤ Esq k := fun k =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hBsq_nonneg : ∀ k, 0 ≤ Bsq k := fun k =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hVE_lo : ∀ k, c_min * Esq k ≤ Vsq k := fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc_min_le i) (sq_nonneg _)
  have hVE_hi : ∀ k, Vsq k ≤ c_max * Esq k := fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc_le_max i) (sq_nonneg _)
  -- Basic limits
  have hV_lim : Tendsto Vsq atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ i : Fin p, c i * (u_star - u_star) ^ 2 := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun i _ =>
      ((hconv i).sub_const u_star).pow 2 |>.const_mul (c i)
  have hB_lim : Tendsto Bsq atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ i : Fin p,
        (u_star / (u_star ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) ^ 2 := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 : Tendsto (fun k => σ k i / ((σ k i) ^ 2 + lam)) atTop (nhds (u_star / (u_star ^ 2 + lam))) :=
      (hconv i).div (((hconv i).pow 2).add_const lam) (by positivity)
    exact (h1.sub_const _).pow 2
  have hC_lim : Tendsto Cdiff atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ i : Fin p,
        (lam / (u_star ^ 2 + lam) - lam / (u_star ^ 2 + lam)) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 : Tendsto (fun k => lam / ((σ k i) ^ 2 + lam)) atTop (nhds (lam / (u_star ^ 2 + lam))) :=
      tendsto_const_nhds.div (((hconv i).pow 2).add_const lam) (by positivity)
    exact h1.sub_const _
  -- Weighted and unweighted L2 perturbation inequalities for k ≥ K
  let M₁ := Real.sqrt t * M
  let M₂ := Real.sqrt (p : ℝ) * M * c_max
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  have hNc_pert : ∀ k ≥ K,
      |Real.sqrt (Vsq (k + 1)) - rate * Real.sqrt (Vsq k)| ≤ M₁ * Vsq k := by
    intro k hk
    have h1 := weighted_l2_abs_sub c (fun i => (hc i).le)
      (fun i => σ (k + 1) i - u_star) (fun i => α * (σ k i - u_star))
    have hscale : Real.sqrt (∑ i, c i * (α * (σ k i - u_star)) ^ 2) =
        rate * Real.sqrt (Vsq k) := by
      have heq : ∑ i, c i * (α * (σ k i - u_star)) ^ 2 = α ^ 2 * Vsq k := by
        calc ∑ i, c i * (α * (σ k i - u_star)) ^ 2
            = ∑ i, α ^ 2 * (c i * (σ k i - u_star) ^ 2) := by
              apply Finset.sum_congr rfl; intro i _; ring
          _ = α ^ 2 * Vsq k := (Finset.mul_sum ..).symm
      rw [heq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs, hrate_eq]
    rw [hscale] at h1
    have hrem : ∑ i, c i * ((σ (k + 1) i - u_star) - α * (σ k i - u_star)) ^ 2 ≤
        (M₁ * Vsq k) ^ 2 := by
      calc ∑ i, c i * ((σ (k + 1) i - u_star) - α * (σ k i - u_star)) ^ 2
          ≤ ∑ i, c i * (M * Vsq k) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            apply mul_le_mul_of_nonneg_left _ (hc i).le
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hquad k hk).2 i) 2
        _ = t * (M * Vsq k) ^ 2 := (Finset.sum_mul ..).symm
        _ = (M₁ * Vsq k) ^ 2 := by
            dsimp [M₁]
            calc t * (M * Vsq k) ^ 2 = Real.sqrt t ^ 2 * (M * Vsq k) ^ 2 := by rw [Real.sq_sqrt ht.le]
              _ = (Real.sqrt t * M * Vsq k) ^ 2 := by ring
    exact le_trans h1 ((Real.sqrt_le_iff).mpr ⟨mul_nonneg hM₁_pos.le (hVsq_nonneg k), hrem⟩)
  have hN2_pert : ∀ k ≥ K,
      |Real.sqrt (Esq (k + 1)) - rate * Real.sqrt (Esq k)| ≤ M₂ * Esq k := by
    intro k hk
    have h1 := weighted_l2_abs_sub (fun _ : Fin p => (1 : ℝ)) (fun _ => zero_le_one)
      (fun i => σ (k + 1) i - u_star) (fun i => α * (σ k i - u_star))
    simp only [one_mul] at h1
    have hscale : Real.sqrt (∑ i, (α * (σ k i - u_star)) ^ 2) = rate * Real.sqrt (Esq k) := by
      have heq : ∑ i, (α * (σ k i - u_star)) ^ 2 = α ^ 2 * Esq k := by
        calc ∑ i, (α * (σ k i - u_star)) ^ 2
            = ∑ i, α ^ 2 * (σ k i - u_star) ^ 2 := by
              apply Finset.sum_congr rfl; intro i _; ring
          _ = α ^ 2 * Esq k := (Finset.mul_sum ..).symm
      rw [heq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs, hrate_eq]
    rw [hscale] at h1
    have hrem : ∑ i, ((σ (k + 1) i - u_star) - α * (σ k i - u_star)) ^ 2 ≤
        (M₂ * Esq k) ^ 2 := by
      calc ∑ i, ((σ (k + 1) i - u_star) - α * (σ k i - u_star)) ^ 2
          ≤ ∑ _i : Fin p, (M * Vsq k) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hquad k hk).2 i) 2
        _ = (p : ℝ) * (M * Vsq k) ^ 2 := by simp
        _ ≤ (p : ℝ) * (M * (c_max * Esq k)) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
            exact pow_le_pow_left₀ (mul_nonneg hM_pos.le (hVsq_nonneg k))
              (mul_le_mul_of_nonneg_left (hVE_hi k) hM_pos.le) 2
        _ = (M₂ * Esq k) ^ 2 := by
            dsimp [M₂]
            calc (p : ℝ) * (M * (c_max * Esq k)) ^ 2
                = Real.sqrt (p : ℝ) ^ 2 * (M * (c_max * Esq k)) ^ 2 := by
                  rw [Real.sq_sqrt (Nat.cast_nonneg p)]
              _ = (Real.sqrt (p : ℝ) * M * c_max * Esq k) ^ 2 := by ring
    exact le_trans h1 ((Real.sqrt_le_iff).mpr ⟨mul_nonneg hM₂_pos.le (hEsq_nonneg k), hrem⟩)
  refine ⟨hV_lim, hB_lim, hC_lim, ?_, ?_⟩
  · -- Linear regime: rho ≠ lam * t
    intro hne
    have hrate_pos : 0 < rate := by
      dsimp [rate]
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)
    -- 1. Exact geometric upper bound Vsq k ≤ C_A * rate ^ (2 * k)
    let s := Real.sqrt θ
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hθ_pos
    have hs_lt1 : s < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; simpa using hθ_lt1
    let D := (M₁ / rate) * Real.sqrt C₀
    have hD_pos : 0 < D := by positivity
    have hNc_step : ∀ k ≥ K,
        Real.sqrt (Vsq (k + 1)) ≤ rate * Real.exp (D * s ^ k) * Real.sqrt (Vsq k) := by
      intro k hk
      have h1 := (abs_le.mp (hNc_pert k hk)).2
      have h2 : Real.sqrt (Vsq (k + 1)) ≤ rate * (1 + (M₁ / rate) * Real.sqrt (Vsq k)) * Real.sqrt (Vsq k) := by
        have hsq : Real.sqrt (Vsq k) * Real.sqrt (Vsq k) = Vsq k := Real.mul_self_sqrt (hVsq_nonneg k)
        have hdiv : rate * (M₁ / rate) = M₁ := mul_div_cancel₀ _ hrate_pos.ne'
        have hrhs : rate * (1 + (M₁ / rate) * Real.sqrt (Vsq k)) * Real.sqrt (Vsq k) =
            rate * Real.sqrt (Vsq k) + M₁ * Vsq k := by
          calc rate * (1 + (M₁ / rate) * Real.sqrt (Vsq k)) * Real.sqrt (Vsq k)
              = rate * Real.sqrt (Vsq k) + (rate * (M₁ / rate)) * (Real.sqrt (Vsq k) * Real.sqrt (Vsq k)) := by ring
            _ = rate * Real.sqrt (Vsq k) + M₁ * Vsq k := by rw [hdiv, hsq]
        linarith
      have h3 : Real.sqrt (Vsq k) ≤ Real.sqrt C₀ * s ^ k := by
        calc Real.sqrt (Vsq k) ≤ Real.sqrt (C₀ * θ ^ k) := Real.sqrt_le_sqrt (hC₀ k)
          _ = Real.sqrt C₀ * Real.sqrt (θ ^ k) := Real.sqrt_mul hC₀_pos.le _
          _ = Real.sqrt C₀ * s ^ k := by rw [real_sqrt_pow hθ_pos.le]
      have h4 : 1 + (M₁ / rate) * Real.sqrt (Vsq k) ≤ Real.exp (D * s ^ k) := by
        have h4a : (M₁ / rate) * Real.sqrt (Vsq k) ≤ D * s ^ k := by
          dsimp [D]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith [Real.add_one_le_exp (D * s ^ k)]
      calc Real.sqrt (Vsq (k + 1))
          ≤ rate * (1 + (M₁ / rate) * Real.sqrt (Vsq k)) * Real.sqrt (Vsq k) := h2
        _ ≤ rate * Real.exp (D * s ^ k) * Real.sqrt (Vsq k) := by
            have := mul_le_mul_of_nonneg_left h4 hrate_pos.le
            exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have hNc_ind : ∀ m,
        Real.sqrt (Vsq (K + m)) ≤
          rate ^ m * Real.exp (∑ j ∈ Finset.range m, D * s ^ (K + j)) * Real.sqrt (Vsq K) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := hNc_step (K + m) (Nat.le_add_right K m)
        calc Real.sqrt (Vsq (K + (m + 1))) = Real.sqrt (Vsq ((K + m) + 1)) := by ring_nf
          _ ≤ rate * Real.exp (D * s ^ (K + m)) * Real.sqrt (Vsq (K + m)) := h1
          _ ≤ rate * Real.exp (D * s ^ (K + m)) *
              (rate ^ m * Real.exp (∑ j ∈ Finset.range m, D * s ^ (K + j)) * Real.sqrt (Vsq K)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
          _ = rate ^ (m + 1) * Real.exp (∑ j ∈ Finset.range (m + 1), D * s ^ (K + j)) * Real.sqrt (Vsq K) := by
            rw [Finset.sum_range_succ, Real.exp_add, pow_succ']; ring
    have hsum_s_le : ∀ m, ∑ j ∈ Finset.range m, D * s ^ (K + j) ≤ D / (1 - s) := by
      intro m
      calc ∑ j ∈ Finset.range m, D * s ^ (K + j)
          ≤ ∑ j ∈ Finset.range m, D * s ^ j := by
            apply Finset.sum_le_sum; intro j _
            apply mul_le_mul_of_nonneg_left _ hD_pos.le
            rw [pow_add]
            exact mul_le_of_le_one_left (pow_nonneg hs_pos.le j) (pow_le_one₀ hs_pos.le hs_lt1.le)
        _ = D * ∑ j ∈ Finset.range m, s ^ j := (Finset.mul_sum ..).symm
        _ = D * ((1 - s ^ m) / (1 - s)) := by
            rw [geom_sum_eq hs_lt1.ne]; congr 1
            have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_lt1.ne
            have h2 : 1 - s ≠ 0 := sub_ne_zero.mpr hs_lt1.ne'
            field_simp [h1, h2]; ring
        _ ≤ D / (1 - s) := by
            have h1s : 0 < 1 - s := by linarith
            rw [mul_div_assoc', div_le_div_iff_of_pos_right h1s]
            have : 0 ≤ D * s ^ m := mul_nonneg hD_pos.le (pow_nonneg hs_pos.le m)
            linarith
    let C_N := max 1 (Real.exp (D / (1 - s)) * Real.sqrt (Vsq K) / rate ^ K)
    have hCN_pos : 0 < C_N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hVsq_tail : ∀ k ≥ K, Vsq k ≤ C_N ^ 2 * rate ^ (2 * k) := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 := hNc_ind m
      have h2 : Real.exp (∑ j ∈ Finset.range m, D * s ^ (K + j)) ≤ Real.exp (D / (1 - s)) :=
        Real.exp_le_exp.mpr (hsum_s_le m)
      have h3 : Real.sqrt (Vsq (K + m)) ≤ C_N * rate ^ (K + m) := by
        calc Real.sqrt (Vsq (K + m))
            ≤ rate ^ m * Real.exp (D / (1 - s)) * Real.sqrt (Vsq K) := by
              have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hrate_pos.le m)
              exact le_trans h1 (mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _))
          _ = (Real.exp (D / (1 - s)) * Real.sqrt (Vsq K) / rate ^ K) * rate ^ (K + m) := by
              rw [pow_add]; field_simp [(pow_pos hrate_pos K).ne']
          _ ≤ C_N * rate ^ (K + m) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hrate_pos.le _)
      calc Vsq (K + m) = (Real.sqrt (Vsq (K + m))) ^ 2 := (Real.sq_sqrt (hVsq_nonneg _)).symm
        _ ≤ (C_N * rate ^ (K + m)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
        _ = C_N ^ 2 * rate ^ (2 * (K + m)) := by
            rw [mul_pow, ← pow_mul, mul_comm (K + m) 2]
    obtain ⟨C_V, hCV_pos, hCV⟩ := cover_prefix_mul (by positivity : 0 < C_N ^ 2)
      (fun k => pow_pos hrate_pos (2 * k)) hVsq_tail
    -- 2. Upper bound for Bsq k
    let L_B := ((lam + 2 * u_star ^ 2) / lam ^ 2) ^ 2
    have hBsq_tail : ∀ k ≥ K, Bsq k ≤ (L_B / c_min * C_V) * rate ^ (2 * k) := by
      intro k hk
      have hterm : ∀ i, (σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) ^ 2 ≤
          L_B * (σ k i - u_star) ^ 2 := by
        intro i
        have hident : σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam) =
            (σ k i - u_star) * (lam - σ k i * u_star) / (((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam)) := by
          have hd1 : (σ k i) ^ 2 + lam ≠ 0 := by positivity
          have hd2 : u_star ^ 2 + lam ≠ 0 := by positivity
          field_simp [hd1, hd2]; ring
        have hnum : |lam - σ k i * u_star| ≤ lam + 2 * u_star ^ 2 := by
          have h1 := (hquad k hk).1 i
          have h2 : 0 ≤ σ k i * u_star := by positivity [hσ_pos k i]
          have h3 : σ k i * u_star ≤ 2 * u_star ^ 2 := by
            calc σ k i * u_star ≤ (2 * u_star) * u_star := mul_le_mul_of_nonneg_right h1.2 hu_pos.le
              _ = 2 * u_star ^ 2 := by ring
          rw [abs_le]; constructor <;> linarith
        have hden : lam ^ 2 ≤ ((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam) := by
          have h1 : lam ≤ (σ k i) ^ 2 + lam := by linarith [sq_nonneg (σ k i)]
          have h2 : lam ≤ u_star ^ 2 + lam := by linarith [sq_nonneg u_star]
          rw [pow_two]; exact mul_le_mul h1 h2 hlam.le (by linarith)
        have habs : |σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)| ≤
            ((lam + 2 * u_star ^ 2) / lam ^ 2) * |σ k i - u_star| := by
          rw [hident, abs_div, abs_mul, abs_of_pos (by positivity : 0 < ((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam))]
          calc |σ k i - u_star| * |lam - σ k i * u_star| / (((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam))
              ≤ |σ k i - u_star| * (lam + 2 * u_star ^ 2) / lam ^ 2 := by
                apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (abs_nonneg _))
                  (by positivity) hden
            _ = ((lam + 2 * u_star ^ 2) / lam ^ 2) * |σ k i - u_star| := by ring
        calc (σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) ^ 2
            = |σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)| ^ 2 := (sq_abs _).symm
          _ ≤ (((lam + 2 * u_star ^ 2) / lam ^ 2) * |σ k i - u_star|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = L_B * (σ k i - u_star) ^ 2 := by dsimp [L_B]; rw [mul_pow, sq_abs]
      calc Bsq k ≤ ∑ i, L_B * (σ k i - u_star) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = L_B * Esq k := (Finset.mul_sum ..).symm
        _ ≤ L_B * (Vsq k / c_min) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [le_div_iff₀ hc_min_pos, mul_comm]; exact hVE_lo k
        _ ≤ L_B * (C_V * rate ^ (2 * k) / c_min) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hCV k) hc_min_pos.le) (by positivity)
        _ = (L_B / c_min * C_V) * rate ^ (2 * k) := by ring
    obtain ⟨C_B, hCB_pos, hCB⟩ := cover_prefix_mul (by positivity : 0 < L_B / c_min * C_V)
      (fun k => pow_pos hrate_pos (2 * k)) hBsq_tail
    -- 3. Upper bound for |Cdiff k| ≤ C_cost * rate ^ k
    let L_C := (p : ℝ) * (3 * u_star / lam) * Real.sqrt (C_V / c_min)
    have hCdiff_tail : ∀ k ≥ K, |Cdiff k| ≤ L_C * rate ^ k := by
      intro k hk
      have hterm : ∀ i, |lam / ((σ k i) ^ 2 + lam) - lam / (u_star ^ 2 + lam)| ≤
          (3 * u_star / lam) * Real.sqrt (C_V / c_min) * rate ^ k := by
        intro i
        have hident : lam / ((σ k i) ^ 2 + lam) - lam / (u_star ^ 2 + lam) =
            -lam * (σ k i + u_star) * (σ k i - u_star) / (((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam)) := by
          have hd1 : (σ k i) ^ 2 + lam ≠ 0 := by positivity
          have hd2 : u_star ^ 2 + lam ≠ 0 := by positivity
          field_simp [hd1, hd2]; ring
        have hsum_le : σ k i + u_star ≤ 3 * u_star := by linarith [(hquad k hk).1 i]
        have hden : lam ^ 2 ≤ ((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam) := by
          have h1 : lam ≤ (σ k i) ^ 2 + lam := by linarith [sq_nonneg (σ k i)]
          have h2 : lam ≤ u_star ^ 2 + lam := by linarith [sq_nonneg u_star]
          rw [pow_two]; exact mul_le_mul h1 h2 hlam.le (by linarith)
        have hvi : |σ k i - u_star| ≤ Real.sqrt (C_V / c_min) * rate ^ k := by
          have h1 : (σ k i - u_star) ^ 2 ≤ C_V / c_min * rate ^ (2 * k) := by
            have h2 : c_min * (σ k i - u_star) ^ 2 ≤ Vsq k :=
              le_trans (mul_le_mul_of_nonneg_right (hc_min_le i) (sq_nonneg _))
                (Finset.single_le_sum (f := fun j => c j * (σ k j - u_star) ^ 2)
                  (fun j _ => mul_nonneg (hc j).le (sq_nonneg _)) (Finset.mem_univ i))
            rw [div_mul_eq_mul_div, le_div_iff₀ hc_min_pos, mul_comm]
            exact le_trans h2 (hCV k)
          rw [← Real.sqrt_sq_eq_abs]
          calc Real.sqrt ((σ k i - u_star) ^ 2)
              ≤ Real.sqrt (C_V / c_min * rate ^ (2 * k)) := Real.sqrt_le_sqrt h1
            _ = Real.sqrt (C_V / c_min) * Real.sqrt ((rate ^ k) ^ 2) := by
                rw [Real.sqrt_mul (div_nonneg hCV_pos.le hc_min_pos.le), ← pow_mul, mul_comm k 2]
            _ = Real.sqrt (C_V / c_min) * rate ^ k := by
                rw [Real.sqrt_sq (pow_nonneg hrate_pos.le k)]
        have hpos_sum : 0 < σ k i + u_star := add_pos (hσ_pos k i) hu_pos
        have hpos_den : 0 < ((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam) := by positivity
        rw [hident, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hlam,
          abs_of_pos hpos_sum, abs_of_pos hpos_den]
        calc lam * (σ k i + u_star) * |σ k i - u_star| / (((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam))
            ≤ lam * (3 * u_star) * (Real.sqrt (C_V / c_min) * rate ^ k) / lam ^ 2 := by
              apply div_le_div₀ (by positivity) _ (by positivity) hden
              have h1 : lam * (σ k i + u_star) ≤ lam * (3 * u_star) :=
                mul_le_mul_of_nonneg_left hsum_le hlam.le
              exact mul_le_mul h1 hvi (abs_nonneg _) (by positivity)
          _ = (3 * u_star / lam) * Real.sqrt (C_V / c_min) * rate ^ k := by
              field_simp [hlam.ne']
      calc |Cdiff k| ≤ ∑ i, |lam / ((σ k i) ^ 2 + lam) - lam / (u_star ^ 2 + lam)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin p, (3 * u_star / lam) * Real.sqrt (C_V / c_min) * rate ^ k :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = L_C * rate ^ k := by simp [L_C, mul_assoc]
    obtain ⟨C_C, hCC_pos, hCC⟩ := cover_prefix_mul (by positivity : 0 < L_C)
      (fun k => pow_pos hrate_pos k) hCdiff_tail
    refine ⟨⟨max (max C_V C_B) C_C, by positivity, fun k =>
      ⟨le_trans (hCV k) (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)),
       le_trans (hCB k) (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)),
       le_trans (hCC k) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩⟩, ?_⟩
    -- 4. Exact asymptotic ratios when ∀ k, Vsq k ≠ 0
    intro hVne
    have hVpos : ∀ k, 0 < Vsq k := fun k => lt_of_le_of_ne (hVsq_nonneg k) (Ne.symm (hVne k))
    have hEpos : ∀ k, 0 < Esq k := fun k => by
      have h1 := hVE_hi k
      have h2 := hVpos k
      by_contra hle; push Not at hle
      have h0 : Esq k = 0 := le_antisymm hle (hEsq_nonneg k)
      rw [h0, mul_zero] at h1; linarith
    -- Ratio for Vsq
    have hNc_ratio : Tendsto (fun k => Real.sqrt (Vsq (k + 1)) / Real.sqrt (Vsq k)) atTop (nhds rate) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hsq_lim : Tendsto (fun k => M₁ * Real.sqrt (Vsq k)) atTop (nhds 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hV_lim).const_mul M₁
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsq_lim) ε hε
      refine ⟨max K N, fun k hk => ?_⟩
      have hkK : k ≥ K := le_trans (le_max_left _ _) hk
      have hkN : k ≥ N := le_trans (le_max_right _ _) hk
      have h1 := hNc_pert k hkK
      have hpos : 0 < Real.sqrt (Vsq k) := Real.sqrt_pos.mpr (hVpos k)
      have h2 : |Real.sqrt (Vsq (k + 1)) / Real.sqrt (Vsq k) - rate| ≤ M₁ * Real.sqrt (Vsq k) := by
        have heq : Real.sqrt (Vsq (k + 1)) / Real.sqrt (Vsq k) - rate =
            (Real.sqrt (Vsq (k + 1)) - rate * Real.sqrt (Vsq k)) / Real.sqrt (Vsq k) := by
          field_simp [hpos.ne']
        rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        calc |Real.sqrt (Vsq (k + 1)) - rate * Real.sqrt (Vsq k)| ≤ M₁ * Vsq k := h1
          _ = M₁ * (Real.sqrt (Vsq k) * Real.sqrt (Vsq k)) := by rw [Real.mul_self_sqrt (hVsq_nonneg k)]
          _ = M₁ * Real.sqrt (Vsq k) * Real.sqrt (Vsq k) := by ring
      have h3 := hN k hkN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h2 h3
    have hV_ratio : Tendsto (fun k => Vsq (k + 1) / Vsq k) atTop (nhds (rate ^ 2)) := by
      have h1 := hNc_ratio.pow 2
      refine h1.congr fun k => ?_
      rw [div_pow, Real.sq_sqrt (hVsq_nonneg _), Real.sq_sqrt (hVsq_nonneg _)]
    -- Ratio for Esq
    have hE_lim : Tendsto Esq atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ i : Fin p, (u_star - u_star) ^ 2 := by simp
      rw [h0]
      exact tendsto_finsetSum _ fun i _ => ((hconv i).sub_const u_star).pow 2
    have hN2_ratio : Tendsto (fun k => Real.sqrt (Esq (k + 1)) / Real.sqrt (Esq k)) atTop (nhds rate) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hsq_lim : Tendsto (fun k => M₂ * Real.sqrt (Esq k)) atTop (nhds 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hE_lim).const_mul M₂
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsq_lim) ε hε
      refine ⟨max K N, fun k hk => ?_⟩
      have hkK : k ≥ K := le_trans (le_max_left _ _) hk
      have hkN : k ≥ N := le_trans (le_max_right _ _) hk
      have h1 := hN2_pert k hkK
      have hpos : 0 < Real.sqrt (Esq k) := Real.sqrt_pos.mpr (hEpos k)
      have h2 : |Real.sqrt (Esq (k + 1)) / Real.sqrt (Esq k) - rate| ≤ M₂ * Real.sqrt (Esq k) := by
        have heq : Real.sqrt (Esq (k + 1)) / Real.sqrt (Esq k) - rate =
            (Real.sqrt (Esq (k + 1)) - rate * Real.sqrt (Esq k)) / Real.sqrt (Esq k) := by
          field_simp [hpos.ne']
        rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        calc |Real.sqrt (Esq (k + 1)) - rate * Real.sqrt (Esq k)| ≤ M₂ * Esq k := h1
          _ = M₂ * (Real.sqrt (Esq k) * Real.sqrt (Esq k)) := by rw [Real.mul_self_sqrt (hEsq_nonneg k)]
          _ = M₂ * Real.sqrt (Esq k) * Real.sqrt (Esq k) := by ring
      have h3 := hN k hkN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h2 h3
    have hE_ratio : Tendsto (fun k => Esq (k + 1) / Esq k) atTop (nhds (rate ^ 2)) := by
      have h1 := hN2_ratio.pow 2
      refine h1.congr fun k => ?_
      rw [div_pow, Real.sq_sqrt (hEsq_nonneg _), Real.sq_sqrt (hEsq_nonneg _)]
    -- Ratio Bsq k / Esq k → β ^ 2 > 0
    let β := (lam - u_star ^ 2) / (u_star ^ 2 + lam) ^ 2
    have hβ_ne : β ≠ 0 := by
      dsimp [β]
      have hnum : lam - u_star ^ 2 ≠ 0 := by
        rw [hu_sq]; intro h0; apply hne
        have : lam * t = rho := by
          have := sub_eq_zero.mp h0
          field_simp [ht.ne'] at this; linarith
        linarith
      exact div_ne_zero hnum (by positivity)
    let L_β := (2 * u_star ^ 3 + 4 * lam * u_star) / (lam * (u_star ^ 2 + lam) ^ 2)
    have hLβ_pos : 0 < L_β := by positivity
    have hBE_lim : Tendsto (fun k => Real.sqrt (Bsq k) / Real.sqrt (Esq k)) atTop (nhds |β|) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hsq_lim : Tendsto (fun k => L_β * Real.sqrt (Esq k)) atTop (nhds 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hE_lim).const_mul L_β
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsq_lim) ε hε
      refine ⟨max K N, fun k hk => ?_⟩
      have hkK : k ≥ K := le_trans (le_max_left _ _) hk
      have hkN : k ≥ N := le_trans (le_max_right _ _) hk
      have htri := weighted_l2_abs_sub (fun _ : Fin p => (1 : ℝ)) (fun _ => zero_le_one)
        (fun i => σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam))
        (fun i => β * (σ k i - u_star))
      simp only [one_mul] at htri
      have hscale : Real.sqrt (∑ i, (β * (σ k i - u_star)) ^ 2) = |β| * Real.sqrt (Esq k) := by
        have heq : ∑ i, (β * (σ k i - u_star)) ^ 2 = β ^ 2 * Esq k := by
          calc ∑ i, (β * (σ k i - u_star)) ^ 2
              = ∑ i, β ^ 2 * (σ k i - u_star) ^ 2 := by apply Finset.sum_congr rfl; intro i _; ring
            _ = β ^ 2 * Esq k := (Finset.mul_sum ..).symm
        rw [heq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
      rw [hscale] at htri
      have hrem : ∑ i, ((σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) -
          β * (σ k i - u_star)) ^ 2 ≤ (L_β * Esq k) ^ 2 := by
        have hpt : ∀ i, |(σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) -
            β * (σ k i - u_star)| ≤ L_β * (σ k i - u_star) ^ 2 := by
          intro i
          have hident : (σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) -
              β * (σ k i - u_star) =
              (σ k i - u_star) ^ 2 * (σ k i * u_star ^ 2 - lam * (σ k i + 2 * u_star)) /
                (((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam) ^ 2) := by
            dsimp [β]
            have hd1 : (σ k i) ^ 2 + lam ≠ 0 := by positivity
            have hd2 : u_star ^ 2 + lam ≠ 0 := by positivity
            field_simp [hd1, hd2]; ring
          have hnum : |σ k i * u_star ^ 2 - lam * (σ k i + 2 * u_star)| ≤
              2 * u_star ^ 3 + 4 * lam * u_star := by
            have h1 := (hquad k hkK).1 i
            have h2 : 0 ≤ σ k i * u_star ^ 2 := mul_nonneg (hσ_pos k i).le (sq_nonneg _)
            have h3 : σ k i * u_star ^ 2 ≤ 2 * u_star ^ 3 := by
              calc σ k i * u_star ^ 2 ≤ (2 * u_star) * u_star ^ 2 :=
                    mul_le_mul_of_nonneg_right h1.2 (sq_nonneg _)
                _ = 2 * u_star ^ 3 := by ring
            have h4 : 0 ≤ lam * (σ k i + 2 * u_star) :=
              mul_nonneg hlam.le (by linarith [hσ_pos k i])
            have h5 : lam * (σ k i + 2 * u_star) ≤ 4 * lam * u_star := by
              calc lam * (σ k i + 2 * u_star) ≤ lam * (2 * u_star + 2 * u_star) :=
                    mul_le_mul_of_nonneg_left (by linarith [h1.2]) hlam.le
                _ = 4 * lam * u_star := by ring
            rw [abs_le]; constructor <;> linarith
          have hden : lam * (u_star ^ 2 + lam) ^ 2 ≤ ((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (σ k i)]) (sq_nonneg _)
          rw [hident, abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
            abs_of_pos (by positivity : 0 < ((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam) ^ 2)]
          calc (σ k i - u_star) ^ 2 * |σ k i * u_star ^ 2 - lam * (σ k i + 2 * u_star)| /
                  (((σ k i) ^ 2 + lam) * (u_star ^ 2 + lam) ^ 2)
              ≤ (σ k i - u_star) ^ 2 * (2 * u_star ^ 3 + 4 * lam * u_star) /
                  (lam * (u_star ^ 2 + lam) ^ 2) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (sq_nonneg _))
                  (by positivity) hden
            _ = L_β * (σ k i - u_star) ^ 2 := by dsimp [L_β]; ring
        calc ∑ i, ((σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) -
                β * (σ k i - u_star)) ^ 2
            ≤ ∑ i, (L_β * (σ k i - u_star) ^ 2) ^ 2 := by
              apply Finset.sum_le_sum; intro i _
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hpt i) 2
          _ = L_β ^ 2 * ∑ i, ((σ k i - u_star) ^ 2) ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
          _ ≤ L_β ^ 2 * (Esq k) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
              have hsum4 : ∑ i, ((σ k i - u_star) ^ 2) ^ 2 ≤ (∑ i, (σ k i - u_star) ^ 2) ^ 2 := by
                have hle : ∀ i, ((σ k i - u_star) ^ 2) ^ 2 ≤ (σ k i - u_star) ^ 2 * Esq k := by
                  intro i
                  have hi : (σ k i - u_star) ^ 2 ≤ Esq k :=
                    Finset.single_le_sum (f := fun j => (σ k j - u_star) ^ 2)
                      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
                  rw [pow_two]
                  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
                calc ∑ i, ((σ k i - u_star) ^ 2) ^ 2
                    ≤ ∑ i, (σ k i - u_star) ^ 2 * Esq k := Finset.sum_le_sum fun i _ => hle i
                  _ = Esq k * Esq k := (Finset.sum_mul ..).symm
                  _ = (Esq k) ^ 2 := (pow_two _).symm
              exact hsum4
          _ = (L_β * Esq k) ^ 2 := (mul_pow ..).symm
      have htri2 := le_trans htri ((Real.sqrt_le_iff).mpr ⟨by positivity, hrem⟩)
      have hpos : 0 < Real.sqrt (Esq k) := Real.sqrt_pos.mpr (hEpos k)
      have h2 : |Real.sqrt (Bsq k) / Real.sqrt (Esq k) - (|β|)| ≤ L_β * Real.sqrt (Esq k) := by
        have heq : Real.sqrt (Bsq k) / Real.sqrt (Esq k) - |β| =
            (Real.sqrt (Bsq k) - |β| * Real.sqrt (Esq k)) / Real.sqrt (Esq k) := by
          field_simp [hpos.ne']
        rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        calc |Real.sqrt (Bsq k) - |β| * Real.sqrt (Esq k)| ≤ L_β * Esq k := htri2
          _ = L_β * Real.sqrt (Esq k) * Real.sqrt (Esq k) := by
              rw [mul_assoc, Real.mul_self_sqrt (hEsq_nonneg k)]
      have h3 := hN k hkN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h2 h3
    have hBE_sq : Tendsto (fun k => Bsq k / Esq k) atTop (nhds (β ^ 2)) := by
      have h1 := hBE_lim.pow 2
      rw [sq_abs] at h1
      refine h1.congr fun k => ?_
      rw [div_pow, Real.sq_sqrt (hBsq_nonneg _), Real.sq_sqrt (hEsq_nonneg _)]
    have hB_ratio : Tendsto (fun k => Bsq (k + 1) / Bsq k) atTop (nhds (rate ^ 2)) := by
      have hshift : Tendsto (fun k => Bsq (k + 1) / Esq (k + 1)) atTop (nhds (β ^ 2)) :=
        hBE_sq.comp (tendsto_add_atTop_nat 1)
      have hcomb : Tendsto (fun k => (Bsq (k + 1) / Esq (k + 1)) * (Esq (k + 1) / Esq k) / (Bsq k / Esq k))
          atTop (nhds (β ^ 2 * rate ^ 2 / β ^ 2)) :=
        (hshift.mul hE_ratio).div hBE_sq (pow_ne_zero 2 hβ_ne)
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hβ_ne)] at hcomb
      have hevB : ∀ᶠ k in atTop, Bsq k ≠ 0 := by
        have hpos : ∀ᶠ k in atTop, (0 : ℝ) < Bsq k / Esq k :=
          hBE_sq.eventually (lt_mem_nhds (pow_pos (abs_pos.mpr hβ_ne) 2 |>.trans_eq (sq_abs β)))
        filter_upwards [hpos] with k hk
        intro h0; rw [h0, zero_div] at hk; exact lt_irrefl 0 hk
      refine hcomb.congr' ?_
      filter_upwards [hevB] with k hk
      field_simp [(hEpos k).ne', (hEpos (k + 1)).ne', hk]
    exact ⟨hV_ratio, hB_ratio⟩
  · -- Quadratic regime: rho = lam * t (so u_star ^ 2 = lam, α = 0, rate = 0)
    intro heq
    have hlam_eq : lam = u_star ^ 2 := by
      rw [hu_sq]; field_simp [ht.ne']; linarith
    have hα0 : α = 0 := by dsimp [α]; rw [hlam_eq, sub_self, zero_div]
    -- Exact Bsq formula when lam = u_star ^ 2
    have hB_ident : ∀ k i,
        σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam) =
          -(σ k i - u_star) ^ 2 / (2 * u_star * ((σ k i) ^ 2 + u_star ^ 2)) := by
      intro k i
      rw [hlam_eq]
      have hd1 : (σ k i) ^ 2 + u_star ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hu_pos.ne']; ring
    -- Tail quadratic bound for Vsq
    have hV_tail : ∀ k ≥ K, Vsq (k + 1) ≤ (t * M ^ 2) * (Vsq k) ^ 2 := by
      intro k hk
      calc Vsq (k + 1) = ∑ i, c i * (σ (k + 1) i - u_star) ^ 2 := rfl
        _ ≤ ∑ i, c i * (M * Vsq k) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            apply mul_le_mul_of_nonneg_left _ (hc i).le
            have h1 : |(σ (k + 1) i - u_star) - α * (σ k i - u_star)| ≤ M * Vsq k := (hquad k hk).2 i
            rw [hα0, zero_mul, sub_zero] at h1
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (t * M ^ 2) * (Vsq k) ^ 2 := by rw [← Finset.sum_mul, mul_pow]; ring
    -- Tail quadratic bound for Bsq
    let C_B_up := (1 / (2 * u_star ^ 3)) ^ 2
    let C_B_lo := (1 / (10 * u_star ^ 3)) ^ 2
    let C_B_quad := C_B_up * (t * M ^ 2 / c_min) ^ 2 * ((p : ℝ) * c_max ^ 2 / C_B_lo) ^ 2
    have hB_tail : ∀ k ≥ K, Bsq (k + 1) ≤ C_B_quad * (Bsq k) ^ 2 := by
      intro k hk
      -- Upper bound on Bsq (k + 1) via Vsq (k + 1) ^ 2
      have hB_up : Bsq (k + 1) ≤ C_B_up * (Esq (k + 1)) ^ 2 := by
        have hterm : ∀ i, (σ (k + 1) i / ((σ (k + 1) i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) ^ 2 ≤
            C_B_up * ((σ (k + 1) i - u_star) ^ 2) ^ 2 := by
          intro i
          rw [hB_ident (k + 1) i, div_pow, neg_sq]
          have hden : 2 * u_star ^ 3 ≤ 2 * u_star * ((σ (k + 1) i) ^ 2 + u_star ^ 2) := by
            have hnn : 0 ≤ 2 * u_star * (σ (k + 1) i) ^ 2 := by positivity
            linarith [show 2 * u_star * ((σ (k + 1) i) ^ 2 + u_star ^ 2) =
              2 * u_star * (σ (k + 1) i) ^ 2 + 2 * u_star ^ 3 by ring]
          have hden2 : (2 * u_star ^ 3) ^ 2 ≤ (2 * u_star * ((σ (k + 1) i) ^ 2 + u_star ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hden 2
          calc ((σ (k + 1) i - u_star) ^ 2) ^ 2 / (2 * u_star * ((σ (k + 1) i) ^ 2 + u_star ^ 2)) ^ 2
              ≤ ((σ (k + 1) i - u_star) ^ 2) ^ 2 / (2 * u_star ^ 3) ^ 2 :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden2
            _ = C_B_up * ((σ (k + 1) i - u_star) ^ 2) ^ 2 := by dsimp [C_B_up]; rw [_root_.one_div_pow]; ring
        have hsum4 : ∑ i, ((σ (k + 1) i - u_star) ^ 2) ^ 2 ≤ (Esq (k + 1)) ^ 2 := by
          have hle : ∀ i, ((σ (k + 1) i - u_star) ^ 2) ^ 2 ≤ (σ (k + 1) i - u_star) ^ 2 * Esq (k + 1) := by
            intro i
            have hi : (σ (k + 1) i - u_star) ^ 2 ≤ Esq (k + 1) :=
              Finset.single_le_sum (f := fun j => (σ (k + 1) j - u_star) ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i)
            rw [pow_two]; exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
          calc ∑ i, ((σ (k + 1) i - u_star) ^ 2) ^ 2
              ≤ ∑ i, (σ (k + 1) i - u_star) ^ 2 * Esq (k + 1) := Finset.sum_le_sum fun i _ => hle i
            _ = (Esq (k + 1)) ^ 2 := by rw [← Finset.sum_mul, pow_two]
        calc Bsq (k + 1) ≤ ∑ i, C_B_up * ((σ (k + 1) i - u_star) ^ 2) ^ 2 :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = C_B_up * ∑ i, ((σ (k + 1) i - u_star) ^ 2) ^ 2 := (Finset.mul_sum ..).symm
          _ ≤ C_B_up * (Esq (k + 1)) ^ 2 := mul_le_mul_of_nonneg_left hsum4 (by positivity)
      -- Lower bound on Bsq k via Vsq k ^ 2
      have hB_lo : (C_B_lo / ((p : ℝ) * c_max ^ 2)) * (Vsq k) ^ 2 ≤ Bsq k := by
        have hterm : ∀ i, C_B_lo * ((σ k i - u_star) ^ 2) ^ 2 ≤
            (σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) ^ 2 := by
          intro i
          rw [hB_ident k i, div_pow, neg_sq]
          have h1 := (hquad k hk).1 i
          have hden : 2 * u_star * ((σ k i) ^ 2 + u_star ^ 2) ≤ 10 * u_star ^ 3 := by
            have hsq : (σ k i) ^ 2 ≤ (2 * u_star) ^ 2 :=
              pow_le_pow_left₀ (hσ_pos k i).le h1.2 2
            have hle : 2 * u_star * ((σ k i) ^ 2 + u_star ^ 2) ≤ 2 * u_star * ((2 * u_star) ^ 2 + u_star ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith [show 2 * u_star * ((2 * u_star) ^ 2 + u_star ^ 2) = 10 * u_star ^ 3 by ring]
          have hden2 : (2 * u_star * ((σ k i) ^ 2 + u_star ^ 2)) ^ 2 ≤ (10 * u_star ^ 3) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hden 2
          calc C_B_lo * ((σ k i - u_star) ^ 2) ^ 2
              = ((σ k i - u_star) ^ 2) ^ 2 / (10 * u_star ^ 3) ^ 2 := by
                dsimp [C_B_lo]; rw [_root_.one_div_pow]; ring
            _ ≤ ((σ k i - u_star) ^ 2) ^ 2 / (2 * u_star * ((σ k i) ^ 2 + u_star ^ 2)) ^ 2 :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden2
        have hcs : (Esq k) ^ 2 ≤ (p : ℝ) * ∑ i, ((σ k i - u_star) ^ 2) ^ 2 := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun _ : Fin p => (1 : ℝ)) (fun i : Fin p => (σ k i - u_star) ^ 2)
          simpa [Esq] using h1
        have hV2 : (Vsq k) ^ 2 ≤ c_max ^ 2 * (Esq k) ^ 2 := by
          have := pow_le_pow_left₀ (hVsq_nonneg k) (hVE_hi k) 2
          rwa [mul_pow] at this
        have hsum4_le : C_B_lo * ∑ i, ((σ k i - u_star) ^ 2) ^ 2 ≤ Bsq k := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hterm i
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have h3 : (Vsq k) ^ 2 ≤ (p : ℝ) * c_max ^ 2 * ∑ i, ((σ k i - u_star) ^ 2) ^ 2 := by
          calc (Vsq k) ^ 2 ≤ c_max ^ 2 * (Esq k) ^ 2 := hV2
            _ ≤ c_max ^ 2 * ((p : ℝ) * ∑ i, ((σ k i - u_star) ^ 2) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ = (p : ℝ) * c_max ^ 2 * ∑ i, ((σ k i - u_star) ^ 2) ^ 2 := by ring
        calc C_B_lo * (Vsq k) ^ 2
            ≤ C_B_lo * ((p : ℝ) * c_max ^ 2 * ∑ i, ((σ k i - u_star) ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = ((p : ℝ) * c_max ^ 2) * (C_B_lo * ∑ i, ((σ k i - u_star) ^ 2) ^ 2) := by ring
          _ ≤ ((p : ℝ) * c_max ^ 2) * Bsq k :=
              mul_le_mul_of_nonneg_left hsum4_le (by positivity)
          _ = Bsq k * ((p : ℝ) * c_max ^ 2) := mul_comm _ _
      -- Combine!
      have hE1 : Esq (k + 1) ≤ (t * M ^ 2 / c_min) * (Vsq k) ^ 2 := by
        have h1 : c_min * Esq (k + 1) ≤ (t * M ^ 2) * (Vsq k) ^ 2 :=
          le_trans (hVE_lo (k + 1)) (hV_tail k hk)
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_min_pos, mul_comm]; exact h1
      have hV2_le : (Vsq k) ^ 2 ≤ ((p : ℝ) * c_max ^ 2 / C_B_lo) * Bsq k := by
        have h1 : 0 < C_B_lo := by positivity
        have h2 : 0 < (p : ℝ) * c_max ^ 2 := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ h1]
        have hB_lo' : C_B_lo * (Vsq k) ^ 2 / ((p : ℝ) * c_max ^ 2) ≤ Bsq k := by
          rwa [div_mul_eq_mul_div] at hB_lo
        have := (div_le_iff₀ h2).mp hB_lo'
        linarith
      calc Bsq (k + 1) ≤ C_B_up * (Esq (k + 1)) ^ 2 := hB_up
        _ ≤ C_B_up * ((t * M ^ 2 / c_min) * (Vsq k) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hEsq_nonneg _) hE1 2) (by positivity)
        _ ≤ C_B_up * ((t * M ^ 2 / c_min) * (((p : ℝ) * c_max ^ 2 / C_B_lo) * Bsq k)) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hV2_le (by positivity)) 2
        _ = C_B_quad * (Bsq k) ^ 2 := by dsimp [C_B_quad]; ring
    -- Note: if Vsq k = 0 (equivalently Bsq k = 0), then σ k i = u_star for all i, hence σ (k+1) i = u_star
    have hzero_fix : ∀ k, (∀ i, σ k i = u_star) → ∀ i, σ (k + 1) i = u_star := by
      intro k hfix
      obtain ⟨hd1, hrec, hle, hdisj⟩ := hstep k
      have hraw : ∀ i, σ k i + lam / σ k i = 2 * u_star := by
        intro i; rw [hfix i, hlam_eq]; field_simp [hu_pos.ne']; ring
      have hsum_u : ∑ i, c i * u_star ^ 2 = rho := by
        rw [← Finset.sum_mul, hu_sq, mul_div_cancel₀ _ ht.ne']
      have hsum_next : ∑ i, c i * (σ (k + 1) i) ^ 2 = 4 * rho / (d k) ^ 2 := by
        have h1 : ∑ i, c i * (σ (k + 1) i) ^ 2 = ∑ i, c i * (2 * u_star / d k) ^ 2 := by
          apply Finset.sum_congr rfl; intro i _; rw [hrec i, hraw i]
        rw [h1]
        have h2 : ∑ i, c i * (2 * u_star / d k) ^ 2 = (4 / (d k) ^ 2) * ∑ i, c i * u_star ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        rw [h2, hsum_u]; ring
      have hd2 : d k = 2 := by
        rcases hdisj with hd | hs
        · rw [hd] at hsum_next; norm_num at hsum_next; linarith
        · rw [hsum_next] at hs
          have hpos : 0 < d k := lt_of_lt_of_le zero_lt_one hd1
          have hsq : (d k) ^ 2 = 4 := by
            have h1 : 4 * rho = rho * (d k) ^ 2 := (div_eq_iff (pow_pos hpos 2).ne').mp hs
            nlinarith only [h1, hrho]
          nlinarith only [hsq, hpos]
      intro i; rw [hrec i, hraw i, hd2]; ring
    have hV_zero_iff : ∀ k, Vsq k = 0 ↔ ∀ i, σ k i = u_star := by
      intro k; constructor
      · intro h0 i
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hc j).le (sq_nonneg _))).mp h0 i (Finset.mem_univ i)
        rcases mul_eq_zero.mp h1 with hci | hsq
        · exact absurd hci (hc i).ne'
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      · intro h; simp [Vsq, h]
    have hB_zero_iff : ∀ k, Bsq k = 0 ↔ ∀ i, σ k i = u_star := by
      intro k; constructor
      · intro h0 i
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp h0 i (Finset.mem_univ i)
        have h2 := sq_eq_zero_iff.mp h1
        rw [hB_ident k i, div_eq_zero_iff] at h2
        rcases h2 with hnum | hden
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp hnum))
        · exfalso; have : 0 < 2 * u_star * ((σ k i) ^ 2 + u_star ^ 2) := by positivity
          linarith
      · intro h; simp [Bsq, h]
    -- Cover prefix k < K for both Vsq and Bsq simultaneously
    let C_tail := max (t * M ^ 2) C_B_quad
    have hCtail_pos : 0 < C_tail := lt_of_lt_of_le (by positivity : 0 < t * M ^ 2) (le_max_left _ _)
    by_cases hK : K = 0
    · refine ⟨C_tail, hCtail_pos, fun k =>
        ⟨le_trans (hV_tail k (by omega)) (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
         le_trans (hB_tail k (by omega)) (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩⟩
    · have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)⟩
      let M_V := (Finset.range K).sup' hne (fun k => Vsq (k + 1) / (Vsq k) ^ 2)
      let M_B := (Finset.range K).sup' hne (fun k => Bsq (k + 1) / (Bsq k) ^ 2)
      let C_all := max C_tail (max M_V M_B)
      refine ⟨C_all, lt_of_lt_of_le hCtail_pos (le_max_left _ _), fun k => ?_⟩
      by_cases hlt : k < K
      · constructor
        · by_cases hv0 : Vsq k = 0
          · have hfix := (hV_zero_iff k).mp hv0
            have hnext : Vsq (k + 1) = 0 := (hV_zero_iff (k + 1)).mpr (hzero_fix k hfix)
            rw [hnext, hv0]; simp
          · have hpos : 0 < (Vsq k) ^ 2 := pow_pos (lt_of_le_of_ne (hVsq_nonneg k) (Ne.symm hv0)) 2
            have hle : Vsq (k + 1) / (Vsq k) ^ 2 ≤ M_V :=
              Finset.le_sup' (f := fun k => Vsq (k + 1) / (Vsq k) ^ 2) (Finset.mem_range.mpr hlt)
            have h1 : Vsq (k + 1) ≤ M_V * (Vsq k) ^ 2 := (div_le_iff₀ hpos).mp hle
            exact le_trans h1 (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hpos.le)
        · by_cases hb0 : Bsq k = 0
          · have hfix := (hB_zero_iff k).mp hb0
            have hnext : Bsq (k + 1) = 0 := (hB_zero_iff (k + 1)).mpr (hzero_fix k hfix)
            rw [hnext, hb0]; simp
          · have hpos : 0 < (Bsq k) ^ 2 := pow_pos (lt_of_le_of_ne (hBsq_nonneg k) (Ne.symm hb0)) 2
            have hle : Bsq (k + 1) / (Bsq k) ^ 2 ≤ M_B :=
              Finset.le_sup' (f := fun k => Bsq (k + 1) / (Bsq k) ^ 2) (Finset.mem_range.mpr hlt)
            have h1 : Bsq (k + 1) ≤ M_B * (Bsq k) ^ 2 := (div_le_iff₀ hpos).mp hle
            exact le_trans h1 (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hpos.le)
      · have hkge : k ≥ K := Nat.le_of_not_lt hlt
        exact ⟨le_trans (hV_tail k hkge) (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (sq_nonneg _)),
               le_trans (hB_tail k hkge) (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (sq_nonneg _))⟩

/-! Section 4: Cost evaluation, global optimality, and main theorem -/

/-- Exact cost evaluation for any `A, B` of the canonical diagonal form. -/
lemma cost_of_diag_form {p q r : ℕ} (X : Mat p q) (lam : ℝ) (hlam : 0 < lam)
    (M_half M_nhalf : Mat p p) (Q_X : Mat q p) (P : Mat p p) (W : Mat p r)
    (σ : Fin p → ℝ)
    (hXQX : X * Q_X = M_half) (hQ_X : Q_Xᵀ * Q_X = 1)
    (hM_inv : M_nhalfᵀ * M_half = 1)
    (hP1 : P * Pᵀ = 1) (hP2 : Pᵀ * P = 1) (hW : W * Wᵀ = 1) :
    let A := M_nhalf * P * diagonal σ * Pᵀ * W
    let B := Q_X * P * diagonal (fun i => σ i / ((σ i) ^ 2 + lam)) * Pᵀ * W
    cost X lam A B = (r : ℝ) - (p : ℝ) + ∑ i, lam / ((σ i) ^ 2 + lam) := by
  intro A B
  have hAB : Aᵀ * X * B = Wᵀ * P * diagonal (fun i => (σ i) ^ 2 / ((σ i) ^ 2 + lam)) * Pᵀ * W := by
    have hAT : Aᵀ = Wᵀ * P * diagonal σ * Pᵀ * M_nhalfᵀ := by
      dsimp [A]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    have hXB : X * B = M_half * P * diagonal (fun i => σ i / ((σ i) ^ 2 + lam)) * Pᵀ * W := by
      dsimp [B]
      calc X * (Q_X * P * diagonal (fun i => σ i / ((σ i) ^ 2 + lam)) * Pᵀ * W)
          = (X * Q_X) * P * diagonal (fun i => σ i / ((σ i) ^ 2 + lam)) * Pᵀ * W := by
            simp only [Matrix.mul_assoc]
        _ = M_half * P * diagonal (fun i => σ i / ((σ i) ^ 2 + lam)) * Pᵀ * W := by rw [hXQX]
    have hdiag1 : diagonal σ * diagonal (fun i => σ i / ((σ i) ^ 2 + lam)) =
        diagonal (fun i => (σ i) ^ 2 / ((σ i) ^ 2 + lam)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    calc Aᵀ * X * B = Aᵀ * (X * B) := by rw [Matrix.mul_assoc]
      _ = (Wᵀ * P * diagonal σ * Pᵀ) * (M_nhalfᵀ * M_half) *
            (P * diagonal (fun i => σ i / ((σ i) ^ 2 + lam)) * Pᵀ * W) := by
          rw [hAT, hXB]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * P * diagonal σ * (Pᵀ * P) * diagonal (fun i => σ i / ((σ i) ^ 2 + lam)) * Pᵀ * W := by
          rw [hM_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * P * (diagonal σ * diagonal (fun i => σ i / ((σ i) ^ 2 + lam))) * Pᵀ * W := by
          rw [hP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * P * diagonal (fun i => (σ i) ^ 2 / ((σ i) ^ 2 + lam)) * Pᵀ * W := by rw [hdiag1]
  have hAB_symm : (Aᵀ * X * B)ᵀ = Aᵀ * X * B := by
    rw [hAB]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hAB_sq : (Aᵀ * X * B) * (Aᵀ * X * B) =
      Wᵀ * P * diagonal (fun i => ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) ^ 2) * Pᵀ * W := by
    rw [hAB]
    have hdiag2 : diagonal (fun i => σ i ^ 2 / (σ i ^ 2 + lam)) *
        diagonal (fun i => σ i ^ 2 / (σ i ^ 2 + lam)) =
        diagonal (fun i => ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    calc (Wᵀ * P * diagonal (fun i => σ i ^ 2 / (σ i ^ 2 + lam)) * Pᵀ * W) *
          (Wᵀ * P * diagonal (fun i => σ i ^ 2 / (σ i ^ 2 + lam)) * Pᵀ * W)
        = Wᵀ * P * diagonal (fun i => σ i ^ 2 / (σ i ^ 2 + lam)) * Pᵀ * (W * Wᵀ) *
          P * diagonal (fun i => σ i ^ 2 / (σ i ^ 2 + lam)) * Pᵀ * W := by
          simp only [Matrix.mul_assoc]
      _ = Wᵀ * P * diagonal (fun i => σ i ^ 2 / (σ i ^ 2 + lam)) * (Pᵀ * P) *
          diagonal (fun i => σ i ^ 2 / (σ i ^ 2 + lam)) * Pᵀ * W := by
          rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * P * (diagonal (fun i => σ i ^ 2 / (σ i ^ 2 + lam)) *
          diagonal (fun i => σ i ^ 2 / (σ i ^ 2 + lam))) * Pᵀ * W := by
          rw [hP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * P * diagonal (fun i => ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) ^ 2) * Pᵀ * W := by rw [hdiag2]
  have htrace_diag : ∀ f : Fin p → ℝ, (Wᵀ * P * diagonal f * Pᵀ * W).trace = ∑ i, f i := by
    intro f
    calc (Wᵀ * P * diagonal f * Pᵀ * W).trace
        = (W * (Wᵀ * P * diagonal f * Pᵀ)).trace := by
          rw [Matrix.trace_mul_comm]
      _ = ((W * Wᵀ) * P * diagonal f * Pᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (P * diagonal f * Pᵀ).trace := by rw [hW, Matrix.one_mul]
      _ = (Pᵀ * (P * diagonal f)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((Pᵀ * P) * diagonal f).trace := by simp only [Matrix.mul_assoc]
      _ = (diagonal f).trace := by rw [hP2, Matrix.one_mul]
      _ = ∑ i, f i := by simp [Matrix.trace_diagonal]
  have hsq1 : OMA.S_mo_368780_c3.sq (1 - Aᵀ * X * B) =
      (r : ℝ) - 2 * ∑ i, (σ i) ^ 2 / ((σ i) ^ 2 + lam) +
      ∑ i, ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) ^ 2 := by
    rw [mat_sq_eq_trace_mul_transpose]
    have hT : (1 - Aᵀ * X * B)ᵀ = 1 - Aᵀ * X * B := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hAB_symm]
    rw [hT, mul_sub, sub_mul, sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one]
    rw [hAB_sq, hAB, htrace_diag, htrace_diag]
    simp only [Fintype.card_fin]
    ring
  have hsqB : OMA.S_mo_368780_c3.sq B = ∑ i, (σ i / ((σ i) ^ 2 + lam)) ^ 2 :=
    mat_sq_orth_diag Q_X P (fun i => σ i / ((σ i) ^ 2 + lam)) W hQ_X hP1 hP2 hW
  dsimp [cost]
  rw [hsq1, hsqB]
  have hBmul : lam * ∑ i, (σ i / ((σ i) ^ 2 + lam)) ^ 2 =
      ∑ i, lam * (σ i / ((σ i) ^ 2 + lam)) ^ 2 := Finset.mul_sum ..
  rw [hBmul]
  have hcomb : ∀ i,
      lam / ((σ i) ^ 2 + lam) - 1 =
        -2 * ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) + ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) ^ 2 +
        lam * (σ i / ((σ i) ^ 2 + lam)) ^ 2 := by
    intro i
    have h0 : (σ i) ^ 2 + lam ≠ 0 := by positivity
    field_simp [h0]; ring
  have hsum_eq : ∑ i, (lam / ((σ i) ^ 2 + lam) - 1) =
      -2 * ∑ i, (σ i) ^ 2 / ((σ i) ^ 2 + lam) +
      ∑ i, ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) ^ 2 +
      ∑ i, lam * (σ i / ((σ i) ^ 2 + lam)) ^ 2 := by
    calc ∑ i, (lam / ((σ i) ^ 2 + lam) - 1)
        = ∑ i, (-2 * ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) + ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) ^ 2 +
            lam * (σ i / ((σ i) ^ 2 + lam)) ^ 2) := Finset.sum_congr rfl fun i _ => hcomb i
      _ = ∑ i, (-2 * ((σ i) ^ 2 / ((σ i) ^ 2 + lam))) +
          ∑ i, ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) ^ 2 +
          ∑ i, lam * (σ i / ((σ i) ^ 2 + lam)) ^ 2 := by simp only [Finset.sum_add_distrib]
      _ = -2 * ∑ i, (σ i) ^ 2 / ((σ i) ^ 2 + lam) +
          ∑ i, ((σ i) ^ 2 / ((σ i) ^ 2 + lam)) ^ 2 +
          ∑ i, lam * (σ i / ((σ i) ^ 2 + lam)) ^ 2 := by rw [← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_eq
  linarith

/-- Global optimality lower bound when `X * Xᵀ = c • 1`. -/
lemma cost_ge_of_isotropic {p q r : ℕ} (hp : 0 < p) {X : Mat p q} {lam rho c : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho) (hc : 0 < c) (hX : X * Xᵀ = c • (1 : Mat p p))
    (P : Mat p r) (Q : Mat q r) (hP : OMA.S_mo_368780_c3.sq P ≤ rho) :
    (r : ℝ) - (p : ℝ) + (p : ℝ) * lam / (c * rho / (p : ℝ) + lam) ≤ cost X lam P Q := by
  -- Step 1: G = Xᵀ * P * Pᵀ * X + lam • 1 is PosDef, hence invertible
  let G : Mat q q := Xᵀ * P * Pᵀ * X + lam • (1 : Mat q q)
  have hG_posDef : G.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · have h1 : (Xᵀ * P * Pᵀ * X).IsHermitian := by
        simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
      have h2 : (lam • (1 : Mat q q)).IsHermitian := by
        simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact h1.add h2
    · intro v hv
      simp only [star_trivial, G, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have h1 : 0 ≤ v ⬝ᵥ ((Xᵀ * P * Pᵀ * X) *ᵥ v) := by
        have heq : Xᵀ * P * Pᵀ * X = (Xᵀ * P) * (Xᵀ * P)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [heq, dotProduct_mul_transpose_mulVec]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 < v ⬝ᵥ v := by
        simp only [dotProduct]
        have hge : 0 ≤ ∑ j, v j * v j := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
        refine lt_of_le_of_ne hge (Ne.symm ?_)
        intro h0
        apply hv; ext j
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).mp h0 j (Finset.mem_univ j)
        exact mul_self_eq_zero.mp hj
      nlinarith
  obtain ⟨U_G, e_G, hUG1, hUG2, hG_eq, heG_pos⟩ := exists_spectral_posDef hG_posDef
  let G_inv : Mat q q := U_G * diagonal (fun i => (e_G i)⁻¹) * U_Gᵀ
  have hG_mul : G * G_inv = 1 := by
    rw [hG_eq]; dsimp [G_inv]
    calc (U_G * diagonal e_G * U_Gᵀ) * (U_G * diagonal (fun i => (e_G i)⁻¹) * U_Gᵀ)
        = U_G * diagonal e_G * (U_Gᵀ * U_G) * diagonal (fun i => (e_G i)⁻¹) * U_Gᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U_G * (diagonal e_G * diagonal (fun i => (e_G i)⁻¹)) * U_Gᵀ := by
          rw [hUG2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U_G * 1 * U_Gᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have : (fun i => e_G i * (e_G i)⁻¹) = fun _ => 1 := by ext i; exact mul_inv_cancel₀ (heG_pos i).ne'
          rw [this, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hUG1]
  let B_P : Mat q r := G_inv * Xᵀ * P
  have hGB : G * B_P = Xᵀ * P := by
    dsimp [B_P]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hG_mul, Matrix.one_mul]
  -- Step 2: Complete the square in Q around B_P
  have hQ_ge : cost X lam P B_P ≤ cost X lam P Q := by
    let E : Mat q r := Q - B_P
    have hQeq : Q = B_P + E := by dsimp [E]; abel
    have hexp : cost X lam P Q = cost X lam P B_P +
        OMA.S_mo_368780_c3.sq (Pᵀ * X * E) + lam * OMA.S_mo_368780_c3.sq E +
        2 * (Eᵀ * (G * B_P - Xᵀ * P)).trace := by
      dsimp [cost]
      rw [hQeq, mat_sq_eq_trace_transpose_mul, mat_sq_eq_trace_transpose_mul,
        mat_sq_eq_trace_transpose_mul, mat_sq_eq_trace_transpose_mul,
        mat_sq_eq_trace_transpose_mul, mat_sq_eq_trace_transpose_mul]
      have h1 : 1 - Pᵀ * X * (B_P + E) = (1 - Pᵀ * X * B_P) - Pᵀ * X * E := by
        rw [Matrix.mul_add]; abel
      rw [h1]
      have hcross1 : ((Pᵀ * X * E)ᵀ * (1 - Pᵀ * X * B_P)).trace =
          ((1 - Pᵀ * X * B_P)ᵀ * (Pᵀ * X * E)).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hcross2 : (Eᵀ * B_P).trace = (B_Pᵀ * E).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      have htr1 : (((1 - Pᵀ * X * B_P) - Pᵀ * X * E)ᵀ * ((1 - Pᵀ * X * B_P) - Pᵀ * X * E)).trace =
          ((1 - Pᵀ * X * B_P)ᵀ * (1 - Pᵀ * X * B_P)).trace -
          2 * ((Pᵀ * X * E)ᵀ * (1 - Pᵀ * X * B_P)).trace +
          ((Pᵀ * X * E)ᵀ * (Pᵀ * X * E)).trace := by
        let Y : Mat r r := 1 - Pᵀ * X * B_P
        let Z : Mat r r := Pᵀ * X * E
        have hYZ : (Y - Z)ᵀ * (Y - Z) = Yᵀ * Y - Yᵀ * Z - (Zᵀ * Y - Zᵀ * Z) := by
          rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub Yᵀ Y Z, Matrix.mul_sub Zᵀ Y Z]
        change ((Y - Z)ᵀ * (Y - Z)).trace = (Yᵀ * Y).trace - 2 * (Zᵀ * Y).trace + (Zᵀ * Z).trace
        rw [hYZ, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
        have hc1 : (Zᵀ * Y).trace = (Yᵀ * Z).trace := hcross1
        linarith
      have htr2 : ((B_P + E)ᵀ * (B_P + E)).trace =
          (B_Pᵀ * B_P).trace + 2 * (Eᵀ * B_P).trace + (Eᵀ * E).trace := by
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, ← hcross2]
        ring
      have htr3 : (Eᵀ * (G * B_P - Xᵀ * P)).trace =
          -((Pᵀ * X * E)ᵀ * (1 - Pᵀ * X * B_P)).trace + lam * (Eᵀ * B_P).trace := by
        have hLHS : Eᵀ * (G * B_P - Xᵀ * P) =
            (Eᵀ * Xᵀ * P * Pᵀ * X * B_P - Eᵀ * Xᵀ * P) + lam • (Eᵀ * B_P) := by
          dsimp [G]
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_add,
            Matrix.mul_smul]
          simp only [Matrix.mul_assoc]; abel
        have hRHS : (Pᵀ * X * E)ᵀ * (1 - Pᵀ * X * B_P) =
            Eᵀ * Xᵀ * P - Eᵀ * Xᵀ * P * Pᵀ * X * B_P := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        rw [hLHS, hRHS, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul]
        ring
      rw [htr1, htr2, htr3]
      ring
    rw [hexp, hGB, sub_self, Matrix.mul_zero, Matrix.trace_zero, mul_zero, add_zero]
    have h1 := mat_sq_nonneg (Pᵀ * X * E)
    have h2 := mat_sq_nonneg E
    nlinarith
  -- Step 3: Simplify cost X lam P B_P using X * Xᵀ = c • 1
  have hcost_BP : cost X lam P B_P = (r : ℝ) - (Pᵀ * X * B_P).trace := by
    dsimp [cost]
    rw [mat_sq_eq_trace_transpose_mul, mat_sq_eq_trace_transpose_mul]
    have h1 : (1 - Pᵀ * X * B_P)ᵀ * (1 - Pᵀ * X * B_P) =
        1 - Pᵀ * X * B_P - (Pᵀ * X * B_P)ᵀ + B_Pᵀ * (Xᵀ * P * Pᵀ * X) * B_P := by
      have hsqT : (Pᵀ * X * B_P)ᵀ * (Pᵀ * X * B_P) = B_Pᵀ * (Xᵀ * P * Pᵀ * X) * B_P := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      calc (1 - Pᵀ * X * B_P)ᵀ * (1 - Pᵀ * X * B_P)
          = (1 - (Pᵀ * X * B_P)ᵀ) * (1 - Pᵀ * X * B_P) := by rw [Matrix.transpose_sub, Matrix.transpose_one]
        _ = 1 - Pᵀ * X * B_P - (Pᵀ * X * B_P)ᵀ + (Pᵀ * X * B_P)ᵀ * (Pᵀ * X * B_P) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
        _ = 1 - Pᵀ * X * B_P - (Pᵀ * X * B_P)ᵀ + B_Pᵀ * (Xᵀ * P * Pᵀ * X) * B_P := by rw [hsqT]
    have h2 : (B_Pᵀ * (Xᵀ * P * Pᵀ * X) * B_P).trace + lam * (B_Pᵀ * B_P).trace =
        (B_Pᵀ * (G * B_P)).trace := by
      have hG_exp : B_Pᵀ * (G * B_P) = B_Pᵀ * (Xᵀ * P * Pᵀ * X) * B_P + lam • (B_Pᵀ * B_P) := by
        dsimp [G]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]
      rw [hG_exp, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      Matrix.trace_transpose]
    simp only [Fintype.card_fin]
    have h3 : (B_Pᵀ * (G * B_P)).trace = (Pᵀ * X * B_P).trace := by
      rw [hGB, ← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    linarith
  -- Step 4: Spectral decomposition of S = c • (P * Pᵀ)
  let S : Mat p p := c • (P * Pᵀ)
  have hS_psd : S.PosSemidef := by
    have hPP : (P * Pᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose P
    exact hPP.smul hc.le
  obtain ⟨R, s, hR1, hR2, hS_eq, hs_nonneg⟩ := exists_spectral_posSemidef hS_psd
  have hS_eq_XB : (S + lam • (1 : Mat p p)) * (X * B_P) = c • P := by
    have h1 : X * (G * B_P) = X * (Xᵀ * P) := congrArg (X * ·) hGB
    have hLHS : X * (G * B_P) = (S + lam • (1 : Mat p p)) * (X * B_P) := by
      dsimp [G, S]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
        Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      have : X * (Xᵀ * P * Pᵀ * X * B_P) = (X * Xᵀ) * P * Pᵀ * (X * B_P) := by
        simp only [Matrix.mul_assoc]
      rw [this, hX, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    have hRHS : X * (Xᵀ * P) = c • P := by
      rw [← Matrix.mul_assoc, hX, Matrix.smul_mul, Matrix.one_mul]
    rw [hLHS, hRHS] at h1; exact h1
  let S_inv : Mat p p := R * diagonal (fun i => (s i + lam)⁻¹) * Rᵀ
  have hSinv_mul : S_inv * (S + lam • (1 : Mat p p)) = 1 := by
    rw [hS_eq]; dsimp [S_inv]
    have h1 : R * diagonal s * Rᵀ + lam • (1 : Mat p p) =
        R * diagonal (fun i => s i + lam) * Rᵀ := by
      have : lam • (1 : Mat p p) = R * diagonal (fun _ => lam) * Rᵀ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hR1]
      rw [this, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
    rw [h1]
    calc (R * diagonal (fun i => (s i + lam)⁻¹) * Rᵀ) * (R * diagonal (fun i => s i + lam) * Rᵀ)
        = R * diagonal (fun i => (s i + lam)⁻¹) * (Rᵀ * R) * diagonal (fun i => s i + lam) * Rᵀ := by
          simp only [Matrix.mul_assoc]
      _ = R * (diagonal (fun i => (s i + lam)⁻¹) * diagonal (fun i => s i + lam)) * Rᵀ := by
          rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R * 1 * Rᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have : (fun i => (s i + lam)⁻¹ * (s i + lam)) = fun _ => 1 := by
            ext i; exact inv_mul_cancel₀ (by linarith [hs_nonneg i])
          rw [this, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hR1]
  have hXB_eq : X * B_P = S_inv * (c • P) := by
    calc X * B_P = 1 * (X * B_P) := (Matrix.one_mul _).symm
      _ = S_inv * (S + lam • (1 : Mat p p)) * (X * B_P) := by rw [hSinv_mul]
      _ = S_inv * ((S + lam • (1 : Mat p p)) * (X * B_P)) := by rw [Matrix.mul_assoc]
      _ = S_inv * (c • P) := by rw [hS_eq_XB]
  have htr_PXB : (Pᵀ * X * B_P).trace = (p : ℝ) - ∑ i, lam / (s i + lam) := by
    calc (Pᵀ * X * B_P).trace = (Pᵀ * (X * B_P)).trace := by rw [Matrix.mul_assoc]
      _ = ((X * B_P) * Pᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (S_inv * S).trace := by
          rw [hXB_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_smul]
      _ = (R * diagonal (fun i => s i / (s i + lam)) * Rᵀ).trace := by
          rw [hS_eq]; dsimp [S_inv]
          have hdiag : diagonal (fun i => (s i + lam)⁻¹) * diagonal s =
              diagonal (fun i => s i / (s i + lam)) := by
            rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
          congr 1
          calc (R * diagonal (fun i => (s i + lam)⁻¹) * Rᵀ) * (R * diagonal s * Rᵀ)
              = R * diagonal (fun i => (s i + lam)⁻¹) * (Rᵀ * R) * diagonal s * Rᵀ := by
                simp only [Matrix.mul_assoc]
            _ = R * (diagonal (fun i => (s i + lam)⁻¹) * diagonal s) * Rᵀ := by
                rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = R * diagonal (fun i => s i / (s i + lam)) * Rᵀ := by rw [hdiag]
      _ = ∑ i, s i / (s i + lam) := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR2, Matrix.one_mul, Matrix.trace_diagonal]
      _ = ∑ i, (1 - lam / (s i + lam)) := by
          apply Finset.sum_congr rfl; intro i _
          have hpos : s i + lam ≠ 0 := by linarith [hs_nonneg i]
          field_simp [hpos]; ring
      _ = (p : ℝ) - ∑ i, lam / (s i + lam) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
  -- Step 5: Cauchy-Schwarz on ∑ (s i + lam) and ∑ 1 / (s i + lam)
  have hsum_s : ∑ i, s i ≤ c * rho := by
    have h1 : ∑ i, s i = S.trace := by
      rw [hS_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR2, Matrix.one_mul, Matrix.trace_diagonal]
    rw [h1]
    dsimp [S]
    rw [Matrix.trace_smul, smul_eq_mul, ← mat_sq_eq_trace_mul_transpose]
    exact mul_le_mul_of_nonneg_left hP hc.le
  have hcs : (p : ℝ) ^ 2 ≤ (∑ i, (s i + lam)) * (∑ i, (s i + lam)⁻¹) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (s i + lam)) (fun i => (Real.sqrt (s i + lam))⁻¹)
    have hL : ∑ i : Fin p, Real.sqrt (s i + lam) * (Real.sqrt (s i + lam))⁻¹ = (p : ℝ) := by
      have : ∀ i : Fin p, Real.sqrt (s i + lam) * (Real.sqrt (s i + lam))⁻¹ = 1 := fun i =>
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith [hs_nonneg i])).ne'
      simp [this]
    have hR1 : ∑ i : Fin p, Real.sqrt (s i + lam) ^ 2 = ∑ i, (s i + lam) :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by linarith [hs_nonneg i])
    have hR2 : ∑ i : Fin p, ((Real.sqrt (s i + lam))⁻¹) ^ 2 = ∑ i, (s i + lam)⁻¹ :=
      Finset.sum_congr rfl fun i _ => by rw [inv_pow, Real.sq_sqrt (by linarith [hs_nonneg i])]
    rwa [hL, hR1, hR2] at h1
  have hsum_sl_pos : 0 < ∑ i, (s i + lam) :=
    Finset.sum_pos (fun i _ => by linarith [hs_nonneg i]) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hsum_sl_le : ∑ i, (s i + lam) ≤ c * rho + (p : ℝ) * lam := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hhp : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hinv_ge : (p : ℝ) / (c * rho / (p : ℝ) + lam) ≤ ∑ i, (s i + lam)⁻¹ := by
    have h1 : (p : ℝ) ^ 2 / (∑ i, (s i + lam)) ≤ ∑ i, (s i + lam)⁻¹ :=
      (div_le_iff₀ hsum_sl_pos).mpr (by linarith)
    have h2 : (p : ℝ) ^ 2 / (c * rho + (p : ℝ) * lam) ≤ (p : ℝ) ^ 2 / (∑ i, (s i + lam)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hsum_sl_pos hsum_sl_le
    have h3 : (p : ℝ) / (c * rho / (p : ℝ) + lam) = (p : ℝ) ^ 2 / (c * rho + (p : ℝ) * lam) := by
      have hden1 : c * rho / (p : ℝ) + lam ≠ 0 := by positivity
      have hden2 : c * rho + (p : ℝ) * lam ≠ 0 := by positivity
      field_simp [hhp.ne', hden1, hden2]
    linarith
  have hlam_sum : (p : ℝ) * lam / (c * rho / (p : ℝ) + lam) ≤ ∑ i, lam / (s i + lam) := by
    have h1 : ∑ i, lam / (s i + lam) = lam * ∑ i, (s i + lam)⁻¹ := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [div_eq_mul_inv]
    rw [h1]
    calc (p : ℝ) * lam / (c * rho / (p : ℝ) + lam)
        = lam * ((p : ℝ) / (c * rho / (p : ℝ) + lam)) := by ring
      _ ≤ lam * ∑ i, (s i + lam)⁻¹ := mul_le_mul_of_nonneg_left hinv_ge hlam.le
  linarith [hQ_ge, hcost_BP, htr_PXB]

set_option maxHeartbeats 800000 in
/-- Main proof assembling the matrix diagonalization, scalar rates, and optimality iff. -/
theorem main_proof : ∀ (p q r : ℕ) (_ : 0 < p) (X : Mat p q) (lam rho : ℝ),
    0 < lam → 0 < rho → ∀ (A : ℕ → Mat p r) (B : ℕ → Mat q r),
    OMA.S_mo_368780_c3.sq (A 0) ≤ rho →
    (∀ k, step X lam rho (A k) (B k) (A (k + 1))) →
    ∃ (M_inv : Mat p p), M_inv * (X * Xᵀ) = 1 ∧ (X * Xᵀ) * M_inv = 1 ∧
      let t := Matrix.trace M_inv
      let rate := |rho - lam * t| / (rho + lam * t)
      0 < t ∧ 0 ≤ rate ∧ rate < 1 ∧
      ∃ (A_star : Mat p r) (B_star : Mat q r),
        OMA.S_mo_368780_c3.sq A_star = rho ∧
        step X lam rho A_star B_star A_star ∧
        Tendsto (fun k => OMA.S_mo_368780_c3.sq (A k - A_star)) atTop (nhds 0) ∧
        Tendsto (fun k => OMA.S_mo_368780_c3.sq (B k - B_star)) atTop (nhds 0) ∧
        Tendsto (fun k => cost X lam (A k) (B k)) atTop (nhds (cost X lam A_star B_star)) ∧
        (rho ≠ lam * t →
          (∃ C : ℝ, 0 < C ∧ ∀ k,
            OMA.S_mo_368780_c3.sq (A k - A_star) ≤ C * rate ^ (2 * k) ∧
            OMA.S_mo_368780_c3.sq (B k - B_star) ≤ C * rate ^ (2 * k) ∧
            |cost X lam (A k) (B k) - cost X lam A_star B_star| ≤ C * rate ^ k) ∧
          ((∀ k, A k ≠ A_star) →
            Tendsto (fun k => OMA.S_mo_368780_c3.sq (A (k + 1) - A_star) /
              OMA.S_mo_368780_c3.sq (A k - A_star)) atTop (nhds (rate ^ 2)) ∧
            Tendsto (fun k => OMA.S_mo_368780_c3.sq (B (k + 1) - B_star) /
              OMA.S_mo_368780_c3.sq (B k - B_star)) atTop (nhds (rate ^ 2)))) ∧
        (rho = lam * t →
          ∃ C : ℝ, 0 < C ∧ ∀ k,
            OMA.S_mo_368780_c3.sq (A (k + 1) - A_star) ≤ C * OMA.S_mo_368780_c3.sq (A k - A_star) ^ 2 ∧
            OMA.S_mo_368780_c3.sq (B (k + 1) - B_star) ≤ C * OMA.S_mo_368780_c3.sq (B k - B_star) ^ 2) ∧
        ((∀ (P : Mat p r) (Q : Mat q r), OMA.S_mo_368780_c3.sq P ≤ rho →
            cost X lam A_star B_star ≤ cost X lam P Q) ↔
          ∃ c : ℝ, X * Xᵀ = c • (1 : Mat p p)) := by
  intro p q r hp X lam rho hlam hrho A B hA0 hstep
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  -- Step 1: Extract invertibility of M = X * Xᵀ from step 0
  obtain ⟨U0, V0, hU0G, hGU0, hB0, hV0H, hHV0, _⟩ := hstep 0
  let M : Mat p p := X * Xᵀ
  have hM_posDef : M.PosDef := by
    apply posDef_mul_transpose_of_ker X
    intro v hv
    have hHv : (X * B 0 * (B 0)ᵀ * Xᵀ) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    calc v = (1 : Mat p p) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (V0 * (X * B 0 * (B 0)ᵀ * Xᵀ)) *ᵥ v := by rw [hV0H]
      _ = V0 *ᵥ ((X * B 0 * (B 0)ᵀ * Xᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hHv, Matrix.mulVec_zero]
  obtain ⟨R, μ, hR1, hR2, hM_eq, hμ_pos⟩ := exists_spectral_posDef hM_posDef
  let M_inv : Mat p p := R * diagonal (fun i => (μ i)⁻¹) * Rᵀ
  let M_half : Mat p p := R * diagonal (fun i => Real.sqrt (μ i)) * Rᵀ
  let M_nhalf : Mat p p := R * diagonal (fun i => (Real.sqrt (μ i))⁻¹) * Rᵀ
  have hMinv_left : M_inv * M = 1 := by
    rw [hM_eq]; dsimp [M_inv]
    calc (R * diagonal (fun i => (μ i)⁻¹) * Rᵀ) * (R * diagonal μ * Rᵀ)
        = R * diagonal (fun i => (μ i)⁻¹) * (Rᵀ * R) * diagonal μ * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = R * (diagonal (fun i => (μ i)⁻¹) * diagonal μ) * Rᵀ := by
          rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R * 1 * Rᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have : (fun i => (μ i)⁻¹ * μ i) = fun _ => 1 := by ext i; exact inv_mul_cancel₀ (hμ_pos i).ne'
          rw [this, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hR1]
  have hMinv_right : M * M_inv = 1 := mul_eq_one_comm.mp hMinv_left
  have hMhalf_symm : M_halfᵀ = M_half := by
    dsimp [M_half]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hMnhalf_symm : M_nhalfᵀ = M_nhalf := by
    dsimp [M_nhalf]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hMhalf_nhalf : M_half * M_nhalf = 1 := by
    dsimp [M_half, M_nhalf]
    calc (R * diagonal (fun i => Real.sqrt (μ i)) * Rᵀ) * (R * diagonal (fun i => (Real.sqrt (μ i))⁻¹) * Rᵀ)
        = R * diagonal (fun i => Real.sqrt (μ i)) * (Rᵀ * R) * diagonal (fun i => (Real.sqrt (μ i))⁻¹) * Rᵀ := by
          simp only [Matrix.mul_assoc]
      _ = R * (diagonal (fun i => Real.sqrt (μ i)) * diagonal (fun i => (Real.sqrt (μ i))⁻¹)) * Rᵀ := by
          rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R * 1 * Rᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have : (fun i => Real.sqrt (μ i) * (Real.sqrt (μ i))⁻¹) = fun _ => 1 := by
            ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ_pos i)).ne'
          rw [this, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hR1]
  have hMnhalf_half : M_nhalf * M_half = 1 := mul_eq_one_comm.mp hMhalf_nhalf
  have hMhalf_sq : M_half * M_half = M := by
    rw [hM_eq]; dsimp [M_half]
    have hdiag : diagonal (fun i => Real.sqrt (μ i)) * diagonal (fun i => Real.sqrt (μ i)) = diagonal μ := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hμ_pos i).le
    calc (R * diagonal (fun i => Real.sqrt (μ i)) * Rᵀ) * (R * diagonal (fun i => Real.sqrt (μ i)) * Rᵀ)
        = R * diagonal (fun i => Real.sqrt (μ i)) * (Rᵀ * R) * diagonal (fun i => Real.sqrt (μ i)) * Rᵀ := by
          simp only [Matrix.mul_assoc]
      _ = R * (diagonal (fun i => Real.sqrt (μ i)) * diagonal (fun i => Real.sqrt (μ i))) * Rᵀ := by
          rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R * diagonal μ * Rᵀ := by rw [hdiag]
  have hMnhalf_sq : M_nhalf * M_nhalf = M_inv := by
    dsimp [M_nhalf, M_inv]
    have hdiag : diagonal (fun i => (Real.sqrt (μ i))⁻¹) * diagonal (fun i => (Real.sqrt (μ i))⁻¹) =
        diagonal (fun i => (μ i)⁻¹) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
      rw [← mul_inv, Real.mul_self_sqrt (hμ_pos i).le]
    calc (R * diagonal (fun i => (Real.sqrt (μ i))⁻¹) * Rᵀ) * (R * diagonal (fun i => (Real.sqrt (μ i))⁻¹) * Rᵀ)
        = R * diagonal (fun i => (Real.sqrt (μ i))⁻¹) * (Rᵀ * R) * diagonal (fun i => (Real.sqrt (μ i))⁻¹) * Rᵀ := by
          simp only [Matrix.mul_assoc]
      _ = R * (diagonal (fun i => (Real.sqrt (μ i))⁻¹) * diagonal (fun i => (Real.sqrt (μ i))⁻¹)) * Rᵀ := by
          rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R * diagonal (fun i => (μ i)⁻¹) * Rᵀ := by rw [hdiag]
  let Q_X : Mat q p := Xᵀ * M_nhalf
  have hQX_orth : Q_Xᵀ * Q_X = 1 := by
    dsimp [Q_X]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hMnhalf_symm]
    calc M_nhalf * X * (Xᵀ * M_nhalf) = M_nhalf * M * M_nhalf := by simp only [M, Matrix.mul_assoc]
      _ = M_nhalf * (M_half * M_half) * M_nhalf := by rw [hMhalf_sq]
      _ = (M_nhalf * M_half) * (M_half * M_nhalf) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMnhalf_half, hMhalf_nhalf, Matrix.mul_one]
  have hXQX : X * Q_X = M_half := by
    dsimp [Q_X]
    calc X * (Xᵀ * M_nhalf) = M * M_nhalf := by simp only [M, Matrix.mul_assoc]
      _ = (M_half * M_half) * M_nhalf := by rw [hMhalf_sq]
      _ = M_half * (M_half * M_nhalf) := by rw [Matrix.mul_assoc]
      _ = M_half := by rw [hMhalf_nhalf, Matrix.mul_one]
  have ht_eq : M_inv.trace = ∑ i, (μ i)⁻¹ := by
    dsimp [M_inv]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR2, Matrix.one_mul, Matrix.trace_diagonal]
  have ht_pos : 0 < M_inv.trace := by
    rw [ht_eq]; exact Finset.sum_pos (fun i _ => inv_pos.mpr (hμ_pos i)) Finset.univ_nonempty
  -- Step 2: Show U_0 = M_half * A 0 has U_0 * U_0ᵀ PosDef
  let U_0 : Mat p r := M_half * A 0
  have hU0_posDef : (U_0 * U_0ᵀ).PosDef := by
    apply posDef_mul_transpose_of_ker U_0
    intro v hv
    have hGB0 : (Xᵀ * A 0 * (A 0)ᵀ * X + lam • (1 : Mat q q)) * B 0 = Xᵀ * A 0 := by
      rw [hB0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGU0, Matrix.one_mul]
    have hXB0 : (U_0 * U_0ᵀ + lam • (1 : Mat p p)) * (M_nhalf * X * B 0) = U_0 := by
      have h1 : M_nhalf * X * ((Xᵀ * A 0 * (A 0)ᵀ * X + lam • (1 : Mat q q)) * B 0) =
          M_nhalf * X * (Xᵀ * A 0) := congrArg (M_nhalf * X * ·) hGB0
      have hRHS : M_nhalf * X * (Xᵀ * A 0) = U_0 := by
        calc M_nhalf * X * (Xᵀ * A 0) = M_nhalf * M * A 0 := by simp only [M, Matrix.mul_assoc]
          _ = M_nhalf * (M_half * M_half) * A 0 := by rw [hMhalf_sq]
          _ = (M_nhalf * M_half) * U_0 := by dsimp [U_0]; simp only [Matrix.mul_assoc]
          _ = U_0 := by rw [hMnhalf_half, Matrix.one_mul]
      have hLHS : M_nhalf * X * ((Xᵀ * A 0 * (A 0)ᵀ * X + lam • (1 : Mat q q)) * B 0) =
          (U_0 * U_0ᵀ + lam • (1 : Mat p p)) * (M_nhalf * X * B 0) := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
          Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        congr 1
        have hUT : U_0ᵀ = (A 0)ᵀ * M_half := by
          dsimp [U_0]; rw [Matrix.transpose_mul, hMhalf_symm]
        calc M_nhalf * X * (Xᵀ * A 0 * (A 0)ᵀ * X * B 0)
            = M_nhalf * M * A 0 * (A 0)ᵀ * ((1 : Mat p p) * (X * B 0)) := by
              rw [Matrix.one_mul]; simp only [M, Matrix.mul_assoc]
          _ = (M_nhalf * M_half) * M_half * A 0 * (A 0)ᵀ * ((M_half * M_nhalf) * (X * B 0)) := by
              rw [← hMhalf_sq, hMhalf_nhalf]; simp only [Matrix.mul_assoc]
          _ = U_0 * U_0ᵀ * (M_nhalf * X * B 0) := by
              rw [hMnhalf_half, Matrix.one_mul, hUT]; dsimp [U_0]; simp only [Matrix.mul_assoc]
      rw [hLHS, hRHS] at h1; exact h1
    have hT0 : (M_nhalf * X * B 0)ᵀ *ᵥ ((U_0 * U_0ᵀ + lam • (1 : Mat p p)) *ᵥ v) = 0 := by
      have h1 : (U_0 * U_0ᵀ + lam • (1 : Mat p p))ᵀ = U_0 * U_0ᵀ + lam • (1 : Mat p p) := by
        simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul]
      rw [Matrix.mulVec_mulVec, ← h1, ← Matrix.transpose_mul, hXB0, hv]
    have hlamv : (U_0 * U_0ᵀ + lam • (1 : Mat p p)) *ᵥ v = lam • v := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero, zero_add]
    rw [hlamv, Matrix.mulVec_smul] at hT0
    have hMXB : (M_nhalf * X * B 0)ᵀ *ᵥ v = 0 := (smul_eq_zero.mp hT0).resolve_left hlam.ne'
    have hHmv : (X * B 0 * (B 0)ᵀ * Xᵀ) *ᵥ (M_nhalf *ᵥ v) = 0 := by
      have h1 : (B 0)ᵀ *ᵥ (Xᵀ *ᵥ (M_nhalf *ᵥ v)) = 0 := by
        have heq : (M_nhalf * X * B 0)ᵀ = (B 0)ᵀ * Xᵀ * M_nhalf := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hMnhalf_symm, Matrix.mul_assoc]
        rw [heq] at hMXB
        simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hMXB
      calc (X * B 0 * (B 0)ᵀ * Xᵀ) *ᵥ (M_nhalf *ᵥ v)
          = (X * B 0) *ᵥ ((B 0)ᵀ *ᵥ (Xᵀ *ᵥ (M_nhalf *ᵥ v))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.mulVec_zero]
    have hmv0 : M_nhalf *ᵥ v = 0 := by
      calc M_nhalf *ᵥ v = (V0 * (X * B 0 * (B 0)ᵀ * Xᵀ)) *ᵥ (M_nhalf *ᵥ v) := by
            rw [hV0H, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hHmv, Matrix.mulVec_zero]
    calc v = (M_half * M_nhalf) *ᵥ v := by rw [hMhalf_nhalf, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hmv0, Matrix.mulVec_zero]
  obtain ⟨P, e₀, hP1, hP2, hU0_eq, he₀_pos⟩ := exists_spectral_posDef hU0_posDef
  let σ₀ : Fin p → ℝ := fun i => Real.sqrt (e₀ i)
  have hσ₀_pos : ∀ i, 0 < σ₀ i := fun i => Real.sqrt_pos.mpr (he₀_pos i)
  let W : Mat p r := P * diagonal (fun i => (σ₀ i)⁻¹) * Pᵀ * U_0
  have hW : W * Wᵀ = 1 := by
    have hWT : Wᵀ = U_0ᵀ * P * diagonal (fun i => (σ₀ i)⁻¹) * Pᵀ := by
      dsimp [W]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    rw [hWT]; dsimp [W]
    calc P * diagonal (fun i => (σ₀ i)⁻¹) * Pᵀ * U_0 * (U_0ᵀ * P * diagonal (fun i => (σ₀ i)⁻¹) * Pᵀ)
        = P * diagonal (fun i => (σ₀ i)⁻¹) * Pᵀ * (U_0 * U_0ᵀ) * P * diagonal (fun i => (σ₀ i)⁻¹) * Pᵀ := by
          simp only [Matrix.mul_assoc]
      _ = P * diagonal (fun i => (σ₀ i)⁻¹) * (Pᵀ * P) * diagonal e₀ * (Pᵀ * P) * diagonal (fun i => (σ₀ i)⁻¹) * Pᵀ := by
          rw [hU0_eq]; simp only [Matrix.mul_assoc]
      _ = P * (diagonal (fun i => (σ₀ i)⁻¹) * diagonal e₀ * diagonal (fun i => (σ₀ i)⁻¹)) * Pᵀ := by
          rw [hP2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * 1 * Pᵀ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          have : (fun i => (σ₀ i)⁻¹ * e₀ i * (σ₀ i)⁻¹) = fun _ => 1 := by
            ext i; dsimp [σ₀]
            have hne : Real.sqrt (e₀ i) ≠ 0 := (Real.sqrt_pos.mpr (he₀_pos i)).ne'
            have hsq : Real.sqrt (e₀ i) * Real.sqrt (e₀ i) = e₀ i := Real.mul_self_sqrt (he₀_pos i).le
            field_simp [hne]; linarith
          rw [this, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hP1]
  have hA0_form : A 0 = M_nhalf * P * diagonal σ₀ * Pᵀ * W := by
    dsimp [W, U_0]
    have hdiag : diagonal σ₀ * diagonal (fun i => (σ₀ i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have : (fun i => σ₀ i * (σ₀ i)⁻¹) = fun _ => 1 := by ext i; exact mul_inv_cancel₀ (hσ₀_pos i).ne'
      rw [this, Matrix.diagonal_one]
    calc A 0 = (M_nhalf * M_half) * A 0 := by rw [hMnhalf_half, Matrix.one_mul]
      _ = M_nhalf * (P * 1 * Pᵀ) * (M_half * A 0) := by
          rw [Matrix.mul_one, hP1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M_nhalf * P * (diagonal σ₀ * diagonal (fun i => (σ₀ i)⁻¹)) * Pᵀ * (M_half * A 0) := by
          rw [hdiag]; simp only [Matrix.mul_assoc]
      _ = M_nhalf * P * diagonal σ₀ * (Pᵀ * P) * diagonal (fun i => (σ₀ i)⁻¹) * Pᵀ * (M_half * A 0) := by
          rw [hP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M_nhalf * P * diagonal σ₀ * Pᵀ * (P * diagonal (fun i => (σ₀ i)⁻¹) * Pᵀ * (M_half * A 0)) := by
          simp only [Matrix.mul_assoc]
  -- Step 3: Define weights c i and verify c i > 0 and ∑ c i = M_inv.trace
  let c : Fin p → ℝ := fun i => ((M_nhalf * P)ᵀ * (M_nhalf * P)) i i
  have hc_pos : ∀ i, 0 < c i := by
    intro i
    dsimp [c]
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    have hge : 0 ≤ ∑ j, (M_nhalf * P) j i * (M_nhalf * P) j i :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg _
    refine lt_of_le_of_ne hge (Ne.symm ?_)
    intro h0
    have hcol : ∀ j, (M_nhalf * P) j i = 0 := fun j =>
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)).mp h0 j (Finset.mem_univ j))
    have h1 : (Pᵀ * M_half * (M_nhalf * P)) i i = 1 := by
      have : Pᵀ * M_half * (M_nhalf * P) = 1 := by
        calc Pᵀ * M_half * (M_nhalf * P) = Pᵀ * (M_half * M_nhalf) * P := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hMhalf_nhalf, Matrix.mul_one, hP2]
      rw [this]; simp
    rw [Matrix.mul_apply] at h1
    have h2 : ∑ j, (Pᵀ * M_half) i j * (M_nhalf * P) j i = 0 := by
      apply Finset.sum_eq_zero; intro j _; rw [hcol j, mul_zero]
    linarith
  have hc_sum : ∑ i, c i = M_inv.trace := by
    change ((M_nhalf * P)ᵀ * (M_nhalf * P)).trace = M_inv.trace
    rw [Matrix.transpose_mul, hMnhalf_symm, Matrix.trace_mul_comm]
    calc (M_nhalf * P * (Pᵀ * M_nhalf)).trace = (M_nhalf * (P * Pᵀ) * M_nhalf).trace := by
          simp only [Matrix.mul_assoc]
      _ = M_inv.trace := by rw [hP1, Matrix.mul_one, hMnhalf_sq]
  -- Step 4: Construct scalar recurrence (σ, d) matching (A, B) by induction
  let σ_next : (Fin p → ℝ) → (Fin p → ℝ) := fun s =>
    let Sraw := ∑ i, c i * (s i + lam / s i) ^ 2
    let dk := max 1 (Real.sqrt (Sraw / rho))
    fun i => (s i + lam / s i) / dk
  let σ : ℕ → Fin p → ℝ := fun k => Nat.rec σ₀ (fun _ s => σ_next s) k
  let d : ℕ → ℝ := fun k =>
    max 1 (Real.sqrt ((∑ i, c i * (σ k i + lam / σ k i) ^ 2) / rho))
  have hσ_pos_all : ∀ k i, 0 < σ k i := by
    intro k
    induction k with
    | zero => exact hσ₀_pos
    | succ k ih =>
      intro i
      change 0 < (σ k i + lam / σ k i) / d k
      have hdpos : 0 < d k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      exact div_pos (add_pos (ih i) (div_pos hlam (ih i))) hdpos
  have hσ_step : ∀ k,
      1 ≤ d k ∧
      (∀ i, σ (k + 1) i = (σ k i + lam / σ k i) / d k) ∧
      ∑ i, c i * (σ (k + 1) i) ^ 2 ≤ rho ∧
      (d k = 1 ∨ ∑ i, c i * (σ (k + 1) i) ^ 2 = rho) := by
    intro k
    refine ⟨le_max_left _ _, fun _ => rfl, ?_, ?_⟩
    · let Sraw := ∑ i, c i * (σ k i + lam / σ k i) ^ 2
      have hSraw_nn : 0 ≤ Sraw := Finset.sum_nonneg fun i _ => mul_nonneg (hc_pos i).le (sq_nonneg _)
      have hd_pos : 0 < d k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hsum : ∑ i, c i * (σ (k + 1) i) ^ 2 = Sraw / (d k) ^ 2 := by
        have hrec : ∀ i, σ (k + 1) i = (σ k i + lam / σ k i) / d k := fun _ => rfl
        dsimp [Sraw]
        simp_rw [hrec, div_pow, ← mul_div_assoc, ← Finset.sum_div]
      rw [hsum, div_le_iff₀ (pow_pos hd_pos 2)]
      have h1 : Real.sqrt (Sraw / rho) ≤ d k := le_max_right _ _
      have h2 : Sraw / rho ≤ (d k) ^ 2 := by
        calc Sraw / rho = (Real.sqrt (Sraw / rho)) ^ 2 := (Real.sq_sqrt (div_nonneg hSraw_nn hrho.le)).symm
          _ ≤ (d k) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      linarith [(div_le_iff₀ hrho).mp h2]
    · let Sraw := ∑ i, c i * (σ k i + lam / σ k i) ^ 2
      have hSraw_nn : 0 ≤ Sraw := Finset.sum_nonneg fun i _ => mul_nonneg (hc_pos i).le (sq_nonneg _)
      by_cases h1 : Real.sqrt (Sraw / rho) ≤ 1
      · left; exact max_eq_left h1
      · right
        push Not at h1
        have hd_eq : d k = Real.sqrt (Sraw / rho) := max_eq_right h1.le
        have hsum : ∑ i, c i * (σ (k + 1) i) ^ 2 = Sraw / (d k) ^ 2 := by
          have hrec : ∀ i, σ (k + 1) i = (σ k i + lam / σ k i) / d k := fun _ => rfl
          dsimp [Sraw]
          simp_rw [hrec, div_pow, ← mul_div_assoc, ← Finset.sum_div]
        rw [hsum, hd_eq, Real.sq_sqrt (div_nonneg hSraw_nn hrho.le)]
        have hSpos : 0 < Sraw := by
          by_contra hle; push Not at hle
          have h0 : Sraw = 0 := le_antisymm hle hSraw_nn
          rw [h0, zero_div, Real.sqrt_zero] at h1; linarith
        field_simp [hrho.ne', hSpos.ne']
  -- Prove by induction that A k and B k match the diagonal form!
  have hAB_form : ∀ k,
      A k = M_nhalf * P * diagonal (σ k) * Pᵀ * W ∧
      B k = Q_X * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by
    have hstep_B : ∀ k, A k = M_nhalf * P * diagonal (σ k) * Pᵀ * W →
        B k = Q_X * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by
      intro k hAk
      obtain ⟨Uk, Vk, hUG, hGU, hBk, _, _, _⟩ := hstep k
      let B_cand := Q_X * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W
      have hXTA : Xᵀ * A k = Q_X * P * diagonal (σ k) * Pᵀ * W := by
        rw [hAk]; dsimp [Q_X]; simp only [Matrix.mul_assoc]
      have hGB_cand : (Xᵀ * A k * (A k)ᵀ * X + lam • (1 : Mat q q)) * B_cand = Xᵀ * A k := by
        have hAT : (Xᵀ * A k)ᵀ = Wᵀ * P * diagonal (σ k) * Pᵀ * Q_Xᵀ := by
          rw [hXTA]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
        have hXX : Xᵀ * A k * (A k)ᵀ * X = Q_X * P * diagonal (fun i => (σ k i) ^ 2) * Pᵀ * Q_Xᵀ := by
          have h1 : Xᵀ * A k * (A k)ᵀ * X = (Xᵀ * A k) * (Xᵀ * A k)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
          have hdiag : diagonal (σ k) * diagonal (σ k) = diagonal (fun i => (σ k i) ^ 2) := by
            rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
          rw [h1, hAT, hXTA]
          calc Q_X * P * diagonal (σ k) * Pᵀ * W * (Wᵀ * P * diagonal (σ k) * Pᵀ * Q_Xᵀ)
              = Q_X * P * diagonal (σ k) * Pᵀ * (W * Wᵀ) * P * diagonal (σ k) * Pᵀ * Q_Xᵀ := by
                simp only [Matrix.mul_assoc]
            _ = Q_X * P * diagonal (σ k) * (Pᵀ * P) * diagonal (σ k) * Pᵀ * Q_Xᵀ := by
                rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Q_X * P * (diagonal (σ k) * diagonal (σ k)) * Pᵀ * Q_Xᵀ := by
                rw [hP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Q_X * P * diagonal (fun i => (σ k i) ^ 2) * Pᵀ * Q_Xᵀ := by rw [hdiag]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hXX]
        have hterm1 : (Q_X * P * diagonal (fun i => (σ k i) ^ 2) * Pᵀ * Q_Xᵀ) * B_cand =
            Q_X * P * diagonal (fun i => (σ k i) ^ 3 / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by
          dsimp [B_cand]
          have hdiag : diagonal (fun i => (σ k i) ^ 2) *
              diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) =
              diagonal (fun i => (σ k i) ^ 3 / ((σ k i) ^ 2 + lam)) := by
            rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
          calc Q_X * P * diagonal (fun i => (σ k i) ^ 2) * Pᵀ * Q_Xᵀ *
                (Q_X * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W)
              = Q_X * P * diagonal (fun i => (σ k i) ^ 2) * Pᵀ * (Q_Xᵀ * Q_X) *
                P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by
                simp only [Matrix.mul_assoc]
            _ = Q_X * P * diagonal (fun i => (σ k i) ^ 2) * (Pᵀ * P) *
                diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by
                rw [hQX_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Q_X * P * (diagonal (fun i => (σ k i) ^ 2) *
                diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam))) * Pᵀ * W := by
                rw [hP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Q_X * P * diagonal (fun i => (σ k i) ^ 3 / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by rw [hdiag]
        have hterm2 : lam • B_cand =
            Q_X * P * diagonal (fun i => lam * σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by
          dsimp [B_cand]
          have hsmul : lam • diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) =
              diagonal (fun i => lam * σ k i / ((σ k i) ^ 2 + lam)) := by
            rw [smul_diagonal_eq]; congr 1; ext i; ring
          rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, hsmul]
        have hdiag_add : diagonal (fun i => (σ k i) ^ 3 / ((σ k i) ^ 2 + lam)) +
            diagonal (fun i => lam * σ k i / ((σ k i) ^ 2 + lam)) = diagonal (σ k) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
            have hden : (σ k i) ^ 2 + lam ≠ 0 := by positivity
            field_simp [hden]
          · simp [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij]
        rw [hterm1, hterm2, hXTA]
        simp only [← Matrix.add_mul, ← Matrix.mul_add, hdiag_add]
      calc B k = Uk * (Xᵀ * A k) := by rw [hBk, Matrix.mul_assoc]
        _ = Uk * ((Xᵀ * A k * (A k)ᵀ * X + lam • (1 : Mat q q)) * B_cand) := by rw [hGB_cand]
        _ = (Uk * (Xᵀ * A k * (A k)ᵀ * X + lam • (1 : Mat q q))) * B_cand := by rw [← Matrix.mul_assoc]
        _ = B_cand := by rw [hUG, Matrix.one_mul]
    have hA_all : ∀ k, A k = M_nhalf * P * diagonal (σ k) * Pᵀ * W := by
      intro k
      induction k with
      | zero => exact hA0_form
      | succ k ih =>
        have hBk := hstep_B k ih
        obtain ⟨_, Vk, _, _, _, hVH, _, d_act, hd_ge, hVXB, hsq_le, hdisj⟩ := hstep k
        let A_raw := M_nhalf * P * diagonal (fun i => σ k i + lam / σ k i) * Pᵀ * W
        have hXB : X * B k = M_half * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by
          rw [hBk]
          calc X * (Q_X * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W)
              = (X * Q_X) * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by
                simp only [Matrix.mul_assoc]
            _ = M_half * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by rw [hXQX]
        have hH : X * B k * (B k)ᵀ * Xᵀ =
            M_half * P * diagonal (fun i => (σ k i / ((σ k i) ^ 2 + lam)) ^ 2) * Pᵀ * M_half := by
          have h1 : X * B k * (B k)ᵀ * Xᵀ = (X * B k) * (X * B k)ᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          have hT : (X * B k)ᵀ = Wᵀ * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * M_half := by
            rw [hXB]
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              hMhalf_symm, Matrix.mul_assoc]
          have hdiag : diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) *
              diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) =
              diagonal (fun i => (σ k i / ((σ k i) ^ 2 + lam)) ^ 2) := by
            rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
          rw [h1, hT, hXB]
          calc M_half * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W *
                (Wᵀ * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * M_half)
              = M_half * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * (W * Wᵀ) *
                P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * M_half := by
                simp only [Matrix.mul_assoc]
            _ = M_half * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * (Pᵀ * P) *
                diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * M_half := by
                rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = M_half * P * (diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) *
                diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam))) * Pᵀ * M_half := by
                rw [hP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = M_half * P * diagonal (fun i => (σ k i / ((σ k i) ^ 2 + lam)) ^ 2) * Pᵀ * M_half := by rw [hdiag]
        have hHA : (X * B k * (B k)ᵀ * Xᵀ) * A_raw = X * B k := by
          rw [hH, hXB]; dsimp [A_raw]
          have hdiag : diagonal (fun i => (σ k i / ((σ k i) ^ 2 + lam)) ^ 2) *
              diagonal (fun i => σ k i + lam / σ k i) =
              diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) := by
            rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
            have hsi : σ k i ≠ 0 := (hσ_pos_all k i).ne'
            have hden : (σ k i) ^ 2 + lam ≠ 0 := by positivity
            field_simp [hsi, hden]
          calc M_half * P * diagonal (fun i => (σ k i / ((σ k i) ^ 2 + lam)) ^ 2) * Pᵀ * M_half *
                (M_nhalf * P * diagonal (fun i => σ k i + lam / σ k i) * Pᵀ * W)
              = M_half * P * diagonal (fun i => (σ k i / ((σ k i) ^ 2 + lam)) ^ 2) * Pᵀ *
                (M_half * M_nhalf) * P * diagonal (fun i => σ k i + lam / σ k i) * Pᵀ * W := by
                simp only [Matrix.mul_assoc]
            _ = M_half * P * diagonal (fun i => (σ k i / ((σ k i) ^ 2 + lam)) ^ 2) * (Pᵀ * P) *
                diagonal (fun i => σ k i + lam / σ k i) * Pᵀ * W := by
                rw [hMhalf_nhalf, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = M_half * P * (diagonal (fun i => (σ k i / ((σ k i) ^ 2 + lam)) ^ 2) *
                diagonal (fun i => σ k i + lam / σ k i)) * Pᵀ * W := by
                rw [hP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = M_half * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam)) * Pᵀ * W := by rw [hdiag]
        have hAraw_eq : A_raw = d_act • A (k + 1) := by
          calc A_raw = (Vk * (X * B k * (B k)ᵀ * Xᵀ)) * A_raw := by rw [hVH, Matrix.one_mul]
            _ = Vk * ((X * B k * (B k)ᵀ * Xᵀ) * A_raw) := by rw [Matrix.mul_assoc]
            _ = Vk * X * B k := by rw [hHA, Matrix.mul_assoc]
            _ = d_act • A (k + 1) := hVXB
        have hsq_raw : OMA.S_mo_368780_c3.sq A_raw = ∑ i, c i * (σ k i + lam / σ k i) ^ 2 :=
          mat_sq_weighted_diag M_nhalf P (fun i => σ k i + lam / σ k i) W hP1 hW
        have hd_eq : d_act = d k := by
          have hsq1 : OMA.S_mo_368780_c3.sq A_raw = d_act ^ 2 * OMA.S_mo_368780_c3.sq (A (k + 1)) := by
            rw [hAraw_eq, mat_sq_smul]
          have hd_pos : 0 < d_act := lt_of_lt_of_le zero_lt_one hd_ge
          rcases hdisj with hd1 | hsq_rho
          · have hle : OMA.S_mo_368780_c3.sq A_raw ≤ rho := by
              rw [hsq1, hd1]; simpa using hsq_le
            have hsqrt_le : Real.sqrt ((∑ i, c i * (σ k i + lam / σ k i) ^ 2) / rho) ≤ 1 := by
              rw [← hsq_raw, Real.sqrt_le_one]
              exact (div_le_one hrho).mpr hle
            dsimp [d]; rw [hd1, max_eq_left hsqrt_le]
          · have hsq_eq : (∑ i, c i * (σ k i + lam / σ k i) ^ 2) / rho = d_act ^ 2 := by
              rw [← hsq_raw, hsq1, hsq_rho, mul_div_cancel_right₀ _ hrho.ne']
            have hsqrt_eq : Real.sqrt ((∑ i, c i * (σ k i + lam / σ k i) ^ 2) / rho) = d_act := by
              rw [hsq_eq, Real.sqrt_sq hd_pos.le]
            dsimp [d]; rw [hsqrt_eq, max_eq_right hd_ge]
        have hd_pos : 0 < d k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        rw [hd_eq] at hAraw_eq
        have hAk1 : A (k + 1) = (d k)⁻¹ • A_raw := by
          rw [hAraw_eq, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]
        rw [hAk1]; dsimp [A_raw]
        have hsmul : (d k)⁻¹ • diagonal (fun i => σ k i + lam / σ k i) = diagonal (σ (k + 1)) := by
          rw [smul_diagonal_eq]; congr 1; ext i
          change (d k)⁻¹ * (σ k i + lam / σ k i) = (σ k i + lam / σ k i) / d k
          ring
        rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, hsmul]
    exact fun k => ⟨hA_all k, hstep_B k (hA_all k)⟩
  -- Step 5: Define A_star, B_star and relate all norms/costs to scalar quantities
  let t := M_inv.trace
  let rate := |rho - lam * t| / (rho + lam * t)
  let u_star := Real.sqrt (rho / t)
  have hu_pos : 0 < u_star := Real.sqrt_pos.mpr (div_pos hrho ht_pos)
  have hu_sq : u_star ^ 2 = rho / t := Real.sq_sqrt (div_pos hrho ht_pos).le
  let A_star : Mat p r := M_nhalf * P * diagonal (fun _ : Fin p => u_star) * Pᵀ * W
  let B_star : Mat q r := Q_X * P * diagonal (fun _ : Fin p => u_star / (u_star ^ 2 + lam)) * Pᵀ * W
  have hsq_Astar : OMA.S_mo_368780_c3.sq A_star = rho := by
    rw [mat_sq_weighted_diag M_nhalf P (fun _ => u_star) W hP1 hW, ← Finset.sum_mul]
    change (∑ i, c i) * u_star ^ 2 = rho
    rw [hc_sum, hu_sq, mul_div_cancel₀ _ ht_pos.ne']
  -- Check step X lam rho A_star B_star A_star
  have hstep_star : step X lam rho A_star B_star A_star := by
    have hXTA : Xᵀ * A_star = u_star • (Q_X * W) := by
      dsimp [A_star, Q_X]
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      calc Xᵀ * (M_nhalf * P * Pᵀ * W) = Xᵀ * M_nhalf * (P * Pᵀ) * W := by simp only [Matrix.mul_assoc]
        _ = Xᵀ * M_nhalf * W := by rw [hP1, Matrix.mul_one]
    have hB_simp : B_star = (u_star / (u_star ^ 2 + lam)) • (Q_X * W) := by
      dsimp [B_star]
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.smul_mul]
      congr 1
      calc Q_X * P * Pᵀ * W = Q_X * (P * Pᵀ) * W := by simp only [Matrix.mul_assoc]
        _ = Q_X * W := by rw [hP1, Matrix.mul_one]
    have hA_simp : A_star = u_star • (M_nhalf * W) := by
      dsimp [A_star]
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.smul_mul]
      congr 1
      calc M_nhalf * P * Pᵀ * W = M_nhalf * (P * Pᵀ) * W := by simp only [Matrix.mul_assoc]
        _ = M_nhalf * W := by rw [hP1, Matrix.mul_one]
    have hG_star : Xᵀ * A_star * A_starᵀ * X + lam • (1 : Mat q q) =
        u_star ^ 2 • (Q_X * Q_Xᵀ) + lam • (1 : Mat q q) := by
      have h1 : Xᵀ * A_star * A_starᵀ * X = (Xᵀ * A_star) * (Xᵀ * A_star)ᵀ := by
        symm
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [h1, hXTA, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.transpose_mul]
      congr 1
      have hqq : Q_X * W * (Wᵀ * Q_Xᵀ) = Q_X * Q_Xᵀ := by
        calc Q_X * W * (Wᵀ * Q_Xᵀ) = Q_X * (W * Wᵀ) * Q_Xᵀ := by simp only [Matrix.mul_assoc]
          _ = Q_X * Q_Xᵀ := by rw [hW, Matrix.mul_one]
      rw [hqq, pow_two]
    let U_star : Mat q q := lam⁻¹ • (1 : Mat q q) - (u_star ^ 2 / (lam * (u_star ^ 2 + lam))) • (Q_X * Q_Xᵀ)
    have hQQ_sq : (Q_X * Q_Xᵀ) * (Q_X * Q_Xᵀ) = Q_X * Q_Xᵀ := by
      calc (Q_X * Q_Xᵀ) * (Q_X * Q_Xᵀ) = Q_X * (Q_Xᵀ * Q_X) * Q_Xᵀ := by simp only [Matrix.mul_assoc]
        _ = Q_X * Q_Xᵀ := by rw [hQX_orth, Matrix.mul_one]
    have hUG_star : U_star * (Xᵀ * A_star * A_starᵀ * X + lam • (1 : Mat q q)) = 1 := by
      rw [hG_star]; dsimp [U_star]
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul]
      simp only [Matrix.one_mul, Matrix.mul_one, hQQ_sq, smul_smul]
      have h1 : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam.ne'
      have h2 : lam⁻¹ * u_star ^ 2 - (u_star ^ 2 / (lam * (u_star ^ 2 + lam)) * u_star ^ 2 +
          u_star ^ 2 / (lam * (u_star ^ 2 + lam)) * lam) = 0 := by
        have hd : u_star ^ 2 + lam ≠ 0 := by positivity
        field_simp [hlam.ne', hd]; ring
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      rw [h1, one_mul]
      have h2' : (lam⁻¹ * u_star ^ 2 - (u_star ^ 2 / (lam * (u_star ^ 2 + lam)) * u_star ^ 2 +
          u_star ^ 2 / (lam * (u_star ^ 2 + lam)) * lam)) * (Q_X * Q_Xᵀ) i j = 0 := by
        rw [h2, zero_mul]
      linarith
    have hGU_star : (Xᵀ * A_star * A_starᵀ * X + lam • (1 : Mat q q)) * U_star = 1 :=
      mul_eq_one_comm.mp hUG_star
    have hB_eq_star : B_star = U_star * Xᵀ * A_star := by
      rw [Matrix.mul_assoc, hXTA, hB_simp]; dsimp [U_star]
      rw [Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, smul_smul, smul_smul]
      have hQQW : (Q_X * Q_Xᵀ) * (Q_X * W) = Q_X * W := by
        calc (Q_X * Q_Xᵀ) * (Q_X * W) = Q_X * (Q_Xᵀ * Q_X) * W := by simp only [Matrix.mul_assoc]
          _ = Q_X * W := by rw [hQX_orth, Matrix.mul_one]
      rw [hQQW, ← sub_smul]
      congr 1
      have hd : u_star ^ 2 + lam ≠ 0 := by positivity
      field_simp [hlam.ne', hd]; ring
    have hXB_star : X * B_star = (u_star / (u_star ^ 2 + lam)) • (M_half * W) := by
      rw [hB_simp, Matrix.mul_smul, ← Matrix.mul_assoc, hXQX]
    have hH_star : X * B_star * B_starᵀ * Xᵀ = (u_star / (u_star ^ 2 + lam)) ^ 2 • M := by
      have h1 : X * B_star * B_starᵀ * Xᵀ = (X * B_star) * (X * B_star)ᵀ := by
        symm
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [h1, hXB_star, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.transpose_mul, hMhalf_symm]
      have hMW : M_half * W * (Wᵀ * M_half) = M := by
        calc M_half * W * (Wᵀ * M_half) = M_half * (W * Wᵀ) * M_half := by simp only [Matrix.mul_assoc]
          _ = M := by rw [hW, Matrix.mul_one, hMhalf_sq]
      rw [hMW]
      congr 1
      ring
    let cH := (u_star / (u_star ^ 2 + lam)) ^ 2
    have hcH_pos : 0 < cH := by positivity
    let V_star : Mat p p := cH⁻¹ • M_inv
    have hVH_star : V_star * (X * B_star * B_starᵀ * Xᵀ) = 1 := by
      rw [hH_star]; dsimp [V_star]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hcH_pos.ne', one_smul, hMinv_left]
    have hHV_star : (X * B_star * B_starᵀ * Xᵀ) * V_star = 1 :=
      mul_eq_one_comm.mp hVH_star
    refine ⟨U_star, V_star, hUG_star, hGU_star, hB_eq_star, hVH_star, hHV_star,
      (u_star ^ 2 + lam) / u_star ^ 2, ?_, ?_, hsq_Astar.le, Or.inr hsq_Astar⟩
    · rw [le_div_iff₀ (pow_pos hu_pos 2)]; linarith
    · rw [Matrix.mul_assoc, hXB_star, hA_simp]; dsimp [V_star, cH]
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
      have hMM : M_inv * (M_half * W) = M_nhalf * W := by
        rw [← Matrix.mul_assoc, ← hMnhalf_sq, Matrix.mul_assoc M_nhalf M_nhalf M_half, hMnhalf_half, Matrix.mul_one]
      rw [hMM]
      congr 1
      have hd : u_star ^ 2 + lam ≠ 0 := by positivity
      field_simp [hu_pos.ne', hd]
  -- Step 6: Express sq (A k - A_star), sq (B k - B_star), and cost via scalar sequences
  have hsq_A_diff : ∀ k, OMA.S_mo_368780_c3.sq (A k - A_star) = ∑ i, c i * (σ k i - u_star) ^ 2 := by
    intro k
    have hdiff : A k - A_star = M_nhalf * P * diagonal (fun i => σ k i - u_star) * Pᵀ * W := by
      rw [(hAB_form k).1]; dsimp [A_star]
      simp only [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rw [hdiff]
    exact mat_sq_weighted_diag M_nhalf P (fun i => σ k i - u_star) W hP1 hW
  have hsq_B_diff : ∀ k, OMA.S_mo_368780_c3.sq (B k - B_star) =
      ∑ i, (σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) ^ 2 := by
    intro k
    have hdiff : B k - B_star =
        Q_X * P * diagonal (fun i => σ k i / ((σ k i) ^ 2 + lam) - u_star / (u_star ^ 2 + lam)) * Pᵀ * W := by
      rw [(hAB_form k).2]; dsimp [B_star]
      simp only [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rw [hdiff]
    exact mat_sq_orth_diag Q_X P _ W hQX_orth hP1 hP2 hW
  have hcost_k : ∀ k, cost X lam (A k) (B k) = (r : ℝ) - (p : ℝ) + ∑ i, lam / ((σ k i) ^ 2 + lam) := by
    intro k
    rw [(hAB_form k).1, (hAB_form k).2]
    exact cost_of_diag_form X lam hlam M_half M_nhalf Q_X P W (σ k) hXQX hQX_orth
      (by rw [hMnhalf_symm, hMnhalf_half]) hP1 hP2 hW
  have hcost_star : cost X lam A_star B_star = (r : ℝ) - (p : ℝ) + ∑ _i : Fin p, lam / (u_star ^ 2 + lam) :=
    cost_of_diag_form X lam hlam M_half M_nhalf Q_X P W (fun _ => u_star) hXQX hQX_orth
      (by rw [hMnhalf_symm, hMnhalf_half]) hP1 hP2 hW
  have hcost_diff : ∀ k, cost X lam (A k) (B k) - cost X lam A_star B_star =
      ∑ i, (lam / ((σ k i) ^ 2 + lam) - lam / (u_star ^ 2 + lam)) := by
    intro k; rw [hcost_k k, hcost_star, Finset.sum_sub_distrib]; ring
  -- Step 7: Apply scalar_rates
  have hσ0_le : ∑ i, c i * (σ 0 i) ^ 2 ≤ rho := by
    have h1 : OMA.S_mo_368780_c3.sq (A 0) = ∑ i, c i * (σ 0 i) ^ 2 := by
      rw [(hAB_form 0).1]
      exact mat_sq_weighted_diag M_nhalf P (σ 0) W hP1 hW
    linarith
  have hsr := scalar_rates hp hlam hrho c hc_pos σ d hσ₀_pos hσ0_le hσ_step
  simp only [hc_sum] at hsr
  obtain ⟨hV_lim, hB_lim, hC_lim, hlin, hquad_rate⟩ := hsr
  -- Step 8: Global optimality iff
  have hopt_iff : (∀ (P' : Mat p r) (Q' : Mat q r), OMA.S_mo_368780_c3.sq P' ≤ rho →
      cost X lam A_star B_star ≤ cost X lam P' Q') ↔ ∃ c0 : ℝ, X * Xᵀ = c0 • (1 : Mat p p) := by
    constructor
    · -- → direction: contrapositive using eigenvalues μ of M = X * Xᵀ
      intro hopt
      by_contra hno
      push Not at hno
      have hnot_eq : ∃ i₁ i₂ : Fin p, μ i₁ ≠ μ i₂ := by
        by_contra hall
        push Not at hall
        let c0 := μ ⟨0, hp⟩
        apply hno c0
        change M = c0 • (1 : Mat p p)
        rw [hM_eq]
        have hμ_eq : μ = fun _ => c0 := funext fun i => hall i ⟨0, hp⟩
        rw [hμ_eq, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hR1]
      obtain ⟨j₁, j₂, hjne⟩ := hnot_eq
      have hlt_ex : ∃ i₁ i₂ : Fin p, μ i₂ < μ i₁ := by
        rcases lt_or_gt_of_ne hjne with h | h
        · exact ⟨j₂, j₁, h⟩
        · exact ⟨j₁, j₂, h⟩
      obtain ⟨i₁, i₂, hμ_lt⟩ := hlt_ex
      have hi12 : i₁ ≠ i₂ := fun h => by rw [h] at hμ_lt; exact lt_irrefl _ hμ_lt
      let D := u_star ^ 2 + lam
      have hD_pos : 0 < D := by positivity
      let s_star : Fin p → ℝ := fun i => u_star ^ 2 / μ i
      have hs_pos : ∀ i, 0 < s_star i := fun i => div_pos (pow_pos hu_pos 2) (hμ_pos i)
      have hμ1_pos : 0 < μ i₁ := hμ_pos i₁
      have hμ2_pos : 0 < μ i₂ := hμ_pos i₂
      let ε := min (s_star i₂ / 2) (D * (μ i₁ - μ i₂) / (4 * μ i₁ * μ i₂))
      have hpos4 : 0 < 4 * μ i₁ * μ i₂ := mul_pos (mul_pos (by norm_num) hμ1_pos) hμ2_pos
      have hε_pos : 0 < ε := lt_min (by linarith [hs_pos i₂]) (div_pos (mul_pos hD_pos (by linarith)) hpos4)
      have hε_lt_s2 : ε < s_star i₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith [hs_pos i₂])
      have hε_lt_quad : 2 * μ i₁ * μ i₂ * ε < D * (μ i₁ - μ i₂) := by
        have h1 : ε ≤ D * (μ i₁ - μ i₂) / (4 * μ i₁ * μ i₂) := min_le_right _ _
        have h2 : 4 * μ i₁ * μ i₂ * ε ≤ D * (μ i₁ - μ i₂) := (le_div_iff₀ hpos4).mp h1 |> fun h => by linarith
        have hpos2 : 0 < 2 * μ i₁ * μ i₂ * ε := mul_pos (mul_pos (mul_pos (by norm_num) hμ1_pos) hμ2_pos) hε_pos
        linarith
      let s : Fin p → ℝ := fun i =>
        if i = i₁ then s_star i₁ + ε else if i = i₂ then s_star i₂ - ε else s_star i
      have hs_pos' : ∀ i, 0 < s i := by
        intro i; dsimp [s]
        split_ifs with h1 h2
        · linarith [hs_pos i₁]
        · linarith [hε_lt_s2]
        · exact hs_pos i
      let σ_pert : Fin p → ℝ := fun i => Real.sqrt (μ i * s i)
      let P_pert : Mat p r := M_nhalf * R * diagonal σ_pert * Rᵀ * W
      let Q_pert : Mat q r := Q_X * R * diagonal (fun i => σ_pert i / ((σ_pert i) ^ 2 + lam)) * Rᵀ * W
      have hsq_Ppert : OMA.S_mo_368780_c3.sq P_pert = rho := by
        rw [mat_sq_weighted_diag M_nhalf R σ_pert W hR1 hW]
        have hMR : (M_nhalf * R)ᵀ * (M_nhalf * R) = diagonal (fun i => (μ i)⁻¹) := by
          rw [Matrix.transpose_mul, hMnhalf_symm, Matrix.mul_assoc, ← Matrix.mul_assoc M_nhalf M_nhalf R,
            hMnhalf_sq]
          dsimp [M_inv]
          calc Rᵀ * (R * diagonal (fun i => (μ i)⁻¹) * Rᵀ * R)
              = (Rᵀ * R) * diagonal (fun i => (μ i)⁻¹) * (Rᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = diagonal (fun i => (μ i)⁻¹) := by rw [hR2, Matrix.one_mul, Matrix.mul_one]
        rw [hMR]
        have hterm : ∀ i, diagonal (fun j => (μ j)⁻¹) i i * (σ_pert i) ^ 2 = s i := by
          intro i
          simp only [Matrix.diagonal_apply_eq]
          dsimp [σ_pert]
          rw [Real.sq_sqrt (mul_pos (hμ_pos i) (hs_pos' i)).le]
          field_simp [(hμ_pos i).ne']
        simp_rw [hterm]
        have hsum_s : ∑ i, s i = ∑ i, s_star i := by
          have h1 : ∀ i, s i = s_star i + (if i = i₁ then ε else 0) - (if i = i₂ then ε else 0) := by
            intro i; dsimp [s]
            by_cases h1 : i = i₁
            · subst h1; simp [hi12]
            · by_cases h2 : i = i₂
              · subst h2; simp [h1]
              · simp [h1, h2]
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          simp
        rw [hsum_s]
        calc ∑ i, s_star i = u_star ^ 2 * ∑ i, (μ i)⁻¹ := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp [s_star]; ring
          _ = u_star ^ 2 * t := by rw [← ht_eq]
          _ = rho := by rw [hu_sq, div_mul_cancel₀ _ ht_pos.ne']
      have hcost_Ppert : cost X lam P_pert Q_pert =
          (r : ℝ) - (p : ℝ) + ∑ i, lam / (μ i * s i + lam) := by
        have h1 : cost X lam P_pert Q_pert = (r : ℝ) - (p : ℝ) + ∑ i, lam / ((σ_pert i) ^ 2 + lam) :=
          cost_of_diag_form X lam hlam M_half M_nhalf Q_X R W σ_pert hXQX hQX_orth
            (by rw [hMnhalf_symm, hMnhalf_half]) hR1 hR2 hW
        rw [h1]
        congr 1
        apply Finset.sum_congr rfl; intro i _
        rw [Real.sq_sqrt (mul_pos (hμ_pos i) (hs_pos' i)).le]
      have hstrict : cost X lam P_pert Q_pert < cost X lam A_star B_star := by
        rw [hcost_Ppert, hcost_star]
        have hdiff_sum : (∑ i, lam / (μ i * s i + lam)) - (∑ _i : Fin p, lam / (u_star ^ 2 + lam)) =
            (lam / (D + μ i₁ * ε) + lam / (D - μ i₂ * ε) - 2 * lam / D) := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ i, lam / (μ i * s i + lam) - lam / D =
              (if i = i₁ then lam / (D + μ i₁ * ε) - lam / D else 0) +
              (if i = i₂ then lam / (D - μ i₂ * ε) - lam / D else 0) := by
            intro i
            by_cases h1 : i = i₁
            · rw [h1, if_pos rfl, if_neg hi12, add_zero]
              have hms : μ i₁ * s i₁ + lam = D + μ i₁ * ε := by
                dsimp [s, s_star, D]; rw [if_pos rfl]; field_simp [(hμ_pos i₁).ne']; ring
              rw [hms]
            · by_cases h2 : i = i₂
              · rw [h2, if_neg (Ne.symm hi12), if_pos rfl, zero_add]
                have hms : μ i₂ * s i₂ + lam = D - μ i₂ * ε := by
                  dsimp [s, s_star, D]; rw [if_neg (Ne.symm hi12), if_pos rfl]
                  field_simp [(hμ_pos i₂).ne']; ring
                rw [hms]
              · rw [if_neg h1, if_neg h2, add_zero]
                have hms : μ i * s i + lam = D := by
                  dsimp [s, s_star, D]; rw [if_neg h1, if_neg h2]; field_simp [(hμ_pos i).ne']
                rw [hms, sub_self]
          have h1 : ∀ i, lam / (μ i * s i + lam) - lam / (u_star ^ 2 + lam) =
              (if i = i₁ then lam / (D + μ i₁ * ε) - lam / D else 0) +
              (if i = i₂ then lam / (D - μ i₂ * ε) - lam / D else 0) := hterm
          simp_rw [h1, Finset.sum_add_distrib]
          simp; ring
        have hD1 : 0 < D + μ i₁ * ε := by positivity
        have hD2 : 0 < D - μ i₂ * ε := by
          have : μ i₂ * ε < μ i₂ * s_star i₂ := mul_lt_mul_of_pos_left hε_lt_s2 (hμ_pos i₂)
          have hms : μ i₂ * s_star i₂ = u_star ^ 2 := mul_div_cancel₀ _ (hμ_pos i₂).ne'
          dsimp [D]; linarith
        have hneg : lam / (D + μ i₁ * ε) + lam / (D - μ i₂ * ε) - 2 * lam / D < 0 := by
          have hident : lam / (D + μ i₁ * ε) + lam / (D - μ i₂ * ε) - 2 * lam / D =
              -(lam * ε * (D * (μ i₁ - μ i₂) - 2 * μ i₁ * μ i₂ * ε)) /
                (D * (D + μ i₁ * ε) * (D - μ i₂ * ε)) := by
            rw [div_add_div _ _ hD1.ne' hD2.ne', div_sub_div _ _ (mul_ne_zero hD1.ne' hD2.ne') hD_pos.ne']
            congr 1 <;> ring
          rw [hident]
          exact div_neg_of_neg_of_pos
            (neg_lt_zero.mpr (mul_pos (mul_pos hlam hε_pos) (sub_pos.mpr hε_lt_quad)))
            (by positivity)
        linarith
      linarith [hopt P_pert Q_pert hsq_Ppert.le]
    · -- ← direction: X * Xᵀ = c0 • 1 implies global optimality
      rintro ⟨c0, hXc0⟩
      have hc0_pos : 0 < c0 := by
        have h1 := congrArg (fun N : Mat p p => N ⟨0, hp⟩ ⟨0, hp⟩) hXc0
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at h1
        have h2 : 0 < (X * Xᵀ) ⟨0, hp⟩ ⟨0, hp⟩ := by
          have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM_posDef).2 (x := Pi.single ⟨0, hp⟩ (1 : ℝ)) (by
            intro h; have := congrFun h ⟨0, hp⟩; simp at this)
          simpa [M, dotProduct, Matrix.mulVec, Pi.single_apply] using hpos
        linarith
      have hMinv_c0 : M_inv = c0⁻¹ • (1 : Mat p p) := by
        apply matrix_inv_unique_right hMinv_left
        change (X * Xᵀ) * (c0⁻¹ • (1 : Mat p p)) = 1
        rw [hXc0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
          mul_inv_cancel₀ hc0_pos.ne', one_smul]
      have ht_c0 : t = (p : ℝ) / c0 := by
        dsimp [t]; rw [hMinv_c0, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
        simp only [Fintype.card_fin]; ring
      have hu2_c0 : u_star ^ 2 = c0 * rho / (p : ℝ) := by
        rw [hu_sq, ht_c0]
        have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
        field_simp [hp_ne, hc0_pos.ne']
      intro P' Q' hP'
      have hlb := cost_ge_of_isotropic hp hlam hrho hc0_pos hXc0 P' Q' hP'
      rw [hcost_star]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu2_c0]
      rw [← mul_div_assoc]
      exact hlb
  -- Step 9: Assemble the final existential witness
  have hrate_nonneg : 0 ≤ rate := div_nonneg (abs_nonneg _) (by positivity)
  have hrate_lt1 : rate < 1 := by
    dsimp [rate]; rw [div_lt_one (by positivity), abs_lt]
    constructor <;> linarith [mul_pos hlam ht_pos]
  refine ⟨M_inv, hMinv_left, hMinv_right, ht_pos, hrate_nonneg, hrate_lt1,
    A_star, B_star, hsq_Astar, hstep_star, ?_, ?_, ?_, ?_, ?_, hopt_iff⟩
  · simpa [hsq_A_diff] using hV_lim
  · simpa [hsq_B_diff] using hB_lim
  · have h1 := hC_lim.add_const (cost X lam A_star B_star)
    rw [zero_add] at h1
    refine h1.congr fun k => ?_
    linarith [hcost_diff k]
  · intro hne
    obtain ⟨⟨C, hC_pos, hC⟩, hrat⟩ := hlin hne
    refine ⟨⟨C, hC_pos, fun k => ?_⟩, ?_⟩
    · rw [hsq_A_diff k, hsq_B_diff k, hcost_diff k]
      exact hC k
    · intro hAne
      have hVne : ∀ k, ∑ i, c i * (σ k i - u_star) ^ 2 ≠ 0 := by
        intro k
        rw [← hsq_A_diff k]
        exact (mat_sq_pos_of_ne_zero (sub_ne_zero.mpr (hAne k))).ne'
      obtain ⟨hA_r, hB_r⟩ := hrat hVne
      exact ⟨by simpa [hsq_A_diff] using hA_r, by simpa [hsq_B_diff] using hB_r⟩
  · intro heq
    obtain ⟨C, hC_pos, hC⟩ := hquad_rate heq
    refine ⟨C, hC_pos, fun k => ?_⟩
    rw [hsq_A_diff (k + 1), hsq_A_diff k, hsq_B_diff (k + 1), hsq_B_diff k]
    exact hC k

end
end OMA.P_mo_368780_c3

theorem OMA.solution : type_of% @OMA.S_mo_368780_c3.main :=
  OMA.P_mo_368780_c3.main_proof
