import OMAStatements.S_mo_450236_c3

/-!
Proof of OMA.S_mo_450236_c3.main (MathOverflow 450236).
The coordinate model definitions in the statement are reused from mo-450236-c2.
Part 1 proves the exact implicit characterization of all admissible curvatures
via spectral decomposition of the flat, spherical, and hyperbolic Gram matrices.
Part 2 exhibits the integer-distance strict metric with distances (2,4,4,3,3,5),
whose admissible curvatures are exactly {-∞, κ} with κ > 0, and proves that
cos (√κ) is a root of an irreducible quintic over ℚ with exactly three real
roots and Galois group S_5, hence not solvable by radicals in ℂ.
Part 3 constructs a 5-parameter hyperbolic family with exponentially decaying
sixth distance offset and proves that no nonzero 7-variable real polynomial
vanishes across all strict 4-point metrics and their negative curvatures.
-/

open Matrix Polynomial OMA.S_mo_450236_c3

namespace OMA.P_mo_450236_c3

noncomputable def flatGram(d : Distances) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2

lemma metric_nonneg {d : Distances} (hd : IsFourMetric d) (i j : Fin 4) : 0 ≤ d i j := by
  by_cases h : i = j
  · subst h; rw [hd.1]
  · exact le_of_lt (hd.2.1 i j h)

lemma det_fin4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
               M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
               M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
               M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
               M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue]
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  ring

lemma cayleyMenger_det_eq (d : Distances) (hd : IsFourMetric d) :
    (cayleyMenger d).det = 8 * (flatGram d).det := by
  have hdiag := hd.1
  have hsym := hd.2.2.1
  rw [Matrix.det_fin_three, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, det_fin4_eq, Matrix.submatrix_apply, Fin.isValue]
  have s0 : (0 : Fin 5).succAbove = ![1, 2, 3, 4] := by ext i; fin_cases i <;> rfl
  have s1 : (1 : Fin 5).succAbove = ![0, 2, 3, 4] := by ext i; fin_cases i <;> rfl
  have s2 : (2 : Fin 5).succAbove = ![0, 1, 3, 4] := by ext i; fin_cases i <;> rfl
  have s3 : (3 : Fin 5).succAbove = ![0, 1, 2, 4] := by ext i; fin_cases i <;> rfl
  have s4 : (4 : Fin 5).succAbove = ![0, 1, 2, 3] := by ext i; fin_cases i <;> rfl
  have c00 : cayleyMenger d 0 0 = 0 := rfl
  have c01 : cayleyMenger d 0 1 = 1 := rfl
  have c02 : cayleyMenger d 0 2 = 1 := rfl
  have c03 : cayleyMenger d 0 3 = 1 := rfl
  have c04 : cayleyMenger d 0 4 = 1 := rfl
  have c10 : cayleyMenger d 1 0 = 1 := rfl
  have c20 : cayleyMenger d 2 0 = 1 := rfl
  have c30 : cayleyMenger d 3 0 = 1 := rfl
  have c40 : cayleyMenger d 4 0 = 1 := rfl
  have c11 : cayleyMenger d 1 1 = d 0 0 ^ 2 := rfl
  have c12 : cayleyMenger d 1 2 = d 0 1 ^ 2 := rfl
  have c13 : cayleyMenger d 1 3 = d 0 2 ^ 2 := rfl
  have c14 : cayleyMenger d 1 4 = d 0 3 ^ 2 := rfl
  have c21 : cayleyMenger d 2 1 = d 1 0 ^ 2 := rfl
  have c22 : cayleyMenger d 2 2 = d 1 1 ^ 2 := rfl
  have c23 : cayleyMenger d 2 3 = d 1 2 ^ 2 := rfl
  have c24 : cayleyMenger d 2 4 = d 1 3 ^ 2 := rfl
  have c31 : cayleyMenger d 3 1 = d 2 0 ^ 2 := rfl
  have c32 : cayleyMenger d 3 2 = d 2 1 ^ 2 := rfl
  have c33 : cayleyMenger d 3 3 = d 2 2 ^ 2 := rfl
  have c34 : cayleyMenger d 3 4 = d 2 3 ^ 2 := rfl
  have c41 : cayleyMenger d 4 1 = d 3 0 ^ 2 := rfl
  have c42 : cayleyMenger d 4 2 = d 3 1 ^ 2 := rfl
  have c43 : cayleyMenger d 4 3 = d 3 2 ^ 2 := rfl
  have c44 : cayleyMenger d 4 4 = d 3 3 ^ 2 := rfl
  simp only [s0, s1, s2, s3, s4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 4).succ = (3 : Fin 5) from rfl,
    show (3 : Fin 4).succ = (4 : Fin 5) from rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
    c00, c01, c02, c03, c04, c10, c20, c30, c40,
    c11, c12, c13, c14, c21, c22, c23, c24, c31, c32, c33, c34, c41, c42, c43, c44,
    flatGram,
    hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]
  ring

lemma det_sub_hermitian_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (t : ℝ) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det = ∏ i : Fin n, (t - hA.eigenvalues i) := by
  set U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary.1
  have hUU : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hsub : t • (1 : Matrix (Fin n) (Fin n) ℝ) - A =
      U * Matrix.diagonal (fun i => t - hA.eigenvalues i) * Uᵀ := by
    have hdiag_t : Matrix.diagonal (fun _ : Fin n => t) = t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    have h1 : t • (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => t) * Uᵀ := by
      rw [hdiag_t, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    conv_lhs => rw [h1, hspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
    Matrix.det_one, one_mul, Matrix.det_diagonal]

lemma det_add_hermitian_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (t : ℝ) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ) + A).det = ∏ i : Fin n, (t + hA.eigenvalues i) := by
  have h := det_sub_hermitian_eq A hA (-t)
  have hlhs : (-t) • (1 : Matrix (Fin n) (Fin n) ℝ) - A = -(t • 1 + A) := by
    ext i j; simp [neg_smul]; ring
  rw [hlhs, Matrix.det_neg] at h
  have hrhs : (∏ i : Fin n, (-t - hA.eigenvalues i)) = (-1 : ℝ) ^ n * ∏ i : Fin n, (t + hA.eigenvalues i) := by
    have : ∀ i : Fin n, -t - hA.eigenvalues i = (-1) * (t + hA.eigenvalues i) := fun i => by ring
    simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hrhs, Fintype.card_fin] at h
  have hne : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  exact mul_left_cancel₀ hne h

lemma det_fin3_poly (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) :
    let l := hA.eigenvalues
    l 0 + l 1 + l 2 = A 0 0 + A 1 1 + A 2 2 ∧
    l 0 * l 1 + l 0 * l 2 + l 1 * l 2 =
      (A 0 0 * A 1 1 - A 0 1 ^ 2) + (A 0 0 * A 2 2 - A 0 2 ^ 2) + (A 1 1 * A 2 2 - A 1 2 ^ 2) ∧
    l 0 * l 1 * l 2 = A.det := by
  have hsym : ∀ i j, A j i = A i j := fun i j => by
    have := congr_fun (congr_fun hA.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hpoly : ∀ t : ℝ,
      (t - hA.eigenvalues 0) * (t - hA.eigenvalues 1) * (t - hA.eigenvalues 2) =
      t ^ 3 - (A 0 0 + A 1 1 + A 2 2) * t ^ 2 +
      ((A 0 0 * A 1 1 - A 0 1 ^ 2) + (A 0 0 * A 2 2 - A 0 2 ^ 2) + (A 1 1 * A 2 2 - A 1 2 ^ 2)) * t -
      A.det := by
    intro t
    have h := det_sub_hermitian_eq A hA t
    rw [Fin.prod_univ_three] at h
    rw [← h, Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, hsym 0 1, hsym 0 2, hsym 1 2]
    norm_num [Fin.ext_iff]
    ring
  have h0 := hpoly 0
  have h1 := hpoly 1
  have hm1 := hpoly (-1)
  refine ⟨by linarith, by linarith, by linarith⟩

lemma flatModel_iff_cayleyMenger_det_eq_zero {d : Distances} (hd : IsFourMetric d) :
    flatModel d ↔ (cayleyMenger d).det = 0 := by
  rw [cayleyMenger_det_eq d hd]
  constructor
  · rintro ⟨x, y, hxy⟩
    have hG : ∀ i j : Fin 3, flatGram d i j =
        (x i.succ - x 0) * (x j.succ - x 0) + (y i.succ - y 0) * (y j.succ - y 0) := by
      intro i j
      have h0i := hxy 0 i.succ
      have h0j := hxy 0 j.succ
      have hij := hxy i.succ j.succ
      dsimp [flatGram]
      linarith
    have hdet : (flatGram d).det = 0 := by
      rw [Matrix.det_fin_three]
      simp only [hG]
      ring
    linarith
  · intro hdet16
    have hdet : (flatGram d).det = 0 := by linarith
    have hG : (flatGram d).IsHermitian := by
      ext i j
      simp [Matrix.conjTranspose_apply, flatGram, hd.2.2.1 i.succ j.succ]
      ring
    obtain ⟨he1, he2, he3⟩ := det_fin3_poly (flatGram d) hG
    set l := hG.eigenvalues
    have htr : 0 ≤ flatGram d 0 0 + flatGram d 1 1 + flatGram d 2 2 := by
      simp only [flatGram, hd.1]
      nlinarith [sq_nonneg (d 0 1), sq_nonneg (d 0 2), sq_nonneg (d 0 3)]
    have hminor : ∀ i j : Fin 3, 0 ≤ flatGram d i i * flatGram d j j - flatGram d i j ^ 2 := by
      intro i j
      simp only [flatGram, hd.1]
      have h1 := hd.2.2.2 0 i.succ j.succ
      have h2 := hd.2.2.2 i.succ 0 j.succ
      have h3 := hd.2.2.2 i.succ j.succ 0
      rw [hd.2.2.1 i.succ 0] at h2 h3
      rw [hd.2.2.1 j.succ 0] at h3
      have hnn1 := metric_nonneg hd 0 i.succ
      have hnn2 := metric_nonneg hd 0 j.succ
      have hnn3 := metric_nonneg hd i.succ j.succ
      have hfac : (d 0 i.succ ^ 2 + d 0 i.succ ^ 2 - 0 ^ 2) / 2 *
          ((d 0 j.succ ^ 2 + d 0 j.succ ^ 2 - 0 ^ 2) / 2) -
          ((d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2) ^ 2 =
          (d 0 i.succ + d 0 j.succ + d i.succ j.succ) *
          (d 0 i.succ + d 0 j.succ - d i.succ j.succ) *
          (d 0 i.succ - d 0 j.succ + d i.succ j.succ) *
          (-d 0 i.succ + d 0 j.succ + d i.succ j.succ) / 4 := by ring
      rw [hfac]
      have ha1 : 0 ≤ d 0 i.succ + d 0 j.succ + d i.succ j.succ := by linarith
      have ha2 : 0 ≤ d 0 i.succ + d 0 j.succ - d i.succ j.succ := by linarith
      have ha3 : 0 ≤ d 0 i.succ - d 0 j.succ + d i.succ j.succ := by linarith
      have ha4 : 0 ≤ -d 0 i.succ + d 0 j.succ + d i.succ j.succ := by linarith
      have : 0 ≤ (d 0 i.succ + d 0 j.succ + d i.succ j.succ) *
          (d 0 i.succ + d 0 j.succ - d i.succ j.succ) *
          (d 0 i.succ - d 0 j.succ + d i.succ j.succ) *
          (-d 0 i.succ + d 0 j.succ + d i.succ j.succ) := by
        positivity
      linarith
    have he1' : 0 ≤ l 0 + l 1 + l 2 := by linarith
    have he2' : 0 ≤ l 0 * l 1 + l 0 * l 2 + l 1 * l 2 := by
      linarith [hminor 0 1, hminor 0 2, hminor 1 2]
    have he3' : l 0 * l 1 * l 2 = 0 := by linarith
    set U : Matrix (Fin 3) (Fin 3) ℝ := hG.eigenvectorUnitary.1
    have hspec : ∀ a b : Fin 3, flatGram d a b =
        l 0 * U a 0 * U b 0 + l 1 * U a 1 * U b 1 + l 2 * U a 2 * U b 2 := by
      intro a b
      have h := hG.spectral_theorem
      have h' := congr_fun (congr_fun h a) b
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h'
      simpa [U, l, mul_assoc, mul_left_comm, mul_comm] using h'
    have mkFlat : ∀ (p q r : Fin 3), l r = 0 → 0 ≤ l p → 0 ≤ l q →
        (∀ a b : Fin 3, flatGram d a b = l p * U a p * U b p + l q * U a q * U b q) →
        flatModel d := by
      intro p q r _ hlp hlq hgram
      refine ⟨Fin.cases 0 (fun i => Real.sqrt (l p) * U i p),
              Fin.cases 0 (fun i => Real.sqrt (l q) * U i q), ?_⟩
      intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · simp [hd.1]
      · simp only [Fin.cases_zero, Fin.cases_succ, zero_sub, neg_sq]
        have hgb := hgram b b
        simp only [flatGram, hd.1] at hgb
        calc (Real.sqrt (l p) * U b p) ^ 2 + (Real.sqrt (l q) * U b q) ^ 2
            = Real.sqrt (l p) ^ 2 * (U b p * U b p) + Real.sqrt (l q) ^ 2 * (U b q * U b q) := by ring
          _ = l p * U b p * U b p + l q * U b q * U b q := by
              rw [Real.sq_sqrt hlp, Real.sq_sqrt hlq]; ring
          _ = d 0 b.succ ^ 2 := by linarith
      · simp only [Fin.cases_zero, Fin.cases_succ, sub_zero]
        have hga := hgram a a
        simp only [flatGram, hd.1] at hga
        rw [hd.2.2.1 a.succ 0]
        calc (Real.sqrt (l p) * U a p) ^ 2 + (Real.sqrt (l q) * U a q) ^ 2
            = Real.sqrt (l p) ^ 2 * (U a p * U a p) + Real.sqrt (l q) ^ 2 * (U a q * U a q) := by ring
          _ = l p * U a p * U a p + l q * U a q * U a q := by
              rw [Real.sq_sqrt hlp, Real.sq_sqrt hlq]; ring
          _ = d 0 a.succ ^ 2 := by linarith
      · simp only [Fin.cases_succ]
        have hga := hgram a a
        have hgb := hgram b b
        have hgab := hgram a b
        simp only [flatGram, hd.1] at hga hgb hgab
        have hsq : (Real.sqrt (l p) * U a p - Real.sqrt (l p) * U b p) ^ 2 +
            (Real.sqrt (l q) * U a q - Real.sqrt (l q) * U b q) ^ 2 =
            (l p * U a p * U a p + l q * U a q * U a q) +
            (l p * U b p * U b p + l q * U b q * U b q) -
            2 * (l p * U a p * U b p + l q * U a q * U b q) := by
          have hp := Real.sq_sqrt hlp
          have hq := Real.sq_sqrt hlq
          calc (Real.sqrt (l p) * U a p - Real.sqrt (l p) * U b p) ^ 2 +
               (Real.sqrt (l q) * U a q - Real.sqrt (l q) * U b q) ^ 2
              = Real.sqrt (l p) ^ 2 * (U a p - U b p) ^ 2 +
                Real.sqrt (l q) ^ 2 * (U a q - U b q) ^ 2 := by ring
            _ = l p * (U a p - U b p) ^ 2 + l q * (U a q - U b q) ^ 2 := by rw [hp, hq]
            _ = _ := by ring
        linarith
    rcases mul_eq_zero.mp he3' with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact mkFlat 1 2 0 h0 (by nlinarith) (by nlinarith) (fun a b => by rw [hspec a b, h0]; ring)
      · exact mkFlat 0 2 1 h1 (by nlinarith) (by nlinarith) (fun a b => by rw [hspec a b, h1]; ring)
    · exact mkFlat 0 1 2 h2 (by nlinarith) (by nlinarith) (fun a b => by rw [hspec a b, h2]; ring)

lemma cos_gram3_det (a b c : ℝ) :
    1 + 2 * Real.cos a * Real.cos b * Real.cos c -
      Real.cos a ^ 2 - Real.cos b ^ 2 - Real.cos c ^ 2 =
    4 * Real.sin ((a + b + c) / 2) * Real.sin ((a + b - c) / 2) *
      Real.sin ((a - b + c) / 2) * Real.sin ((-a + b + c) / 2) := by
  have h1 : ∀ x y : ℝ, 2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
    intro x y
    rw [Real.cos_sub, Real.cos_add]; ring
  have e1 := h1 ((a + b + c) / 2) ((a + b - c) / 2)
  have e2 := h1 ((a - b + c) / 2) ((-a + b + c) / 2)
  have ha1 : (a + b + c) / 2 - (a + b - c) / 2 = c := by ring
  have ha2 : (a + b + c) / 2 + (a + b - c) / 2 = a + b := by ring
  have ha3 : (a - b + c) / 2 - (-a + b + c) / 2 = a - b := by ring
  have ha4 : (a - b + c) / 2 + (-a + b + c) / 2 = c := by ring
  rw [ha1, ha2] at e1
  rw [ha3, ha4] at e2
  have hprod : 4 * Real.sin ((a + b + c) / 2) * Real.sin ((a + b - c) / 2) *
      Real.sin ((a - b + c) / 2) * Real.sin ((-a + b + c) / 2) =
      (Real.cos c - Real.cos (a + b)) * (Real.cos (a - b) - Real.cos c) := by
    linear_combination (2 * Real.sin ((a - b + c) / 2) * Real.sin ((-a + b + c) / 2)) * e1 +
      (Real.cos c - Real.cos (a + b)) * e2
  rw [hprod, Real.cos_add, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

lemma cosh_gram3_det (a b c : ℝ) :
    1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
      Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 =
    4 * Real.sinh ((a + b + c) / 2) * Real.sinh ((a + b - c) / 2) *
      Real.sinh ((a - b + c) / 2) * Real.sinh ((-a + b + c) / 2) := by
  have h1 : ∀ x y : ℝ, 2 * Real.sinh x * Real.sinh y = Real.cosh (x + y) - Real.cosh (x - y) := by
    intro x y
    rw [Real.cosh_add, Real.cosh_sub]; ring
  have e1 := h1 ((a + b + c) / 2) ((a + b - c) / 2)
  have e2 := h1 ((a - b + c) / 2) ((-a + b + c) / 2)
  have ha1 : (a + b + c) / 2 - (a + b - c) / 2 = c := by ring
  have ha2 : (a + b + c) / 2 + (a + b - c) / 2 = a + b := by ring
  have ha3 : (a - b + c) / 2 - (-a + b + c) / 2 = a - b := by ring
  have ha4 : (a - b + c) / 2 + (-a + b + c) / 2 = c := by ring
  rw [ha1, ha2] at e1
  rw [ha3, ha4] at e2
  have hprod : 4 * Real.sinh ((a + b + c) / 2) * Real.sinh ((a + b - c) / 2) *
      Real.sinh ((a - b + c) / 2) * Real.sinh ((-a + b + c) / 2) =
      (Real.cosh (a + b) - Real.cosh c) * (Real.cosh c - Real.cosh (a - b)) := by
    linear_combination (2 * Real.sinh ((a - b + c) / 2) * Real.sinh ((-a + b + c) / 2)) * e1 +
      (Real.cosh (a + b) - Real.cosh c) * e2
  rw [hprod, Real.cosh_add, Real.cosh_sub]
  nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.cosh_sq_sub_sinh_sq b]

lemma det_fin4_expand (A : Matrix (Fin 4) (Fin 4) ℝ) (hsym : ∀ i j, A j i = A i j)
    (hdiag : ∀ i, A i i = 1) (t : ℝ) :
    (t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - A).det =
    t ^ 4 - 4 * t ^ 3 +
      ((1 - A 0 1 ^ 2) + (1 - A 0 2 ^ 2) + (1 - A 0 3 ^ 2) +
       (1 - A 1 2 ^ 2) + (1 - A 1 3 ^ 2) + (1 - A 2 3 ^ 2)) * t ^ 2 -
      ((1 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 1 ^ 2 - A 0 2 ^ 2 - A 1 2 ^ 2) +
       (1 + 2 * A 0 1 * A 0 3 * A 1 3 - A 0 1 ^ 2 - A 0 3 ^ 2 - A 1 3 ^ 2) +
       (1 + 2 * A 0 2 * A 0 3 * A 2 3 - A 0 2 ^ 2 - A 0 3 ^ 2 - A 2 3 ^ 2) +
       (1 + 2 * A 1 2 * A 1 3 * A 2 3 - A 1 2 ^ 2 - A 1 3 ^ 2 - A 2 3 ^ 2)) * t +
      A.det := by
  rw [det_fin4_eq, det_fin4_eq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
    hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3]
  norm_num [Fin.ext_iff]
  ring

lemma det_fin4_poly_coeffs (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsHermitian)
    (hdiag : ∀ i, A i i = 1) :
    let l := hA.eigenvalues
    l 0 + l 1 + l 2 + l 3 = 4 ∧
    l 0 * l 1 + l 0 * l 2 + l 0 * l 3 + l 1 * l 2 + l 1 * l 3 + l 2 * l 3 =
      (1 - A 0 1 ^ 2) + (1 - A 0 2 ^ 2) + (1 - A 0 3 ^ 2) +
      (1 - A 1 2 ^ 2) + (1 - A 1 3 ^ 2) + (1 - A 2 3 ^ 2) ∧
    l 0 * l 1 * l 2 + l 0 * l 1 * l 3 + l 0 * l 2 * l 3 + l 1 * l 2 * l 3 =
      (1 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 1 ^ 2 - A 0 2 ^ 2 - A 1 2 ^ 2) +
      (1 + 2 * A 0 1 * A 0 3 * A 1 3 - A 0 1 ^ 2 - A 0 3 ^ 2 - A 1 3 ^ 2) +
      (1 + 2 * A 0 2 * A 0 3 * A 2 3 - A 0 2 ^ 2 - A 0 3 ^ 2 - A 2 3 ^ 2) +
      (1 + 2 * A 1 2 * A 1 3 * A 2 3 - A 1 2 ^ 2 - A 1 3 ^ 2 - A 2 3 ^ 2) ∧
    l 0 * l 1 * l 2 * l 3 = A.det := by
  have hsym : ∀ i j, A j i = A i j := fun i j => by
    have := congr_fun (congr_fun hA.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hpoly : ∀ t : ℝ,
      (t - hA.eigenvalues 0) * (t - hA.eigenvalues 1) *
      (t - hA.eigenvalues 2) * (t - hA.eigenvalues 3) =
      t ^ 4 - 4 * t ^ 3 +
      ((1 - A 0 1 ^ 2) + (1 - A 0 2 ^ 2) + (1 - A 0 3 ^ 2) +
       (1 - A 1 2 ^ 2) + (1 - A 1 3 ^ 2) + (1 - A 2 3 ^ 2)) * t ^ 2 -
      ((1 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 1 ^ 2 - A 0 2 ^ 2 - A 1 2 ^ 2) +
       (1 + 2 * A 0 1 * A 0 3 * A 1 3 - A 0 1 ^ 2 - A 0 3 ^ 2 - A 1 3 ^ 2) +
       (1 + 2 * A 0 2 * A 0 3 * A 2 3 - A 0 2 ^ 2 - A 0 3 ^ 2 - A 2 3 ^ 2) +
       (1 + 2 * A 1 2 * A 1 3 * A 2 3 - A 1 2 ^ 2 - A 1 3 ^ 2 - A 2 3 ^ 2)) * t +
      A.det := by
    intro t
    have h := det_sub_hermitian_eq A hA t
    rw [Fin.prod_univ_four] at h
    rw [← h, det_fin4_expand A hsym hdiag t]
  have h0 := hpoly 0
  have h1 := hpoly 1
  have hm1 := hpoly (-1)
  have h2 := hpoly 2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma det_fin4_rank3_eq_zero (x y z : Fin 4 → ℝ) (e1 e2 e3 : ℝ) :
    (Matrix.of fun i j : Fin 4 => e1 * x i * x j + e2 * y i * y j + e3 * z i * z j).det = 0 := by
  rw [det_fin4_eq]
  simp only [Matrix.of_apply]
  ring

lemma sphereModel_iff {d : Distances} (hd : IsFourMetric d) {s : ℝ} (hs : 0 < s) :
    sphereModel d s ↔
      (∀ i j k, s * (d i j + d j k + d k i) ≤ 2 * Real.pi) ∧ (sphereGram d s).det = 0 := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩
    refine ⟨?_, ?_⟩
    · intro i j k
      have hij := (hxyz i j).1
      have hjk := (hxyz j k).1
      have hki := (hxyz k i).1
      by_cases heq : i = j ∨ j = k ∨ k = i
      · rcases heq with rfl | rfl | rfl
        · rw [hd.1, hd.2.2.1 k i]; linarith
        · rw [hd.1, hd.2.2.1 j i]; linarith
        · rw [hd.1, hd.2.2.1 j k]; linarith
      · push Not at heq
        obtain ⟨hij_ne, hjk_ne, hki_ne⟩ := heq
        set a := s * d i j
        set b := s * d j k
        set c := s * d k i
        have ha_pos : 0 < a := mul_pos hs (hd.2.1 i j hij_ne)
        have hb_pos : 0 < b := mul_pos hs (hd.2.1 j k hjk_ne)
        have hc_pos : 0 < c := mul_pos hs (hd.2.1 k i hki_ne)
        have htri1 : c ≤ a + b := by
          have := hd.2.2.2 i j k; rw [hd.2.2.1 i k] at this; nlinarith
        have htri2 : b ≤ a + c := by
          have := hd.2.2.2 j i k; rw [hd.2.2.1 j i, hd.2.2.1 i k] at this; nlinarith
        have htri3 : a ≤ b + c := by
          have := hd.2.2.2 i k j; rw [hd.2.2.1 i k, hd.2.2.1 k j] at this; nlinarith
        by_contra hgt
        push Not at hgt
        have hsum_gt : 2 * Real.pi < a + b + c := by dsimp [a, b, c]; linarith
        have hsum_le : a + b + c ≤ 3 * Real.pi := by linarith
        have hsub1 : 0 < (a + b - c) / 2 := by linarith
        have hsub2 : 0 < (a - b + c) / 2 := by linarith
        have hsub3 : 0 < (-a + b + c) / 2 := by linarith
        have hsub1' : (a + b - c) / 2 < Real.pi := by linarith
        have hsub2' : (a - b + c) / 2 < Real.pi := by linarith
        have hsub3' : (-a + b + c) / 2 < Real.pi := by linarith
        have hs1 : 0 < Real.sin ((a + b - c) / 2) := Real.sin_pos_of_pos_of_lt_pi hsub1 hsub1'
        have hs2 : 0 < Real.sin ((a - b + c) / 2) := Real.sin_pos_of_pos_of_lt_pi hsub2 hsub2'
        have hs3 : 0 < Real.sin ((-a + b + c) / 2) := Real.sin_pos_of_pos_of_lt_pi hsub3 hsub3'
        have hs0 : Real.sin ((a + b + c) / 2) < 0 := by
          have : Real.sin ((a + b + c) / 2) = -Real.sin ((a + b + c) / 2 - Real.pi) := by
            rw [Real.sin_sub_pi]; ring
          rw [this]
          have hpos : 0 < Real.sin ((a + b + c) / 2 - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
          linarith
        have hneg : 1 + 2 * Real.cos a * Real.cos b * Real.cos c -
            Real.cos a ^ 2 - Real.cos b ^ 2 - Real.cos c ^ 2 < 0 := by
          rw [cos_gram3_det]
          have h123 : 0 < Real.sin ((a + b - c) / 2) * Real.sin ((a - b + c) / 2) *
              Real.sin ((-a + b + c) / 2) := mul_pos (mul_pos hs1 hs2) hs3
          nlinarith
        have hgram_nonneg : 0 ≤ 1 + 2 * Real.cos a * Real.cos b * Real.cos c -
            Real.cos a ^ 2 - Real.cos b ^ 2 - Real.cos c ^ 2 := by
          have hci := (hxyz i i).2
          have hcj := (hxyz j j).2
          have hck := (hxyz k k).2
          have hcij := (hxyz i j).2
          have hcjk := (hxyz j k).2
          have hcki := (hxyz k i).2
          simp only [hd.1, mul_zero, Real.cos_zero] at hci hcj hck
          have h1 : x i ^ 2 + y i ^ 2 + z i ^ 2 = 1 := by linarith
          have h2 : x j ^ 2 + y j ^ 2 + z j ^ 2 = 1 := by linarith
          have h3 : x k ^ 2 + y k ^ 2 + z k ^ 2 = 1 := by linarith
          have hdet3 : (x i ^ 2 + y i ^ 2 + z i ^ 2) * (x j ^ 2 + y j ^ 2 + z j ^ 2) *
              (x k ^ 2 + y k ^ 2 + z k ^ 2) +
              2 * (x i * x j + y i * y j + z i * z j) *
                  (x j * x k + y j * y k + z j * z k) *
                  (x k * x i + y k * y i + z k * z i) -
              (x i ^ 2 + y i ^ 2 + z i ^ 2) * (x j * x k + y j * y k + z j * z k) ^ 2 -
              (x j ^ 2 + y j ^ 2 + z j ^ 2) * (x k * x i + y k * y i + z k * z i) ^ 2 -
              (x k ^ 2 + y k ^ 2 + z k ^ 2) * (x i * x j + y i * y j + z i * z j) ^ 2 =
              (x i * (y j * z k - y k * z j) - y i * (x j * z k - x k * z j) +
                z i * (x j * y k - x k * y j)) ^ 2 := by ring
          rw [h1, h2, h3, hcij, hcjk, hcki] at hdet3
          have hpos := sq_nonneg (x i * (y j * z k - y k * z j) -
            y i * (x j * z k - x k * z j) + z i * (x j * y k - x k * y j))
          dsimp [a, b, c]
          linarith
        linarith
    · have hmat : sphereGram d s =
          Matrix.of (fun i j : Fin 4 => 1 * x i * x j + 1 * y i * y j + 1 * z i * z j) := by
        ext i j
        simp only [sphereGram, Matrix.of_apply, one_mul]
        exact ((hxyz i j).2).symm
      rw [hmat]
      exact det_fin4_rank3_eq_zero x y z 1 1 1
  · rintro ⟨hperim, hdet⟩
    have hle_pi : ∀ i j, s * d i j ≤ Real.pi := by
      intro i j
      have h := hperim i j i
      rw [hd.2.2.1 j i, hd.1] at h
      linarith
    have hC : (sphereGram d s).IsHermitian := by
      ext i j
      simp [Matrix.conjTranspose_apply, sphereGram, hd.2.2.1 i j]
    have hdiag : ∀ i, sphereGram d s i i = 1 := fun i => by
      simp [sphereGram, hd.1]
    have hsym : ∀ i j, sphereGram d s j i = sphereGram d s i j := fun i j => by
      simp [sphereGram, hd.2.2.1 j i]
    have hminor3 : ∀ i j k : Fin 4,
        0 ≤ 1 + 2 * sphereGram d s i j * sphereGram d s i k * sphereGram d s j k -
          sphereGram d s i j ^ 2 - sphereGram d s i k ^ 2 - sphereGram d s j k ^ 2 := by
      intro i j k
      simp only [sphereGram]
      have hreorder : 1 + 2 * Real.cos (s * d i j) * Real.cos (s * d i k) * Real.cos (s * d j k) -
          Real.cos (s * d i j) ^ 2 - Real.cos (s * d i k) ^ 2 - Real.cos (s * d j k) ^ 2 =
          1 + 2 * Real.cos (s * d i j) * Real.cos (s * d j k) * Real.cos (s * d k i) -
          Real.cos (s * d i j) ^ 2 - Real.cos (s * d j k) ^ 2 - Real.cos (s * d k i) ^ 2 := by
        rw [hd.2.2.1 k i]; ring
      rw [hreorder, cos_gram3_det]
      have ha : 0 ≤ s * d i j := mul_nonneg (le_of_lt hs) (metric_nonneg hd i j)
      have hb : 0 ≤ s * d j k := mul_nonneg (le_of_lt hs) (metric_nonneg hd j k)
      have hc : 0 ≤ s * d k i := mul_nonneg (le_of_lt hs) (metric_nonneg hd k i)
      have hp : s * d i j + s * d j k + s * d k i ≤ 2 * Real.pi := by
        have := hperim i j k; linarith
      have ht1 : s * d k i ≤ s * d i j + s * d j k := by
        have := hd.2.2.2 i j k; rw [hd.2.2.1 i k] at this; nlinarith
      have ht2 : s * d j k ≤ s * d i j + s * d k i := by
        have := hd.2.2.2 j i k; rw [hd.2.2.1 j i, hd.2.2.1 i k] at this; nlinarith
      have ht3 : s * d i j ≤ s * d j k + s * d k i := by
        have := hd.2.2.2 i k j; rw [hd.2.2.1 i k, hd.2.2.1 k j] at this; nlinarith
      have hs0 : 0 ≤ Real.sin ((s * d i j + s * d j k + s * d k i) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hs1 : 0 ≤ Real.sin ((s * d i j + s * d j k - s * d k i) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hle_pi i j, hle_pi j k])
      have hs2 : 0 ≤ Real.sin ((s * d i j - s * d j k + s * d k i) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hle_pi i j, hle_pi k i])
      have hs3 : 0 ≤ Real.sin ((-(s * d i j) + s * d j k + s * d k i) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hle_pi j k, hle_pi k i])
      positivity
    have hminor2 : ∀ i j : Fin 4, 0 ≤ 1 - sphereGram d s i j ^ 2 := fun i j => by
      simp only [sphereGram]
      nlinarith [Real.sin_sq_add_cos_sq (s * d i j), sq_nonneg (Real.sin (s * d i j))]
    set l := hC.eigenvalues
    have hl_nonneg : ∀ i : Fin 4, 0 ≤ l i := by
      intro idx
      by_contra hneg
      push Not at hneg
      set t := -l idx
      have ht_pos : 0 < t := by linarith
      have h1 := det_add_hermitian_eq (sphereGram d s) hC t
      rw [Fin.prod_univ_four] at h1
      have hzero : (t + l 0) * (t + l 1) * (t + l 2) * (t + l 3) = 0 := by
        fin_cases idx <;> simp [t]
      have h2 := det_fin4_expand (sphereGram d s) hsym hdiag (-t)
      have hsub_eq : (-t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - sphereGram d s =
          -(t • 1 + sphereGram d s) := by ext i j; simp [neg_smul]; ring
      rw [hsub_eq, Matrix.det_neg, Fintype.card_fin] at h2
      have hpos : 0 < (t • (1 : Matrix (Fin 4) (Fin 4) ℝ) + sphereGram d s).det := by
        have hm01 := hminor2 0 1; have hm02 := hminor2 0 2; have hm03 := hminor2 0 3
        have hm12 := hminor2 1 2; have hm13 := hminor2 1 3; have hm23 := hminor2 2 3
        have h30 := hminor3 0 1 2; have h31 := hminor3 0 1 3
        have h32 := hminor3 0 2 3; have h33 := hminor3 1 2 3
        have : (-1 : ℝ) ^ 4 = 1 := by norm_num
        rw [this, one_mul, hdet] at h2
        nlinarith [pow_pos ht_pos 4, pow_pos ht_pos 3, sq_nonneg t]
      linarith
    obtain ⟨_, _, _, he4⟩ := det_fin4_poly_coeffs (sphereGram d s) hC hdiag
    have hprod0 : l 0 * l 1 * l 2 * l 3 = 0 := by linarith
    set U : Matrix (Fin 4) (Fin 4) ℝ := hC.eigenvectorUnitary.1
    have hspec : ∀ i j : Fin 4, sphereGram d s i j =
        l 0 * U i 0 * U j 0 + l 1 * U i 1 * U j 1 +
        l 2 * U i 2 * U j 2 + l 3 * U i 3 * U j 3 := by
      intro i j
      have h := congr_fun (congr_fun hC.spectral_theorem i) j
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_four] at h
      simpa [U, l, mul_assoc, mul_left_comm, mul_comm] using h
    have mkSphere : ∀ (p q r : Fin 4),
        (∀ i j : Fin 4, sphereGram d s i j =
          l p * U i p * U j p + l q * U i q * U j q + l r * U i r * U j r) →
        sphereModel d s := by
      intro p q r hgram
      refine ⟨fun i => Real.sqrt (l p) * U i p,
              fun i => Real.sqrt (l q) * U i q,
              fun i => Real.sqrt (l r) * U i r, fun i j => ⟨hle_pi i j, ?_⟩⟩
      have hp := Real.sq_sqrt (hl_nonneg p)
      have hq := Real.sq_sqrt (hl_nonneg q)
      have hr := Real.sq_sqrt (hl_nonneg r)
      have hg := hgram i j
      dsimp [sphereGram] at hg
      calc (Real.sqrt (l p) * U i p) * (Real.sqrt (l p) * U j p) +
           (Real.sqrt (l q) * U i q) * (Real.sqrt (l q) * U j q) +
           (Real.sqrt (l r) * U i r) * (Real.sqrt (l r) * U j r)
          = Real.sqrt (l p) ^ 2 * (U i p * U j p) +
            Real.sqrt (l q) ^ 2 * (U i q * U j q) +
            Real.sqrt (l r) ^ 2 * (U i r * U j r) := by ring
        _ = l p * U i p * U j p + l q * U i q * U j q + l r * U i r * U j r := by
            rw [hp, hq, hr]; ring
        _ = Real.cos (s * d i j) := hg.symm
    rcases mul_eq_zero.mp hprod0 with h012 | h3
    · rcases mul_eq_zero.mp h012 with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · exact mkSphere 1 2 3 (fun i j => by rw [hspec i j, h0]; ring)
        · exact mkSphere 0 2 3 (fun i j => by rw [hspec i j, h1]; ring)
      · exact mkSphere 0 1 3 (fun i j => by rw [hspec i j, h2]; ring)
    · exact mkSphere 0 1 2 (fun i j => by rw [hspec i j, h3]; ring)

lemma three_eig_signature {a b c : ℝ}
    (h1 : 0 < a + b + c) (h2 : a * b + a * c + b * c < 0) (h3 : 0 ≤ a * b * c) :
    (0 < a ∧ b ≤ 0 ∧ c ≤ 0) ∨ (0 < b ∧ a ≤ 0 ∧ c ≤ 0) ∨ (0 < c ∧ a ≤ 0 ∧ b ≤ 0) := by
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · have hc : c < 0 := by nlinarith
      nlinarith [mul_pos ha hb]
    · by_cases hc : 0 < c
      · have hb' : b < 0 := by nlinarith
        nlinarith [mul_pos ha hc]
      · exact Or.inl ⟨ha, le_of_not_gt hb, le_of_not_gt hc⟩
  · by_cases hb : 0 < b
    · by_cases hc : 0 < c
      · have ha' : a < 0 := by nlinarith
        nlinarith [mul_pos hb hc]
      · exact Or.inr (Or.inl ⟨hb, le_of_not_gt ha, le_of_not_gt hc⟩)
    · by_cases hc : 0 < c
      · exact Or.inr (Or.inr ⟨hc, le_of_not_gt ha, le_of_not_gt hb⟩)
      · linarith

lemma hyperbolicModel_of_bilin {d : Distances} (hd : IsFourMetric d) {s : ℝ}
    (t₀ x₀ y₀ : Fin 4 → ℝ)
    (hbilin : ∀ i j : Fin 4, t₀ i * t₀ j - x₀ i * x₀ j - y₀ i * y₀ j = Real.cosh (s * d i j)) :
    hyperbolicModel d s := by
  have htsq : ∀ i : Fin 4, t₀ i ^ 2 = 1 + x₀ i ^ 2 + y₀ i ^ 2 := by
    intro i
    have h := hbilin i i
    rw [hd.1, mul_zero, Real.cosh_zero] at h
    linarith
  have hsame_sign : ∀ i j : Fin 4, 0 < t₀ i * t₀ j := by
    intro i j
    set ti := t₀ i; set tj := t₀ j; set xi := x₀ i; set xj := x₀ j; set yi := y₀ i; set yj := y₀ j
    have h1 : ti ^ 2 = 1 + xi ^ 2 + yi ^ 2 := htsq i
    have h2 : tj ^ 2 = 1 + xj ^ 2 + yj ^ 2 := htsq j
    have hcs : (xi * xj + yi * yj) ^ 2 ≤ (xi ^ 2 + yi ^ 2) * (xj ^ 2 + yj ^ 2) := by
      nlinarith only [sq_nonneg (xi * yj - yi * xj)]
    have hprod : (ti * tj) ^ 2 = (1 + xi ^ 2 + yi ^ 2) * (1 + xj ^ 2 + yj ^ 2) := by
      calc (ti * tj) ^ 2 = ti ^ 2 * tj ^ 2 := mul_pow ti tj 2
        _ = (1 + xi ^ 2 + yi ^ 2) * (1 + xj ^ 2 + yj ^ 2) := by rw [h1, h2]
    have hlt : (xi * xj + yi * yj) ^ 2 < (ti * tj) ^ 2 := by
      nlinarith only [hcs, hprod, sq_nonneg xi, sq_nonneg yi, sq_nonneg xj, sq_nonneg yj]
    have hc : 1 ≤ Real.cosh (s * d i j) := Real.one_le_cosh _
    have hb : ti * tj - xi * xj - yi * yj = Real.cosh (s * d i j) := hbilin i j
    nlinarith only [hlt, hc, hb]
  by_cases ht0 : 0 < t₀ 0
  · refine ⟨t₀, x₀, y₀, fun i => ?_, hbilin⟩
    have := hsame_sign 0 i
    nlinarith only [ht0, this]
  · have ht0_neg : t₀ 0 < 0 := by
      have := htsq 0
      nlinarith only [ht0, this, sq_nonneg (x₀ 0), sq_nonneg (y₀ 0)]
    refine ⟨fun i => -t₀ i, fun i => -x₀ i, fun i => -y₀ i, fun i => ?_, fun i j => ?_⟩
    · have := hsame_sign 0 i
      nlinarith only [ht0_neg, this]
    · linarith only [hbilin i j]

lemma hyperbolicModel_iff {d : Distances} (hd : IsFourMetric d) {s : ℝ} (hs : 0 < s) :
    hyperbolicModel d s ↔ (hyperbolicGram d s).det = 0 := by
  constructor
  · rintro ⟨t, x, y, _, htxy⟩
    have hmat : hyperbolicGram d s =
        Matrix.of (fun i j : Fin 4 => 1 * t i * t j + (-1) * x i * x j + (-1) * y i * y j) := by
      ext i j
      simp only [hyperbolicGram, Matrix.of_apply]
      linarith [htxy i j]
    rw [hmat]
    exact det_fin4_rank3_eq_zero t x y 1 (-1) (-1)
  · intro hdet
    have hH : (hyperbolicGram d s).IsHermitian := by
      ext i j
      simp [Matrix.conjTranspose_apply, hyperbolicGram, hd.2.2.1 i j]
    have hdiag : ∀ i, hyperbolicGram d s i i = 1 := fun i => by
      simp [hyperbolicGram, hd.1]
    obtain ⟨he1, he2, he3, he4⟩ := det_fin4_poly_coeffs (hyperbolicGram d s) hH hdiag
    set l := hH.eigenvalues
    have hminor2_nonpos : ∀ i j : Fin 4, 1 - hyperbolicGram d s i j ^ 2 ≤ 0 := fun i j => by
      simp only [hyperbolicGram]
      nlinarith [Real.cosh_sq_sub_sinh_sq (s * d i j), sq_nonneg (Real.sinh (s * d i j))]
    have hminor2_neg : 1 - hyperbolicGram d s 0 1 ^ 2 < 0 := by
      simp only [hyperbolicGram]
      have hpos : 0 < s * d 0 1 := mul_pos hs (hd.2.1 0 1 (by decide))
      have hgt : 1 < Real.cosh (s * d 0 1) := Real.one_lt_cosh.mpr hpos.ne'
      nlinarith
    have hminor3 : ∀ i j k : Fin 4,
        0 ≤ 1 + 2 * hyperbolicGram d s i j * hyperbolicGram d s i k * hyperbolicGram d s j k -
          hyperbolicGram d s i j ^ 2 - hyperbolicGram d s i k ^ 2 - hyperbolicGram d s j k ^ 2 := by
      intro i j k
      simp only [hyperbolicGram]
      have hreorder : 1 + 2 * Real.cosh (s * d i j) * Real.cosh (s * d i k) * Real.cosh (s * d j k) -
          Real.cosh (s * d i j) ^ 2 - Real.cosh (s * d i k) ^ 2 - Real.cosh (s * d j k) ^ 2 =
          1 + 2 * Real.cosh (s * d i j) * Real.cosh (s * d j k) * Real.cosh (s * d k i) -
          Real.cosh (s * d i j) ^ 2 - Real.cosh (s * d j k) ^ 2 - Real.cosh (s * d k i) ^ 2 := by
        rw [hd.2.2.1 k i]; ring
      rw [hreorder, cosh_gram3_det]
      have ha : 0 ≤ s * d i j := mul_nonneg (le_of_lt hs) (metric_nonneg hd i j)
      have hb : 0 ≤ s * d j k := mul_nonneg (le_of_lt hs) (metric_nonneg hd j k)
      have hc : 0 ≤ s * d k i := mul_nonneg (le_of_lt hs) (metric_nonneg hd k i)
      have ht1 : s * d k i ≤ s * d i j + s * d j k := by
        have := hd.2.2.2 i j k; rw [hd.2.2.1 i k] at this; nlinarith
      have ht2 : s * d j k ≤ s * d i j + s * d k i := by
        have := hd.2.2.2 j i k; rw [hd.2.2.1 j i, hd.2.2.1 i k] at this; nlinarith
      have ht3 : s * d i j ≤ s * d j k + s * d k i := by
        have := hd.2.2.2 i k j; rw [hd.2.2.1 i k, hd.2.2.1 k j] at this; nlinarith
      have hs0 : 0 ≤ Real.sinh ((s * d i j + s * d j k + s * d k i) / 2) :=
        Real.sinh_nonneg_iff.mpr (by linarith)
      have hs1 : 0 ≤ Real.sinh ((s * d i j + s * d j k - s * d k i) / 2) :=
        Real.sinh_nonneg_iff.mpr (by linarith)
      have hs2 : 0 ≤ Real.sinh ((s * d i j - s * d j k + s * d k i) / 2) :=
        Real.sinh_nonneg_iff.mpr (by linarith)
      have hs3 : 0 ≤ Real.sinh ((-(s * d i j) + s * d j k + s * d k i) / 2) :=
        Real.sinh_nonneg_iff.mpr (by linarith)
      positivity
    have he1' : 0 < l 0 + l 1 + l 2 + l 3 := by linarith
    have he2' : l 0 * l 1 + l 0 * l 2 + l 0 * l 3 + l 1 * l 2 + l 1 * l 3 + l 2 * l 3 < 0 := by
      linarith [hminor2_neg, hminor2_nonpos 0 2, hminor2_nonpos 0 3,
        hminor2_nonpos 1 2, hminor2_nonpos 1 3, hminor2_nonpos 2 3]
    have he3' : 0 ≤ l 0 * l 1 * l 2 + l 0 * l 1 * l 3 + l 0 * l 2 * l 3 + l 1 * l 2 * l 3 := by
      linarith [hminor3 0 1 2, hminor3 0 1 3, hminor3 0 2 3, hminor3 1 2 3]
    have hprod0 : l 0 * l 1 * l 2 * l 3 = 0 := by linarith
    set U : Matrix (Fin 4) (Fin 4) ℝ := hH.eigenvectorUnitary.1
    have hspec : ∀ i j : Fin 4, hyperbolicGram d s i j =
        l 0 * U i 0 * U j 0 + l 1 * U i 1 * U j 1 +
        l 2 * U i 2 * U j 2 + l 3 * U i 3 * U j 3 := by
      intro i j
      have h := congr_fun (congr_fun hH.spectral_theorem i) j
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_four] at h
      simpa [U, l, mul_assoc, mul_left_comm, mul_comm] using h
    have mkHyp : ∀ (p q r : Fin 4), 0 < l p → l q ≤ 0 → l r ≤ 0 →
        (∀ i j : Fin 4, hyperbolicGram d s i j =
          l p * U i p * U j p + l q * U i q * U j q + l r * U i r * U j r) →
        hyperbolicModel d s := by
      intro p q r hlp hlq hlr hgram
      refine hyperbolicModel_of_bilin hd
        (fun i => Real.sqrt (l p) * U i p)
        (fun i => Real.sqrt (-l q) * U i q)
        (fun i => Real.sqrt (-l r) * U i r) ?_
      intro i j
      have hp := Real.sq_sqrt (le_of_lt hlp)
      have hq := Real.sq_sqrt (neg_nonneg.mpr hlq)
      have hr := Real.sq_sqrt (neg_nonneg.mpr hlr)
      have hg := hgram i j
      dsimp [hyperbolicGram] at hg
      calc (Real.sqrt (l p) * U i p) * (Real.sqrt (l p) * U j p) -
           (Real.sqrt (-l q) * U i q) * (Real.sqrt (-l q) * U j q) -
           (Real.sqrt (-l r) * U i r) * (Real.sqrt (-l r) * U j r)
          = Real.sqrt (l p) ^ 2 * (U i p * U j p) -
            Real.sqrt (-l q) ^ 2 * (U i q * U j q) -
            Real.sqrt (-l r) ^ 2 * (U i r * U j r) := by ring
        _ = l p * U i p * U j p + l q * U i q * U j q + l r * U i r * U j r := by
            rw [hp, hq, hr]; ring
        _ = Real.cosh (s * d i j) := hg.symm
    rcases mul_eq_zero.mp hprod0 with h012 | h3
    · rcases mul_eq_zero.mp h012 with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · have s1 : 0 < l 1 + l 2 + l 3 := by linarith only [he1', h0]
          have s2 : l 1 * l 2 + l 1 * l 3 + l 2 * l 3 < 0 := by rw [h0] at he2'; linarith only [he2']
          have s3 : 0 ≤ l 1 * l 2 * l 3 := by rw [h0] at he3'; linarith only [he3']
          rcases three_eig_signature s1 s2 s3 with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
          · exact mkHyp 1 2 3 hp hq hr (fun i j => by rw [hspec i j, h0]; ring)
          · exact mkHyp 2 1 3 hp hq hr (fun i j => by rw [hspec i j, h0]; ring)
          · exact mkHyp 3 1 2 hp hq hr (fun i j => by rw [hspec i j, h0]; ring)
        · have s1 : 0 < l 0 + l 2 + l 3 := by linarith only [he1', h1]
          have s2 : l 0 * l 2 + l 0 * l 3 + l 2 * l 3 < 0 := by rw [h1] at he2'; linarith only [he2']
          have s3 : 0 ≤ l 0 * l 2 * l 3 := by rw [h1] at he3'; linarith only [he3']
          rcases three_eig_signature s1 s2 s3 with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
          · exact mkHyp 0 2 3 hp hq hr (fun i j => by rw [hspec i j, h1]; ring)
          · exact mkHyp 2 0 3 hp hq hr (fun i j => by rw [hspec i j, h1]; ring)
          · exact mkHyp 3 0 2 hp hq hr (fun i j => by rw [hspec i j, h1]; ring)
      · have s1 : 0 < l 0 + l 1 + l 3 := by linarith only [he1', h2]
        have s2 : l 0 * l 1 + l 0 * l 3 + l 1 * l 3 < 0 := by rw [h2] at he2'; linarith only [he2']
        have s3 : 0 ≤ l 0 * l 1 * l 3 := by rw [h2] at he3'; linarith only [he3']
        rcases three_eig_signature s1 s2 s3 with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
        · exact mkHyp 0 1 3 hp hq hr (fun i j => by rw [hspec i j, h2]; ring)
        · exact mkHyp 1 0 3 hp hq hr (fun i j => by rw [hspec i j, h2]; ring)
        · exact mkHyp 3 0 1 hp hq hr (fun i j => by rw [hspec i j, h2]; ring)
    · have s1 : 0 < l 0 + l 1 + l 2 := by linarith only [he1', h3]
      have s2 : l 0 * l 1 + l 0 * l 2 + l 1 * l 2 < 0 := by rw [h3] at he2'; linarith only [he2']
      have s3 : 0 ≤ l 0 * l 1 * l 2 := by rw [h3] at he3'; linarith only [he3']
      rcases three_eig_signature s1 s2 s3 with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
      · exact mkHyp 0 1 2 hp hq hr (fun i j => by rw [hspec i j, h3]; ring)
      · exact mkHyp 1 0 2 hp hq hr (fun i j => by rw [hspec i j, h3]; ring)
      · exact mkHyp 2 0 1 hp hq hr (fun i j => by rw [hspec i j, h3]; ring)

def d0Nat : Fin 4 → Fin 4 → ℕ :=
  ![![0, 2, 4, 4], ![2, 0, 3, 3], ![4, 3, 0, 5], ![4, 3, 5, 0]]

def d0 : Fin 4 → Fin 4 → ℝ := fun i j => (d0Nat i j : ℝ)

def pReal (x : ℝ) : ℝ := 24 * x ^ 5 + 20 * x ^ 4 - 18 * x ^ 3 - 18 * x ^ 2 - 2 * x + 1
def pDeriv (x : ℝ) : ℝ := 120 * x ^ 4 + 80 * x ^ 3 - 54 * x ^ 2 - 36 * x - 2

noncomputable def pInt : ℤ[X] :=
  C 24 * X ^ 5 + C 20 * X ^ 4 - C 18 * X ^ 3 - C 18 * X ^ 2 - C 2 * X + C 1

noncomputable def pRat : ℚ[X] := pInt.map (Int.castRingHom ℚ)

lemma hasDerivAt_pReal (x : ℝ) : HasDerivAt pReal (pDeriv x) x := by
  have h5 := (hasDerivAt_pow 5 x).const_mul (24 : ℝ)
  have h4 := (hasDerivAt_pow 4 x).const_mul (20 : ℝ)
  have h3 := (hasDerivAt_pow 3 x).const_mul (18 : ℝ)
  have h2 := (hasDerivAt_pow 2 x).const_mul (18 : ℝ)
  have h1 := (hasDerivAt_id x).const_mul (2 : ℝ)
  have h0 := hasDerivAt_const x (1 : ℝ)
  have h := ((((h5.add h4).sub h3).sub h2).sub h1).add h0
  rwa [show 24 * (((5 : ℕ) : ℝ) * x ^ (5 - 1)) + 20 * (((4 : ℕ) : ℝ) * x ^ (4 - 1)) -
      18 * (((3 : ℕ) : ℝ) * x ^ (3 - 1)) - 18 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) -
      2 * 1 + 0 = pDeriv x by unfold pDeriv; norm_num; ring] at h

lemma pDeriv_pos_of_le_neg45 {x : ℝ} (hx : x ≤ -4 / 5) : 0 < pDeriv x := by
  set u := -4 / 5 - x with hu_def
  have hu : 0 ≤ u := by linarith
  have hx_eq : x = -4 / 5 - u := by linarith
  rw [hx_eq]
  have h : pDeriv (-4 / 5 - u) =
      120 * u ^ 4 + 304 * u ^ 3 + 1074 / 5 * u ^ 2 + 1044 / 25 * u + 54 / 125 := by
    unfold pDeriv; ring
  rw [h]; positivity

lemma pDeriv_pos_of_ge_34 {x : ℝ} (hx : 3 / 4 ≤ x) : 0 < pDeriv x := by
  set u := x - 3 / 4 with hu_def
  have hu : 0 ≤ u := by linarith
  have hx_eq : x = 3 / 4 + u := by linarith
  rw [hx_eq]
  have h : pDeriv (3 / 4 + u) =
      120 * u ^ 4 + 440 * u ^ 3 + 531 * u ^ 2 + 441 / 2 * u + 395 / 32 := by
    unfold pDeriv; ring
  rw [h]; positivity

lemma pReal_pos_on_neg45_zero {x : ℝ} (h1 : -4 / 5 ≤ x) (h2 : x ≤ 0) : 0 < pReal x := by
  by_cases hmid : x ≤ -1 / 2
  · set u := x + 4 / 5 with hu_def
    set v := -1 / 2 - x with hv_def
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have hx_eq : x = (-4 / 5 * v + (-1 / 2) * u) / (3 / 10) := by linarith
    have hid : (3 / 10 : ℝ) ^ 5 * pReal x =
        1 / 4 * u ^ 5 + 5 / 4 * u ^ 4 * v + 331 / 100 * u ^ 3 * v ^ 2 +
        1219 / 250 * u ^ 2 * v ^ 3 + 406 / 125 * u * v ^ 4 + 1949 / 3125 * v ^ 5 := by
      rw [hx_eq]; unfold pReal; ring
    have hpos : 0 < 1 / 4 * u ^ 5 + 5 / 4 * u ^ 4 * v + 331 / 100 * u ^ 3 * v ^ 2 +
        1219 / 250 * u ^ 2 * v ^ 3 + 406 / 125 * u * v ^ 4 + 1949 / 3125 * v ^ 5 := by
      by_cases hu0 : u = 0
      · have hv0 : 0 < v := by linarith
        rw [hu0]; positivity
      · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        positivity
    nlinarith [show (0 : ℝ) < (3 / 10 : ℝ) ^ 5 by norm_num]
  · push Not at hmid
    set u := x + 1 / 2 with hu_def
    set v := -x with hv_def
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have hx_eq : x = (-1 / 2 * v + 0 * u) / (1 / 2) := by linarith
    have hid : (1 / 2 : ℝ) ^ 5 * pReal x =
        u ^ 5 + 6 * u ^ 4 * v + 19 / 2 * u ^ 3 * v ^ 2 +
        19 / 4 * u ^ 2 * v ^ 3 + 5 / 4 * u * v ^ 4 + 1 / 4 * v ^ 5 := by
      rw [hx_eq]; unfold pReal; ring
    have hpos : 0 < u ^ 5 + 6 * u ^ 4 * v + 19 / 2 * u ^ 3 * v ^ 2 +
        19 / 4 * u ^ 2 * v ^ 3 + 5 / 4 * u * v ^ 4 + 1 / 4 * v ^ 5 := by
      have hu_pos : 0 < u := by linarith
      positivity
    nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ 5 by norm_num]

lemma pDeriv_neg_on_zero_35 {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 3 / 5) : pDeriv x < 0 := by
  set u := x with hu_def
  set v := 3 / 5 - x with hv_def
  have hu : 0 ≤ u := h1
  have hv : 0 ≤ v := by linarith
  have hx_eq : x = (0 * v + 3 / 5 * u) / (3 / 5) := by linarith
  have hid : (3 / 5 : ℝ) ^ 4 * pDeriv x =
      -(1276 / 125 * u ^ 4 + 472 / 5 * u ^ 3 * v + 2406 / 25 * u ^ 2 * v ^ 2 +
        148 / 5 * u * v ^ 3 + 2 * v ^ 4) := by
    rw [hx_eq]; unfold pDeriv; ring
  have hpos : 0 < 1276 / 125 * u ^ 4 + 472 / 5 * u ^ 3 * v + 2406 / 25 * u ^ 2 * v ^ 2 +
      148 / 5 * u * v ^ 3 + 2 * v ^ 4 := by
    by_cases hu0 : u = 0
    · have hv0 : 0 < v := by linarith
      rw [hu0]; positivity
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      positivity
  nlinarith [show (0 : ℝ) < (3 / 5 : ℝ) ^ 4 by norm_num]

lemma pReal_neg_on_35_34 {x : ℝ} (h1 : 3 / 5 ≤ x) (h2 : x ≤ 3 / 4) : pReal x < 0 := by
  set u := x - 3 / 5 with hu_def
  set v := 3 / 4 - x with hv_def
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hx_eq : x = (3 / 5 * v + 3 / 4 * u) / (3 / 20) := by linarith
  have hid : (3 / 20 : ℝ) ^ 5 * pReal x =
      -(793 / 128 * u ^ 5 + 2101 / 64 * u ^ 4 * v + 53503 / 800 * u ^ 3 * v ^ 2 +
        33109 / 500 * u ^ 2 * v ^ 3 + 802 / 25 * u * v ^ 4 + 19093 / 3125 * v ^ 5) := by
    rw [hx_eq]; unfold pReal; ring
  have hpos : 0 < 793 / 128 * u ^ 5 + 2101 / 64 * u ^ 4 * v + 53503 / 800 * u ^ 3 * v ^ 2 +
      33109 / 500 * u ^ 2 * v ^ 3 + 802 / 25 * u * v ^ 4 + 19093 / 3125 * v ^ 5 := by
    by_cases hu0 : u = 0
    · have hv0 : 0 < v := by linarith
      rw [hu0]; positivity
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      positivity
  nlinarith [show (0 : ℝ) < (3 / 20 : ℝ) ^ 5 by norm_num]

lemma pReal_strictMono_left : StrictMonoOn pReal (Set.Iic (-4 / 5 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun x _ => (hasDerivAt_pReal x).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Iic] at hx
      rw [(hasDerivAt_pReal x).deriv]
      exact pDeriv_pos_of_le_neg45 (le_of_lt hx))

lemma pReal_strictAnti_mid : StrictAntiOn pReal (Set.Icc (0 : ℝ) (3 / 5)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ => (hasDerivAt_pReal x).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hasDerivAt_pReal x).deriv]
      exact pDeriv_neg_on_zero_35 (le_of_lt hx.1) (le_of_lt hx.2))

lemma pReal_strictMono_right : StrictMonoOn pReal (Set.Ici (3 / 4 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ => (hasDerivAt_pReal x).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hasDerivAt_pReal x).deriv]
      exact pDeriv_pos_of_ge_34 (le_of_lt hx))

lemma pReal_exists_three_roots :
    ∃ r1 r2 r3 : ℝ,
      r1 ∈ Set.Ioo (-1 : ℝ) (-4 / 5) ∧ pReal r1 = 0 ∧
      r2 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ pReal r2 = 0 ∧
      r3 ∈ Set.Ioo (9 / 10 : ℝ) 1 ∧ pReal r3 = 0 := by
  have hcont : Continuous pReal := by unfold pReal; fun_prop
  have h1 : (0 : ℝ) ∈ Set.Icc (pReal (-1)) (pReal (-4 / 5)) := by
    unfold pReal; norm_num
  obtain ⟨r1, hr1, hpr1⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -4 / 5)
    hcont.continuousOn h1
  have hr1' : r1 ∈ Set.Ioo (-1 : ℝ) (-4 / 5) := by
    refine ⟨lt_of_le_of_ne hr1.1 ?_, lt_of_le_of_ne hr1.2 ?_⟩
    · rintro rfl; unfold pReal at hpr1; norm_num at hpr1
    · rintro rfl; unfold pReal at hpr1; norm_num at hpr1
  have h2 : (0 : ℝ) ∈ Set.Icc (pReal (1 / 2)) (pReal 0) := by
    unfold pReal; norm_num
  obtain ⟨r2, hr2, hpr2⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hcont.continuousOn h2
  have hr2' : r2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨lt_of_le_of_ne hr2.1 ?_, lt_of_le_of_ne hr2.2 ?_⟩
    · rintro rfl; unfold pReal at hpr2; norm_num at hpr2
    · rintro rfl; unfold pReal at hpr2; norm_num at hpr2
  have h3 : (0 : ℝ) ∈ Set.Icc (pReal (9 / 10)) (pReal 1) := by
    unfold pReal; norm_num
  obtain ⟨r3, hr3, hpr3⟩ := intermediate_value_Icc (by norm_num : (9 / 10 : ℝ) ≤ 1)
    hcont.continuousOn h3
  have hr3' : r3 ∈ Set.Ioo (9 / 10 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hr3.1 ?_, lt_of_le_of_ne hr3.2 ?_⟩
    · rintro rfl; unfold pReal at hpr3; norm_num at hpr3
    · rintro rfl; unfold pReal at hpr3; norm_num at hpr3
  exact ⟨r1, r2, r3, hr1', hpr1, hr2', hpr2, hr3', hpr3⟩

lemma pReal_roots_eq {r1 r2 r3 : ℝ}
    (hr1 : r1 ∈ Set.Ioo (-1 : ℝ) (-4 / 5)) (hpr1 : pReal r1 = 0)
    (hr2 : r2 ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hpr2 : pReal r2 = 0)
    (hr3 : r3 ∈ Set.Ioo (9 / 10 : ℝ) 1) (hpr3 : pReal r3 = 0)
    {x : ℝ} (hx : pReal x = 0) : x = r1 ∨ x = r2 ∨ x = r3 := by
  by_cases h1 : x ≤ -4 / 5
  · left
    exact pReal_strictMono_left.injOn h1 (le_of_lt hr1.2) (hx.trans hpr1.symm)
  · by_cases h2 : x ≤ 0
    · exfalso; linarith [pReal_pos_on_neg45_zero (le_of_not_ge h1) h2]
    · by_cases h3 : x ≤ 3 / 5
      · right; left
        exact pReal_strictAnti_mid.injOn ⟨le_of_not_ge h2, h3⟩
          ⟨le_of_lt hr2.1, by linarith [hr2.2]⟩ (hx.trans hpr2.symm)
      · by_cases h4 : x ≤ 3 / 4
        · exfalso; linarith [pReal_neg_on_35_34 (le_of_not_ge h3) h4]
        · right; right
          exact pReal_strictMono_right.injOn (le_of_not_ge h4) (show (3 / 4 : ℝ) ≤ r3 by linarith [hr3.1])
            (hx.trans hpr3.symm)

lemma pInt_natDegree : pInt.natDegree = 5 := by
  unfold pInt
  compute_degree!

lemma pInt_leadingCoeff : pInt.leadingCoeff = 24 := by
  rw [Polynomial.leadingCoeff, pInt_natDegree]
  unfold pInt
  simp [coeff_X_pow, coeff_X, coeff_one]

lemma pInt_coeff_zero : pInt.coeff 0 = 1 := by
  unfold pInt
  simp [coeff_X_pow]

lemma pInt_isPrimitive : pInt.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have h0 : r ∣ pInt.coeff 0 := by
    rcases hr with ⟨q, hq⟩
    refine ⟨q.coeff 0, ?_⟩
    simpa [coeff_C_mul] using congr_arg (fun f => f.coeff 0) hq
  rw [pInt_coeff_zero] at h0
  exact isUnit_of_dvd_one h0

lemma pMod5_no_root (x : ZMod 5) :
    (4 * x ^ 5 + 2 * x ^ 3 + 2 * x ^ 2 + 3 * x + 1 : ZMod 5) ≠ 0 := by
  fin_cases x <;> decide

lemma pMod5_quad_rem_ne (r s : ZMod 5) :
    (24 * r ^ 4 - 20 * r ^ 3 - 72 * r ^ 2 * s - 18 * r ^ 2 + 40 * r * s + 18 * r + 24 * s ^ 2 + 18 * s - 2 : ZMod 5) ≠ 0 ∨
    (24 * r ^ 3 * s - 20 * r ^ 2 * s - 48 * r * s ^ 2 - 18 * r * s + 20 * s ^ 2 + 18 * s + 1 : ZMod 5) ≠ 0 := by
  fin_cases r <;> fin_cases s <;> decide

lemma pMod5_no_root24 (x : ZMod 5) :
    (24 * x ^ 5 + 20 * x ^ 4 - 18 * x ^ 3 - 18 * x ^ 2 - 2 * x + 1 : ZMod 5) ≠ 0 := by
  fin_cases x <;> decide

lemma zmod5_24_ne_zero : ((24 : ℤ) : ZMod 5) ≠ 0 := by decide

lemma pInt_map_zmod5_eq :
    pInt.map (Int.castRingHom (ZMod 5)) =
      C (24 : ZMod 5) * X ^ 5 + C 20 * X ^ 4 - C 18 * X ^ 3 - C 18 * X ^ 2 - C 2 * X + C 1 := by
  unfold pInt
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  simp only [eq_intCast, Int.cast_ofNat, Int.cast_one]

lemma pMod5_natDegree : (pInt.map (Int.castRingHom (ZMod 5))).natDegree = 5 := by
  rw [pInt_map_zmod5_eq]
  have h4 : C (24 : ZMod 5) * X ^ 5 + C 20 * X ^ 4 - C 18 * X ^ 3 - C 18 * X ^ 2 - C 2 * X + C 1 =
      C (4 : ZMod 5) * X ^ 5 + C 2 * X ^ 3 + C 2 * X ^ 2 + C 3 * X + C 1 := by
    ext n; rcases n with _ | _ | _ | _ | _ | _ | n <;>
      simp [coeff_X_pow, coeff_X, coeff_one] <;> decide
  rw [h4]
  compute_degree!

lemma pMod5_irreducible : Irreducible (pInt.map (Int.castRingHom (ZMod 5))) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  set f : (ZMod 5)[X] := pInt.map (Int.castRingHom (ZMod 5))
  have hf_eq : f = C (24 : ZMod 5) * X ^ 5 + C 20 * X ^ 4 - C 18 * X ^ 3 - C 18 * X ^ 2 - C 2 * X + C 1 :=
    pInt_map_zmod5_eq
  have hf_deg : f.natDegree = 5 := pMod5_natDegree
  have hf_ne : f ≠ 0 := by intro h; rw [h] at hf_deg; simp at hf_deg
  have hno_root : ∀ x : ZMod 5, f.eval x ≠ 0 := by
    intro x
    rw [hf_eq]
    simpa [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] using pMod5_no_root24 x
  have hno_deg1 : ∀ g : (ZMod 5)[X], g.natDegree = 1 → ¬ (g ∣ f) := by
    intro g hg hdvd
    have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hg)
    have hlc_eq : g.coeff 1 = g.leadingCoeff := by rw [Polynomial.leadingCoeff, hg]
    have hg_eq : g = C g.leadingCoeff * X + C (g.coeff 0) := by
      rw [← hlc_eq]; exact Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hg)
    have hroot : g.eval (-g.coeff 0 / g.leadingCoeff) = 0 := by
      set a := g.leadingCoeff
      set b := g.coeff 0
      set x0 := -b / a
      have hev : g.eval x0 = a * x0 + b := by
        rw [hg_eq]
        simp [eval_add, eval_mul, eval_C, eval_X]
      rw [hev]
      dsimp [x0]
      rw [mul_div_cancel₀ _ hlc, neg_add_cancel]
    rcases hdvd with ⟨q, hq⟩
    have hf0 : f.eval (-g.coeff 0 / g.leadingCoeff) = 0 := by
      rw [hq, eval_mul, hroot, zero_mul]
    exact hno_root _ hf0
  have hno_deg2 : ∀ g : (ZMod 5)[X], g.natDegree = 2 → ¬ (g ∣ f) := by
    intro g hg hdvd
    have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hg)
    set g' : (ZMod 5)[X] := C g.leadingCoeff⁻¹ * g
    have hg'_monic : g'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc]
    have hg'_deg : g'.natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc), hg]
    have hg'_dvd : g' ∣ f := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨C g.leadingCoeff * q, ?_⟩
      calc f = g * q := hq
        _ = (C g.leadingCoeff⁻¹ * C g.leadingCoeff) * (g * q) := by
            rw [← map_mul, inv_mul_cancel₀ hlc, map_one, one_mul]
        _ = g' * (C g.leadingCoeff * q) := by dsimp [g']; ring
    set r : ZMod 5 := g'.coeff 1
    set s : ZMod 5 := g'.coeff 0
    have hg'_eq : g' = X ^ 2 + C r * X + C s := by
      ext n
      rcases n with _ | _ | _ | n
      · simp [s]
      · simp [r]
      · have : g'.coeff 2 = 1 := by
          rw [← hg'_deg]; exact hg'_monic
        simp [this]
      · have : g'.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [this]
    set q0 : (ZMod 5)[X] := C 24 * X ^ 3 + C (20 - 24 * r) * X ^ 2 +
      C (24 * r ^ 2 - 20 * r - 24 * s - 18) * X +
      C (-24 * r ^ 3 + 20 * r ^ 2 + 48 * r * s + 18 * r - 20 * s - 18)
    set remA : ZMod 5 := 24 * r ^ 4 - 20 * r ^ 3 - 72 * r ^ 2 * s - 18 * r ^ 2 + 40 * r * s + 18 * r + 24 * s ^ 2 + 18 * s - 2
    set remB : ZMod 5 := 24 * r ^ 3 * s - 20 * r ^ 2 * s - 48 * r * s ^ 2 - 18 * r * s + 20 * s ^ 2 + 18 * s + 1
    have hdiv : f = g' * q0 + (C remA * X + C remB) := by
      rw [hf_eq, hg'_eq]
      dsimp only [q0, remA, remB]
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
      ring
    rcases hg'_dvd with ⟨q1, hq1⟩
    have hdvd_rem : g' ∣ (C remA * X + C remB) := by
      refine ⟨q1 - q0, ?_⟩
      rw [mul_sub, ← hq1, hdiv]
      ring
    have hrem_zero : C remA * X + C remB = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hne
      have hrem_deg : (C remA * X + C remB).natDegree ≤ 1 := by
        calc (C remA * X + C remB).natDegree
            ≤ max (C remA * X).natDegree (C remB).natDegree := natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max (le_trans (natDegree_mul_le) (by simp)) (by simp)
          _ = 1 := by decide
      omega
    have hA0 : remA = 0 := by
      have := congr_arg (fun p => p.coeff 1) hrem_zero
      simpa using this
    have hB0 : remB = 0 := by
      have := congr_arg (fun p => p.coeff 0) hrem_zero
      simpa using this
    rcases pMod5_quad_rem_ne r s with h | h
    · exact h hA0
    · exact h hB0
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hf_ne hab
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hf_ne hab
    have hdeg : a.natDegree + b.natDegree = 5 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hf_deg]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      refine (isUnit_iff_ne_zero.mpr ?_).map C
      intro h0
      apply ha0
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero]
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        refine (isUnit_iff_ne_zero.mpr ?_).map C
        intro h0
        apply hb0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero]
      · exfalso
        have hcases : a.natDegree = 1 ∨ a.natDegree = 2 ∨ b.natDegree = 1 ∨ b.natDegree = 2 := by
          omega
        rcases hcases with h | h | h | h
        · exact hno_deg1 a h ⟨b, hab⟩
        · exact hno_deg2 a h ⟨b, hab⟩
        · exact hno_deg1 b h ⟨a, by rw [mul_comm]; exact hab⟩
        · exact hno_deg2 b h ⟨a, by rw [mul_comm]; exact hab⟩

lemma pInt_irreducible : Irreducible pInt := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [pInt_natDegree] at this; omega
  · intro a b hab
    have hmap : pInt.map (Int.castRingHom (ZMod 5)) =
        a.map (Int.castRingHom (ZMod 5)) * b.map (Int.castRingHom (ZMod 5)) := by
      rw [hab, Polynomial.map_mul]
    rcases pMod5_irreducible.isUnit_or_isUnit hmap with hua | hub
    · left
      have ha_map_deg : (a.map (Int.castRingHom (ZMod 5))).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hua
      have hlc_ne : ((a.leadingCoeff : ℤ) : ZMod 5) ≠ 0 := by
        intro h0
        have hprod : ((pInt.leadingCoeff : ℤ) : ZMod 5) =
            ((a.leadingCoeff : ℤ) : ZMod 5) * ((b.leadingCoeff : ℤ) : ZMod 5) := by
          rw [hab, Polynomial.leadingCoeff_mul, Int.cast_mul]
        rw [h0, zero_mul, pInt_leadingCoeff] at hprod
        exact zmod5_24_ne_zero hprod
      have ha_deg : a.natDegree = 0 := by
        have hcoeff : (a.map (Int.castRingHom (ZMod 5))).coeff a.natDegree ≠ 0 := by
          rw [Polynomial.coeff_map]; exact hlc_ne
        have hle := Polynomial.le_natDegree_of_ne_zero hcoeff
        omega
      have ha_eq := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
      have hdvd : C (a.coeff 0) ∣ pInt := ⟨b, by rw [← ha_eq]; exact hab⟩
      have hu0 : IsUnit (a.coeff 0) :=
        (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp pInt_isPrimitive) (a.coeff 0) hdvd
      rw [ha_eq]
      exact hu0.map C
    · right
      have hb_map_deg : (b.map (Int.castRingHom (ZMod 5))).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hub
      have hlc_ne : ((b.leadingCoeff : ℤ) : ZMod 5) ≠ 0 := by
        intro h0
        have hprod : ((pInt.leadingCoeff : ℤ) : ZMod 5) =
            ((a.leadingCoeff : ℤ) : ZMod 5) * ((b.leadingCoeff : ℤ) : ZMod 5) := by
          rw [hab, Polynomial.leadingCoeff_mul, Int.cast_mul]
        rw [h0, mul_zero, pInt_leadingCoeff] at hprod
        exact zmod5_24_ne_zero hprod
      have hb_deg : b.natDegree = 0 := by
        have hcoeff : (b.map (Int.castRingHom (ZMod 5))).coeff b.natDegree ≠ 0 := by
          rw [Polynomial.coeff_map]; exact hlc_ne
        have hle := Polynomial.le_natDegree_of_ne_zero hcoeff
        omega
      have hb_eq := Polynomial.eq_C_of_natDegree_eq_zero hb_deg
      have hdvd : C (b.coeff 0) ∣ pInt := ⟨a, by rw [mul_comm, ← hb_eq]; exact hab⟩
      have hu0 : IsUnit (b.coeff 0) :=
        (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp pInt_isPrimitive) (b.coeff 0) hdvd
      rw [hb_eq]
      exact hu0.map C

lemma pRat_irreducible : Irreducible pRat :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast pInt_isPrimitive).mp pInt_irreducible

lemma pRat_natDegree : pRat.natDegree = 5 := by
  unfold pRat
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, pInt_natDegree]

lemma aeval_pRat_eq_pReal (x : ℝ) : Polynomial.aeval x pRat = pReal x := by
  unfold pRat pInt pReal
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, eq_intCast, Int.cast_ofNat,
    Int.cast_one, map_ofNat, map_one]

lemma aeval_pRat_complex (x : ℝ) : Polynomial.aeval ((x : ℝ) : ℂ) pRat = ((pReal x : ℝ) : ℂ) := by
  have h1 : Polynomial.aeval (algebraMap ℝ ℂ x) pRat =
      algebraMap ℝ ℂ (Polynomial.aeval x pRat) :=
    Polynomial.aeval_algebraMap_apply ℂ x pRat
  simpa [aeval_pRat_eq_pReal] using h1

lemma root_not_solvableByRad {c0 : ℝ} (hc0 : pReal c0 = 0) :
    ((c0 : ℝ) : ℂ) ∉ solvableByRad ℚ ℂ := by
  intro hsolv
  have hgal_solv : Group.IsSolvable pRat.Gal :=
    isSolvable_gal_of_irreducible hsolv pRat_irreducible
      (by rw [aeval_pRat_complex, hc0, Complex.ofReal_zero])
  have hp_deg_prime : pRat.natDegree.Prime := by rw [pRat_natDegree]; decide
  have hp_sep : pRat.Separable := pRat_irreducible.separable
  have hcard_C : Fintype.card (pRat.rootSet ℂ) = 5 := by
    rw [Polynomial.card_rootSet_eq_natDegree hp_sep (IsAlgClosed.splits _), pRat_natDegree]
  obtain ⟨r1, r2, r3, hr1, hpr1, hr2, hpr2, hr3, hpr3⟩ := pReal_exists_three_roots
  have hrootSet_R : pRat.rootSet ℝ = {r1, r2, r3} := by
    ext x
    simp only [Polynomial.mem_rootSet_of_ne pRat_irreducible.ne_zero,
      aeval_pRat_eq_pReal, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact pReal_roots_eq hr1 hpr1 hr2 hpr2 hr3 hpr3
    · rintro (rfl | rfl | rfl) <;> assumption
  have hcard_R : Fintype.card (pRat.rootSet ℝ) = 3 := by
    have hr12 : r1 ≠ r2 := by linarith [hr1.2, hr2.1]
    have hr13 : r1 ≠ r3 := by linarith [hr1.2, hr3.1]
    have hr23 : r2 ≠ r3 := by linarith [hr2.2, hr3.1]
    have hset : (Set.toFinset (pRat.rootSet ℝ)) = ({r1, r2, r3} : Finset ℝ) := by
      ext x; simp [hrootSet_R]
    rw [← Set.toFinset_card, hset]
    simp [hr12, hr13, hr23]
  have : Fact ((pRat.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom pRat ℂ) :=
    Polynomial.Gal.galActionHom_bijective_of_prime_degree pRat_irreducible hp_deg_prime
      (by omega)
  have hperm_solv : Group.IsSolvable (Equiv.Perm (pRat.rootSet ℂ)) :=
    Group.isSolvable_of_surjective hbij.2
  have hnot_solv : ¬ Group.IsSolvable (Equiv.Perm (pRat.rootSet ℂ)) :=
    Equiv.Perm.not_isSolvable (pRat.rootSet ℂ) (by
      rw [Cardinal.mk_fintype, hcard_C]; norm_num)
  exact hnot_solv hperm_solv

-- Bridge lemmas for Part 2 (concrete metric d0) and final assembly

lemma cos_two_mul_eq (s : ℝ) : Real.cos (2 * s) = 2 * Real.cos s ^ 2 - 1 := Real.cos_two_mul s

lemma cos_three_mul_eq (s : ℝ) : Real.cos (3 * s) = 4 * Real.cos s ^ 3 - 3 * Real.cos s := by
  have h : 3 * s = 2 * s + s := by ring
  rw [h, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq s
  calc (2 * Real.cos s ^ 2 - 1) * Real.cos s - 2 * Real.sin s * Real.cos s * Real.sin s
      = (2 * Real.cos s ^ 2 - 1) * Real.cos s - 2 * Real.sin s ^ 2 * Real.cos s := by ring
    _ = (2 * Real.cos s ^ 2 - 1) * Real.cos s - 2 * (1 - Real.cos s ^ 2) * Real.cos s := by
        rw [show Real.sin s ^ 2 = 1 - Real.cos s ^ 2 by linarith]
    _ = 4 * Real.cos s ^ 3 - 3 * Real.cos s := by ring

lemma cos_four_mul_eq (s : ℝ) :
    Real.cos (4 * s) = 8 * Real.cos s ^ 4 - 8 * Real.cos s ^ 2 + 1 := by
  have h : 4 * s = 2 * (2 * s) := by ring
  rw [h, Real.cos_two_mul, Real.cos_two_mul]
  ring

lemma cos_five_mul_eq (s : ℝ) :
    Real.cos (5 * s) = 16 * Real.cos s ^ 5 - 20 * Real.cos s ^ 3 + 5 * Real.cos s := by
  have h : 5 * s = 3 * s + 2 * s := by ring
  rw [h, Real.cos_add, cos_three_mul_eq, Real.cos_two_mul, Real.sin_two_mul]
  have hsin3 : Real.sin (3 * s) = Real.sin s * (4 * Real.cos s ^ 2 - 1) := by
    have h3 : 3 * s = 2 * s + s := by ring
    rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    ring
  rw [hsin3]
  have hsc := Real.sin_sq_add_cos_sq s
  calc (4 * Real.cos s ^ 3 - 3 * Real.cos s) * (2 * Real.cos s ^ 2 - 1) -
        Real.sin s * (4 * Real.cos s ^ 2 - 1) * (2 * Real.sin s * Real.cos s)
      = (4 * Real.cos s ^ 3 - 3 * Real.cos s) * (2 * Real.cos s ^ 2 - 1) -
        Real.sin s ^ 2 * (2 * Real.cos s * (4 * Real.cos s ^ 2 - 1)) := by ring
    _ = (4 * Real.cos s ^ 3 - 3 * Real.cos s) * (2 * Real.cos s ^ 2 - 1) -
        (1 - Real.cos s ^ 2) * (2 * Real.cos s * (4 * Real.cos s ^ 2 - 1)) := by
        rw [show Real.sin s ^ 2 = 1 - Real.cos s ^ 2 by linarith]
    _ = 16 * Real.cos s ^ 5 - 20 * Real.cos s ^ 3 + 5 * Real.cos s := by ring

lemma cosh_two_mul_eq (s : ℝ) : Real.cosh (2 * s) = 2 * Real.cosh s ^ 2 - 1 := by
  rw [Real.cosh_two_mul]
  linarith [Real.cosh_sq_sub_sinh_sq s]

lemma cosh_three_mul_eq (s : ℝ) : Real.cosh (3 * s) = 4 * Real.cosh s ^ 3 - 3 * Real.cosh s := by
  have h : 3 * s = 2 * s + s := by ring
  rw [h, Real.cosh_add, cosh_two_mul_eq, Real.sinh_two_mul]
  have hcs := Real.cosh_sq_sub_sinh_sq s
  calc (2 * Real.cosh s ^ 2 - 1) * Real.cosh s + 2 * Real.sinh s * Real.cosh s * Real.sinh s
      = (2 * Real.cosh s ^ 2 - 1) * Real.cosh s + 2 * Real.sinh s ^ 2 * Real.cosh s := by ring
    _ = (2 * Real.cosh s ^ 2 - 1) * Real.cosh s + 2 * (Real.cosh s ^ 2 - 1) * Real.cosh s := by
        rw [show Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 by linarith]
    _ = 4 * Real.cosh s ^ 3 - 3 * Real.cosh s := by ring

lemma cosh_four_mul_eq (s : ℝ) :
    Real.cosh (4 * s) = 8 * Real.cosh s ^ 4 - 8 * Real.cosh s ^ 2 + 1 := by
  have h : 4 * s = 2 * (2 * s) := by ring
  rw [h, cosh_two_mul_eq, cosh_two_mul_eq]
  ring

lemma cosh_five_mul_eq (s : ℝ) :
    Real.cosh (5 * s) = 16 * Real.cosh s ^ 5 - 20 * Real.cosh s ^ 3 + 5 * Real.cosh s := by
  have h : 5 * s = 3 * s + 2 * s := by ring
  rw [h, Real.cosh_add, cosh_three_mul_eq, cosh_two_mul_eq, Real.sinh_two_mul]
  have hcs := Real.cosh_sq_sub_sinh_sq s
  have hsinh3 : Real.sinh (3 * s) = Real.sinh s * (4 * Real.cosh s ^ 2 - 1) := by
    have h3 : 3 * s = 2 * s + s := by ring
    rw [h3, Real.sinh_add, Real.sinh_two_mul, cosh_two_mul_eq]
    ring
  rw [hsinh3]
  calc (4 * Real.cosh s ^ 3 - 3 * Real.cosh s) * (2 * Real.cosh s ^ 2 - 1) +
        Real.sinh s * (4 * Real.cosh s ^ 2 - 1) * (2 * Real.sinh s * Real.cosh s)
      = (4 * Real.cosh s ^ 3 - 3 * Real.cosh s) * (2 * Real.cosh s ^ 2 - 1) +
        Real.sinh s ^ 2 * (2 * Real.cosh s * (4 * Real.cosh s ^ 2 - 1)) := by ring
    _ = (4 * Real.cosh s ^ 3 - 3 * Real.cosh s) * (2 * Real.cosh s ^ 2 - 1) +
        (Real.cosh s ^ 2 - 1) * (2 * Real.cosh s * (4 * Real.cosh s ^ 2 - 1)) := by
        rw [show Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 by linarith]
    _ = 16 * Real.cosh s ^ 5 - 20 * Real.cosh s ^ 3 + 5 * Real.cosh s := by ring

def d0ChebMat (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 2 * c ^ 2 - 1, 8 * c ^ 4 - 8 * c ^ 2 + 1, 8 * c ^ 4 - 8 * c ^ 2 + 1],
    ![2 * c ^ 2 - 1, 1, 4 * c ^ 3 - 3 * c, 4 * c ^ 3 - 3 * c],
    ![8 * c ^ 4 - 8 * c ^ 2 + 1, 4 * c ^ 3 - 3 * c, 1, 16 * c ^ 5 - 20 * c ^ 3 + 5 * c],
    ![8 * c ^ 4 - 8 * c ^ 2 + 1, 4 * c ^ 3 - 3 * c, 16 * c ^ 5 - 20 * c ^ 3 + 5 * c, 1]]

lemma d0ChebMat_det (c : ℝ) :
    (d0ChebMat c).det =
      -2 * (c - 1) ^ 3 * (4 * c ^ 2 + 2 * c - 1) ^ 3 * pReal c := by
  rw [det_fin4_eq]
  simp only [d0ChebMat, pReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons]
  ring

lemma d0_sphereGram_eq (s : ℝ) : sphereGram d0 s = d0ChebMat (Real.cos s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphereGram, d0, d0Nat, d0ChebMat]
  all_goals first
    | (rw [mul_comm s 2]; exact cos_two_mul_eq s)
    | (rw [mul_comm s 3]; exact cos_three_mul_eq s)
    | (rw [mul_comm s 4]; exact cos_four_mul_eq s)
    | (rw [mul_comm s 5]; exact cos_five_mul_eq s)

lemma d0_hyperbolicGram_eq (s : ℝ) : hyperbolicGram d0 s = d0ChebMat (Real.cosh s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hyperbolicGram, d0, d0Nat, d0ChebMat]
  all_goals first
    | (rw [mul_comm s 2]; exact cosh_two_mul_eq s)
    | (rw [mul_comm s 3]; exact cosh_three_mul_eq s)
    | (rw [mul_comm s 4]; exact cosh_four_mul_eq s)
    | (rw [mul_comm s 5]; exact cosh_five_mul_eq s)

lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t - Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      rwa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by norm_num] at h
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub hb
      rwa [zero_sub] at h
    have h3 := h1.sub h2
    rwa [show -Real.sin t - -t = t - Real.sin t by ring] at h3
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hf_deriv t).deriv]
        linarith [Real.sin_le (le_of_lt ht)])
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  dsimp [f] at h0
  norm_num at h0
  linarith

lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let g : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have hb : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (t ^ 2 / 2) t := by
      have h := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
      rwa [show ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 = t ^ 2 / 2 by norm_num; ring] at h
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t :=
      (hasDerivAt_id t).sub hb
    exact h1.sub h2
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hg_deriv t).deriv]
        linarith [one_sub_sq_div_two_le_cos (le_of_lt ht)])
  have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    have h0 := hg_mono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    dsimp [g] at h0 ⊢
    norm_num at h0
    linarith
  let h : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (g t) t := by
    intro t
    have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      have h' := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      rwa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by norm_num] at h'
    have hc : HasDerivAt (fun u : ℝ => u ^ 4 / 24) (t ^ 3 / 6) t := by
      have h' := (hasDerivAt_pow 4 t).div_const (24 : ℝ)
      rwa [show ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 = t ^ 3 / 6 by norm_num; ring] at h'
    have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
      have h' := ((hasDerivAt_const t (1 : ℝ)).sub hb).add hc
      rwa [zero_sub] at h'
    have h2 := h1.sub (Real.hasDerivAt_cos t)
    rwa [show -t + t ^ 3 / 6 - -Real.sin t = g t by dsimp [g]; ring] at h2
  have hh_mono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hh_deriv t).deriv]
        exact hg_nonneg t (le_of_lt ht))
  have h0 := hh_mono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  dsimp [h] at h0
  norm_num at h0
  linarith

lemma d0_isFourMetric : IsFourMetric d0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [d0, d0Nat]
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | contradiction | (simp [d0, d0Nat])
  · intro i j; fin_cases i <;> fin_cases j <;> simp [d0, d0Nat]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [d0, d0Nat]

lemma d0_strict_tri :
    ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → d0 i k < d0 i j + d0 j k := by
  intro i j k hij hjk hik
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (norm_num [d0, d0Nat])

lemma d0_treeModel : treeModel d0 := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [d0, d0Nat]

lemma d0_perim_le_13 (i j k : Fin 4) : d0 i j + d0 j k + d0 k i ≤ 13 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [d0, d0Nat]

lemma d0_cayleyMenger_det_ne_zero : (cayleyMenger d0).det ≠ 0 := by
  rw [cayleyMenger_det_eq d0 d0_isFourMetric, Matrix.det_fin_three]
  have h01 : d0 0 1 = 2 := by simp [d0, show d0Nat 0 1 = 2 from rfl]
  have h02 : d0 0 2 = 4 := by simp [d0, show d0Nat 0 2 = 4 from rfl]
  have h03 : d0 0 3 = 4 := by simp [d0, show d0Nat 0 3 = 4 from rfl]
  have h11 : d0 1 1 = 0 := by simp [d0, show d0Nat 1 1 = 0 from rfl]
  have h12 : d0 1 2 = 3 := by simp [d0, show d0Nat 1 2 = 3 from rfl]
  have h13 : d0 1 3 = 3 := by simp [d0, show d0Nat 1 3 = 3 from rfl]
  have h21 : d0 2 1 = 3 := by simp [d0, show d0Nat 2 1 = 3 from rfl]
  have h22 : d0 2 2 = 0 := by simp [d0, show d0Nat 2 2 = 0 from rfl]
  have h23 : d0 2 3 = 5 := by simp [d0, show d0Nat 2 3 = 5 from rfl]
  have h31 : d0 3 1 = 3 := by simp [d0, show d0Nat 3 1 = 3 from rfl]
  have h32 : d0 3 2 = 5 := by simp [d0, show d0Nat 3 2 = 5 from rfl]
  have h33 : d0 3 3 = 0 := by simp [d0, show d0Nat 3 3 = 0 from rfl]
  simp only [flatGram, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    h01, h02, h03, h11, h12, h13, h21, h22, h23, h31, h32, h33]
  norm_num

lemma part1_main :
    ∀ d : Distances, IsFourMetric d → ∀ K : WithBot ℝ,
      embeds d K ↔ implicitAdmissible d K := by
  intro d hd K
  unfold embeds implicitAdmissible
  refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ ?_))
  · exact and_congr_right fun _ => flatModel_iff_cayleyMenger_det_eq_zero hd
  · refine exists_congr fun s => and_congr_right fun hs => and_congr_right fun _ => ?_
    exact sphereModel_iff hd hs
  · refine exists_congr fun s => and_congr_right fun hs => and_congr_right fun _ => ?_
    exact hyperbolicModel_iff hd hs

lemma part2_main :
    ∃ d : Distances, IsFourMetric d ∧
      (∀ i j, ∃ n : ℕ, d i j = n) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i k < d i j + d j k) ∧
      ∃ κ : ℝ, 0 < κ ∧
        (∀ K : WithBot ℝ, embeds d K ↔ K = ⊥ ∨ K = ↑κ) ∧
        ((Real.cos (Real.sqrt κ) : ℝ) : ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨_, _, c0, _, _, _, _, hc0_mem, hc0_root⟩ := pReal_exists_three_roots
  set s0 := Real.arccos c0
  have hs0_pos : 0 < s0 := by
    have hlt : c0 < 1 := hc0_mem.2
    have := Real.strictAntiOn_arccos ⟨by linarith [hc0_mem.1], le_of_lt hlt⟩
      ⟨by norm_num, le_refl 1⟩ hlt
    simpa [s0] using this
  have hs0_lt : s0 < 12 / 25 := by
    have hcos_lt : Real.cos (12 / 25) < c0 := by
      have h1 := cos_le_taylor4 (x := 12 / 25) (by norm_num)
      linarith [hc0_mem.1]
    have hcos_eq : Real.cos s0 = c0 := Real.cos_arccos (by linarith [hc0_mem.1]) (le_of_lt hc0_mem.2)
    have h12_mem : (12 / 25 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨by norm_num, by linarith [Real.pi_gt_d2]⟩
    have hs0_mem : s0 ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg c0, Real.arccos_le_pi c0⟩
    by_contra hge
    push Not at hge
    have hle : Real.cos s0 ≤ Real.cos (12 / 25) :=
      Real.strictAntiOn_cos.antitoneOn h12_mem hs0_mem hge
    linarith
  have hs0_perim : ∀ i j k : Fin 4, s0 * (d0 i j + d0 j k + d0 k i) ≤ 2 * Real.pi := by
    intro i j k
    have h13 := d0_perim_le_13 i j k
    have hnn : 0 ≤ d0 i j + d0 j k + d0 k i := by
      have := metric_nonneg d0_isFourMetric i j
      have := metric_nonneg d0_isFourMetric j k
      have := metric_nonneg d0_isFourMetric k i
      linarith
    have hpi := Real.pi_gt_d2
    nlinarith
  have hs0_det : (sphereGram d0 s0).det = 0 := by
    rw [d0_sphereGram_eq, d0ChebMat_det,
      Real.cos_arccos (by linarith [hc0_mem.1]) (le_of_lt hc0_mem.2), hc0_root, mul_zero]
  refine ⟨d0, d0_isFourMetric, fun i j => ⟨d0Nat i j, rfl⟩, d0_strict_tri,
    s0 ^ 2, sq_pos_of_pos hs0_pos, ?_, ?_⟩
  · intro K
    rw [part1_main d0 d0_isFourMetric K]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, hcm⟩ | ⟨s, hs, rfl, hperim, hdet⟩ | ⟨s, hs, rfl, hdet⟩)
      · exact Or.inl rfl
      · exact (d0_cayleyMenger_det_ne_zero hcm).elim
      · right
        have h13 : s * 13 ≤ 2 * Real.pi := by
          have h := hperim 0 2 3
          have h02 : d0 0 2 = 4 := by simp [d0, show d0Nat 0 2 = 4 from rfl]
          have h23 : d0 2 3 = 5 := by simp [d0, show d0Nat 2 3 = 5 from rfl]
          have h30 : d0 3 0 = 4 := by simp [d0, show d0Nat 3 0 = 4 from rfl]
          rw [h02, h23, h30] at h
          linarith
        have hs_lt_half : s < 1 / 2 := by linarith [Real.pi_lt_d2]
        have hcos_gt : 3 / 4 < Real.cos s := by
          have h1 := one_sub_sq_div_two_le_cos (le_of_lt hs)
          nlinarith
        have hcos_lt_one : Real.cos s < 1 := by
          have := Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
            ⟨le_of_lt hs, by linarith [Real.pi_gt_d2]⟩ hs
          simpa using this
        rw [d0_sphereGram_eq, d0ChebMat_det] at hdet
        have hquad : 0 < 4 * Real.cos s ^ 2 + 2 * Real.cos s - 1 := by nlinarith
        have hp0 : pReal (Real.cos s) = 0 := by
          rcases mul_eq_zero.mp hdet with hleft | hp
          · rcases mul_eq_zero.mp hleft with h1 | h2
            · rcases mul_eq_zero.mp h1 with hneg2 | hcm1
              · norm_num at hneg2
              · have := eq_zero_of_pow_eq_zero hcm1; linarith
            · have := eq_zero_of_pow_eq_zero h2; linarith
          · exact hp
        have hcos_eq : Real.cos s = c0 :=
          pReal_strictMono_right.injOn (le_of_lt hcos_gt)
            (show (3 / 4 : ℝ) ≤ c0 by linarith [hc0_mem.1])
            (hp0.trans hc0_root.symm)
        have hcos_eq' : Real.cos s = Real.cos s0 := by
          rw [hcos_eq, Real.cos_arccos (by linarith [hc0_mem.1]) (le_of_lt hc0_mem.2)]
        have hs_eq : s = s0 := Real.injOn_cos
          ⟨le_of_lt hs, by linarith [Real.pi_gt_d2]⟩
          ⟨Real.arccos_nonneg c0, Real.arccos_le_pi c0⟩ hcos_eq'
        rw [hs_eq]
      · exfalso
        rw [d0_hyperbolicGram_eq, d0ChebMat_det] at hdet
        have hch : 1 < Real.cosh s := Real.one_lt_cosh.mpr hs.ne'
        have hquad : 0 < 4 * Real.cosh s ^ 2 + 2 * Real.cosh s - 1 := by nlinarith
        have hp_pos : 0 < pReal (Real.cosh s) := by
          have h1 : pReal 1 < pReal (Real.cosh s) :=
            pReal_strictMono_right (by norm_num) (show (3 / 4 : ℝ) ≤ Real.cosh s by linarith) hch
          have hp1 : pReal 1 = 7 := by unfold pReal; norm_num
          linarith
        have hne : -2 * (Real.cosh s - 1) ^ 3 * (4 * Real.cosh s ^ 2 + 2 * Real.cosh s - 1) ^ 3 *
            pReal (Real.cosh s) ≠ 0 := by
          apply mul_ne_zero
          · apply mul_ne_zero
            · apply mul_ne_zero (by norm_num) (pow_ne_zero 3 (by linarith))
            · exact pow_ne_zero 3 hquad.ne'
          · exact hp_pos.ne'
        exact hne hdet
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, d0_treeModel⟩
      · exact Or.inr (Or.inr (Or.inl ⟨s0, hs0_pos, rfl, hs0_perim, hs0_det⟩))
  · rw [Real.sqrt_sq (le_of_lt hs0_pos),
      Real.cos_arccos (by linarith [hc0_mem.1]) (le_of_lt hc0_mem.2)]
    exact root_not_solvableByRad hc0_root

noncomputable def myArccosh(w : ℝ) : ℝ := Real.log (w + Real.sqrt (w ^ 2 - 1))

lemma cosh_myArccosh {w : ℝ} (hw : 1 ≤ w) : Real.cosh (myArccosh w) = w := by
  unfold myArccosh
  have hsq : 0 ≤ w ^ 2 - 1 := by nlinarith
  have hpos : 0 < w + Real.sqrt (w ^ 2 - 1) := by
    have := Real.sqrt_nonneg (w ^ 2 - 1); linarith
  have hprod : (w + Real.sqrt (w ^ 2 - 1)) * (w - Real.sqrt (w ^ 2 - 1)) = 1 := by
    have hs := Real.sq_sqrt hsq
    nlinarith
  have hinv : (w + Real.sqrt (w ^ 2 - 1))⁻¹ = w - Real.sqrt (w ^ 2 - 1) :=
    (eq_inv_of_mul_eq_one_right (by linarith [hprod])).symm
  rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

lemma myArccosh_pos_of_gt_one {w : ℝ} (hw : 1 < w) : 0 < myArccosh w := by
  unfold myArccosh
  apply Real.log_pos
  have := Real.sqrt_nonneg (w ^ 2 - 1)
  linarith

lemma myArccosh_gt_of_gt_cosh {w t : ℝ} (ht : 0 ≤ t) (h : Real.cosh t < w) :
    t < myArccosh w := by
  have hw : 1 < w := lt_of_le_of_lt (Real.one_le_cosh t) h
  have ha : 0 ≤ myArccosh w := le_of_lt (myArccosh_pos_of_gt_one hw)
  by_contra hle
  push Not at hle
  have hc : Real.cosh (myArccosh w) ≤ Real.cosh t := by
    rw [Real.cosh_le_cosh, abs_of_nonneg ha, abs_of_nonneg ht]
    exact hle
  rw [cosh_myArccosh (le_of_lt hw)] at hc
  linarith

lemma myArccosh_le_log_two_mul {w : ℝ} (hw : 1 ≤ w) :
    myArccosh w ≤ Real.log (2 * w) := by
  unfold myArccosh
  apply Real.log_le_log
  · have := Real.sqrt_nonneg (w ^ 2 - 1); linarith
  · have hsq : Real.sqrt (w ^ 2 - 1) ≤ w := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    linarith

def InBox (r : Fin 5 → ℝ) : Prop :=
  r 0 ∈ Set.Icc (19 / 20 : ℝ) (21 / 20) ∧
  r 1 ∈ Set.Icc (23 / 20 : ℝ) (25 / 20) ∧
  r 2 ∈ Set.Icc (25 / 20 : ℝ) (27 / 20) ∧
  r 3 ∈ Set.Icc (29 / 20 : ℝ) (31 / 20) ∧
  r 4 ∈ Set.Icc (23 / 20 : ℝ) (25 / 20)

noncomputable def hypCth (r : Fin 5 → ℝ) (s : ℝ) : ℝ :=
  (Real.cosh (s * r 0) * Real.cosh (s * r 1) - Real.cosh (s * r 3)) /
    (Real.sinh (s * r 0) * Real.sinh (s * r 1))

noncomputable def hypCph (r : Fin 5 → ℝ) (s : ℝ) : ℝ :=
  (Real.cosh (s * r 0) * Real.cosh (s * r 2) - Real.cosh (s * r 4)) /
    (Real.sinh (s * r 0) * Real.sinh (s * r 2))

noncomputable def hypW (r : Fin 5 → ℝ) (s : ℝ) : ℝ :=
  let cth := hypCth r s
  let cph := hypCph r s
  let sth := Real.sqrt (1 - cth ^ 2)
  let sph := Real.sqrt (1 - cph ^ 2)
  Real.cosh (s * r 1) * Real.cosh (s * r 2) -
    Real.sinh (s * r 1) * Real.sinh (s * r 2) * (cth * cph - sth * sph)

noncomputable def hypD23 (r : Fin 5 → ℝ) (s : ℝ) : ℝ :=
  myArccosh (hypW r s) / s

noncomputable def hypDist (r : Fin 5 → ℝ) (s : ℝ) : Distances :=
  ![![0, r 0, r 1, r 2],
    ![r 0, 0, r 3, r 4],
    ![r 1, r 3, 0, hypD23 r s],
    ![r 2, r 4, hypD23 r s, 0]]

lemma cosh_lt_of_abs_lt {a b : ℝ} (h : |a| < b) : Real.cosh a < Real.cosh b := by
  rw [Real.cosh_lt_cosh]
  exact lt_of_lt_of_le h (le_abs_self b)

lemma hypCth_abs_lt_one {r : Fin 5 → ℝ} (hr : InBox r) {s : ℝ} (hs : 0 < s) :
    |hypCth r s| < 1 := by
  obtain ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, _, ⟨h3l, h3u⟩, _⟩ := hr
  have hs0 : 0 < Real.sinh (s * r 0) := Real.sinh_pos_iff.mpr (by nlinarith)
  have hs1 : 0 < Real.sinh (s * r 1) := Real.sinh_pos_iff.mpr (by nlinarith)
  have hden : 0 < Real.sinh (s * r 0) * Real.sinh (s * r 1) := mul_pos hs0 hs1
  have hlt1 : Real.cosh (s * r 0 - s * r 1) < Real.cosh (s * r 3) := by
    apply cosh_lt_of_abs_lt
    rw [abs_lt]; constructor <;> nlinarith
  have hlt2 : Real.cosh (s * r 3) < Real.cosh (s * r 0 + s * r 1) := by
    apply cosh_lt_of_abs_lt
    rw [abs_lt]; constructor <;> nlinarith
  rw [Real.cosh_sub] at hlt1
  rw [Real.cosh_add] at hlt2
  unfold hypCth
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

lemma hypCph_abs_lt_one {r : Fin 5 → ℝ} (hr : InBox r) {s : ℝ} (hs : 0 < s) :
    |hypCph r s| < 1 := by
  obtain ⟨⟨h0l, h0u⟩, _, ⟨h2l, h2u⟩, _, ⟨h4l, h4u⟩⟩ := hr
  have hs0 : 0 < Real.sinh (s * r 0) := Real.sinh_pos_iff.mpr (by nlinarith)
  have hs2 : 0 < Real.sinh (s * r 2) := Real.sinh_pos_iff.mpr (by nlinarith)
  have hden : 0 < Real.sinh (s * r 0) * Real.sinh (s * r 2) := mul_pos hs0 hs2
  have hlt1 : Real.cosh (s * r 0 - s * r 2) < Real.cosh (s * r 4) := by
    apply cosh_lt_of_abs_lt
    rw [abs_lt]; constructor <;> nlinarith
  have hlt2 : Real.cosh (s * r 4) < Real.cosh (s * r 0 + s * r 2) := by
    apply cosh_lt_of_abs_lt
    rw [abs_lt]; constructor <;> nlinarith
  rw [Real.cosh_sub] at hlt1
  rw [Real.cosh_add] at hlt2
  unfold hypCph
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

lemma hypW_formula {r : Fin 5 → ℝ} (hr : InBox r) {s : ℝ} (hs : 0 < s) :
    let A := (Real.cosh (s * r 3) - Real.cosh (s * r 0 - s * r 1)) *
      (Real.cosh (s * r 0 + s * r 2) - Real.cosh (s * r 4)) / (2 * Real.sinh (s * r 0) ^ 2)
    let B := (Real.cosh (s * r 0 + s * r 1) - Real.cosh (s * r 3)) *
      (Real.cosh (s * r 4) - Real.cosh (s * r 0 - s * r 2)) / (2 * Real.sinh (s * r 0) ^ 2)
    0 < A ∧ 0 < B ∧ hypW r s = Real.cosh (s * r 1 - s * r 2) + (Real.sqrt A + Real.sqrt B) ^ 2 := by
  have ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h4l, h4u⟩⟩ := hr
  have hs0 : 0 < Real.sinh (s * r 0) := Real.sinh_pos_iff.mpr (by nlinarith)
  have hs1 : 0 < Real.sinh (s * r 1) := Real.sinh_pos_iff.mpr (by nlinarith)
  have hs2 : 0 < Real.sinh (s * r 2) := Real.sinh_pos_iff.mpr (by nlinarith)
  have hcth := hypCth_abs_lt_one hr hs
  have hcph := hypCph_abs_lt_one hr hs
  set cth := hypCth r s
  set cph := hypCph r s
  have h1m_th : 1 - cth = (Real.cosh (s * r 3) - Real.cosh (s * r 0 - s * r 1)) /
      (Real.sinh (s * r 0) * Real.sinh (s * r 1)) := by
    dsimp [cth, hypCth]
    rw [Real.cosh_sub]
    field_simp [hs0.ne', hs1.ne']
    ring
  have h1p_th : 1 + cth = (Real.cosh (s * r 0 + s * r 1) - Real.cosh (s * r 3)) /
      (Real.sinh (s * r 0) * Real.sinh (s * r 1)) := by
    dsimp [cth, hypCth]
    rw [Real.cosh_add]
    field_simp [hs0.ne', hs1.ne']
    ring
  have h1m_ph : 1 - cph = (Real.cosh (s * r 4) - Real.cosh (s * r 0 - s * r 2)) /
      (Real.sinh (s * r 0) * Real.sinh (s * r 2)) := by
    dsimp [cph, hypCph]
    rw [Real.cosh_sub]
    field_simp [hs0.ne', hs2.ne']
    ring
  have h1p_ph : 1 + cph = (Real.cosh (s * r 0 + s * r 2) - Real.cosh (s * r 4)) /
      (Real.sinh (s * r 0) * Real.sinh (s * r 2)) := by
    dsimp [cph, hypCph]
    rw [Real.cosh_add]
    field_simp [hs0.ne', hs2.ne']
    ring
  have hmth_pos : 0 < 1 - cth := by linarith [(abs_lt.mp hcth).2]
  have hpth_pos : 0 < 1 + cth := by linarith [(abs_lt.mp hcth).1]
  have hmph_pos : 0 < 1 - cph := by linarith [(abs_lt.mp hcph).2]
  have hpph_pos : 0 < 1 + cph := by linarith [(abs_lt.mp hcph).1]
  set A := (Real.cosh (s * r 3) - Real.cosh (s * r 0 - s * r 1)) *
    (Real.cosh (s * r 0 + s * r 2) - Real.cosh (s * r 4)) / (2 * Real.sinh (s * r 0) ^ 2)
  set B := (Real.cosh (s * r 0 + s * r 1) - Real.cosh (s * r 3)) *
    (Real.cosh (s * r 4) - Real.cosh (s * r 0 - s * r 2)) / (2 * Real.sinh (s * r 0) ^ 2)
  have hA_eq : A = Real.sinh (s * r 1) * Real.sinh (s * r 2) * ((1 - cth) * (1 + cph) / 2) := by
    rw [h1m_th, h1p_ph]
    dsimp [A]
    field_simp [hs0.ne', hs1.ne', hs2.ne']
  have hB_eq : B = Real.sinh (s * r 1) * Real.sinh (s * r 2) * ((1 + cth) * (1 - cph) / 2) := by
    rw [h1p_th, h1m_ph]
    dsimp [B]
    field_simp [hs0.ne', hs1.ne', hs2.ne']
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  refine ⟨hA_pos, hB_pos, ?_⟩
  have hAB : Real.sqrt (A * B) = Real.sinh (s * r 1) * Real.sinh (s * r 2) *
      (Real.sqrt (1 - cth ^ 2) * Real.sqrt (1 - cph ^ 2) / 2) := by
    have hprod : A * B = (Real.sinh (s * r 1) * Real.sinh (s * r 2) / 2) ^ 2 *
        ((1 - cth ^ 2) * (1 - cph ^ 2)) := by
      rw [hA_eq, hB_eq]; ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by nlinarith [hmth_pos, hpth_pos])]
    ring
  have hsq : (Real.sqrt A + Real.sqrt B) ^ 2 =
      Real.sinh (s * r 1) * Real.sinh (s * r 2) *
        (1 - cth * cph + Real.sqrt (1 - cth ^ 2) * Real.sqrt (1 - cph ^ 2)) := by
    have h1 : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * Real.sqrt (A * B) := by
      rw [add_sq, Real.sq_sqrt (le_of_lt hA_pos), Real.sq_sqrt (le_of_lt hB_pos),
        mul_assoc, ← Real.sqrt_mul (le_of_lt hA_pos)]
      ring
    rw [h1, hAB, hA_eq, hB_eq]
    ring
  unfold hypW
  dsimp only
  rw [hsq, Real.cosh_sub]
  ring

lemma hypDist_hyperbolicModel {r : Fin 5 → ℝ} (hr : InBox r) {s : ℝ} (hs : 0 < s) :
    hyperbolicModel (hypDist r s) s := by
  have hcth := hypCth_abs_lt_one hr hs
  have hcph := hypCph_abs_lt_one hr hs
  obtain ⟨_, _, hW_eq⟩ := hypW_formula hr hs
  have hW_ge : 1 ≤ hypW r s := by
    rw [hW_eq]
    have hsq := sq_nonneg (Real.sqrt ((Real.cosh (s * r 3) - Real.cosh (s * r 0 - s * r 1)) *
        (Real.cosh (s * r 0 + s * r 2) - Real.cosh (s * r 4)) / (2 * Real.sinh (s * r 0) ^ 2)) +
      Real.sqrt ((Real.cosh (s * r 0 + s * r 1) - Real.cosh (s * r 3)) *
        (Real.cosh (s * r 4) - Real.cosh (s * r 0 - s * r 2)) / (2 * Real.sinh (s * r 0) ^ 2)))
    linarith [Real.one_le_cosh (s * r 1 - s * r 2)]
  set cth := hypCth r s
  set cph := hypCph r s
  set sth := Real.sqrt (1 - cth ^ 2)
  set sph := Real.sqrt (1 - cph ^ 2)
  have hsth_sq : sth ^ 2 = 1 - cth ^ 2 := Real.sq_sqrt (by nlinarith [(abs_lt.mp hcth).1, (abs_lt.mp hcth).2])
  have hsph_sq : sph ^ 2 = 1 - cph ^ 2 := Real.sq_sqrt (by nlinarith [(abs_lt.mp hcph).1, (abs_lt.mp hcph).2])
  have h0l := hr.1.1; have h1l := hr.2.1.1; have h2l := hr.2.2.1.1
  have hs0 : Real.sinh (s * r 0) ≠ 0 := (Real.sinh_pos_iff.mpr (by nlinarith)).ne'
  have hs1 : Real.sinh (s * r 1) ≠ 0 := (Real.sinh_pos_iff.mpr (by nlinarith)).ne'
  have hs2 : Real.sinh (s * r 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by nlinarith)).ne'
  let t : Fin 4 → ℝ := ![1, Real.cosh (s * r 0), Real.cosh (s * r 1), Real.cosh (s * r 2)]
  let x : Fin 4 → ℝ := ![0, Real.sinh (s * r 0), Real.sinh (s * r 1) * cth, Real.sinh (s * r 2) * cph]
  let y : Fin 4 → ℝ := ![0, 0, Real.sinh (s * r 1) * sth, -(Real.sinh (s * r 2) * sph)]
  refine ⟨t, x, y, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [t]
    · simp [t, Real.cosh_pos]
    · simp [t, Real.cosh_pos]
    · simp [t, Real.cosh_pos]
  · intro i j
    have h12 : Real.cosh (s * r 0) * Real.cosh (s * r 1) -
        Real.sinh (s * r 0) * (Real.sinh (s * r 1) * cth) = Real.cosh (s * r 3) := by
      dsimp [cth, hypCth]; field_simp [hs0, hs1]; ring
    have h13 : Real.cosh (s * r 0) * Real.cosh (s * r 2) -
        Real.sinh (s * r 0) * (Real.sinh (s * r 2) * cph) = Real.cosh (s * r 4) := by
      dsimp [cph, hypCph]; field_simp [hs0, hs2]; ring
    have h23 : Real.cosh (s * r 1) * Real.cosh (s * r 2) -
        Real.sinh (s * r 1) * cth * (Real.sinh (s * r 2) * cph) -
        Real.sinh (s * r 1) * sth * -(Real.sinh (s * r 2) * sph) =
        Real.cosh (s * hypD23 r s) := by
      rw [hypD23, mul_div_cancel₀ _ hs.ne', cosh_myArccosh hW_ge]
      unfold hypW; dsimp only [cth, cph, sth, sph]; ring
    have h00 : (1 : ℝ) * 1 - 0 * 0 - 0 * 0 = Real.cosh (s * 0) := by simp
    have h11 : Real.cosh (s * r 0) * Real.cosh (s * r 0) - Real.sinh (s * r 0) * Real.sinh (s * r 0) - 0 * 0 = Real.cosh (s * 0) := by
      simp only [mul_zero, Real.cosh_zero, sub_zero]
      linarith only [Real.cosh_sq_sub_sinh_sq (s * r 0)]
    have h22 : Real.cosh (s * r 1) * Real.cosh (s * r 1) -
        (Real.sinh (s * r 1) * cth) * (Real.sinh (s * r 1) * cth) -
        (Real.sinh (s * r 1) * sth) * (Real.sinh (s * r 1) * sth) = Real.cosh (s * 0) := by
      simp only [mul_zero, Real.cosh_zero]
      have hcs := Real.cosh_sq_sub_sinh_sq (s * r 1)
      calc Real.cosh (s * r 1) * Real.cosh (s * r 1) -
           (Real.sinh (s * r 1) * cth) * (Real.sinh (s * r 1) * cth) -
           (Real.sinh (s * r 1) * sth) * (Real.sinh (s * r 1) * sth)
          = Real.cosh (s * r 1) ^ 2 - Real.sinh (s * r 1) ^ 2 * (cth ^ 2 + sth ^ 2) := by ring
        _ = Real.cosh (s * r 1) ^ 2 - Real.sinh (s * r 1) ^ 2 * 1 := by rw [hsth_sq]; ring
        _ = 1 := by linarith only [hcs]
    have h33 : Real.cosh (s * r 2) * Real.cosh (s * r 2) -
        (Real.sinh (s * r 2) * cph) * (Real.sinh (s * r 2) * cph) -
        -(Real.sinh (s * r 2) * sph) * -(Real.sinh (s * r 2) * sph) = Real.cosh (s * 0) := by
      simp only [mul_zero, Real.cosh_zero]
      have hcs := Real.cosh_sq_sub_sinh_sq (s * r 2)
      calc Real.cosh (s * r 2) * Real.cosh (s * r 2) -
           (Real.sinh (s * r 2) * cph) * (Real.sinh (s * r 2) * cph) -
           -(Real.sinh (s * r 2) * sph) * -(Real.sinh (s * r 2) * sph)
          = Real.cosh (s * r 2) ^ 2 - Real.sinh (s * r 2) ^ 2 * (cph ^ 2 + sph ^ 2) := by ring
        _ = Real.cosh (s * r 2) ^ 2 - Real.sinh (s * r 2) ^ 2 * 1 := by rw [hsph_sq]; ring
        _ = 1 := by linarith only [hcs]
    fin_cases i <;> fin_cases j
    · simpa [t, x, y, hypDist] using h00
    · simp [t, x, y, hypDist]
    · simp [t, x, y, hypDist]
    · simp [t, x, y, hypDist]
    · simp [t, x, y, hypDist]
    · simpa [t, x, y, hypDist] using h11
    · simpa [t, x, y, hypDist] using h12
    · simpa [t, x, y, hypDist] using h13
    · simp [t, x, y, hypDist]
    · simpa [t, x, y, hypDist, mul_comm] using h12
    · simpa [t, x, y, hypDist] using h22
    · simpa [t, x, y, hypDist] using h23
    · simp [t, x, y, hypDist]
    · simpa [t, x, y, hypDist, mul_comm] using h13
    · simpa [t, x, y, hypDist, mul_comm] using h23
    · simpa [t, x, y, hypDist] using h33

lemma exp_neg_le_inv_two_pow {x : ℝ} {n : ℕ} (hx : (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ (1 / 2 : ℝ) ^ n := by
  have h1 : Real.exp (-x) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h2 : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2e n
      _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul]; simp
  rw [Real.exp_neg, Real.exp_neg] at h1
  have hpos : (0 : ℝ) < Real.exp (n : ℝ) := Real.exp_pos _
  have hinv : (Real.exp (n : ℝ))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
    (inv_le_inv₀ hpos (by positivity)).mpr h2
  have hpow : ((2 : ℝ) ^ n)⁻¹ = (1 / 2 : ℝ) ^ n := by
    rw [one_div, inv_pow]
  rw [Real.exp_neg, ← hpow]
  exact le_trans h1 hinv

lemma cosh_sub_cosh_bounds {a b c : ℝ} (ha : c ≤ a) (hb : |b| + c ≤ a) (hc : 0 ≤ c) :
    Real.exp a / 2 * (1 - 2 * Real.exp (-c)) ≤ Real.cosh a - Real.cosh b ∧
    Real.cosh a - Real.cosh b ≤ Real.exp a / 2 * (1 + Real.exp (-c)) := by
  have hca_lo : Real.exp a / 2 ≤ Real.cosh a := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-a)]
  have hca_hi : Real.cosh a ≤ Real.exp a / 2 * (1 + Real.exp (-c)) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-a) ≤ Real.exp (a - c) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp a * Real.exp (-c) = Real.exp (a - c) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    linarith
  have hcb_pos : 0 < Real.cosh b := Real.cosh_pos b
  have hcb_hi : Real.cosh b ≤ Real.exp (a - c) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp b ≤ Real.exp (a - c) :=
      Real.exp_le_exp.mpr (by linarith [le_abs_self b])
    have h2 : Real.exp (-b) ≤ Real.exp (a - c) :=
      Real.exp_le_exp.mpr (by linarith [neg_le_abs b])
    linarith
  have hmul : Real.exp a * Real.exp (-c) = Real.exp (a - c) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  constructor <;> linarith

lemma hypD23_asymptotics {r : Fin 5 → ℝ} (hr : InBox r) :
    let L := r 2 + r 3 - r 0
    ∀ s : ℝ, 80 ≤ s →
      0 < hypD23 r s - L ∧ hypD23 r s - L ≤ 8 * Real.exp (-s / 10) ∧
      hypD23 r s < L + 1 / 10 := by
  have ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h4l, h4u⟩⟩ := hr
  intro L s hs
  have hs_pos : 0 < s := by linarith
  set delta := (r 2 + r 3) - (r 1 + r 4)
  have hL_ge : (33 / 20 : ℝ) ≤ L := by dsimp [L]; linarith
  have hL_le : L ≤ 39 / 20 := by dsimp [L]; linarith
  have hdel_ge : (1 / 5 : ℝ) ≤ delta := by dsimp [delta]; linarith
  have hdel_le : delta ≤ 3 / 5 := by dsimp [delta]; linarith
  set eps := Real.exp (-s / 2)
  have heps_pos : 0 < eps := Real.exp_pos _
  have heps_le : eps ≤ 1 / 100 := by
    have h := exp_neg_le_inv_two_pow (x := s / 2) (n := 7) (by norm_num; linarith)
    have hneg : -(s / 2) = -s / 2 := by ring
    rw [hneg] at h
    linarith [show (1 / 2 : ℝ) ^ 7 ≤ 1 / 100 by norm_num]
  have he10_le : Real.exp (-s / 10) ≤ 1 / 100 := by
    have h := exp_neg_le_inv_two_pow (x := s / 10) (n := 7) (by norm_num; linarith)
    have hneg : -(s / 10) = -s / 10 := by ring
    rw [hneg] at h
    linarith [show (1 / 2 : ℝ) ^ 7 ≤ 1 / 100 by norm_num]
  have he02_le : Real.exp (-s / 5) ≤ 1 / 100 := by
    have h := exp_neg_le_inv_two_pow (x := s / 5) (n := 7) (by norm_num; linarith)
    have hneg : -(s / 5) = -s / 5 := by ring
    rw [hneg] at h
    linarith [show (1 / 2 : ℝ) ^ 7 ≤ 1 / 100 by norm_num]
  obtain ⟨hA_pos, hB_pos, hW_eq⟩ := hypW_formula hr hs_pos
  set A := (Real.cosh (s * r 3) - Real.cosh (s * r 0 - s * r 1)) *
    (Real.cosh (s * r 0 + s * r 2) - Real.cosh (s * r 4)) / (2 * Real.sinh (s * r 0) ^ 2)
  set B := (Real.cosh (s * r 0 + s * r 1) - Real.cosh (s * r 3)) *
    (Real.cosh (s * r 4) - Real.cosh (s * r 0 - s * r 2)) / (2 * Real.sinh (s * r 0) ^ 2)
  have hfA1 := cosh_sub_cosh_bounds (a := s * r 3) (b := s * r 0 - s * r 1) (c := s / 2)
    (by nlinarith only [h3l, hs])
    (by have : |s * r 0 - s * r 1| ≤ s * r 3 - s / 2 := abs_le.mpr ⟨by nlinarith only [h0l, h1u, h3l, hs], by nlinarith only [h0u, h1l, h3l, hs]⟩; linarith)
    (by linarith only [hs])
  have hfA2 := cosh_sub_cosh_bounds (a := s * r 0 + s * r 2) (b := s * r 4) (c := s / 2)
    (by nlinarith only [h0l, h2l, hs])
    (by have : |s * r 4| ≤ s * r 0 + s * r 2 - s / 2 := abs_le.mpr ⟨by nlinarith only [h0l, h2l, h4l, hs], by nlinarith only [h0l, h2l, h4u, hs]⟩; linarith)
    (by linarith only [hs])
  have hfB1 := cosh_sub_cosh_bounds (a := s * r 0 + s * r 1) (b := s * r 3) (c := s / 2)
    (by nlinarith only [h0l, h1l, hs])
    (by have : |s * r 3| ≤ s * r 0 + s * r 1 - s / 2 := abs_le.mpr ⟨by nlinarith only [h0l, h1l, h3l, hs], by nlinarith only [h0l, h1l, h3u, hs]⟩; linarith)
    (by linarith only [hs])
  have hfB2 := cosh_sub_cosh_bounds (a := s * r 4) (b := s * r 0 - s * r 2) (c := s / 2)
    (by nlinarith only [h4l, hs])
    (by have : |s * r 0 - s * r 2| ≤ s * r 4 - s / 2 := abs_le.mpr ⟨by nlinarith only [h0l, h2u, h4l, hs], by nlinarith only [h0u, h2l, h4l, hs]⟩; linarith)
    (by linarith only [hs])
  have hden_pos : 0 < 2 * Real.sinh (s * r 0) ^ 2 := by
    have : 0 < Real.sinh (s * r 0) := Real.sinh_pos_iff.mpr (by nlinarith only [h0l, hs])
    positivity
  have hden_hi : 2 * Real.sinh (s * r 0) ^ 2 ≤ Real.exp (2 * (s * r 0)) / 2 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (s * r 0) - Real.exp (-(s * r 0)) ≤ Real.exp (s * r 0) := by
      linarith [Real.exp_pos (-(s * r 0))]
    have h0 : 0 ≤ Real.exp (s * r 0) - Real.exp (-(s * r 0)) := by
      have : Real.exp (-(s * r 0)) ≤ Real.exp (s * r 0) := Real.exp_le_exp.mpr (by nlinarith only [h0l, hs])
      linarith
    have hsq : (Real.exp (s * r 0) - Real.exp (-(s * r 0))) ^ 2 ≤ Real.exp (s * r 0) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    have he2 : Real.exp (s * r 0) ^ 2 = Real.exp (2 * (s * r 0)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith only [hsq, he2]
  have hden_lo : Real.exp (2 * (s * r 0)) / 2 * (1 - 2 * eps) ≤ 2 * Real.sinh (s * r 0) ^ 2 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(2 * (s * r 0))) ≤ eps := Real.exp_le_exp.mpr (by nlinarith only [h0l, hs])
    have hmul : Real.exp (s * r 0) * Real.exp (-(s * r 0)) = 1 := by
      rw [← Real.exp_add]; simp
    have hsq_eq : (Real.exp (s * r 0) - Real.exp (-(s * r 0))) ^ 2 =
        Real.exp (2 * (s * r 0)) - 2 + Real.exp (-(2 * (s * r 0))) := by
      have e1 : Real.exp (s * r 0) ^ 2 = Real.exp (2 * (s * r 0)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-(s * r 0)) ^ 2 = Real.exp (-(2 * (s * r 0))) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith only [hmul, e1, e2]
    have h2 : 2 ≤ Real.exp (2 * (s * r 0)) * (2 * eps) := by
      have he : Real.exp (2 * (s * r 0)) * eps = Real.exp (2 * (s * r 0) - s / 2) := by
        dsimp [eps]; rw [← Real.exp_add]; congr 1; ring
      rw [mul_left_comm, he]
      have : 1 ≤ Real.exp (2 * (s * r 0) - s / 2) := Real.one_le_exp (by nlinarith only [h0l, hs])
      linarith
    have hpos_tail : 0 < Real.exp (-(2 * (s * r 0))) := Real.exp_pos _
    linarith only [hsq_eq, h2, hpos_tail]
  -- Simplify exp ratios for A and B
  have hexpA : Real.exp (s * r 3) * Real.exp (s * r 0 + s * r 2) / Real.exp (2 * (s * r 0)) =
      Real.exp (s * L) := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; dsimp [L]; ring
  have hexpB : Real.exp (s * r 0 + s * r 1) * Real.exp (s * r 4) / Real.exp (2 * (s * r 0)) =
      Real.exp (s * (L - delta)) := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; dsimp [L, delta]; ring
  have hneg_half : -(s / 2) = -s / 2 := by ring
  rw [hneg_half] at hfA1 hfA2 hfB1 hfB2
  -- Bounds on A
  have h1m2 : 0 ≤ 1 - 2 * eps := by linarith only [heps_le]
  have h1m2_pos : 0 < 1 - 2 * eps := by linarith only [heps_le]
  have hA_lo : Real.exp (s * L) / 2 * (1 - 4 * eps) ≤ A := by
    have h1nn : 0 ≤ Real.exp (s * r 0 + s * r 2) / 2 * (1 - 2 * eps) := by positivity
    have h2nn : 0 ≤ Real.cosh (s * r 3) - Real.cosh (s * r 0 - s * r 1) :=
      le_trans (by positivity) hfA1.1
    have hnum_lo : Real.exp (s * r 3) / 2 * (1 - 2 * eps) *
        (Real.exp (s * r 0 + s * r 2) / 2 * (1 - 2 * eps)) ≤
        (Real.cosh (s * r 3) - Real.cosh (s * r 0 - s * r 1)) *
        (Real.cosh (s * r 0 + s * r 2) - Real.cosh (s * r 4)) :=
      mul_le_mul hfA1.1 hfA2.1 h1nn h2nn
    have hnum_nn : 0 ≤ (Real.cosh (s * r 3) - Real.cosh (s * r 0 - s * r 1)) *
        (Real.cosh (s * r 0 + s * r 2) - Real.cosh (s * r 4)) :=
      le_trans (by positivity) hnum_lo
    have hdiv : (Real.exp (s * r 3) / 2 * (1 - 2 * eps) *
        (Real.exp (s * r 0 + s * r 2) / 2 * (1 - 2 * eps))) / (Real.exp (2 * (s * r 0)) / 2) ≤ A := by
      calc _ ≤ ((Real.cosh (s * r 3) - Real.cosh (s * r 0 - s * r 1)) *
                (Real.cosh (s * r 0 + s * r 2) - Real.cosh (s * r 4))) /
                (Real.exp (2 * (s * r 0)) / 2) :=
              div_le_div_of_nonneg_right hnum_lo (by positivity)
        _ ≤ A := div_le_div_of_nonneg_left hnum_nn hden_pos hden_hi
    have hrew : (Real.exp (s * r 3) / 2 * (1 - 2 * eps) *
        (Real.exp (s * r 0 + s * r 2) / 2 * (1 - 2 * eps))) / (Real.exp (2 * (s * r 0)) / 2) =
        Real.exp (s * L) / 2 * (1 - 2 * eps) ^ 2 := by
      rw [← hexpA]; ring
    rw [hrew] at hdiv
    nlinarith only [hdiv, sq_nonneg eps, Real.exp_pos (s * L)]
  have hA_hi : A ≤ Real.exp (s * L) / 2 * (1 + 6 * eps) := by
    have hnum_hi : (Real.cosh (s * r 3) - Real.cosh (s * r 0 - s * r 1)) *
        (Real.cosh (s * r 0 + s * r 2) - Real.cosh (s * r 4)) ≤
        (Real.exp (s * r 3) / 2 * (1 + eps)) * (Real.exp (s * r 0 + s * r 2) / 2 * (1 + eps)) :=
      mul_le_mul hfA1.2 hfA2.2
        (le_trans (by positivity) hfA2.1) (by positivity)
    have hdiv : A ≤ ((Real.exp (s * r 3) / 2 * (1 + eps)) *
        (Real.exp (s * r 0 + s * r 2) / 2 * (1 + eps))) / (Real.exp (2 * (s * r 0)) / 2 * (1 - 2 * eps)) := by
      calc A ≤ ((Real.exp (s * r 3) / 2 * (1 + eps)) *
                (Real.exp (s * r 0 + s * r 2) / 2 * (1 + eps))) / (2 * Real.sinh (s * r 0) ^ 2) :=
              div_le_div_of_nonneg_right hnum_hi (le_of_lt hden_pos)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
    have hrew : ((Real.exp (s * r 3) / 2 * (1 + eps)) *
        (Real.exp (s * r 0 + s * r 2) / 2 * (1 + eps))) / (Real.exp (2 * (s * r 0)) / 2 * (1 - 2 * eps)) =
        Real.exp (s * L) / 2 * ((1 + eps) ^ 2 / (1 - 2 * eps)) := by
      rw [← hexpA]; field_simp [Real.exp_ne_zero]
    rw [hrew] at hdiv
    have hfrac : (1 + eps) ^ 2 / (1 - 2 * eps) ≤ 1 + 6 * eps := by
      rw [div_le_iff₀ h1m2_pos]
      nlinarith only [heps_pos, heps_le]
    have := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ Real.exp (s * L) / 2 by positivity)
    linarith only [hdiv, this]
  -- Bounds on B
  have hB_lo : Real.exp (s * (L - delta)) / 4 ≤ B := by
    have h1nn : 0 ≤ Real.exp (s * r 4) / 2 * (1 - 2 * eps) := by positivity
    have h2nn : 0 ≤ Real.cosh (s * r 0 + s * r 1) - Real.cosh (s * r 3) :=
      le_trans (by positivity) hfB1.1
    have hnum_lo : Real.exp (s * r 0 + s * r 1) / 2 * (1 - 2 * eps) *
        (Real.exp (s * r 4) / 2 * (1 - 2 * eps)) ≤
        (Real.cosh (s * r 0 + s * r 1) - Real.cosh (s * r 3)) *
        (Real.cosh (s * r 4) - Real.cosh (s * r 0 - s * r 2)) :=
      mul_le_mul hfB1.1 hfB2.1 h1nn h2nn
    have hnum_nn : 0 ≤ (Real.cosh (s * r 0 + s * r 1) - Real.cosh (s * r 3)) *
        (Real.cosh (s * r 4) - Real.cosh (s * r 0 - s * r 2)) :=
      le_trans (by positivity) hnum_lo
    have hdiv : (Real.exp (s * r 0 + s * r 1) / 2 * (1 - 2 * eps) *
        (Real.exp (s * r 4) / 2 * (1 - 2 * eps))) / (Real.exp (2 * (s * r 0)) / 2) ≤ B := by
      calc _ ≤ ((Real.cosh (s * r 0 + s * r 1) - Real.cosh (s * r 3)) *
                (Real.cosh (s * r 4) - Real.cosh (s * r 0 - s * r 2))) /
                (Real.exp (2 * (s * r 0)) / 2) :=
              div_le_div_of_nonneg_right hnum_lo (by positivity)
        _ ≤ B := div_le_div_of_nonneg_left hnum_nn hden_pos hden_hi
    have hrew : (Real.exp (s * r 0 + s * r 1) / 2 * (1 - 2 * eps) *
        (Real.exp (s * r 4) / 2 * (1 - 2 * eps))) / (Real.exp (2 * (s * r 0)) / 2) =
        Real.exp (s * (L - delta)) / 2 * (1 - 2 * eps) ^ 2 := by
      rw [← hexpB]; ring
    rw [hrew] at hdiv
    have h12 : (1 / 2 : ℝ) ≤ (1 - 2 * eps) ^ 2 := by nlinarith only [heps_le, heps_pos]
    nlinarith only [hdiv, h12, Real.exp_pos (s * (L - delta))]
  have hB_hi : B ≤ Real.exp (s * (L - delta)) := by
    have hnum_hi : (Real.cosh (s * r 0 + s * r 1) - Real.cosh (s * r 3)) *
        (Real.cosh (s * r 4) - Real.cosh (s * r 0 - s * r 2)) ≤
        (Real.exp (s * r 0 + s * r 1) / 2 * (1 + eps)) * (Real.exp (s * r 4) / 2 * (1 + eps)) :=
      mul_le_mul hfB1.2 hfB2.2
        (le_trans (by positivity) hfB2.1) (by positivity)
    have hdiv : B ≤ ((Real.exp (s * r 0 + s * r 1) / 2 * (1 + eps)) *
        (Real.exp (s * r 4) / 2 * (1 + eps))) / (Real.exp (2 * (s * r 0)) / 2 * (1 - 2 * eps)) := by
      calc B ≤ ((Real.exp (s * r 0 + s * r 1) / 2 * (1 + eps)) *
                (Real.exp (s * r 4) / 2 * (1 + eps))) / (2 * Real.sinh (s * r 0) ^ 2) :=
              div_le_div_of_nonneg_right hnum_hi (le_of_lt hden_pos)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
    have hrew : ((Real.exp (s * r 0 + s * r 1) / 2 * (1 + eps)) *
        (Real.exp (s * r 4) / 2 * (1 + eps))) / (Real.exp (2 * (s * r 0)) / 2 * (1 - 2 * eps)) =
        Real.exp (s * (L - delta)) / 2 * ((1 + eps) ^ 2 / (1 - 2 * eps)) := by
      rw [← hexpB]; field_simp [Real.exp_ne_zero]
    rw [hrew] at hdiv
    have hfrac : (1 + eps) ^ 2 / (1 - 2 * eps) ≤ 2 := by
      rw [div_le_iff₀ h1m2_pos]; nlinarith only [heps_pos, heps_le]
    have := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ Real.exp (s * (L - delta)) / 2 by positivity)
    linarith only [hdiv, this]
  -- Step 1: Lower bound cosh(s * L) < hypW r s, hence 0 < hypD23 r s - L
  have hsqrtAB_lo : Real.exp (s * L) / 2 * Real.exp (-3 * s / 10) ≤ 2 * Real.sqrt (A * B) := by
    have hA_lo' : Real.exp (s * L) / 4 ≤ A := by nlinarith only [hA_lo, heps_le, Real.exp_pos (s * L)]
    have hmul : (Real.exp (s * L) / 4 * Real.exp (-3 * s / 10)) ^ 2 ≤ A * B := by
      have hsq_eq : (Real.exp (s * L) / 4 * Real.exp (-3 * s / 10)) ^ 2 =
          (Real.exp (s * L) / 4) * (Real.exp (s * L - 3 * s / 5) / 4) := by
        rw [mul_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have : Real.exp (2 * (s * L)) * Real.exp (2 * (-3 * s / 10)) =
            Real.exp (s * L) * Real.exp (s * L - 3 * s / 5) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linarith only [this]
      rw [hsq_eq]
      have hdel_cmp : Real.exp (s * L - 3 * s / 5) ≤ Real.exp (s * (L - delta)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hdel_le, hs])
      exact mul_le_mul hA_lo' (by linarith only [hB_lo, hdel_cmp]) (by positivity) (le_of_lt hA_pos)
    have hsq : Real.exp (s * L) / 4 * Real.exp (-3 * s / 10) ≤ Real.sqrt (A * B) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; exact hmul
    linarith only [hsq]
  have hW_gt_cosh : Real.cosh (s * L) < hypW r s := by
    rw [hW_eq, add_sq, Real.sq_sqrt (le_of_lt hA_pos), Real.sq_sqrt (le_of_lt hB_pos),
      mul_assoc, ← Real.sqrt_mul (le_of_lt hA_pos)]
    have hcL : Real.cosh (s * L) ≤ Real.exp (s * L) / 2 * (1 + eps) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (-(s * L)) ≤ Real.exp (s * L - s / 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [hL_ge, hs])
      have h2 : Real.exp (s * L) * eps = Real.exp (s * L - s / 2) := by
        dsimp [eps]; rw [← Real.exp_add]; congr 1; ring
      linarith only [h1, h2]
    have hdom : 5 * eps < Real.exp (-3 * s / 10) := by
      have hsplit : eps = Real.exp (-3 * s / 10) * Real.exp (-s / 5) := by
        dsimp [eps]; rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      nlinarith only [he02_le, Real.exp_pos (-3 * s / 10)]
    have hcm : 0 < Real.cosh (s * r 1 - s * r 2) := Real.cosh_pos _
    nlinarith only [hA_lo, hB_pos, hsqrtAB_lo, hcL, hdom, hcm, Real.exp_pos (s * L)]
  have hd_gt : 0 < hypD23 r s - L := by
    have h1 : s * L < myArccosh (hypW r s) :=
      myArccosh_gt_of_gt_cosh (by nlinarith only [hL_ge, hs]) hW_gt_cosh
    unfold hypD23
    rw [sub_pos, lt_div_iff₀ hs_pos]
    linarith only [h1]
  -- Step 2: Upper bound hypW r s ≤ exp(s * L) / 2 * (1 + 8 * exp(-s / 10))
  have hsqrtAB_hi : 2 * Real.sqrt (A * B) ≤ 2 * Real.exp (s * L) * Real.exp (-s / 10) := by
    have hA_hi' : A ≤ Real.exp (s * L) := by nlinarith only [hA_hi, heps_le, Real.exp_pos (s * L)]
    have hmul : A * B ≤ (Real.exp (s * L) * Real.exp (-s / 10)) ^ 2 := by
      have hsq_eq : (Real.exp (s * L) * Real.exp (-s / 10)) ^ 2 =
          Real.exp (s * L) * Real.exp (s * L - s / 5) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hsq_eq]
      have hdel_cmp : Real.exp (s * (L - delta)) ≤ Real.exp (s * L - s / 5) :=
        Real.exp_le_exp.mpr (by nlinarith only [hdel_ge, hs])
      exact mul_le_mul hA_hi' (le_trans hB_hi hdel_cmp) (le_of_lt hB_pos) (by positivity)
    have hsq : Real.sqrt (A * B) ≤ Real.exp (s * L) * Real.exp (-s / 10) :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, hmul⟩
    linarith only [hsq]
  have hW_hi : hypW r s ≤ Real.exp (s * L) / 2 * (1 + 8 * Real.exp (-s / 10)) := by
    rw [hW_eq, add_sq, Real.sq_sqrt (le_of_lt hA_pos), Real.sq_sqrt (le_of_lt hB_pos),
      mul_assoc, ← Real.sqrt_mul (le_of_lt hA_pos)]
    have hcm_hi : Real.cosh (s * r 1 - s * r 2) ≤ Real.exp (s * L) / 2 * Real.exp (-s / 10) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (s * r 1 - s * r 2) ≤ Real.exp (s * L - s / 10) / 2 := by
        have : Real.exp (s * r 1 - s * r 2) * 2 ≤ Real.exp (s * L - s / 10) := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc Real.exp (s * r 1 - s * r 2) * 2
              ≤ Real.exp (s * r 1 - s * r 2) * Real.exp 1 :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = Real.exp (s * r 1 - s * r 2 + 1) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (s * L - s / 10) := Real.exp_le_exp.mpr (by nlinarith only [h1u, h2l, hL_ge, hs])
        linarith only [this]
      have h2 : Real.exp (-(s * r 1 - s * r 2)) ≤ Real.exp (s * L - s / 10) / 2 := by
        have : Real.exp (-(s * r 1 - s * r 2)) * 2 ≤ Real.exp (s * L - s / 10) := by
          have h2' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc Real.exp (-(s * r 1 - s * r 2)) * 2
              ≤ Real.exp (-(s * r 1 - s * r 2)) * Real.exp 1 :=
                mul_le_mul_of_nonneg_left h2' (by positivity)
            _ = Real.exp (-(s * r 1 - s * r 2) + 1) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (s * L - s / 10) := Real.exp_le_exp.mpr (by nlinarith only [h1l, h2u, hL_ge, hs])
        linarith only [this]
      have hmul : Real.exp (s * L) * Real.exp (-s / 10) = Real.exp (s * L - s / 10) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith only [h1, h2, hmul]
    have h6eps : 6 * eps ≤ Real.exp (-s / 10) := by
      have hsplit : eps = Real.exp (-s / 10) * Real.exp (-2 * s / 5) := by
        dsimp [eps]; rw [← Real.exp_add]; congr 1; ring
      have he04 : Real.exp (-2 * s / 5) ≤ 1 / 100 := by
        have := Real.exp_le_exp.mpr (show -2 * s / 5 ≤ -s / 5 by linarith only [hs])
        linarith only [this, he02_le]
      rw [hsplit]
      nlinarith only [he04, Real.exp_pos (-s / 10)]
    have hB_hi' : B ≤ Real.exp (s * L) * Real.exp (-s / 10) := by
      have : Real.exp (s * (L - delta)) ≤ Real.exp (s * L - s / 10) :=
        Real.exp_le_exp.mpr (by nlinarith only [hdel_ge, hs])
      have hmul : Real.exp (s * L) * Real.exp (-s / 10) = Real.exp (s * L - s / 10) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith only [hB_hi, this, hmul]
    nlinarith only [hcm_hi, hA_hi, h6eps, hsqrtAB_hi, hB_hi', Real.exp_pos (s * L)]
  have hW_ge1 : 1 ≤ hypW r s := le_trans (Real.one_le_cosh (s * L)) (le_of_lt hW_gt_cosh)
  have hd_hi : hypD23 r s - L ≤ 8 * Real.exp (-s / 10) := by
    have hlog1 : myArccosh (hypW r s) ≤ Real.log (Real.exp (s * L) * (1 + 8 * Real.exp (-s / 10))) :=
      le_trans (myArccosh_le_log_two_mul hW_ge1)
        (Real.log_le_log (by linarith) (by linarith))
    rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp] at hlog1
    have hlog2 : Real.log (1 + 8 * Real.exp (-s / 10)) ≤ 8 * Real.exp (-s / 10) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 8 * Real.exp (-s / 10) by positivity)]
    have hle : myArccosh (hypW r s) - s * L ≤ 8 * Real.exp (-s / 10) := by linarith
    unfold hypD23
    have hdiv : myArccosh (hypW r s) / s - L = (myArccosh (hypW r s) - s * L) / s := by
      field_simp [hs_pos.ne']
    rw [hdiv]
    calc (myArccosh (hypW r s) - s * L) / s
        ≤ (8 * Real.exp (-s / 10)) / s := div_le_div_of_nonneg_right hle (le_of_lt hs_pos)
      _ ≤ 8 * Real.exp (-s / 10) := div_le_self (by positivity) (by linarith)
  exact ⟨hd_gt, hd_hi, by linarith⟩

lemma hypDist_isStrictMetric {r : Fin 5 → ℝ} (hr : InBox r) {s : ℝ} (hs : 80 ≤ s) :
    IsFourMetric (hypDist r s) ∧
    (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → hypDist r s i k < hypDist r s i j + hypDist r s j k) := by
  obtain ⟨hgt, _, hlt⟩ := hypD23_asymptotics hr s hs
  obtain ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h4l, h4u⟩⟩ := hr
  have hd_lo : (33 / 20 : ℝ) < hypD23 r s := by linarith
  have hd_hi : hypD23 r s < 41 / 20 := by linarith
  have hstrict : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      hypDist r s i k < hypDist r s i j + hypDist r s j k := by
    intro i j k hij hjk hik
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction | (simp [hypDist]; linarith)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hstrict⟩
  · intro i; fin_cases i <;> simp [hypDist]
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | contradiction | (simp [hypDist]; linarith)
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hypDist]
  · intro i j k
    by_cases hij : i = j
    · subst hij; fin_cases i <;> fin_cases k <;> simp [hypDist] <;> linarith
    by_cases hjk : j = k
    · subst hjk; fin_cases i <;> fin_cases j <;> simp [hypDist] <;> linarith
    by_cases hik : i = k
    · subst hik; fin_cases i <;> fin_cases j <;> simp [hypDist] <;> linarith
    exact le_of_lt (hstrict i j k hij hjk hik)

-- Polynomial non-vanishing on a box in ℝ^n
lemma exists_eval_ne_zero_on_box : ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i < b i) →
    ∀ f : MvPolynomial (Fin n) ℝ, f ≠ 0 →
      ∃ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (a i) (b i)) ∧ MvPolynomial.eval x f ≠ 0
  | 0, _, _, _, f, hf => by
      refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
      set c := (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)) f
      have heq : f = MvPolynomial.C c := by
        have h := (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).symm_apply_apply f
        simpa [c] using h.symm
      intro h0
      apply hf
      have hc : c = 0 := by
        have h1 := congr_arg (MvPolynomial.eval Fin.elim0) heq
        simpa [MvPolynomial.eval_C, h0] using h1.symm
      rw [heq, hc, map_zero]
  | n + 1, a, b, hab, f, hf => by
      set g : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n f
      have hg : g ≠ 0 := by
        intro h0; apply hf; exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simp [g, h0])
      obtain ⟨k, hk⟩ : ∃ k, g.coeff k ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hg; exact Polynomial.ext fun k => hall k
      obtain ⟨x', hx'_box, hx'_ne⟩ := exists_eval_ne_zero_on_box n
        (fun i => a i.succ) (fun i => b i.succ) (fun i => hab i.succ) (g.coeff k) hk
      set h : Polynomial ℝ := g.map (MvPolynomial.eval x')
      have hh_ne : h ≠ 0 := by
        intro h0
        have := congr_arg (fun p => p.coeff k) h0
        simp [h] at this
        exact hx'_ne this
      have hinf : (Set.Icc (a 0) (b 0)).Infinite := Set.Icc_infinite (hab 0)
      have hfin : (↑h.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
      obtain ⟨x0, hx0_box, hx0_not_root⟩ := (hinf.sdiff hfin).nonempty
      have hx0_eval : h.eval x0 ≠ 0 := by
        intro hev
        apply hx0_not_root
        simp [Polynomial.mem_roots hh_ne, hev]
      refine ⟨Fin.cons x0 x', ?_, ?_⟩
      · intro i
        refine Fin.cases hx0_box (fun j => hx'_box j) i
      · have heval : MvPolynomial.eval (Fin.cons x0 x') f = h.eval x0 := by
          have h1 := MvPolynomial.eval_eq_eval_mv_eval' x' x0 f
          simpa [g, h, Polynomial.eval_map] using h1
        rw [heval]
        exact hx0_eval

lemma poly_eval_neg_sq_bounded_below {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ c, 0 < c ∧ ∃ S : ℝ, ∀ s : ℝ, S ≤ s → c ≤ |p.eval (-(s ^ 2))| := by
  by_cases hdeg : p.natDegree = 0
  · refine ⟨|p.coeff 0|, ?_, 0, fun s _ => ?_⟩
    · rw [abs_pos]
      intro h0
      apply hp
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
    · conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      simp
  · set d := p.natDegree
    have hd_pos : 1 ≤ d := by omega
    have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
    let M : ℝ := ∑ i ∈ Finset.range d, |p.coeff i|
    set S := max 1 (2 * (M + 1) / |p.leadingCoeff|)
    refine ⟨1, by norm_num, S, fun s hs => ?_⟩
    have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
    have hs2 : 2 * (M + 1) / |p.leadingCoeff| ≤ s := le_trans (le_max_right _ _) hs
    have hs_sq : s ≤ s ^ 2 := by nlinarith
    have hsum : p.eval (-(s ^ 2)) =
        p.leadingCoeff * (-(s ^ 2)) ^ d + ∑ i ∈ Finset.range d, p.coeff i * (-(s ^ 2)) ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, Polynomial.leadingCoeff]
    have hlow_bound : ∑ i ∈ Finset.range d, |p.coeff i * (-(s ^ 2)) ^ i| ≤ M * (s ^ 2) ^ (d - 1) := by
      calc ∑ i ∈ Finset.range d, |p.coeff i * (-(s ^ 2)) ^ i|
          = ∑ i ∈ Finset.range d, |p.coeff i| * (s ^ 2) ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg s)]
        _ ≤ ∑ i ∈ Finset.range d, |p.coeff i| * (s ^ 2) ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by nlinarith) hi') (abs_nonneg _)
        _ = M * (s ^ 2) ^ (d - 1) := by rw [← Finset.sum_mul]
    have htri : |p.leadingCoeff| * (s ^ 2) ^ d - M * (s ^ 2) ^ (d - 1) ≤ |p.eval (-(s ^ 2))| := by
      rw [hsum]
      have h1 : |p.leadingCoeff * (-(s ^ 2)) ^ d| - |∑ i ∈ Finset.range d, p.coeff i * (-(s ^ 2)) ^ i| ≤
          |p.leadingCoeff * (-(s ^ 2)) ^ d + ∑ i ∈ Finset.range d, p.coeff i * (-(s ^ 2)) ^ i| := by
        have := abs_sub_abs_le_abs_sub (p.leadingCoeff * (-(s ^ 2)) ^ d)
          (-(∑ i ∈ Finset.range d, p.coeff i * (-(s ^ 2)) ^ i))
        simpa [sub_neg_eq_add, abs_neg] using this
      have h2 : |p.leadingCoeff * (-(s ^ 2)) ^ d| = |p.leadingCoeff| * (s ^ 2) ^ d := by
        rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg s)]
      have h3 : |∑ i ∈ Finset.range d, p.coeff i * (-(s ^ 2)) ^ i| ≤ M * (s ^ 2) ^ (d - 1) :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) hlow_bound
      linarith
    have hpow_eq : (s ^ 2) ^ d = (s ^ 2) ^ (d - 1) * s ^ 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    have hpow_ge1 : 1 ≤ (s ^ 2) ^ (d - 1) := one_le_pow₀ (by nlinarith)
    have hlead : M + 1 ≤ |p.leadingCoeff| * s ^ 2 := by
      have h1 : 2 * (M + 1) ≤ |p.leadingCoeff| * s := by
        have h' := (div_le_iff₀ hlc_pos).mp hs2
        linarith
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    rw [hpow_eq] at htri
    nlinarith

lemma poly_eval_neg_sq_le_pow (p : Polynomial ℝ) :
    ∃ C > 0, ∀ s : ℝ, 1 ≤ s → |p.eval (-(s ^ 2))| ≤ C * s ^ (2 * p.natDegree) := by
  let C : ℝ := 1 + ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|
  refine ⟨C, by positivity, fun s hs => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (-(s ^ 2)) ^ i|
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i * (-(s ^ 2)) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * (s ^ 2) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg s)]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * s ^ (2 * p.natDegree) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * s ^ (2 * p.natDegree) := by
        rw [← Finset.sum_mul]
    _ ≤ C * s ^ (2 * p.natDegree) := by
        have hpos : 0 ≤ s ^ (2 * p.natDegree) := by positivity
        dsimp [C]
        nlinarith

lemma bivariate_vanish_exp_decay_eq_zero {Q : Polynomial (Polynomial ℝ)} {L : ℝ}
    {z : ℝ → ℝ} {S0 : ℝ}
    (hz_pos : ∀ s, S0 ≤ s → 0 < z s)
    (hz_le : ∀ s, S0 ≤ s → z s ≤ 8 * Real.exp (-s / 10))
    (hvan : ∀ s, S0 ≤ s → (Q.map (Polynomial.evalRingHom (-(s ^ 2)))).eval (L + z s) = 0) :
    Q = 0 := by
  by_contra hQ
  set Q' : Polynomial (Polynomial ℝ) := Q.comp (Polynomial.X + Polynomial.C (Polynomial.C L))
  have hQ'_ne : Q' ≠ 0 := by
    intro h0
    apply hQ
    have hcomp : Q'.comp (Polynomial.X - Polynomial.C (Polynomial.C L)) = Q := by
      dsimp [Q']
      rw [Polynomial.comp_assoc]
      have : (Polynomial.X + Polynomial.C (Polynomial.C L)).comp
          (Polynomial.X - Polynomial.C (Polynomial.C L)) = Polynomial.X := by
        simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [this, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hcomp
    exact hcomp.symm
  -- Find smallest m with Q'.coeff m ≠ 0
  have hex : ∃ n, Q'.coeff n ≠ 0 := by
    by_contra hall; push Not at hall; apply hQ'_ne; exact Polynomial.ext fun n => hall n
  classical
  let m := Nat.find hex
  have hm_ne : Q'.coeff m ≠ 0 := Nat.find_spec hex
  have hm_lt : ∀ j < m, Q'.coeff j = 0 := fun j hj => by
    by_contra hne; exact Nat.find_min hex hj hne
  obtain ⟨c, hc_pos, S1, hS1⟩ := poly_eval_neg_sq_bounded_below hm_ne
  -- Show for all s ≥ S0, (Q'.coeff m).eval (-(s^2)) = - ∑_{j=m+1}^{D} (Q'.coeff j).eval (-(s^2)) * (z s)^(j - m)
  set D := Q'.natDegree
  have hsum_eq : ∀ s, S0 ≤ s →
      (Q'.coeff m).eval (-(s ^ 2)) =
        -(∑ j ∈ Finset.Ico (m + 1) (D + 1), (Q'.coeff j).eval (-(s ^ 2)) * (z s) ^ (j - m)) := by
    intro s hs
    have h0 : (Q'.map (Polynomial.evalRingHom (-(s ^ 2)))).eval (z s) = 0 := by
      have hmap : Q'.map (Polynomial.evalRingHom (-(s ^ 2))) =
          (Q.map (Polynomial.evalRingHom (-(s ^ 2)))).comp (Polynomial.X + Polynomial.C L) := by
        dsimp [Q']
        rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
        simp
      rw [hmap, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        add_comm]
      exact hvan s hs
    rw [Polynomial.eval_eq_sum_range' (n := D + 1) (by
      exact Nat.lt_succ_of_le Polynomial.natDegree_map_le)] at h0
    simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h0
    have hzm_ne : (z s) ^ m ≠ 0 := pow_ne_zero m (hz_pos s hs).ne'
    have hm_le : m ≤ D := Polynomial.le_natDegree_of_ne_zero hm_ne
    have hfactor : ∑ i ∈ Finset.range (D + 1), (Q'.coeff i).eval (-(s ^ 2)) * z s ^ i =
        z s ^ m * ((Q'.coeff m).eval (-(s ^ 2)) +
          ∑ j ∈ Finset.Ico (m + 1) (D + 1), (Q'.coeff j).eval (-(s ^ 2)) * z s ^ (j - m)) := by
      rw [← Finset.sum_range_add_sum_Ico _ (show m + 1 ≤ D + 1 by omega)]
      have hlow : ∑ i ∈ Finset.range m, (Q'.coeff i).eval (-(s ^ 2)) * z s ^ i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hm_lt i (Finset.mem_range.mp hi), Polynomial.eval_zero, zero_mul]
      rw [Finset.sum_range_succ, hlow, zero_add, mul_add, mul_comm (z s ^ m), Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : m ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hjm]
    rw [hfactor] at h0
    rcases mul_eq_zero.mp h0 with hbad | hzero
    · exact (hzm_ne hbad).elim
    · linarith
  -- Bound the tail as s → ∞: each term goes to 0!
  have htend_tail : Filter.Tendsto
      (fun s : ℝ => ∑ j ∈ Finset.Ico (m + 1) (D + 1),
        |(Q'.coeff j).eval (-(s ^ 2))| * (8 * Real.exp (-s / 10)) ^ (j - m))
      Filter.atTop (nhds 0) := by
    have hzero : (0 : ℝ) = ∑ _j ∈ Finset.Ico (m + 1) (D + 1), (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun j hj => ?_
    have hj_gt : 1 ≤ j - m := by have := (Finset.mem_Ico.mp hj).1; omega
    obtain ⟨Cj, hCj_pos, hCj⟩ := poly_eval_neg_sq_le_pow (Q'.coeff j)
    let N := 2 * (Q'.coeff j).natDegree
    have htend_exp : Filter.Tendsto
        (fun s : ℝ => (Cj * 8 ^ (j - m) * 10 ^ N) * ((s / 10) ^ N * Real.exp (-(s / 10))))
        Filter.atTop (nhds 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
      have h2 : Filter.Tendsto (fun s : ℝ => s / 10) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num) Filter.tendsto_id
      simpa using (h1.comp h2).const_mul (Cj * 8 ^ (j - m) * 10 ^ N)
    refine squeeze_zero_norm' ?_ htend_exp
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := hCj s hs
    have hpow_le : Real.exp (-s / 10) ^ (j - m) ≤ Real.exp (-s / 10) := by
      have hle1 : Real.exp (-s / 10) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc Real.exp (-s / 10) ^ (j - m)
          ≤ Real.exp (-s / 10) ^ 1 := pow_le_pow_of_le_one (by positivity) hle1 hj_gt
        _ = Real.exp (-s / 10) := pow_one _
    have h2 : (8 * Real.exp (-s / 10)) ^ (j - m) ≤ 8 ^ (j - m) * Real.exp (-s / 10) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have h3 : (Cj * 8 ^ (j - m) * 10 ^ N) * ((s / 10) ^ N * Real.exp (-(s / 10))) =
        Cj * s ^ N * (8 ^ (j - m) * Real.exp (-s / 10)) := by
      have hneg : -(s / 10) = -s / 10 := by ring
      rw [hneg, div_pow]
      field_simp
    rw [h3]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [Metric.tendsto_atTop] at htend_tail
  obtain ⟨S2, hS2⟩ := htend_tail (c / 2) (by linarith)
  set s := max (max S0 S1) (max S2 1)
  have hs0 : S0 ≤ s := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs1 : S1 ≤ s := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs2 : S2 ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlow := hS1 s hs1
  have hup := hS2 s hs2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)] at hup
  have hbound : |(Q'.coeff m).eval (-(s ^ 2))| ≤
      ∑ j ∈ Finset.Ico (m + 1) (D + 1),
        |(Q'.coeff j).eval (-(s ^ 2))| * (8 * Real.exp (-s / 10)) ^ (j - m) := by
    rw [hsum_eq s hs0, abs_neg]
    calc |∑ j ∈ Finset.Ico (m + 1) (D + 1), (Q'.coeff j).eval (-(s ^ 2)) * z s ^ (j - m)|
        ≤ ∑ j ∈ Finset.Ico (m + 1) (D + 1), |(Q'.coeff j).eval (-(s ^ 2)) * z s ^ (j - m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.Ico (m + 1) (D + 1), |(Q'.coeff j).eval (-(s ^ 2))| * (z s) ^ (j - m) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_pow, abs_of_pos (hz_pos s hs0)]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt (hz_pos s hs0)) (hz_le s hs0) _) (abs_nonneg _)
  linarith

lemma part3_main (P : MvPolynomial (Fin 7) ℝ)
    (hP : ∀ d : Distances, IsFourMetric d →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i k < d i j + d j k) →
      ∀ s : ℝ, 0 < s → hyperbolicModel d s →
        MvPolynomial.eval ![d 0 1, d 0 2, d 0 3, d 1 2, d 1 3, d 2 3, -(s ^ 2)] P = 0) :
    P = 0 := by
  by_contra hPne
  -- Permute variables Fin 7: 0 ↦ 5 (d23), 1 ↦ 6 (κ), 2..6 ↦ 0..4 (r0..r4)
  let e : Fin 7 ≃ Fin 7 :=
    { toFun := ![5, 6, 0, 1, 2, 3, 4]
      invFun := ![2, 3, 4, 5, 6, 0, 1]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  set P1 : MvPolynomial (Fin 7) ℝ := MvPolynomial.rename e.symm P
  have hP1 : P1 ≠ 0 := by
    intro h0; apply hPne
    have := congr_arg (MvPolynomial.rename e) h0
    simpa [P1, MvPolynomial.rename_rename] using this
  -- Convert P1 to Polynomial (Polynomial (MvPolynomial (Fin 5) ℝ))
  let Φ : MvPolynomial (Fin 7) ℝ ≃+* Polynomial (Polynomial (MvPolynomial (Fin 5) ℝ)) :=
    (MvPolynomial.finSuccEquiv ℝ 6).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.finSuccEquiv ℝ 5).toRingEquiv)
  set Q2 := Φ P1
  have hQ2 : Q2 ≠ 0 := by
    intro h0; apply hP1; exact Φ.injective (by simp [Q2, h0])
  obtain ⟨i0, j0, hij0⟩ : ∃ i0 j0, (Q2.coeff i0).coeff j0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQ2; exact Polynomial.ext fun i => Polynomial.ext fun j => hall i j
  let a : Fin 5 → ℝ := ![19 / 20, 23 / 20, 25 / 20, 29 / 20, 23 / 20]
  let b : Fin 5 → ℝ := ![21 / 20, 25 / 20, 27 / 20, 31 / 20, 25 / 20]
  have hab : ∀ i : Fin 5, a i < b i := fun i => by fin_cases i <;> norm_num [a, b]
  obtain ⟨r, hr_box, hr_ne⟩ := exists_eval_ne_zero_on_box 5 a b hab ((Q2.coeff i0).coeff j0) hij0
  have hr : InBox r := ⟨hr_box 0, hr_box 1, hr_box 2, hr_box 3, hr_box 4⟩
  set Q : Polynomial (Polynomial ℝ) := Q2.map (Polynomial.mapRingHom (MvPolynomial.eval r))
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have := congr_arg (fun q => (q.coeff i0).coeff j0) h0
    simp [Q] at this
    exact hr_ne this
  have hQ_eval : ∀ x y : ℝ,
      (Q.map (Polynomial.evalRingHom y)).eval x =
        MvPolynomial.eval ![r 0, r 1, r 2, r 3, r 4, x, y] P := by
    intro x y
    have h1 : MvPolynomial.eval ![r 0, r 1, r 2, r 3, r 4, x, y] P =
        MvPolynomial.eval (Fin.cons x (Fin.cons y r)) P1 := by
      dsimp [P1]
      rw [MvPolynomial.eval_rename]
      exact congr_arg (fun g => MvPolynomial.eval g P) (funext fun k => by fin_cases k <;> rfl)
    rw [h1]
    have h2 : MvPolynomial.eval (Fin.cons x (Fin.cons y r)) P1 =
        ((MvPolynomial.finSuccEquiv ℝ 6 P1).map (MvPolynomial.eval (Fin.cons y r))).eval x := by
      simpa [Polynomial.eval_map] using MvPolynomial.eval_eq_eval_mv_eval' (Fin.cons y r) x P1
    rw [h2]
    congr 1
    dsimp [Q, Q2, Φ]
    simp only [RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, RingEquiv.coe_toRingHom,
      Polynomial.mapEquiv_apply, Polynomial.map_map]
    refine Polynomial.ext fun k => ?_
    simp only [Polynomial.coeff_map, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.coe_evalRingHom, RingHom.coe_coe, AlgEquiv.coe_ringEquiv]
    simpa [Polynomial.eval_map] using
      (MvPolynomial.eval_eq_eval_mv_eval' r y ((MvPolynomial.finSuccEquiv ℝ 6 P1).coeff k)).symm
  -- Apply bivariate_vanish_exp_decay_eq_zero with L = r 2 + r 3 - r 0 and z s = hypD23 r s - L
  set L := r 2 + r 3 - r 0
  have hQ_zero : Q = 0 := bivariate_vanish_exp_decay_eq_zero (L := L)
    (z := fun s => hypD23 r s - L) (S0 := 80)
    (fun s hs => (hypD23_asymptotics hr s hs).1)
    (fun s hs => (hypD23_asymptotics hr s hs).2.1)
    (fun s hs => by
      have hadd : L + (hypD23 r s - L) = hypD23 r s := by ring
      rw [hadd, hQ_eval]
      obtain ⟨hmet, hstr⟩ := hypDist_isStrictMetric hr hs
      have hhyp := hypDist_hyperbolicModel hr (s := s) (by linarith)
      have h0 := hP (hypDist r s) hmet hstr s (by linarith) hhyp
      simpa [hypDist] using h0)
  exact hQ_ne hQ_zero

lemma part3_full :
    ∀ P : MvPolynomial (Fin 7) ℝ,
      (∀ d : Distances, IsFourMetric d →
        (∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i k < d i j + d j k) →
        ∀ κ : ℝ, κ < 0 → embeds d (↑κ) →
          MvPolynomial.eval ![d 0 1, d 0 2, d 0 3, d 1 2, d 1 3, d 2 3, κ] P = 0) →
      P = 0 := by
  intro P hP
  refine part3_main P ?_
  intro d hd hstr s hs hhyp
  have hneg : -(s ^ 2) < 0 := by nlinarith
  have hemb : embeds d (↑(-(s ^ 2))) :=
    Or.inr (Or.inr (Or.inr ⟨s, hs, rfl, hhyp⟩))
  exact hP d hd hstr (-(s ^ 2)) hneg hemb

end OMA.P_mo_450236_c3

theorem OMA.solution : type_of% @OMA.S_mo_450236_c3.main :=
  ⟨OMA.P_mo_450236_c3.part1_main,
   OMA.P_mo_450236_c3.part2_main,
   OMA.P_mo_450236_c3.part3_full⟩
