import OMAStatements.S_arxiv_2610_10894_c2

open OMA.S_arxiv_2610_10894_c2
open Matrix Polynomial

private theorem form_sq (n : ℕ) : formJ n * formJ n = 1 := by
  unfold formJ
  rw [Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  split <;> norm_num

private theorem inv_eq (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : IsSU n A) : A⁻¹ = formJ n * Aᴴ * formJ n := by
  have hm : (formJ n * Aᴴ * formJ n) * A = 1 := by
    rw [mul_assoc (formJ n) Aᴴ, mul_assoc, h.1, form_sq]
  calc
    A⁻¹ = ((formJ n * Aᴴ * formJ n) * A) * A⁻¹ := by rw [hm, one_mul]
    _ = formJ n * Aᴴ * formJ n := by
      rw [mul_assoc, Matrix.mul_nonsing_inv A (by rw [h.2]; exact isUnit_one), mul_one]

private theorem general (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : IsSU n A) :
    A⁻¹.trace = star A.trace ∧
    A.charpoly.map (starRingEnd ℂ) = (-1) ^ (n + 1) * A.charpoly.reverse := by
  constructor
  · rw [inv_eq n A h, Matrix.trace_mul_comm, ← mul_assoc, form_sq, one_mul]
    simp [Matrix.trace]
  · have hc : A⁻¹.charpoly = A.charpoly.map (starRingEnd ℂ) := by
      rw [inv_eq n A h, Matrix.charpoly_mul_comm, ← mul_assoc, form_sq, one_mul]
      change ((A.map (starRingEnd ℂ)).transpose).charpoly = _
      rw [Matrix.charpoly_transpose, Matrix.charpoly_map]
    have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by rw [h.2]; exact isUnit_one)
    rw [← hc, Matrix.charpoly_inv A hu, h.2, Matrix.reverse_charpoly]
    simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_10894_c2.main := by
  refine ⟨general, ?_⟩
  intro A h
  have hd : A.charpoly.natDegree = 4 := by simp
  have hh := (general 3 A h).2
  norm_num at hh
  have hc (i : ℕ) (hi : i ≤ 4) :
      star (A.charpoly.coeff i) = A.charpoly.coeff (4 - i) := by
    have he := congrArg (fun p : ℂ[X] => p.coeff i) hh
    simpa [Polynomial.coeff_reverse, hd, hi] using he
  have h0 : A.charpoly.coeff 0 = 1 := by
    have he := (Matrix.det_eq_sign_charpoly_coeff A).symm.trans h.2
    norm_num at he
    exact he
  have h4 : A.charpoly.coeff 4 = 1 := by
    rw [← hd, ← Polynomial.leadingCoeff, A.charpoly_monic.leadingCoeff]
  have h3 : A.charpoly.coeff 3 = -A.trace := by
    simpa using (congrArg Neg.neg (Matrix.trace_eq_neg_charpoly_coeff A)).symm
  have h1 : A.charpoly.coeff 1 = -star A.trace := by
    simpa [h3] using (hc 3 (by decide)).symm
  have h2' : star (A.charpoly.coeff 2) = A.charpoly.coeff 2 :=
    hc 2 (by decide)
  have h2 : ((A.charpoly.coeff 2).re : ℂ) = A.charpoly.coeff 2 := by
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im h2'
      simp at him
      simp
      linarith
  refine ⟨(A.charpoly.coeff 2).re, ?_⟩
  ext i
  by_cases hi : i ≤ 4
  · interval_cases i <;> simp [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul,
      coeff_one, h0, h1, h2, h3, h4]
  · have hi' : 4 < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi')]
    simp [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_one, coeff_X, show i ≠ 4 by omega,
      show i ≠ 3 by omega, show i ≠ 2 by omega, show i ≠ 1 by omega, show i ≠ 0 by omega, show 1 ≠ i by omega]
