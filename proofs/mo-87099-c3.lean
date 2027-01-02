import OMAStatements.S_mo_87099_c3

open Matrix
open OMA.S_mo_87099_c3

namespace OMA.P_mo_87099_c3

section Helpers

lemma dotProduct_self_eq_zero_iff {k : ℕ} (v : Fin k → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin k)), (0 : ℝ) ≤ v j * v j :=
      fun j _ => mul_self_nonneg (v j)
    have hi : v i * v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    simp

lemma rank_eq_of_mulVec_eq_zero_iff {a b c : ℕ}
    (M : Matrix (Fin a) (Fin c) ℝ) (N : Matrix (Fin b) (Fin c) ℝ)
    (h : ∀ v, M.mulVec v = 0 ↔ N.mulVec v = 0) : M.rank = N.rank := by
  have hker : LinearMap.ker M.mulVecLin = LinearMap.ker N.mulVecLin := by
    ext v
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using h v
  have hM := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hN := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) =
    Module.finrank ℝ (LinearMap.range N.mulVecLin)
  rw [hker] at hM
  omega

lemma rank_transpose_mul_self {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (Mᵀ * M).rank = M.rank := by
  apply rank_eq_of_mulVec_eq_zero_iff
  intro v
  constructor
  · intro hv
    rw [← dotProduct_self_eq_zero_iff]
    have h1 : M.mulVec v ⬝ᵥ M.mulVec v = v ⬝ᵥ (Mᵀ * M).mulVec v := by
      symm
      calc
        v ⬝ᵥ (Mᵀ * M).mulVec v = v ⬝ᵥ Mᵀ.mulVec (M.mulVec v) := by
              rw [← Matrix.mulVec_mulVec]
        _ = (v ᵥ* Mᵀ) ⬝ᵥ M.mulVec v := Matrix.dotProduct_mulVec v Mᵀ (M.mulVec v)
        _ = M.mulVec v ⬝ᵥ M.mulVec v := by rw [Matrix.vecMul_transpose]
    rw [h1, hv, dotProduct_zero]
  · intro hv
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

lemma isUnit_left_of_isUnit_mul {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (h : IsUnit (A * B)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [Matrix.det_mul] at h
  exact isUnit_of_mul_isUnit_left h

lemma isUnit_right_of_isUnit_mul {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (h : IsUnit (A * B)) : IsUnit B := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [Matrix.det_mul] at h
  exact isUnit_of_mul_isUnit_right h

lemma isUnit_transpose_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} :
    IsUnit Aᵀ ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]

lemma isUnit_diagonal_of_pos {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) :
    IsUnit (diagonal s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hs i))

lemma conjTranspose_real {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : Mᴴ = Mᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial M

lemma sum_subtype_eq_sum_univ {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (f : α → ℝ) (hzero : ∀ a, ¬ p a → f a = 0) :
    (∑ a : {a : α // p a}, f a.1) = ∑ a : α, f a := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ => by simp) f]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a _ ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact hzero a ha

lemma mul_eq_one_comm_of_card {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α β ℝ} {B : Matrix β α ℝ}
    (hcard : Fintype.card α = Fintype.card β) (h : A * B = 1) : B * A = 1 := by
  let e : α ≃ β := Fintype.equivOfCardEq hcard
  let A' : Matrix β β ℝ := A.reindex e (Equiv.refl β)
  let B' : Matrix β β ℝ := B.reindex (Equiv.refl β) e
  have h1 : A' * B' = 1 := by
    have hmul : A' * B' = (A * B).reindex e e := by
      ext i j
      simp [A', B', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [hmul, h]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  have h2 : B' * A' = 1 := mul_eq_one_comm.mp h1
  ext i j
  have hij := congr_fun (congr_fun h2 i) j
  simp only [A', B', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.one_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq] at hij ⊢
  rw [← hij]
  exact Fintype.sum_equiv e (fun x => B i x * A x j) (fun y => B i (e.symm y) * A (e.symm y) j)
    (fun x => by simp)

lemma orthogonal_mul_self_transpose {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) :
    Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp hQ

lemma unitary_real_mul_transpose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp U.2
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_real] using h

lemma unitary_real_transpose_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_real] using h

lemma spectral_eq_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal hA.eigenvalues *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_real, Function.comp_def] using h

lemma symmSqrt_transpose {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) :
    (symmSqrt G hG)ᵀ = symmSqrt G hG := by
  simp [symmSqrt, Matrix.transpose_mul, Matrix.mul_assoc]

lemma posSemidef_symmSqrt_conj {n : ℕ} {G_A G_B : Matrix (Fin n) (Fin n) ℝ}
    (hGA : G_A.PosSemidef) (hGB : G_B.PosSemidef) :
    (symmSqrt G_A hGA * G_B * symmSqrt G_A hGA).PosSemidef := by
  have h := hGB.conjTranspose_mul_mul_same (symmSqrt G_A hGA)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, symmSqrt_transpose] at h

lemma symmSqrt_mul_self {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) :
    symmSqrt G hG * symmSqrt G hG = G := by
  let U : Matrix (Fin n) (Fin n) ℝ := hG.1.eigenvectorUnitary
  have hUU : Uᵀ * U = 1 := unitary_real_transpose_mul hG.1.eigenvectorUnitary
  have hsq : diagonal (fun i => Real.sqrt (hG.1.eigenvalues i)) *
      diagonal (fun i => Real.sqrt (hG.1.eigenvalues i)) = diagonal hG.1.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hG.eigenvalues_nonneg i)
  calc
    symmSqrt G hG * symmSqrt G hG
        = U * diagonal (fun i => Real.sqrt (hG.1.eigenvalues i)) * (Uᵀ * U) *
            diagonal (fun i => Real.sqrt (hG.1.eigenvalues i)) * Uᵀ := by
          simp only [symmSqrt, U, Matrix.mul_assoc]
    _ = U * (diagonal (fun i => Real.sqrt (hG.1.eigenvalues i)) *
            diagonal (fun i => Real.sqrt (hG.1.eigenvalues i))) * Uᵀ := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * diagonal hG.1.eigenvalues * Uᵀ := by rw [hsq]
    _ = G := (spectral_eq_real hG.1).symm

end Helpers

/-! Section: Question 1 positive procedure -/

section Question1Pos

lemma prove_q1_positive : Question1Positive := by
  classical
  intro d n m _hm
  intro A B L J γ hC hrank
  have hGA : (Aᵀ * A).PosSemidef := by
    simpa [conjTranspose_real] using Matrix.posSemidef_conjTranspose_mul_self A
  have hGB : (Bᵀ * B).PosSemidef := by
    simpa [conjTranspose_real] using Matrix.posSemidef_conjTranspose_mul_self B
  set S : Matrix (Fin n) (Fin n) ℝ := symmSqrt (Aᵀ * A) hGA
  have hST : Sᵀ = S := symmSqrt_transpose (Aᵀ * A) hGA
  have hSS : S * S = Aᵀ * A := symmSqrt_mul_self (Aᵀ * A) hGA
  set N : Matrix (Fin n) (Fin n) ℝ := S * (Bᵀ * B) * S
  have hN : N.PosSemidef := posSemidef_symmSqrt_conj hGA hGB
  set U_N : Matrix (Fin n) (Fin n) ℝ := (hN.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set e : Fin n → ℝ := hN.1.eigenvalues
  have hU_mul : U_N * U_Nᵀ = 1 := unitary_real_mul_transpose hN.1.eigenvectorUnitary
  have hU_tmul : U_Nᵀ * U_N = 1 := unitary_real_transpose_mul hN.1.eigenvectorUnitary
  have hN_spec : N = U_N * diagonal e * U_Nᵀ := spectral_eq_real hN.1
  have hN_rank_eq : N.rank = (A * Bᵀ).rank := by
    have h1 : N = (B * S)ᵀ * (B * S) := by
      simp only [N, Matrix.transpose_mul, hST, Matrix.mul_assoc]
    rw [h1, rank_transpose_mul_self, ← Matrix.rank_transpose, Matrix.transpose_mul, hST]
    apply rank_eq_of_mulVec_eq_zero_iff
    intro v
    rw [← dotProduct_self_eq_zero_iff, ← dotProduct_self_eq_zero_iff]
    have hquad : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (w : Fin b → ℝ),
        M.mulVec w ⬝ᵥ M.mulVec w = w ⬝ᵥ (Mᵀ * M).mulVec w := by
      intro a b M w
      symm
      calc
        w ⬝ᵥ (Mᵀ * M).mulVec w = w ⬝ᵥ Mᵀ.mulVec (M.mulVec w) := by
              rw [← Matrix.mulVec_mulVec]
        _ = (w ᵥ* Mᵀ) ⬝ᵥ M.mulVec w := Matrix.dotProduct_mulVec w Mᵀ (M.mulVec w)
        _ = M.mulVec w ⬝ᵥ M.mulVec w := by rw [Matrix.vecMul_transpose]
    have hlhs : (S * Bᵀ).mulVec v ⬝ᵥ (S * Bᵀ).mulVec v =
        Bᵀ.mulVec v ⬝ᵥ (S * S).mulVec (Bᵀ.mulVec v) := by
      have h2 := hquad S (Bᵀ.mulVec v)
      simpa [Matrix.mulVec_mulVec, hST] using h2
    have hrhs : (A * Bᵀ).mulVec v ⬝ᵥ (A * Bᵀ).mulVec v =
        Bᵀ.mulVec v ⬝ᵥ (Aᵀ * A).mulVec (Bᵀ.mulVec v) := by
      have h2 := hquad A (Bᵀ.mulVec v)
      simpa [Matrix.mulVec_mulVec] using h2
    rw [hlhs, hrhs, hSS]
  have hN_rank_card : N.rank = Fintype.card {k : Fin n // 0 < e k} := by
    have hUdet : U_N.det ≠ 0 := by
      have hu : IsUnit U_N := isUnit_left_of_isUnit_mul (by rw [hU_mul]; exact isUnit_one)
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det U_N).mp hu)
    have hUTdet : U_Nᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hUdet
    rw [hN_spec, Matrix.rank_mul_eq_left_of_det_ne_zero U_Nᵀ _ hUTdet,
      Matrix.rank_mul_eq_right_of_det_ne_zero U_N _ hUdet, Matrix.rank_diagonal]
    refine Fintype.card_congr ?_
    refine Equiv.subtypeEquivRight ?_
    intro k
    have hnonneg : 0 ≤ e k := hN.eigenvalues_nonneg k
    constructor
    · intro hne
      exact lt_of_le_of_ne hnonneg (Ne.symm hne)
    · exact ne_of_gt
  have hm_card : Fintype.card {k : Fin n // 0 < e k} = m := by
    rw [← hN_rank_card, hN_rank_eq, hrank]
  have hrec : recoverQ1 n m (Aᵀ * A) (Bᵀ * B) =
      let φ : Fin m ≃ {k : Fin n // 0 < e k} := (Fintype.equivFinOfCardEq hm_card).symm
      let Y : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r i => U_N r (φ i).1
      let lam : Fin m → ℝ := fun i => e (φ i).1
      (Yᵀ * S, diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Yᵀ * S * (Bᵀ * B)) := by
    unfold recoverQ1
    rw [dif_pos ⟨hGA, hGB⟩]
    dsimp only
    rw [dif_pos hm_card]
  rw [hrec]
  dsimp only
  set φ : Fin m ≃ {k : Fin n // 0 < e k} := (Fintype.equivFinOfCardEq hm_card).symm
  set Y : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r i => U_N r (φ i).1
  set lam : Fin m → ℝ := fun i => e (φ i).1
  set s : Fin m → ℝ := fun i => Real.sqrt (lam i)
  have hlam_pos : ∀ i, 0 < lam i := fun i => (φ i).2
  have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hlam_pos i)
  have hs_sq : ∀ i, s i * s i = lam i := fun i => Real.mul_self_sqrt (le_of_lt (hlam_pos i))
  have hYTY : Yᵀ * Y = 1 := by
    ext i j
    have h1 := congr_fun (congr_fun hU_tmul (φ i).1) (φ j).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Y, Matrix.of_apply] at h1 ⊢
    rw [h1]
    have hiff : (φ i).1 = (φ j).1 ↔ i = j := by
      constructor
      · intro h; exact φ.injective (Subtype.ext h)
      · intro h; rw [h]
    by_cases hij : i = j
    · simp [hij]
    · have hne : (φ i).1 ≠ (φ j).1 := fun h => hij (hiff.mp h)
      simp [hij, hne]
  have hNU : N * U_N = U_N * diagonal e := by
    rw [hN_spec, Matrix.mul_assoc, Matrix.mul_assoc, hU_tmul, Matrix.mul_one]
  have hNY : N * Y = Y * diagonal lam := by
    ext r j
    have h1 := congr_fun (congr_fun hNU r) (φ j).1
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h1 ⊢
    simp only [Y, Matrix.of_apply, lam] at h1 ⊢
    exact h1
  have hYTN : Yᵀ * N = diagonal lam * Yᵀ := by
    have hNT : Nᵀ = N := by
      simp only [N, Matrix.transpose_mul, hST, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h1 := congr_arg Matrix.transpose hNY
    simpa [Matrix.transpose_mul, hNT, Matrix.diagonal_transpose] using h1
  have hdiag_lam : diagonal (fun i => (lam i)⁻¹) * diagonal lam = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (ne_of_gt (hlam_pos i))]
    · simp [hij]
  have hdiag_lam' : diagonal lam * diagonal (fun i => (lam i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (ne_of_gt (hlam_pos i))]
    · simp [hij]
  have hdiag_s : diagonal s * diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (ne_of_gt (hs_pos i))]
    · simp [hij]
  have hdiag_s_lam : diagonal (fun i => (s i)⁻¹) * diagonal lam * diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hsi : s i ≠ 0 := ne_of_gt (hs_pos i)
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← hs_sq i]
      field_simp [hsi]
    · simp [hij]
  have hdiag_s_lam_inv : diagonal s * diagonal (fun i => (lam i)⁻¹) = diagonal (fun i => (s i)⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    have hsi : s i ≠ 0 := ne_of_gt (hs_pos i)
    rw [← hs_sq i]
    field_simp [hsi]
  let U : Matrix (Fin m) (Fin d) ℝ :=
    diagonal (fun i => (lam i)⁻¹) * Yᵀ * S * (Bᵀ * B) * Aᵀ
  let V : Matrix (Fin m) (Fin d) ℝ :=
    diagonal (fun i => (s i)⁻¹) * Yᵀ * S * Bᵀ
  have hUA : U * A = Yᵀ * S := by
    calc
      U * A = diagonal (fun i => (lam i)⁻¹) * Yᵀ * S * (Bᵀ * B) * (Aᵀ * A) := by
            simp only [U, Matrix.mul_assoc]
      _ = diagonal (fun i => (lam i)⁻¹) * Yᵀ * S * (Bᵀ * B) * (S * S) := by rw [hSS]
      _ = diagonal (fun i => (lam i)⁻¹) * (Yᵀ * N) * S := by
            simp only [N, Matrix.mul_assoc]
      _ = (diagonal (fun i => (lam i)⁻¹) * diagonal lam) * Yᵀ * S := by
            rw [hYTN]; simp only [Matrix.mul_assoc]
      _ = Yᵀ * S := by rw [hdiag_lam, Matrix.one_mul]
  have hVB : V * B = diagonal (fun i => (s i)⁻¹) * Yᵀ * S * (Bᵀ * B) := by
    simp only [V, Matrix.mul_assoc]
  have hUUT : U * Uᵀ = 1 := by
    have hUT : Uᵀ = A * (Bᵀ * B) * S * Y * diagonal (fun i => (lam i)⁻¹) := by
      simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        hST, Matrix.mul_assoc]
    calc
      U * Uᵀ
          = diagonal (fun i => (lam i)⁻¹) * Yᵀ * S * (Bᵀ * B) * (Aᵀ * A) *
              (Bᵀ * B) * S * Y * diagonal (fun i => (lam i)⁻¹) := by
            rw [hUT]; simp only [U, Matrix.mul_assoc]
      _ = diagonal (fun i => (lam i)⁻¹) * (Yᵀ * N) * (N * Y) * diagonal (fun i => (lam i)⁻¹) := by
            rw [← hSS]; simp only [N, Matrix.mul_assoc]
      _ = (diagonal (fun i => (lam i)⁻¹) * diagonal lam) * (Yᵀ * Y) *
            (diagonal lam * diagonal (fun i => (lam i)⁻¹)) := by
            rw [hYTN, hNY]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_lam, hYTY, hdiag_lam', Matrix.one_mul, Matrix.mul_one]
  have hVVT : V * Vᵀ = 1 := by
    have hVT : Vᵀ = B * S * Y * diagonal (fun i => (s i)⁻¹) := by
      simp only [V, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        hST, Matrix.mul_assoc]
    calc
      V * Vᵀ = diagonal (fun i => (s i)⁻¹) * Yᵀ * (N * Y) * diagonal (fun i => (s i)⁻¹) := by
            rw [hVT]; simp only [V, N, Matrix.mul_assoc]
      _ = diagonal (fun i => (s i)⁻¹) * (Yᵀ * Y) * diagonal lam * diagonal (fun i => (s i)⁻¹) := by
            rw [hNY]; simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => (s i)⁻¹) * diagonal lam * diagonal (fun i => (s i)⁻¹) := by
            rw [hYTY, Matrix.mul_one]
      _ = 1 := hdiag_s_lam
  have hUC : U * (A * Bᵀ) = diagonal s * V := by
    calc
      U * (A * Bᵀ) = (U * A) * Bᵀ := (Matrix.mul_assoc U A Bᵀ).symm
      _ = Yᵀ * S * Bᵀ := by rw [hUA]
      _ = (diagonal s * diagonal (fun i => (s i)⁻¹)) * Yᵀ * S * Bᵀ := by
            rw [hdiag_s, Matrix.one_mul]
      _ = diagonal s * V := by simp only [V, Matrix.mul_assoc]
  have hVCT : V * (A * Bᵀ)ᵀ = diagonal s * U := by
    calc
      V * (A * Bᵀ)ᵀ = V * (B * Aᵀ) := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (V * B) * Aᵀ := (Matrix.mul_assoc V B Aᵀ).symm
      _ = diagonal (fun i => (s i)⁻¹) * Yᵀ * S * (Bᵀ * B) * Aᵀ := by rw [hVB]
      _ = (diagonal s * diagonal (fun i => (lam i)⁻¹)) * Yᵀ * S * (Bᵀ * B) * Aᵀ := by
            rw [hdiag_s_lam_inv]
      _ = diagonal s * U := by simp only [U, Matrix.mul_assoc]
  have hUCVT : U * (A * Bᵀ) * Vᵀ = diagonal s := by
    rw [hUC, Matrix.mul_assoc, hVVT, Matrix.mul_one]
  have hprod_unit : IsUnit ((U * L) * (diagonal γ * (J * Vᵀ))) := by
    have heq : (U * L) * (diagonal γ * (J * Vᵀ)) = diagonal s := by
      calc
        (U * L) * (diagonal γ * (J * Vᵀ))
            = U * (L * diagonal γ * J) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (A * Bᵀ) * Vᵀ := by rw [← hC]
        _ = diagonal s := hUCVT
    rw [heq]
    exact isUnit_diagonal_of_pos hs_pos
  have hUL : IsUnit (U * L) := isUnit_left_of_isUnit_mul hprod_unit
  have hVJT : IsUnit (V * Jᵀ) := by
    have hJV : IsUnit (J * Vᵀ) := isUnit_right_of_isUnit_mul (isUnit_right_of_isUnit_mul hprod_unit)
    rw [← isUnit_transpose_iff] at hJV
    simpa [Matrix.transpose_mul] using hJV
  exact ⟨U, V, s, hUUT, hVVT, hs_pos, hUC, hVCT, hUL, hVJT, hUA, hVB⟩

end Question1Pos

/-! Section: Question 1 necessity of the rank assumption -/

section Question1Nec

lemma prove_q1_rank_necessary : Question1RankNecessary := by
  classical
  intro d n m hm_pos hm_lt hrec
  rcases hrec with ⟨recover, hrecover⟩
  set k := min d n
  have hmk : m < k := hm_lt
  have hkd : k ≤ d := min_le_left d n
  have hkn : k ≤ n := min_le_right d n
  let A : Matrix (Fin d) (Fin n) ℝ :=
    Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0
  let B : Matrix (Fin d) (Fin n) ℝ := 0
  let PQ := recover (Bᵀ * A) (Aᵀ * A) (Bᵀ * B)
  let P : Matrix (Fin m) (Fin n) ℝ := PQ.1
  let P1 : Matrix (Fin m) (Fin k) ℝ :=
    Matrix.of fun r j => P r (Fin.castLE hkn j)
  have hnot_inj : ¬ Function.Injective P1.mulVecLin := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  have hker_ne : LinearMap.ker P1.mulVecLin ≠ ⊥ := by
    intro hbot
    exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw_mul : P1.mulVec w = 0 := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hw_ker
  have hex_j0 : ∃ j0 : Fin k, w j0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw_ne (funext hall)
  rcases hex_j0 with ⟨j0, hj0⟩
  let j0d : Fin d := Fin.castLE hkd j0
  have hcard_compl : m - 1 ≤ Fintype.card {r : Fin d // r ≠ j0d} := by
    have h1 : Fintype.card {r : Fin d // r ≠ j0d} = d - 1 := by
      simp [Fintype.card_subtype_compl]
    omega
  let emb : Fin (m - 1) ↪ {r : Fin d // r ≠ j0d} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hcard_compl))
  let L : Matrix (Fin d) (Fin m) ℝ :=
    Matrix.of fun r c =>
      if hc : (c : ℕ) = 0 then
        if hr : (r : ℕ) < k then w ⟨r, hr⟩ else 0
      else
        if r = (emb ⟨(c : ℕ) - 1, by omega⟩).1 then 1 else 0
  let J : Matrix (Fin m) (Fin d) ℝ :=
    Matrix.of fun r c => if (r : ℕ) = (c : ℕ) then 1 else 0
  have hL_inj : Function.Injective L.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    have hmul : L.mulVec α = 0 := by
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hα
    have hα0 : α ⟨0, hm_pos⟩ = 0 := by
      have hrow := congr_fun hmul j0d
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      have hsum : ∑ c : Fin m, L j0d c * α c = w j0 * α ⟨0, hm_pos⟩ := by
        rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
        · simp [L, j0d]
        · intro c _ hc
          have hc0 : (c : ℕ) ≠ 0 := fun h => hc (Fin.ext h)
          have hne : j0d ≠ (emb ⟨(c : ℕ) - 1, by omega⟩).1 :=
            Ne.symm (emb ⟨(c : ℕ) - 1, by omega⟩).2
          simp [L, hc0, hne]
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      rw [hsum] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left hj0
    ext c
    by_cases hc : (c : ℕ) = 0
    · have hc_eq : c = ⟨0, hm_pos⟩ := Fin.ext hc
      simp [hc_eq, hα0]
    · let idx : Fin (m - 1) := ⟨(c : ℕ) - 1, by omega⟩
      have hrow := congr_fun hmul (emb idx).1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      have hsum : ∑ c' : Fin m, L (emb idx).1 c' * α c' = α c := by
        rw [Finset.sum_eq_single c]
        · simp [L, hc, idx]
        · intro c' _ hcc'
          by_cases hc' : (c' : ℕ) = 0
          · have hc'_eq : c' = ⟨0, hm_pos⟩ := Fin.ext hc'
            rw [hc'_eq, hα0, mul_zero]
          · have hne_idx : idx ≠ ⟨(c' : ℕ) - 1, by omega⟩ := by
              intro heq
              apply hcc'
              ext
              have hval := congr_arg Fin.val heq
              dsimp [idx] at hval
              omega
            have hne_emb : (emb idx).1 ≠ (emb ⟨(c' : ℕ) - 1, by omega⟩).1 := fun h =>
              hne_idx (emb.injective (Subtype.ext h))
            simp [L, hc', hne_emb]
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      rw [hsum] at hrow
      exact hrow
  have hL_rank : L.rank = m := by
    change Module.finrank ℝ (LinearMap.range L.mulVecLin) = m
    rw [LinearMap.finrank_range_of_inj hL_inj, Module.finrank_pi, Fintype.card_fin]
  have hJT_inj : Function.Injective Jᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    have hmul : Jᵀ.mulVec α = 0 := hα
    ext r
    have hr_lt : (r : ℕ) < d := lt_of_lt_of_le r.2 (le_trans (le_of_lt hmk) hkd)
    have hrow := congr_fun hmul ⟨r, hr_lt⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have hsum : ∑ c : Fin m, Jᵀ ⟨r, hr_lt⟩ c * α c = α r := by
      rw [Finset.sum_eq_single r]
      · simp [J]
      · intro c _ hcr
        have hne : (c : ℕ) ≠ (r : ℕ) := fun h => hcr (Fin.ext h)
        simp [J, hne]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    rw [hsum] at hrow
    exact hrow
  have hJ_rank : J.rank = m := by
    rw [← Matrix.rank_transpose]
    change Module.finrank ℝ (LinearMap.range Jᵀ.mulVecLin) = m
    rw [LinearMap.finrank_range_of_inj hJT_inj, Module.finrank_pi, Fintype.card_fin]
  have hfact : A * Bᵀ = L * diagonal (0 : Fin m → ℝ) * J := by
    simp [B]
  obtain ⟨U, V, hUL, _, hUA, _⟩ := hrecover A B L J 0 hfact hL_rank hJ_rank
  have hUA_eq : U * A = P := hUA
  have hU_col : ∀ (r : Fin m) (j : Fin k), U r (Fin.castLE hkd j) = P r (Fin.castLE hkn j) := by
    intro r j
    have h1 := congr_fun (congr_fun hUA_eq r) (Fin.castLE hkn j)
    rw [← h1]
    simp only [Matrix.mul_apply, A, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.castLE hkd j)]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hi (Fin.ext h)
      simp [hne]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hcol0 : ∀ r : Fin m, (U * L) r ⟨0, hm_pos⟩ = 0 := by
    intro r
    have h1 : (U * L) r ⟨0, hm_pos⟩ = P1.mulVec w r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P1, Matrix.of_apply]
      have hsub : ∑ x : Fin d, U r x * L x ⟨0, hm_pos⟩ =
          ∑ x ∈ Finset.univ.filter (fun x : Fin d => (x : ℕ) < k), U r x * L x ⟨0, hm_pos⟩ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [L, hx]
      rw [hsub]
      symm
      refine Finset.sum_bij (fun (j : Fin k) _ => Fin.castLE hkd j) ?_ ?_ ?_ ?_
      · intro j _
        simp [j.2]
      · intro j₁ _ j₂ _ h
        exact Fin.castLE_injective hkd h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _
        rw [← hU_col r j]
        simp [L, j.2]
    rw [h1, hw_mul, Pi.zero_apply]
  have hdet0 : (U * L).det = 0 := Matrix.det_eq_zero_of_column_eq_zero ⟨0, hm_pos⟩ hcol0
  have hdet_ne : (U * L).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUL)
  exact hdet_ne hdet0

end Question1Nec

/-! Section: Question 2 complete solution -/

section Question2

lemma q2_sol_iff_param {d n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (l : Fin n → ℝ) (s : Fin d → ℝ)
    (hQ : Qᵀ * Q = 1) (hl : ∀ j, 0 ≤ l j) (hs : ∀ i, 0 ≤ s i)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    IsQ2Sol Q l s X ↔ IsQ2Param Q l s X := by
  classical
  have hQQT : Q * Qᵀ = 1 := orthogonal_mul_self_transpose hQ
  constructor
  · intro hX
    let Y : Matrix (Fin d) (Fin n) ℝ := X * Q
    have hY : Y * diagonal l * Yᵀ = diagonal s := by
      calc
        Y * diagonal l * Yᵀ = X * (Q * diagonal l * Qᵀ) * Xᵀ := by
          simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = diagonal s := hX
    let W : Matrix (Fin d) (Fin n) ℝ :=
      diagonal (fun i => (Real.sqrt (s i))⁻¹) * Y * diagonal (fun j => Real.sqrt (l j))
    let N : Matrix (Fin d) (Fin n) ℝ :=
      Y * diagonal (fun j => if l j = 0 then (1 : ℝ) else 0)
    refine ⟨W, N, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      simp only [W, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rcases hij with hi | hj
      · simp [hi]
      · simp [hj]
    · have hsq_l : diagonal (fun j => Real.sqrt (l j)) *
          diagonal (fun j => Real.sqrt (l j)) = diagonal l := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext j; exact Real.mul_self_sqrt (hl j)
      have hWT : Wᵀ = diagonal (fun j => Real.sqrt (l j)) * Yᵀ *
          diagonal (fun i => (Real.sqrt (s i))⁻¹) := by
        simp only [W, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      calc
        W * Wᵀ
            = diagonal (fun i => (Real.sqrt (s i))⁻¹) * Y *
                (diagonal (fun j => Real.sqrt (l j)) * diagonal (fun j => Real.sqrt (l j))) *
                Yᵀ * diagonal (fun i => (Real.sqrt (s i))⁻¹) := by
              rw [hWT]; simp only [W, Matrix.mul_assoc]
        _ = diagonal (fun i => (Real.sqrt (s i))⁻¹) * (Y * diagonal l * Yᵀ) *
              diagonal (fun i => (Real.sqrt (s i))⁻¹) := by
              rw [hsq_l]; simp only [Matrix.mul_assoc]
        _ = diagonal (fun i => (Real.sqrt (s i))⁻¹) * diagonal s *
              diagonal (fun i => (Real.sqrt (s i))⁻¹) := by rw [hY]
        _ = diagonal (fun i => if s i = 0 then (0 : ℝ) else 1) := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              congr 1; ext i
              by_cases hsi : s i = 0
              · simp [hsi]
              · have hpos : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hsi)
                have hrt : Real.sqrt (s i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
                simp only [hsi, ↓reduceIte]
                have hsq : Real.sqrt (s i) * Real.sqrt (s i) = s i := Real.mul_self_sqrt (hs i)
                calc
                  (Real.sqrt (s i))⁻¹ * s i * (Real.sqrt (s i))⁻¹
                      = (Real.sqrt (s i))⁻¹ * (Real.sqrt (s i) * Real.sqrt (s i)) *
                          (Real.sqrt (s i))⁻¹ := by rw [hsq]
                  _ = 1 := by field_simp [hrt]
    · intro i j hj
      simp [N, Matrix.mul_diagonal, hj]
    · have hzero : ∀ i j, s i = 0 → l j ≠ 0 → Y i j = 0 := by
        intro i j hsi hlj
        have hdiag := congr_fun (congr_fun hY i) i
        rw [Matrix.mul_apply] at hdiag
        simp only [Matrix.mul_diagonal, Matrix.transpose_apply,
          Matrix.diagonal_apply_eq, hsi] at hdiag
        have hnonneg : ∀ j' ∈ (Finset.univ : Finset (Fin n)),
            (0 : ℝ) ≤ Y i j' * l j' * Y i j' := by
          intro j' _
          have : Y i j' * l j' * Y i j' = l j' * (Y i j' * Y i j') := by ring
          rw [this]
          exact mul_nonneg (hl j') (mul_self_nonneg _)
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiag j (Finset.mem_univ j)
        have : l j * (Y i j * Y i j) = 0 := by linarith
        exact mul_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hlj)
      have hYeq : diagonal (fun i => Real.sqrt (s i)) * W *
          diagonal (fun j => (Real.sqrt (l j))⁻¹) + N = Y := by
        ext i j
        simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, W, N]
        by_cases hlj : l j = 0
        · simp [hlj]
        · have hlpos : 0 < l j := lt_of_le_of_ne (hl j) (Ne.symm hlj)
          have hlrt : Real.sqrt (l j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlpos)
          by_cases hsi : s i = 0
          · simp [hlj, hsi, hzero i j hsi hlj]
          · have hspos : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hsi)
            have hsrt : Real.sqrt (s i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hspos)
            simp only [hlj, ↓reduceIte, mul_zero, add_zero]
            field_simp [hsrt, hlrt]
      rw [hYeq]
      simp only [Y, Matrix.mul_assoc, hQQT, Matrix.mul_one]
  · rintro ⟨W, N, hWsupp, hWWT, hNsupp, rfl⟩
    unfold IsQ2Sol
    have hXQ : ((diagonal (fun i => Real.sqrt (s i)) * W *
        diagonal (fun j => (Real.sqrt (l j))⁻¹) + N) * Qᵀ) * Q =
        diagonal (fun i => Real.sqrt (s i)) * W *
        diagonal (fun j => (Real.sqrt (l j))⁻¹) + N := by
      rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
    have hN_l : N * diagonal (fun j => Real.sqrt (l j)) = 0 := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.zero_apply]
      by_cases hlj : l j = 0
      · simp [hlj]
      · simp [hNsupp i j hlj]
    have hW_l : W * diagonal (fun j => (Real.sqrt (l j))⁻¹) *
        diagonal (fun j => Real.sqrt (l j)) = W := by
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.mul_diagonal]
      by_cases hlj : l j = 0
      · simp [hlj, hWsupp i j (Or.inr hlj)]
      · have hlrt : Real.sqrt (l j) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hl j) (Ne.symm hlj)))
        simp [inv_mul_cancel₀ hlrt]
    have hsq_l : diagonal (fun j => Real.sqrt (l j)) *
        diagonal (fun j => Real.sqrt (l j)) = diagonal l := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext j; exact Real.mul_self_sqrt (hl j)
    have hZ : ((diagonal (fun i => Real.sqrt (s i)) * W *
        diagonal (fun j => (Real.sqrt (l j))⁻¹) + N) * Qᵀ) * Q *
        diagonal (fun j => Real.sqrt (l j)) =
        diagonal (fun i => Real.sqrt (s i)) * W := by
      rw [hXQ, Matrix.add_mul, hN_l, add_zero,
        Matrix.mul_assoc (diagonal (fun i => Real.sqrt (s i))),
        Matrix.mul_assoc (diagonal (fun i => Real.sqrt (s i))),
        hW_l]
    have hZT : diagonal (fun j => Real.sqrt (l j)) * Qᵀ *
        ((diagonal (fun i => Real.sqrt (s i)) * W *
          diagonal (fun j => (Real.sqrt (l j))⁻¹) + N) * Qᵀ)ᵀ =
        Wᵀ * diagonal (fun i => Real.sqrt (s i)) := by
      have h1 := congr_arg Matrix.transpose hZ
      simpa [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc] using h1
    calc
      ((diagonal (fun i => Real.sqrt (s i)) * W *
          diagonal (fun j => (Real.sqrt (l j))⁻¹) + N) * Qᵀ) *
        (Q * diagonal l * Qᵀ) *
        ((diagonal (fun i => Real.sqrt (s i)) * W *
          diagonal (fun j => (Real.sqrt (l j))⁻¹) + N) * Qᵀ)ᵀ
          = (((diagonal (fun i => Real.sqrt (s i)) * W *
                diagonal (fun j => (Real.sqrt (l j))⁻¹) + N) * Qᵀ) * Q *
              diagonal (fun j => Real.sqrt (l j))) *
            (diagonal (fun j => Real.sqrt (l j)) * Qᵀ *
              ((diagonal (fun i => Real.sqrt (s i)) * W *
                diagonal (fun j => (Real.sqrt (l j))⁻¹) + N) * Qᵀ)ᵀ) := by
            rw [← hsq_l]; simp only [Matrix.mul_assoc]
      _ = (diagonal (fun i => Real.sqrt (s i)) * W) *
            (Wᵀ * diagonal (fun i => Real.sqrt (s i))) := by rw [hZ, hZT]
      _ = diagonal (fun i => Real.sqrt (s i)) * (W * Wᵀ) *
            diagonal (fun i => Real.sqrt (s i)) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => Real.sqrt (s i)) *
            diagonal (fun i => if s i = 0 then (0 : ℝ) else 1) *
            diagonal (fun i => Real.sqrt (s i)) := by rw [hWWT]
      _ = diagonal s := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; ext i
            by_cases hsi : s i = 0
            · simp [hsi]
            · simp [hsi, Real.mul_self_sqrt (hs i)]

lemma q2_exists_iff {d n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (l : Fin n → ℝ) (s : Fin d → ℝ)
    (hQ : Qᵀ * Q = 1) (hl : ∀ j, 0 ≤ l j) (hs : ∀ i, 0 ≤ s i) :
    (∃ (U : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin n) ℝ),
      Uᵀ * U = 1 ∧ (Uᵀ * A) * (Q * diagonal l * Qᵀ) * (Aᵀ * U) = diagonal s) ↔
    Nat.card {i : Fin d // 0 < s i} ≤ Nat.card {j : Fin n // 0 < l j} := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨U, A, _, hsol⟩
    have hX : IsQ2Sol Q l s (Uᵀ * A) := by
      unfold IsQ2Sol
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hsol
    obtain ⟨W, _, hWsupp, hWWT, _, _⟩ := (q2_sol_iff_param Q l s hQ hl hs (Uᵀ * A)).mp hX
    let W0 : Matrix {i : Fin d // 0 < s i} {j : Fin n // 0 < l j} ℝ :=
      Matrix.of fun i j => W i.1 j.1
    have hW0 : W0 * W0ᵀ = 1 := by
      ext i i'
      have h1 := congr_fun (congr_fun hWWT i.1) i'.1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Matrix.one_apply, W0, Matrix.of_apply] at h1 ⊢
      have hsum : ∑ j : {j : Fin n // 0 < l j}, W i.1 j.1 * W i'.1 j.1 =
          ∑ j : Fin n, W i.1 j * W i'.1 j :=
        sum_subtype_eq_sum_univ (fun j : Fin n => 0 < l j) (fun j => W i.1 j * W i'.1 j)
          fun j hj => by
            have hlj0 : l j = 0 := le_antisymm (not_lt.mp hj) (hl j)
            rw [hWsupp i.1 j (Or.inr hlj0), zero_mul]
      rw [hsum, h1]
      have hsi : s i.1 ≠ 0 := ne_of_gt i.2
      by_cases hii' : i = i'
      · subst hii'; simp [hsi]
      · have hne : i.1 ≠ i'.1 := fun h => hii' (Subtype.ext h)
        simp [hii', hne]
    have hcard_le : Fintype.card {i : Fin d // 0 < s i} ≤ W0.rank := by
      have h1 : (W0 * W0ᵀ).rank = Fintype.card {i : Fin d // 0 < s i} := by
        rw [hW0, Matrix.rank_one]
      rw [← h1]
      exact (Matrix.rank_mul_le W0 W0ᵀ).trans (min_le_left _ _)
    have hrank_le : W0.rank ≤ Fintype.card {j : Fin n // 0 < l j} :=
      Matrix.rank_le_card_width W0
    exact hcard_le.trans hrank_le
  · intro hcard
    let emb : {i : Fin d // 0 < s i} ↪ {j : Fin n // 0 < l j} :=
      Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
    let W : Matrix (Fin d) (Fin n) ℝ :=
      Matrix.of fun i j =>
        if hi : 0 < s i then
          if (emb ⟨i, hi⟩).1 = j then 1 else 0
        else 0
    have hWsupp : ∀ i j, (s i = 0 ∨ l j = 0) → W i j = 0 := by
      intro i j hij
      rcases hij with hi | hj
      · simp [W, hi]
      · simp only [W, Matrix.of_apply]
        split_ifs with hi hjeq
        · exfalso
          have hpos : 0 < l j := hjeq ▸ (emb ⟨i, hi⟩).2
          linarith
        · rfl
        · rfl
    have hWWT : W * Wᵀ = diagonal (fun i => if s i = 0 then (0 : ℝ) else 1) := by
      ext i i'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      by_cases hi : 0 < s i
      · have hsi : s i ≠ 0 := ne_of_gt hi
        rw [Finset.sum_eq_single (emb ⟨i, hi⟩).1]
        · by_cases hi' : 0 < s i'
          · by_cases heq : i = i'
            · subst heq; simp [W, hi, hsi]
            · have hne : (emb ⟨i', hi'⟩).1 ≠ (emb ⟨i, hi⟩).1 := fun h =>
                heq (congr_arg Subtype.val (emb.injective (Subtype.ext h)).symm)
              simp [W, hi, hi', heq, hne]
          · have hne : i ≠ i' := fun h => hi' (h ▸ hi)
            simp [W, hi, hi', hne]
        · intro j _ hj
          simp [W, hi, Ne.symm hj]
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      · have hsi0 : s i = 0 := le_antisymm (not_lt.mp hi) (hs i)
        have hzero : ∀ j : Fin n, W i j * W i' j = 0 := by
          intro j; simp [W, hi]
        rw [Finset.sum_eq_zero (fun j _ => hzero j)]
        split_ifs <;> simp [hsi0]
    let X : Matrix (Fin d) (Fin n) ℝ :=
      (diagonal (fun i => Real.sqrt (s i)) * W *
        diagonal (fun j => (Real.sqrt (l j))⁻¹) + 0) * Qᵀ
    have hX : IsQ2Sol Q l s X :=
      (q2_sol_iff_param Q l s hQ hl hs X).mpr ⟨W, 0, hWsupp, hWWT, fun _ _ _ => rfl, rfl⟩
    refine ⟨1, X, by simp, ?_⟩
    simpa [IsQ2Sol] using hX

lemma q2_recovery_u_only {d n : ℕ} (hnd : n < d)
    (Q : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) (s : Fin d → ℝ)
    (hQ : Qᵀ * Q = 1) (hl : ∀ j, 0 ≤ l j) (hs : ∀ i, 0 ≤ s i)
    (hex : Nat.card {i : Fin d // 0 < s i} ≤ Nat.card {j : Fin n // 0 < l j}) :
    (∃ (T : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
        (X₀ : Matrix (Fin d) (Fin n) ℝ),
      ∀ (U : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin n) ℝ),
        Uᵀ * U = 1 →
        (Uᵀ * A) * (Q * diagonal l * Qᵀ) * (Aᵀ * U) = diagonal s →
        IsUnit (T U) ∧ T U * (Uᵀ * A) = X₀) ↔
    (∀ i, s i = 0) ∧ (∀ j, 0 < l j) := by
  classical
  have hQQT : Q * Qᵀ = 1 := orthogonal_mul_self_transpose hQ
  constructor
  · rintro ⟨T, X₀, hT⟩
    have hall_zero : ∀ X : Matrix (Fin d) (Fin n) ℝ, IsQ2Sol Q l s X → X = 0 := by
      intro X hX
      have hpos := hT 1 X (by simp) (by simpa [IsQ2Sol] using hX)
      have hneg := hT 1 (-X) (by simp) (by
        have h1 : (-X) * (Q * diagonal l * Qᵀ) * (-X)ᵀ = X * (Q * diagonal l * Qᵀ) * Xᵀ := by
          simp
        simpa [IsQ2Sol] using h1.trans hX)
      have heq : T 1 * X = -(T 1 * X) := by
        have h1 : T 1 * X = X₀ := by simpa using hpos.2
        have h2 : -(T 1 * X) = X₀ := by simpa using hneg.2
        exact h1.trans h2.symm
      have hTX0 : T 1 * X = 0 := by
        ext i j
        have hij := congr_fun (congr_fun heq i) j
        simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
        linarith
      obtain ⟨u, hu⟩ := hpos.1
      have hX0 : X = (↑u⁻¹ : Matrix (Fin d) (Fin d) ℝ) * (T 1 * X) := by
        rw [← hu, ← Matrix.mul_assoc]
        simp
      rw [hX0, hTX0, Matrix.mul_zero]
    obtain ⟨U₀, A₀, _, hsol₀⟩ := (q2_exists_iff Q l s hQ hl hs).mpr hex
    have hX₀_sol : IsQ2Sol Q l s (U₀ᵀ * A₀) := by
      unfold IsQ2Sol
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hsol₀
    have hX₀_zero : U₀ᵀ * A₀ = 0 := hall_zero _ hX₀_sol
    have hs0 : ∀ i, s i = 0 := by
      have hdiag : (0 : Matrix (Fin d) (Fin d) ℝ) = diagonal s := by
        have h1 := hX₀_sol
        unfold IsQ2Sol at h1
        rw [hX₀_zero, Matrix.zero_mul, Matrix.zero_mul] at h1
        exact h1
      intro i
      have hi := congr_fun (congr_fun hdiag i) i
      simpa using hi.symm
    have hlpos : ∀ j, 0 < l j := by
      intro j
      by_contra hnot
      have hlj0 : l j = 0 := le_antisymm (not_lt.mp hnot) (hl j)
      have hdpos : 0 < d := lt_of_le_of_lt (Nat.zero_le n) hnd
      let N : Matrix (Fin d) (Fin n) ℝ :=
        Matrix.of fun i j' => if i = ⟨0, hdpos⟩ ∧ j' = j then 1 else 0
      let X : Matrix (Fin d) (Fin n) ℝ := N * Qᵀ
      have hXsol : IsQ2Sol Q l s X := by
        rw [q2_sol_iff_param Q l s hQ hl hs X]
        refine ⟨0, N, fun _ _ _ => rfl, ?_, ?_, ?_⟩
        · ext i i'
          simp [Matrix.diagonal_apply, hs0]
        · intro i j' hj'
          simp only [N, Matrix.of_apply]
          split_ifs with h
          · exact False.elim (hj' (h.2 ▸ hlj0))
          · rfl
        · simp [X]
      have hX0 := hall_zero X hXsol
      have hN0 : N = 0 := by
        calc
          N = N * (Qᵀ * Q) := by rw [hQ, Matrix.mul_one]
          _ = X * Q := by simp only [X, Matrix.mul_assoc]
          _ = 0 := by rw [hX0, Matrix.zero_mul]
      have h1 := congr_fun (congr_fun hN0 ⟨0, hdpos⟩) j
      simp [N] at h1
    exact ⟨hs0, hlpos⟩
  · rintro ⟨hs0, hlpos⟩
    refine ⟨fun _ => 1, 0, ?_⟩
    intro U A _ hsol
    refine ⟨isUnit_one, ?_⟩
    rw [Matrix.one_mul]
    have hX : IsQ2Sol Q l s (Uᵀ * A) := by
      unfold IsQ2Sol
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hsol
    obtain ⟨W, N, hWsupp, _, hNsupp, hXeq⟩ := (q2_sol_iff_param Q l s hQ hl hs (Uᵀ * A)).mp hX
    have hW0 : W = 0 := by
      ext i j; exact hWsupp i j (Or.inl (hs0 i))
    have hN0 : N = 0 := by
      ext i j; exact hNsupp i j (ne_of_gt (hlpos j))
    rw [hXeq, hW0, hN0]
    simp

lemma q2_recovery_left_gl {d n : ℕ} (hnd : n < d)
    (Q : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) (s : Fin d → ℝ)
    (hQ : Qᵀ * Q = 1) (hl : ∀ j, 0 ≤ l j) (hs : ∀ i, 0 ≤ s i)
    (hex : Nat.card {i : Fin d // 0 < s i} ≤ Nat.card {j : Fin n // 0 < l j}) :
    (∀ X₁ X₂ : Matrix (Fin d) (Fin n) ℝ,
      IsQ2Sol Q l s X₁ → IsQ2Sol Q l s X₂ →
      ∃ T : Matrix (Fin d) (Fin d) ℝ, IsUnit T ∧ T * X₁ = X₂) ↔
    (∀ j, 0 < l j) ∧ (Nat.card {i : Fin d // 0 < s i} = n ∨ ∀ i, s i = 0) := by
  classical
  have hQQT : Q * Qᵀ = 1 := orthogonal_mul_self_transpose hQ
  have hex_fin : Fintype.card {i : Fin d // 0 < s i} ≤ Fintype.card {j : Fin n // 0 < l j} := by
    simpa [Nat.card_eq_fintype_card] using hex
  constructor
  · intro hgl
    have hlpos : ∀ j, 0 < l j := by
      intro j0
      by_contra hnot
      have hlj0 : l j0 = 0 := le_antisymm (not_lt.mp hnot) (hl j0)
      obtain ⟨U₀, A₀, _, hsol₀⟩ := (q2_exists_iff Q l s hQ hl hs).mpr hex
      have hX₀ : IsQ2Sol Q l s (U₀ᵀ * A₀) := by
        unfold IsQ2Sol
        simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hsol₀
      obtain ⟨W, _, hWsupp, hWWT, _, _⟩ := (q2_sol_iff_param Q l s hQ hl hs (U₀ᵀ * A₀)).mp hX₀
      let X₁ : Matrix (Fin d) (Fin n) ℝ :=
        (diagonal (fun i => Real.sqrt (s i)) * W *
          diagonal (fun j => (Real.sqrt (l j))⁻¹) + 0) * Qᵀ
      have hX₁ : IsQ2Sol Q l s X₁ :=
        (q2_sol_iff_param Q l s hQ hl hs X₁).mpr ⟨W, 0, hWsupp, hWWT, fun _ _ _ => rfl, rfl⟩
      have hdpos : 0 < d := lt_of_le_of_lt (Nat.zero_le n) hnd
      let N : Matrix (Fin d) (Fin n) ℝ :=
        Matrix.of fun i j => if i = ⟨0, hdpos⟩ ∧ j = j0 then 1 else 0
      let X₂ : Matrix (Fin d) (Fin n) ℝ :=
        (diagonal (fun i => Real.sqrt (s i)) * W *
          diagonal (fun j => (Real.sqrt (l j))⁻¹) + N) * Qᵀ
      have hX₂ : IsQ2Sol Q l s X₂ :=
        (q2_sol_iff_param Q l s hQ hl hs X₂).mpr ⟨W, N, hWsupp, hWWT, fun i j hj => by
          simp only [N, Matrix.of_apply]
          split_ifs with h
          · exact False.elim (hj (h.2 ▸ hlj0))
          · rfl, rfl⟩
      obtain ⟨T, _, hT⟩ := hgl X₁ X₂ hX₁ hX₂
      have hcol_eq : (T * (X₁ * Q)) ⟨0, hdpos⟩ j0 = (X₂ * Q) ⟨0, hdpos⟩ j0 := by
        rw [← Matrix.mul_assoc, hT]
      have hX₁Q : ∀ i, (X₁ * Q) i j0 = 0 := by
        intro i
        simp only [X₁, Matrix.mul_assoc, hQ, Matrix.mul_one, add_zero, Matrix.diagonal_mul,
          Matrix.mul_diagonal, hlj0, Real.sqrt_zero, _root_.inv_zero, mul_zero]
      have hX₂Q : (X₂ * Q) ⟨0, hdpos⟩ j0 = 1 := by
        simp only [X₂, Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.add_apply,
          Matrix.diagonal_mul, Matrix.mul_diagonal, hlj0, Real.sqrt_zero, _root_.inv_zero,
          mul_zero, zero_add, N, Matrix.of_apply, and_self, ↓reduceIte]
      have hlhs0 : (T * (X₁ * Q)) ⟨0, hdpos⟩ j0 = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun i _ => by rw [hX₁Q i, mul_zero]
      linarith
    refine ⟨hlpos, ?_⟩
    rw [Nat.card_eq_fintype_card]
    by_cases hr0 : Fintype.card {i : Fin d // 0 < s i} = 0
    · right
      intro i
      by_contra hsi
      have hpos : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hsi)
      have hgt : 0 < Fintype.card {i : Fin d // 0 < s i} := Fintype.card_pos_iff.mpr ⟨⟨i, hpos⟩⟩
      omega
    · left
      by_contra hr_ne
      have hr_pos : 0 < Fintype.card {i : Fin d // 0 < s i} := Nat.pos_of_ne_zero hr0
      have hr_le : Fintype.card {i : Fin d // 0 < s i} ≤ n := by
        have h1 : Fintype.card {j : Fin n // 0 < l j} ≤ n := by
          simpa using Fintype.card_subtype_le (fun j : Fin n => 0 < l j)
        exact hex_fin.trans h1
      have hr_lt : Fintype.card {i : Fin d // 0 < s i} < n := lt_of_le_of_ne hr_le hr_ne
      set r := Fintype.card {i : Fin d // 0 < s i}
      let eI : {i : Fin d // 0 < s i} ≃ Fin r := Fintype.equivFin _
      let f1 : {i : Fin d // 0 < s i} ↪ Fin n :=
        eI.toEmbedding.trans (Fin.castLEEmb (le_of_lt hr_lt))
      let f2 : {i : Fin d // 0 < s i} ↪ Fin n :=
        eI.toEmbedding.trans ⟨fun t => ⟨(t : ℕ) + 1, by omega⟩, by
          intro a b h; ext; have := congr_arg Fin.val h; dsimp at this; omega⟩
      let mkW : ({i : Fin d // 0 < s i} ↪ Fin n) → Matrix (Fin d) (Fin n) ℝ := fun f =>
        Matrix.of fun i j => if hi : 0 < s i then (if f ⟨i, hi⟩ = j then 1 else 0) else 0
      have hmkW_sol : ∀ f : {i : Fin d // 0 < s i} ↪ Fin n,
          IsQ2Sol Q l s ((diagonal (fun i => Real.sqrt (s i)) * mkW f *
            diagonal (fun j => (Real.sqrt (l j))⁻¹) + 0) * Qᵀ) := by
        intro f
        rw [q2_sol_iff_param Q l s hQ hl hs]
        refine ⟨mkW f, 0, ?_, ?_, fun _ _ _ => rfl, rfl⟩
        · intro i j hij
          rcases hij with hi | hj
          · simp [mkW, hi]
          · exact False.elim (ne_of_gt (hlpos j) hj)
        · ext i i'
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
          by_cases hi : 0 < s i
          · have hsi : s i ≠ 0 := ne_of_gt hi
            rw [Finset.sum_eq_single (f ⟨i, hi⟩)]
            · by_cases hi' : 0 < s i'
              · by_cases heq : i = i'
                · subst heq; simp [mkW, hi, hsi]
                · have hne : f ⟨i', hi'⟩ ≠ f ⟨i, hi⟩ := fun h =>
                    heq (congr_arg Subtype.val (f.injective h).symm)
                  simp [mkW, hi, hi', heq, hne]
              · have hne : i ≠ i' := fun h => hi' (h ▸ hi)
                simp [mkW, hi, hi', hne]
            · intro j _ hj; simp [mkW, hi, Ne.symm hj]
            · intro habs; exact False.elim (habs (Finset.mem_univ _))
          · have hsi0 : s i = 0 := le_antisymm (not_lt.mp hi) (hs i)
            rw [Finset.sum_eq_zero (fun j _ => by simp [mkW, hi])]
            split_ifs
            · simp [hsi0]
            · rfl
      let X₁ := (diagonal (fun i => Real.sqrt (s i)) * mkW f1 *
        diagonal (fun j => (Real.sqrt (l j))⁻¹) + 0) * Qᵀ
      let X₂ := (diagonal (fun i => Real.sqrt (s i)) * mkW f2 *
        diagonal (fun j => (Real.sqrt (l j))⁻¹) + 0) * Qᵀ
      obtain ⟨T, _, hT⟩ := hgl X₁ X₂ (hmkW_sol f1) (hmkW_sol f2)
      let i0 : {i : Fin d // 0 < s i} := eI.symm ⟨r - 1, by omega⟩
      let j0 : Fin n := ⟨r, hr_lt⟩
      have hX₁_col : ∀ i : Fin d, (X₁ * Q) i j0 = 0 := by
        intro i
        simp only [X₁, Matrix.mul_assoc, hQ, Matrix.mul_one, add_zero, Matrix.diagonal_mul,
          Matrix.mul_diagonal, mkW, Matrix.of_apply]
        by_cases hi : 0 < s i
        · have hne : f1 ⟨i, hi⟩ ≠ j0 := by
            intro heq
            have hval := congr_arg Fin.val heq
            simp only [f1, j0, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
              Fin.castLEEmb_apply, Fin.val_castLE] at hval
            have := (eI ⟨i, hi⟩).2
            omega
          simp [hi, hne]
        · simp [hi]
      have hX₂_entry : (X₂ * Q) i0.1 j0 ≠ 0 := by
        simp only [X₂, Matrix.mul_assoc, hQ, Matrix.mul_one, add_zero, Matrix.diagonal_mul,
          Matrix.mul_diagonal, mkW, Matrix.of_apply, i0.2, ↓reduceDIte]
        have hf2 : f2 i0 = j0 := by
          apply Fin.ext
          change (eI i0 : ℕ) + 1 = r
          have hval : eI i0 = ⟨r - 1, by omega⟩ := eI.apply_symm_apply ⟨r - 1, by omega⟩
          rw [hval]
          dsimp
          omega
        simp only [hf2, ↓reduceIte, one_mul]
        exact mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr i0.2))
          (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hlpos j0))))
      have hcol_eq : (T * (X₁ * Q)) i0.1 j0 = (X₂ * Q) i0.1 j0 := by
        rw [← Matrix.mul_assoc, hT]
      have hlhs0 : (T * (X₁ * Q)) i0.1 j0 = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun i _ => by rw [hX₁_col i, mul_zero]
      exact hX₂_entry (hlhs0 ▸ hcol_eq).symm
  · rintro ⟨hlpos, hcase⟩
    intro X₁ X₂ hX₁ hX₂
    rcases hcase with hcard | hs0
    · rw [Nat.card_eq_fintype_card] at hcard
      obtain ⟨W₁, N₁, hW₁supp, hW₁WT, hN₁supp, rfl⟩ := (q2_sol_iff_param Q l s hQ hl hs X₁).mp hX₁
      obtain ⟨W₂, N₂, hW₂supp, hW₂WT, hN₂supp, rfl⟩ := (q2_sol_iff_param Q l s hQ hl hs X₂).mp hX₂
      have hN₁0 : N₁ = 0 := by ext i j; exact hN₁supp i j (ne_of_gt (hlpos j))
      have hN₂0 : N₂ = 0 := by ext i j; exact hN₂supp i j (ne_of_gt (hlpos j))
      rw [hN₁0, hN₂0, add_zero, add_zero]
      have hWTW : ∀ W : Matrix (Fin d) (Fin n) ℝ,
          (∀ i j, (s i = 0 ∨ l j = 0) → W i j = 0) →
          W * Wᵀ = diagonal (fun i => if s i = 0 then (0 : ℝ) else 1) →
          Wᵀ * W = 1 := by
        intro W hWs hWW
        let W0 : Matrix {i : Fin d // 0 < s i} (Fin n) ℝ := Matrix.of fun i j => W i.1 j
        have hW0W0T : W0 * W0ᵀ = 1 := by
          ext i i'
          have h1 := congr_fun (congr_fun hWW i.1) i'.1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            Matrix.one_apply, W0, Matrix.of_apply] at h1 ⊢
          rw [h1]
          have hsi : s i.1 ≠ 0 := ne_of_gt i.2
          by_cases hii' : i = i'
          · subst hii'; simp [hsi]
          · have hne : i.1 ≠ i'.1 := fun h => hii' (Subtype.ext h)
            simp [hii', hne]
        have hW0TW0 : W0ᵀ * W0 = 1 :=
          mul_eq_one_comm_of_card (by simpa using hcard) hW0W0T
        ext j j'
        have h1 := congr_fun (congr_fun hW0TW0 j) j'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, W0, Matrix.of_apply] at h1 ⊢
        rw [← h1]
        symm
        exact sum_subtype_eq_sum_univ (fun i : Fin d => 0 < s i) (fun i => W i j * W i j')
          fun i hi => by
            have hsi0 : s i = 0 := le_antisymm (not_lt.mp hi) (hs i)
            rw [hWs i j (Or.inl hsi0), zero_mul]
      have hW₁TW₁ : W₁ᵀ * W₁ = 1 := hWTW W₁ hW₁supp hW₁WT
      have hW₂TW₂ : W₂ᵀ * W₂ = 1 := hWTW W₂ hW₂supp hW₂WT
      let P0 : Matrix (Fin d) (Fin d) ℝ := diagonal (fun i => if s i = 0 then (1 : ℝ) else 0)
      let Ds : Matrix (Fin d) (Fin d) ℝ := diagonal (fun i => Real.sqrt (s i))
      let Dsi : Matrix (Fin d) (Fin d) ℝ := diagonal (fun i => (Real.sqrt (s i))⁻¹)
      have hDsiDs : Dsi * Ds = diagonal (fun i => if s i = 0 then (0 : ℝ) else 1) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        by_cases hsi : s i = 0
        · simp [hsi]
        · have hrt : Real.sqrt (s i) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hs i) (Ne.symm hsi)))
          simp [hsi, inv_mul_cancel₀ hrt]
      have hDsP0 : P0 * Ds = 0 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hsi : s i = 0 <;> simp [Matrix.diagonal_apply, hsi]
      have hDsiP0 : Dsi * P0 = 0 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hsi : s i = 0 <;> simp [Matrix.diagonal_apply, hsi]
      have hP0P0 : P0 * P0 = P0 := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; by_cases hsi : s i = 0 <;> simp [hsi]
      have hP0_add : diagonal (fun i => if s i = 0 then (0 : ℝ) else 1) + P0 = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij; by_cases hsi : s i = 0 <;> simp [P0, hsi]
        · simp [P0, hij]
      have hPsW : ∀ W : Matrix (Fin d) (Fin n) ℝ,
          (∀ i j, (s i = 0 ∨ l j = 0) → W i j = 0) →
          diagonal (fun i => if s i = 0 then (0 : ℝ) else 1) * W = W := by
        intro W hWs
        ext i j
        simp only [Matrix.diagonal_mul]
        by_cases hsi : s i = 0
        · simp [hsi, hWs i j (Or.inl hsi)]
        · simp [hsi]
      have hWT_Ds : ∀ W : Matrix (Fin d) (Fin n) ℝ,
          (∀ i j, (s i = 0 ∨ l j = 0) → W i j = 0) →
          Wᵀ * (Dsi * Ds) = Wᵀ := by
        intro W hWs
        have h1 := congr_arg Matrix.transpose (hPsW W hWs)
        simpa [Matrix.transpose_mul, Matrix.diagonal_transpose, hDsiDs] using h1
      let T : Matrix (Fin d) (Fin d) ℝ := Ds * W₂ * W₁ᵀ * Dsi + P0
      let Tinv : Matrix (Fin d) (Fin d) ℝ := Ds * W₁ * W₂ᵀ * Dsi + P0
      have hT_Tinv : T * Tinv = 1 := by
        calc
          T * Tinv
              = (Ds * W₂ * W₁ᵀ * Dsi) * (Ds * W₁ * W₂ᵀ * Dsi) +
                (Ds * W₂ * W₁ᵀ) * (Dsi * P0) +
                (P0 * Ds) * (W₁ * W₂ᵀ * Dsi) + P0 * P0 := by
                simp only [T, Tinv, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
                abel
          _ = Ds * W₂ * ((W₁ᵀ * (Dsi * Ds)) * W₁) * W₂ᵀ * Dsi + P0 := by
                rw [hDsiP0, hDsP0, hP0P0, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]
                simp only [Matrix.mul_assoc]
          _ = Ds * (W₂ * W₂ᵀ) * Dsi + P0 := by
                rw [hWT_Ds W₁ hW₁supp, hW₁TW₁, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = diagonal (fun i => if s i = 0 then (0 : ℝ) else 1) + P0 := by
                rw [hW₂WT, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
                congr 1; congr 1; ext i
                by_cases hsi : s i = 0
                · simp [hsi]
                · have hrt : Real.sqrt (s i) ≠ 0 :=
                    ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hs i) (Ne.symm hsi)))
                  simp [hsi, mul_inv_cancel₀ hrt]
          _ = 1 := hP0_add
      have hTinv_T : Tinv * T = 1 := mul_eq_one_comm.mp hT_Tinv
      refine ⟨T, ⟨⟨T, Tinv, hT_Tinv, hTinv_T⟩, rfl⟩, ?_⟩
      calc
        T * (Ds * W₁ * diagonal (fun j => (Real.sqrt (l j))⁻¹) * Qᵀ)
            = (Ds * W₂ * ((W₁ᵀ * (Dsi * Ds)) * W₁) + (P0 * Ds) * W₁) *
                diagonal (fun j => (Real.sqrt (l j))⁻¹) * Qᵀ := by
              simp only [T, Matrix.add_mul, Matrix.mul_assoc]
        _ = Ds * W₂ * diagonal (fun j => (Real.sqrt (l j))⁻¹) * Qᵀ := by
              rw [hWT_Ds W₁ hW₁supp, hW₁TW₁, Matrix.mul_one, hDsP0, Matrix.zero_mul, add_zero]
    · -- Case ∀ i, s i = 0: unique solution X = 0
      have hzero : ∀ X, IsQ2Sol Q l s X → X = 0 := by
        intro X hX
        obtain ⟨W, N, hWs, _, hNs, rfl⟩ := (q2_sol_iff_param Q l s hQ hl hs X).mp hX
        have hW0 : W = 0 := by ext i j; exact hWs i j (Or.inl (hs0 i))
        have hN0 : N = 0 := by ext i j; exact hNs i j (ne_of_gt (hlpos j))
        rw [hW0, hN0]; simp
      rw [hzero X₁ hX₁, hzero X₂ hX₂]
      exact ⟨1, isUnit_one, Matrix.mul_zero 1⟩

lemma q2_orthonormal_char {d n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) (s : Fin d → ℝ)
    (hQ : Qᵀ * Q = 1) (_hl : ∀ j, 0 ≤ l j) (hs : ∀ i, 0 ≤ s i)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    (IsQ2Sol Q l s X ∧ Xᵀ * X = 1) ↔
      let Y := X * Q
      Yᵀ * Y = 1 ∧ (∀ i j, s i ≠ l j → Y i j = 0) ∧
      (∀ μ : ℝ, 0 < μ →
        Nat.card {i : Fin d // s i = μ} = Nat.card {j : Fin n // l j = μ}) := by
  classical
  have hQQT : Q * Qᵀ = 1 := orthogonal_mul_self_transpose hQ
  dsimp only
  set Y : Matrix (Fin d) (Fin n) ℝ := X * Q
  have hYTY_iff : Yᵀ * Y = 1 ↔ Xᵀ * X = 1 := by
    constructor
    · intro h
      calc
        Xᵀ * X = (Q * Qᵀ) * (Xᵀ * X) * (Q * Qᵀ) := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Yᵀ * Y) * Qᵀ := by simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h, Matrix.mul_one, hQQT]
    · intro h
      calc
        Yᵀ * Y = Qᵀ * (Xᵀ * X) * Q := by simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h, Matrix.mul_one, hQ]
  have hsol_iff : IsQ2Sol Q l s X ↔ Y * diagonal l * Yᵀ = diagonal s := by
    unfold IsQ2Sol
    simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
  constructor
  · rintro ⟨hsol, hXTX⟩
    have hYTY : Yᵀ * Y = 1 := hYTY_iff.mpr hXTX
    have hYsol : Y * diagonal l * Yᵀ = diagonal s := hsol_iff.mp hsol
    have hcomm : Y * diagonal l = diagonal s * Y := by
      calc
        Y * diagonal l = Y * diagonal l * (Yᵀ * Y) := by rw [hYTY, Matrix.mul_one]
        _ = (Y * diagonal l * Yᵀ) * Y := by simp only [Matrix.mul_assoc]
        _ = diagonal s * Y := by rw [hYsol]
    have hblock : ∀ i j, s i ≠ l j → Y i j = 0 := by
      intro i j hne
      have h1 := congr_fun (congr_fun hcomm i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
      have h2 : (s i - l j) * Y i j = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
    refine ⟨hYTY, hblock, ?_⟩
    intro μ hμ
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let B : Matrix {i : Fin d // s i = μ} {j : Fin n // l j = μ} ℝ :=
      Matrix.of fun i j => Y i.1 j.1
    have hBTB : Bᵀ * B = 1 := by
      ext j j'
      have h1 := congr_fun (congr_fun hYTY j.1) j'.1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, B,
        Matrix.of_apply] at h1 ⊢
      have hsum : ∑ i : {i : Fin d // s i = μ}, Y i.1 j.1 * Y i.1 j'.1 =
          ∑ i : Fin d, Y i j.1 * Y i j'.1 :=
        sum_subtype_eq_sum_univ (fun i : Fin d => s i = μ) (fun i => Y i j.1 * Y i j'.1)
          fun i hi => by rw [hblock i j.1 (by rw [j.2]; exact hi), zero_mul]
      rw [hsum, h1]
      by_cases hjj' : j = j'
      · subst hjj'; simp
      · have hne : j.1 ≠ j'.1 := fun h => hjj' (Subtype.ext h)
        simp [hjj', hne]
    have hBBT : B * Bᵀ = 1 := by
      ext i i'
      have h1 := congr_fun (congr_fun hYsol i.1) i'.1
      rw [Matrix.mul_apply] at h1 ⊢
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.one_apply, B, Matrix.of_apply] at h1 ⊢
      have hsum : μ * ∑ j : {j : Fin n // l j = μ}, Y i.1 j.1 * Y i'.1 j.1 =
          ∑ j : Fin n, Y i.1 j * l j * Y i'.1 j := by
        rw [Finset.mul_sum]
        have hstep : (∑ j : {j : Fin n // l j = μ}, μ * (Y i.1 j.1 * Y i'.1 j.1)) =
            ∑ j : {j : Fin n // l j = μ}, Y i.1 j.1 * l j.1 * Y i'.1 j.1 :=
          Finset.sum_congr rfl fun j _ => by rw [j.2]; ring
        rw [hstep]
        exact sum_subtype_eq_sum_univ (fun j : Fin n => l j = μ)
          (fun j => Y i.1 j * l j * Y i'.1 j)
          fun j hj => by rw [hblock i.1 j (by rw [i.2]; exact Ne.symm hj), zero_mul, zero_mul]
      rw [← hsum] at h1
      have hμ_ne : μ ≠ 0 := ne_of_gt hμ
      by_cases hii' : i = i'
      · subst hii'
        simp only [↓reduceIte, i.2] at h1 ⊢
        exact mul_left_cancel₀ hμ_ne (by linarith)
      · have hne : i.1 ≠ i'.1 := fun h => hii' (Subtype.ext h)
        simp only [hii', hne, ↓reduceIte] at h1 ⊢
        exact (mul_eq_zero.mp h1).resolve_left hμ_ne
    have hle1 : Fintype.card {i : Fin d // s i = μ} ≤ Fintype.card {j : Fin n // l j = μ} := by
      have h1 : Fintype.card {i : Fin d // s i = μ} ≤ B.rank := by
        have := (Matrix.rank_mul_le B Bᵀ).trans (min_le_left _ _)
        rwa [hBBT, Matrix.rank_one] at this
      exact h1.trans (Matrix.rank_le_card_width B)
    have hle2 : Fintype.card {j : Fin n // l j = μ} ≤ Fintype.card {i : Fin d // s i = μ} := by
      have h1 : Fintype.card {j : Fin n // l j = μ} ≤ Bᵀ.rank := by
        have := (Matrix.rank_mul_le Bᵀ B).trans (min_le_left _ _)
        rwa [hBTB, Matrix.rank_one] at this
      exact h1.trans (Matrix.rank_le_card_width Bᵀ)
    exact le_antisymm hle1 hle2
  · rintro ⟨hYTY, hblock, hmult⟩
    refine ⟨?_, hYTY_iff.mp hYTY⟩
    rw [hsol_iff]
    ext i i'
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases hsi0 : s i = 0
    · have hzero : ∀ j : Fin n, Y i j * l j * Y i' j = 0 := by
        intro j
        by_cases hlj : l j = 0
        · simp [hlj]
        · rw [hblock i j (by rw [hsi0]; exact Ne.symm hlj), zero_mul, zero_mul]
      rw [Finset.sum_eq_zero (fun j _ => hzero j)]
      split_ifs <;> simp [hsi0]
    · have hμ : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hsi0)
      set μ := s i
      by_cases hsi' : s i' = μ
      · let B : Matrix {r : Fin d // s r = μ} {j : Fin n // l j = μ} ℝ :=
          Matrix.of fun r j => Y r.1 j.1
        have hBTB : Bᵀ * B = 1 := by
          ext j j'
          have h1 := congr_fun (congr_fun hYTY j.1) j'.1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, B,
            Matrix.of_apply] at h1 ⊢
          have hsum : ∑ r : {r : Fin d // s r = μ}, Y r.1 j.1 * Y r.1 j'.1 =
              ∑ r : Fin d, Y r j.1 * Y r j'.1 :=
            sum_subtype_eq_sum_univ (fun r : Fin d => s r = μ) (fun r => Y r j.1 * Y r j'.1)
              fun r hr => by rw [hblock r j.1 (by rw [j.2]; exact hr), zero_mul]
          rw [hsum, h1]
          by_cases hjj' : j = j'
          · subst hjj'; simp
          · have hne : j.1 ≠ j'.1 := fun h => hjj' (Subtype.ext h)
            simp [hjj', hne]
        have hcard_eq : Fintype.card {j : Fin n // l j = μ} = Fintype.card {r : Fin d // s r = μ} := by
          simpa [Nat.card_eq_fintype_card] using (hmult μ hμ).symm
        have hBBT : B * Bᵀ = 1 := mul_eq_one_comm_of_card hcard_eq hBTB
        have h1 := congr_fun (congr_fun hBBT ⟨i, rfl⟩) ⟨i', hsi'⟩
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, B,
          Matrix.of_apply] at h1
        have hsum : ∑ j : Fin n, Y i j * l j * Y i' j =
            μ * ∑ j : {j : Fin n // l j = μ}, Y i j.1 * Y i' j.1 := by
          symm
          rw [Finset.mul_sum]
          have hstep : (∑ j : {j : Fin n // l j = μ}, μ * (Y i j.1 * Y i' j.1)) =
              ∑ j : {j : Fin n // l j = μ}, Y i j.1 * l j.1 * Y i' j.1 :=
            Finset.sum_congr rfl fun j _ => by rw [j.2]; ring
          rw [hstep]
          exact sum_subtype_eq_sum_univ (fun j : Fin n => l j = μ)
            (fun j => Y i j * l j * Y i' j)
            fun j hj => by rw [hblock i j (Ne.symm hj), zero_mul, zero_mul]
        rw [hsum, h1]
        by_cases hii' : i = i'
        · subst hii'; simp [μ]
        · have hne : (⟨i, rfl⟩ : {r : Fin d // s r = μ}) ≠ ⟨i', hsi'⟩ := fun h =>
            hii' (congr_arg Subtype.val h)
          simp [hii', hne]
      · have hne : i ≠ i' := fun h => hsi' (h ▸ rfl)
        simp only [hne, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hlj : l j = μ
        · rw [hblock i' j (by rw [hlj]; exact hsi'), mul_zero]
        · rw [hblock i j (Ne.symm hlj), zero_mul, zero_mul]

lemma q2_orthonormal_exists {d n : ℕ} (hnd : n < d)
    (Q : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) (s : Fin d → ℝ)
    (hQ : Qᵀ * Q = 1) (hl : ∀ j, 0 ≤ l j) (hs : ∀ i, 0 ≤ s i) :
    (∃ (U : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin n) ℝ),
      Uᵀ * U = 1 ∧ Aᵀ * A = 1 ∧
      (Uᵀ * A) * (Q * diagonal l * Qᵀ) * (Aᵀ * U) = diagonal s) ↔
    ∀ μ : ℝ, 0 < μ →
      Nat.card {i : Fin d // s i = μ} = Nat.card {j : Fin n // l j = μ} := by
  classical
  have hQQT : Q * Qᵀ = 1 := orthogonal_mul_self_transpose hQ
  constructor
  · rintro ⟨U, A, hU, hA, hsol⟩
    have hXsol : IsQ2Sol Q l s (Uᵀ * A) := by
      unfold IsQ2Sol
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hsol
    have hXorth : (Uᵀ * A)ᵀ * (Uᵀ * A) = 1 := by
      calc
        (Uᵀ * A)ᵀ * (Uᵀ * A) = Aᵀ * (U * Uᵀ) * A := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [orthogonal_mul_self_transpose hU, Matrix.mul_one, hA]
    exact ((q2_orthonormal_char Q l s hQ hl hs (Uᵀ * A)).mp ⟨hXsol, hXorth⟩).2.2
  · intro hmult
    have hcard_pos : Fintype.card {i : Fin d // 0 < s i} = Fintype.card {j : Fin n // 0 < l j} := by
      let vals : Finset ℝ := (Finset.univ.image s ∪ Finset.univ.image l).filter (0 < ·)
      have hLHS : Fintype.card {i : Fin d // 0 < s i} =
          ∑ μ ∈ vals, Fintype.card {i : Fin d // s i = μ} := by
        rw [Fintype.card_subtype]
        have hpart : (Finset.univ.filter fun i : Fin d => 0 < s i) =
            vals.biUnion (fun μ => Finset.univ.filter (fun i : Fin d => s i = μ)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, vals,
            Finset.mem_union, Finset.mem_image]
          constructor
          · intro hpos; exact ⟨s i, ⟨Or.inl ⟨i, rfl⟩, hpos⟩, rfl⟩
          · rintro ⟨μ, ⟨_, hpos⟩, rfl⟩; exact hpos
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Fintype.card_subtype]
        · intro μ₁ _ μ₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact hne (hi₁.symm.trans hi₂)
      have hRHS : Fintype.card {j : Fin n // 0 < l j} =
          ∑ μ ∈ vals, Fintype.card {j : Fin n // l j = μ} := by
        rw [Fintype.card_subtype]
        have hpart : (Finset.univ.filter fun j : Fin n => 0 < l j) =
            vals.biUnion (fun μ => Finset.univ.filter (fun j : Fin n => l j = μ)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, vals,
            Finset.mem_union, Finset.mem_image]
          constructor
          · intro hpos; exact ⟨l j, ⟨Or.inr ⟨j, rfl⟩, hpos⟩, rfl⟩
          · rintro ⟨μ, ⟨_, hpos⟩, rfl⟩; exact hpos
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Fintype.card_subtype]
        · intro μ₁ _ μ₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact hne (hj₁.symm.trans hj₂)
      rw [hLHS, hRHS]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμ_pos : 0 < μ := (Finset.mem_filter.mp hμ).2
      simpa [Nat.card_eq_fintype_card] using hmult μ hμ_pos
    have hcard_zero : Fintype.card {j : Fin n // l j = 0} ≤ Fintype.card {i : Fin d // s i = 0} := by
      have hsum_n : Fintype.card {j : Fin n // l j = 0} + Fintype.card {j : Fin n // 0 < l j} = n := by
        have h1 : Fintype.card {j : Fin n // l j = 0} = Fintype.card {j : Fin n // ¬ (0 < l j)} := by
          refine Fintype.card_congr (Equiv.subtypeEquivRight fun j => ?_)
          constructor
          · intro h; simp [h]
          · intro h; exact le_antisymm (not_lt.mp h) (hl j)
        have h2 := Fintype.card_subtype_compl (fun j : Fin n => 0 < l j)
        have h3 := Fintype.card_subtype_le (fun j : Fin n => 0 < l j)
        simp only [Fintype.card_fin] at h2 h3
        omega
      have hsum_d : Fintype.card {i : Fin d // s i = 0} + Fintype.card {i : Fin d // 0 < s i} = d := by
        have h1 : Fintype.card {i : Fin d // s i = 0} = Fintype.card {i : Fin d // ¬ (0 < s i)} := by
          refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
          constructor
          · intro h; simp [h]
          · intro h; exact le_antisymm (not_lt.mp h) (hs i)
        have h2 := Fintype.card_subtype_compl (fun i : Fin d => 0 < s i)
        have h3 := Fintype.card_subtype_le (fun i : Fin d => 0 < s i)
        simp only [Fintype.card_fin] at h2 h3
        omega
      omega
    let emb0 : {j : Fin n // l j = 0} ↪ {i : Fin d // s i = 0} :=
      Classical.choice (Function.Embedding.nonempty_of_card_le hcard_zero)
    let embμ : ∀ (μ : ℝ), 0 < μ → {j : Fin n // l j = μ} ≃ {i : Fin d // s i = μ} := fun μ hμ =>
      Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using (hmult μ hμ).symm)
    let f : Fin n → Fin d := fun j =>
      if hj : 0 < l j then (embμ (l j) hj ⟨j, rfl⟩).1
      else (emb0 ⟨j, le_antisymm (not_lt.mp hj) (hl j)⟩).1
    have hf_val : ∀ j : Fin n, s (f j) = l j := by
      intro j
      dsimp only [f]
      split_ifs with hj
      · exact (embμ (l j) hj ⟨j, rfl⟩).2
      · rw [(emb0 ⟨j, _⟩).2, le_antisymm (not_lt.mp hj) (hl j)]
    have hf_pos : ∀ (j : Fin n) (μ : ℝ) (hμ : 0 < μ) (hj : l j = μ),
        f j = (embμ μ hμ ⟨j, hj⟩).1 := by
      intro j μ hμ hj
      subst hj
      exact dif_pos hμ
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hEq
      have hlEq : l j₁ = l j₂ := by rw [← hf_val j₁, ← hf_val j₂, hEq]
      by_cases h1 : 0 < l j₁
      · have h1' : (embμ (l j₁) h1 ⟨j₁, rfl⟩).1 = (embμ (l j₁) h1 ⟨j₂, hlEq.symm⟩).1 := by
          rw [← hf_pos j₁ (l j₁) h1 rfl, ← hf_pos j₂ (l j₁) h1 hlEq.symm, hEq]
        have := (embμ (l j₁) h1).injective (Subtype.ext h1')
        exact congr_arg Subtype.val this
      · have h2 : ¬ (0 < l j₂) := hlEq ▸ h1
        have hf1 : f j₁ = (emb0 ⟨j₁, le_antisymm (not_lt.mp h1) (hl j₁)⟩).1 := dif_neg h1
        have hf2 : f j₂ = (emb0 ⟨j₂, le_antisymm (not_lt.mp h2) (hl j₂)⟩).1 := dif_neg h2
        rw [hf1, hf2] at hEq
        exact congr_arg Subtype.val (emb0.injective (Subtype.ext hEq))
    let Y : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun i j => if f j = i then 1 else 0
    let X : Matrix (Fin d) (Fin n) ℝ := Y * Qᵀ
    have hXQ : X * Q = Y := by simp only [X, Matrix.mul_assoc, hQ, Matrix.mul_one]
    have hYTY : Yᵀ * Y = 1 := by
      ext j j'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Y, Matrix.of_apply]
      rw [Finset.sum_eq_single (f j)]
      · by_cases hjj' : j = j'
        · subst hjj'; simp
        · have hne : f j' ≠ f j := fun h => hjj' (hf_inj h).symm
          simp [hjj', hne]
      · intro i _ hi; simp [Ne.symm hi]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    have hblock : ∀ i j, s i ≠ l j → Y i j = 0 := by
      intro i j hne
      simp only [Y, Matrix.of_apply]
      split_ifs with h
      · exact False.elim (hne (h ▸ hf_val j))
      · rfl
    have hX : IsQ2Sol Q l s X ∧ Xᵀ * X = 1 :=
      (q2_orthonormal_char Q l s hQ hl hs X).mpr (by rw [hXQ]; exact ⟨hYTY, hblock, hmult⟩)
    refine ⟨1, X, by simp, hX.2, ?_⟩
    simpa [IsQ2Sol] using hX.1

lemma q2_orthonormal_recovery_u_only {d n : ℕ} (hnd : n < d)
    (Q : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) (s : Fin d → ℝ)
    (hQ : Qᵀ * Q = 1) (hl : ∀ j, 0 ≤ l j) (hs : ∀ i, 0 ≤ s i)
    (hmult : ∀ μ : ℝ, 0 < μ →
      Nat.card {i : Fin d // s i = μ} = Nat.card {j : Fin n // l j = μ}) :
    (∃ (T : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
        (X₀ : Matrix (Fin d) (Fin n) ℝ),
      ∀ (U : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin n) ℝ),
        Uᵀ * U = 1 → Aᵀ * A = 1 →
        (Uᵀ * A) * (Q * diagonal l * Qᵀ) * (Aᵀ * U) = diagonal s →
        IsUnit (T U) ∧ T U * (Uᵀ * A) = X₀) ↔
    n = 0 := by
  constructor
  · rintro ⟨T, X₀, hT⟩
    by_contra hn
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨U, A, hU, hA, hsol⟩ := (q2_orthonormal_exists hnd Q l s hQ hl hs).mpr hmult
    have hpos := hT U A hU hA hsol
    have hneg := hT U (-A) hU (by simpa using hA) (by simpa using hsol)
    have h1 : T U * (Uᵀ * A) = -(T U * (Uᵀ * A)) := by
      have ha := hpos.2
      have hb : -(T U * (Uᵀ * A)) = X₀ := by simpa using hneg.2
      exact ha.trans hb.symm
    have hTX0 : T U * (Uᵀ * A) = 0 := by
      ext i j
      have hij := congr_fun (congr_fun h1 i) j
      simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
      linarith
    obtain ⟨u, hu⟩ := hpos.1
    have hUA0 : Uᵀ * A = 0 := by
      have h2 : Uᵀ * A = (↑u⁻¹ : Matrix (Fin d) (Fin d) ℝ) * (T U * (Uᵀ * A)) := by
        rw [← hu, ← Matrix.mul_assoc]; simp
      rw [h2, hTX0, Matrix.mul_zero]
    have hA0 : A = 0 := by
      calc
        A = (U * Uᵀ) * A := by rw [orthogonal_mul_self_transpose hU, Matrix.one_mul]
        _ = U * (Uᵀ * A) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hUA0, Matrix.mul_zero]
    rw [hA0, Matrix.transpose_zero, Matrix.zero_mul] at hA
    have h01 := congr_fun (congr_fun hA ⟨0, hn_pos⟩) ⟨0, hn_pos⟩
    simp at h01
  · rintro rfl
    refine ⟨fun _ => 1, 0, fun U A _ _ _ => ⟨isUnit_one, ?_⟩⟩
    ext i j
    exact Fin.elim0 j

lemma orthonormal_cols_extend_orth {d n : ℕ} (hnd : n ≤ d)
    (X : Matrix (Fin d) (Fin n) ℝ) (hX : Xᵀ * X = 1) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ,
      Uᵀ * U = 1 ∧ ∀ (i : Fin d) (j : Fin n), U i (Fin.castLE hnd j) = X i j := by
  let s : Set (Fin d) := {k | (k : ℕ) < n}
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun k =>
    if hk : (k : ℕ) < n then WithLp.toLp 2 (fun i => X i ⟨k, hk⟩) else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : (a.1 : ℕ) < n := a.2
    have hb : (b.1 : ℕ) < n := b.2
    simp only [Set.domRestrict_apply, v, ha, hb, ↓reduceDIte]
    rw [EuclideanSpace.inner_toLp_toLp]
    have h1 := congr_fun (congr_fun hX ⟨b.1, hb⟩) ⟨a.1, ha⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h1
    have hdot : (fun i => X i ⟨b.1, hb⟩) ⬝ᵥ star (fun i => X i ⟨a.1, ha⟩) =
        ∑ i : Fin d, X i ⟨b.1, hb⟩ * X i ⟨a.1, ha⟩ := by
      simp [dotProduct]
    rw [hdot, h1]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨b.1, hb⟩ : Fin n) ≠ ⟨a.1, ha⟩ := fun h =>
        hab (Subtype.ext (Fin.ext (congr_arg Fin.val h).symm))
      simp [hab, hne]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    simp
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => (b k).ofLp i
  refine ⟨U, ?_, ?_⟩
  · ext k₁ k₂
    have h1 := (orthonormal_iff_ite.mp b.orthonormal) k₁ k₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U, Matrix.of_apply]
    have hdot : ∑ i : Fin d, (b k₁).ofLp i * (b k₂).ofLp i =
        (b k₂).ofLp ⬝ᵥ star (b k₁).ofLp := by
      simp only [dotProduct, Pi.star_apply, star_trivial, mul_comm]
    rw [hdot, h1]
  · intro i j
    have hj : Fin.castLE hnd j ∈ s := j.2
    have hbj := hb (Fin.castLE hnd j) hj
    simp only [U, Matrix.of_apply, hbj, v, Fin.val_castLE, j.2, ↓reduceDIte]

lemma q2_orthonormal_left_orth {d n : ℕ} (hnd : n < d)
    (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ)
    (h1 : X₁ᵀ * X₁ = 1) (h2 : X₂ᵀ * X₂ = 1) :
    ∃ T : Matrix (Fin d) (Fin d) ℝ, Tᵀ * T = 1 ∧ T * X₁ = X₂ := by
  obtain ⟨U₁, hU₁, hU₁_ext⟩ := orthonormal_cols_extend_orth (le_of_lt hnd) X₁ h1
  obtain ⟨U₂, hU₂, hU₂_ext⟩ := orthonormal_cols_extend_orth (le_of_lt hnd) X₂ h2
  let T : Matrix (Fin d) (Fin d) ℝ := U₂ * U₁ᵀ
  refine ⟨T, ?_, ?_⟩
  · calc
      Tᵀ * T = U₁ * (U₂ᵀ * U₂) * U₁ᵀ := by
        simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hU₂, Matrix.mul_one, orthogonal_mul_self_transpose hU₁]
  · ext i j
    have hU₁TX₁ : ∀ k : Fin d, (U₁ᵀ * X₁) k j = if k = Fin.castLE (le_of_lt hnd) j then 1 else 0 := by
      intro k
      have hcol := congr_fun (congr_fun hU₁ k) (Fin.castLE (le_of_lt hnd) j)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hcol ⊢
      convert hcol using 2 with r
      rw [hU₁_ext r j]
    calc
      (T * X₁) i j = (U₂ * (U₁ᵀ * X₁)) i j := by rw [Matrix.mul_assoc]
      _ = ∑ k : Fin d, U₂ i k * (U₁ᵀ * X₁) k j := by rw [Matrix.mul_apply]
      _ = ∑ k : Fin d, U₂ i k * (if k = Fin.castLE (le_of_lt hnd) j then 1 else 0) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hU₁TX₁ k]
      _ = U₂ i (Fin.castLE (le_of_lt hnd) j) := by simp
      _ = X₂ i j := hU₂_ext i j

lemma q2_orthonormal_sign_unique {d n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) (s : Fin d → ℝ)
    (hQ : Qᵀ * Q = 1) (hl : ∀ j, 0 ≤ l j) (hs : ∀ i, 0 ≤ s i)
    (hlpos : ∀ j, 0 < l j) (hlinj : Function.Injective l)
    (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ)
    (hX₁ : IsQ2Sol Q l s X₁) (hO₁ : X₁ᵀ * X₁ = 1)
    (hX₂ : IsQ2Sol Q l s X₂) (hO₂ : X₂ᵀ * X₂ = 1) :
    ∃ ε : Fin d → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ X₂ = diagonal ε * X₁ := by
  classical
  have hQQT : Q * Qᵀ = 1 := orthogonal_mul_self_transpose hQ
  obtain ⟨hY₁TY₁, hblk₁, hmult⟩ := (q2_orthonormal_char Q l s hQ hl hs X₁).mp ⟨hX₁, hO₁⟩
  obtain ⟨hY₂TY₂, hblk₂, _⟩ := (q2_orthonormal_char Q l s hQ hl hs X₂).mp ⟨hX₂, hO₂⟩
  set Y₁ := X₁ * Q
  set Y₂ := X₂ * Q
  have huniq_i : ∀ (j : Fin n) (i₁ i₂ : Fin d), s i₁ = l j → s i₂ = l j → i₁ = i₂ := by
    intro j i₁ i₂ h1 h2
    have hcard_j : Fintype.card {j' : Fin n // l j' = l j} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨j, rfl⟩, fun ⟨j', hj'⟩ => Subtype.ext (hlinj hj')⟩
    have hcard_i : Fintype.card {i : Fin d // s i = l j} = 1 := by
      have hm := hmult (l j) (hlpos j)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_j] at hm
      exact hm
    have : Subsingleton {i : Fin d // s i = l j} := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard_i)
    exact congr_arg Subtype.val (Subsingleton.elim (⟨i₁, h1⟩ : {i : Fin d // s i = l j}) ⟨i₂, h2⟩)
  have hpm : ∀ (Y : Matrix (Fin d) (Fin n) ℝ),
      Yᵀ * Y = 1 → (∀ i j, s i ≠ l j → Y i j = 0) →
      ∀ i j, s i = l j → Y i j = 1 ∨ Y i j = -1 := by
    intro Y hYTY hblk i j hij
    have h1 := congr_fun (congr_fun hYTY j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single i] at h1
    · exact sq_eq_one_iff.mp (by rw [sq]; exact h1)
    · intro i' _ hi'
      have hne : s i' ≠ l j := fun h => hi' (huniq_i j i' i h hij)
      rw [hblk i' j hne, mul_zero]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  let ε : Fin d → ℝ := fun i =>
    if h : ∃ j : Fin n, s i = l j then
      Y₂ i h.choose * Y₁ i h.choose
    else 1
  refine ⟨ε, ?_, ?_⟩
  · intro i
    dsimp only [ε]
    split_ifs with h
    · rcases hpm Y₁ hY₁TY₁ hblk₁ i h.choose h.choose_spec with h1 | h1 <;>
        rcases hpm Y₂ hY₂TY₂ hblk₂ i h.choose h.choose_spec with h2 | h2 <;>
        simp [h1, h2]
    · exact Or.inl rfl
  · have hYeq : Y₂ = diagonal ε * Y₁ := by
      ext i j
      simp only [Matrix.diagonal_mul]
      by_cases hij : s i = l j
      · have hex : ∃ j' : Fin n, s i = l j' := ⟨j, hij⟩
        have hj_eq : hex.choose = j := hlinj (hex.choose_spec.symm.trans hij)
        dsimp only [ε]
        rw [dif_pos hex, hj_eq]
        rcases hpm Y₁ hY₁TY₁ hblk₁ i j hij with h1 | h1 <;> simp [h1]
      · rw [hblk₁ i j hij, hblk₂ i j hij, mul_zero]
    calc
      X₂ = Y₂ * Qᵀ := by simp only [Y₂, Matrix.mul_assoc, hQQT, Matrix.mul_one]
      _ = diagonal ε * Y₁ * Qᵀ := by rw [hYeq]
      _ = diagonal ε * X₁ := by simp only [Y₁, Matrix.mul_assoc, hQQT, Matrix.mul_one]

lemma prove_q2_complete : Question2Complete := by
  intro d n hnd Q l s hQ hl hs
  refine ⟨q2_sol_iff_param Q l s hQ hl hs,
    q2_exists_iff Q l s hQ hl hs,
    fun hex => ⟨q2_recovery_u_only hnd Q l s hQ hl hs hex,
                q2_recovery_left_gl hnd Q l s hQ hl hs hex⟩,
    q2_orthonormal_char Q l s hQ hl hs,
    q2_orthonormal_exists hnd Q l s hQ hl hs,
    q2_orthonormal_recovery_u_only hnd Q l s hQ hl hs,
    fun X₁ X₂ _ hO₁ _ hO₂ => q2_orthonormal_left_orth hnd X₁ X₂ hO₁ hO₂,
    fun hlpos hlinj X₁ X₂ hX₁ hO₁ hX₂ hO₂ =>
      q2_orthonormal_sign_unique Q l s hQ hl hs hlpos hlinj X₁ X₂ hX₁ hO₁ hX₂ hO₂⟩

end Question2

end OMA.P_mo_87099_c3

theorem OMA.solution : type_of% @OMA.S_mo_87099_c3.main :=
  ⟨OMA.P_mo_87099_c3.prove_q1_positive,
   OMA.P_mo_87099_c3.prove_q1_rank_necessary,
   OMA.P_mo_87099_c3.prove_q2_complete⟩
