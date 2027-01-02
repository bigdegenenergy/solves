import OMAStatements.S_mo_408662_c2

open Matrix OMA.S_mo_408662_c2
open scoped Matrix.Norms.L2Operator

private theorem lowerBound {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    BddBelow {r : ℝ | ∃ B : Matrix ι ι ℝ, B.rank ≤ k ∧ r = ‖A - B‖} := by
  exact ⟨0, by rintro _ ⟨B, hB, rfl⟩; exact norm_nonneg _⟩

private theorem nonemptySet {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    {r : ℝ | ∃ B : Matrix ι ι ℝ, B.rank ≤ k ∧ r = ‖A - B‖}.Nonempty := by
  exact ⟨_, 0, by simp, rfl⟩

private theorem sigma_le_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (k : ℕ) (hB : B.rank ≤ k) :
    sigma A k ≤ ‖A - B‖ :=
  csInf_le (lowerBound A k) ⟨B, hB, rfl⟩

private theorem le_sigma {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) (r : ℝ)
    (h : ∀ B : Matrix ι ι ℝ, B.rank ≤ k → r ≤ ‖A - B‖) :
    r ≤ sigma A k :=
  le_csInf (nonemptySet A k) (by rintro _ ⟨B, hB, rfl⟩; exact h B hB)

private theorem identity_norm {ι : Type} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem slice_norm {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : κ → ι) (hf : Function.Injective f) :
    ‖(1 : Matrix ι ι ℝ).submatrix id f‖ ≤ 1 := by
  let I : Matrix ι ι ℝ := 1
  let P := I.submatrix id f
  have hP : Pᴴ = I.submatrix f id := by
    simp [P, I, Matrix.conjTranspose_submatrix]
  have h : Pᴴ * P = (1 : Matrix κ κ ℝ) := by
    rw [hP, ← Matrix.submatrix_mul I I f id f Function.bijective_id]
    simpa [I] using Matrix.submatrix_one (α := ℝ) f hf
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [h] at hn
  have hi := identity_norm (ι := κ)
  change ‖P‖ ≤ 1
  nlinarith [norm_nonneg P]

private theorem block_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    ‖M.submatrix Sum.inl Sum.inr‖ ≤ ‖M‖ := by
  let I : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := 1
  let P : Matrix (ι ⊕ ι) ι ℝ := I.submatrix id Sum.inl
  let Q : Matrix (ι ⊕ ι) ι ℝ := I.submatrix id Sum.inr
  have hp : ‖Pᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact slice_norm Sum.inl Sum.inl_injective
  have hq : ‖Q‖ ≤ 1 := slice_norm Sum.inr Sum.inr_injective
  have hP : Pᴴ = I.submatrix Sum.inl id := by
    simp [P, I, Matrix.conjTranspose_submatrix]
  have h : Pᴴ * M * Q = M.submatrix Sum.inl Sum.inr := by
    rw [hP]
    change I.submatrix Sum.inl id * M.submatrix id id * I.submatrix id Sum.inr = _
    rw [← Matrix.submatrix_mul I M Sum.inl id id Function.bijective_id]
    rw [← Matrix.submatrix_mul (I * M) I Sum.inl id Sum.inr Function.bijective_id]
    simp [I]
  rw [← h]
  calc
    _ ≤ ‖Pᴴ * M‖ * ‖Q‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Pᴴ‖ * ‖M‖) * 1 :=
      mul_le_mul (Matrix.l2_opNorm_mul _ _) hq (norm_nonneg _) (by positivity)
    _ ≤ ‖M‖ := by simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg M)

private theorem lift_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) : ‖fromBlocks D D D D‖ ≤ 2 * ‖D‖ := by
  let I : Matrix ι ι ℝ := 1
  let p : ι ⊕ ι → ι := Sum.elim id id
  let L := I.submatrix p id
  have hL : Lᴴ = I.submatrix id p := by
    simp [L, I, Matrix.conjTranspose_submatrix]
  have he : L * D * Lᴴ = fromBlocks D D D D := by
    rw [hL]
    change I.submatrix p id * D.submatrix id id * I.submatrix id p = _
    rw [← Matrix.submatrix_mul I D p id id Function.bijective_id,
      ← Matrix.submatrix_mul (I * D) I p id p Function.bijective_id]
    simp only [I, Matrix.one_mul, Matrix.mul_one]
    ext (i | i) (j | j) <;> rfl
  have hg : Lᴴ * L = (2 : ℝ) • I := by
    rw [hL]
    ext i j
    simp only [L, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_sum_type,
      p, Sum.elim_inl, Sum.elim_inr, id_eq, Matrix.smul_apply, smul_eq_mul]
    change (I * I) i j + (I * I) i j = 2 * I i j
    simp [I, two_mul]
  have hs : ‖L‖ * ‖L‖ ≤ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hg, norm_smul]
    have hi : ‖I‖ ≤ 1 := identity_norm
    norm_num
    linarith
  rw [← he]
  calc
    _ ≤ ‖L * D‖ * ‖Lᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖L‖ * ‖D‖) * ‖L‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (‖L‖ * ‖L‖) * ‖D‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (norm_nonneg D)

theorem OMA.solution : type_of% @OMA.S_mo_408662_c2.main := by
  intro C T hT hC n hn k hk
  dsimp only
  let A := coarse C T n
  let F := fine C T n
  let E := fromBlocks (mid C T n 0 - A) (0 : Matrix (Fin n) (Fin n) ℝ)
    0 (mid C T n 1 - A)
  change sigma A k ≤ sigma F k ∧ sigma F k ≤ 2 * sigma A k + ‖E‖
  constructor
  · apply le_sigma
    intro B hB
    have hr : (B.submatrix Sum.inl Sum.inr : Matrix (Fin n) (Fin n) ℝ).rank ≤ k :=
      (Matrix.rank_submatrix_le _ _ _).trans hB
    refine (sigma_le_norm A _ k hr).trans ?_
    have hb := block_norm (F - B)
    rw [Matrix.submatrix_sub] at hb
    exact hb
  · suffices h : (sigma F k - ‖E‖) / 2 ≤ sigma A k by linarith only [h]
    apply le_sigma
    intro B hB
    have hr : (fromBlocks B B B B).rank ≤ k := by
      let p : Fin n ⊕ Fin n → Fin n := Sum.elim id id
      have he : fromBlocks B B B B = B.submatrix p p := by
        ext (i | i) (j | j) <;> rfl
      rw [he]
      exact (Matrix.rank_submatrix_le _ _ _).trans hB
    have he : F - fromBlocks B B B B =
        fromBlocks (A - B) (A - B) (A - B) (A - B) + E := by
      ext (i | i) (j | j) <;>
        simp [F, E, A, fine] <;> ring
    have h : sigma F k ≤ 2 * ‖A - B‖ + ‖E‖ := calc
      sigma F k ≤ ‖F - fromBlocks B B B B‖ := sigma_le_norm F _ k hr
      _ ≤ 2 * ‖A - B‖ + ‖E‖ := by
        rw [he]
        calc
          _ ≤ ‖fromBlocks (A - B) (A - B) (A - B) (A - B)‖ + ‖E‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_left (lift_norm (A - B)) _
    linarith only [h]
