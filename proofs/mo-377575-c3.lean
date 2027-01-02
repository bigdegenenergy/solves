import OMAStatements.S_mo_377575_c3
import Mathlib

/-
Proof of OMA.S_mo_377575_c3.main.

Reuse attribution: the lemmas `exists_congr_one`, `sum_dite_sub`, `exists_block_congr_one`,
`part_symm`, and `part_dim2` are adapted from `mo-377575-c2`.

Outline:
1. Choudhury-Horn leading-principal-minor criterion (`part_choudhury_horn`): proved by
   induction on `n` via Schur-complement symmetric `Rᵀ G R = 1` factorization with upper
   triangular `R`, plus closure of upper triangular matrices under multiplication and inversion.
2. Nondegenerate complete invariant flag criterion (`part_flag`): forward direction uses
   spans of prefixes of columns of `Q`; backward direction chooses a basis adapted to the flag
   and reduces to (1).
3. Transpose invariance (`part_transpose`): conjugate by the order-reversing permutation matrix.
4. Symmetric (`part_symm`), skew-symmetric (`part_skew`), and complex-orthogonal (`part_orth`)
   matrix characterizations.
5. Simple-spectrum characterization (`part_simple_spectrum`): Lagrange interpolation polynomials
   show every invariant subspace is a span of a subset of the given eigenvectors.
6. Small dimensions `n = 2` (`part_dim2`) and `n = 3` (`part_dim3`, via the algebraic cross
   product and Lagrange identity over `ℂ`).
7. Topology (`part_dense`, `part_not_open_not_closed`): upper-triangularize `A = W T W⁻¹`,
   perturb `W` to `W + s⁻¹ • 1` avoiding the finitely many roots of the nonzero polynomials
   `det (s • W + 1)` and `det (((s • W + 1)ᵀ * (s • W + 1))_{<k, <k})`, and pass to the limit.
-/

namespace OMA.P_mo_377575_c3

open scoped Matrix
open OMA.S_mo_377575_c3

/-! ### Part 0: Upper triangular algebra and symmetric `Rᵀ G R = 1` factorization -/

lemma mem_span_range_iff_exists_sum {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (f : ι → V) (x : V) :
    x ∈ Submodule.span ℂ (Set.range f) ↔ ∃ c : ι → ℂ, ∑ i : ι, c i • f i = x := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc, Finsupp.sum_fintype c (fun i a => a • f i) (fun i => zero_smul ℂ (f i))]
  · rintro ⟨c, hc⟩
    refine ⟨Finsupp.equivFunOnFinite.symm c, ?_⟩
    rw [Finsupp.sum_fintype _ (fun i a => a • f i) (fun i => zero_smul ℂ (f i))]
    exact hc

lemma isUpperTriangular_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) :
    IsUpperTriangular (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hik : i ≤ k := not_lt.mp hki
    rw [hB k j (lt_of_lt_of_le hji hik), mul_zero]

lemma isUpperTriangular_diagonal {n : ℕ} (d : Fin n → ℂ) :
    IsUpperTriangular (Matrix.diagonal d) := by
  intro i j hji
  exact Matrix.diagonal_apply_ne d (ne_of_gt hji)

lemma det_of_isUpperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUpperTriangular A) : A.det = ∏ i : Fin n, A i i := by
  have hbt : A.BlockTriangular id := fun i j hji => hA i j hji
  exact Matrix.det_of_isUpperTriangular hbt

lemma isUpperTriangular_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit A) (hA : IsUpperTriangular A) : IsUpperTriangular A⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hdiag : ∀ i : Fin n, A i i ≠ 0 := by
    intro i hi
    apply hAdet.ne_zero
    rw [det_of_isUpperTriangular hA]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  suffices h : ∀ (d : ℕ) (i j : Fin n), n - 1 - i.val = d → j < i → A⁻¹ i j = 0 by
    intro i j hji
    exact h (n - 1 - i.val) i j rfl hji
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j hd hji
    have h0 : (A * A⁻¹) i j = 0 := by
      rw [hmul, Matrix.one_apply_ne (ne_of_gt hji)]
    rw [Matrix.mul_apply] at h0
    have hsum : ∑ k : Fin n, A i k * A⁻¹ k j = A i i * A⁻¹ i j := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hA i k hlt, zero_mul]
        · have hklt : n - 1 - k.val < d := by
            have hk1 : k.val < n := k.isLt
            have hi1 : i.val < k.val := hgt
            omega
          rw [ih (n - 1 - k.val) hklt k j rfl (lt_trans hji hgt), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hdiag i)

lemma exists_upperTriangular_congr_one :
    ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℂ),
      G.transpose = G →
      (∀ (k : ℕ) (hk : k ≤ n), (G.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) →
      ∃ R : Matrix (Fin n) (Fin n) ℂ, IsUpperTriangular R ∧ R.transpose * G * R = 1 := by
  intro n
  induction n with
  | zero =>
    intro G _ _
    refine ⟨1, isUpperTriangular_diagonal _, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    intro G hGs hGmin
    let G0 : Matrix (Fin n) (Fin n) ℂ := G.submatrix Fin.castSucc Fin.castSucc
    have hG0s : G0.transpose = G0 := by
      ext i j
      simp only [G0, Matrix.transpose_apply, Matrix.submatrix_apply]
      have := congrFun (congrFun hGs i.castSucc) j.castSucc
      simpa [Matrix.transpose_apply] using this
    have hG0min : ∀ (k : ℕ) (hk : k ≤ n),
        (G0.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
      intro k hk
      have hsub : G0.submatrix (Fin.castLE hk) (Fin.castLE hk) =
          G.submatrix (Fin.castLE (hk.trans (Nat.le_succ n)))
            (Fin.castLE (hk.trans (Nat.le_succ n))) := by
        ext i j
        rfl
      rw [hsub]
      exact hGmin k (hk.trans (Nat.le_succ n))
    obtain ⟨R0, hR0u, hR0eq⟩ := ih G0 hG0s hG0min
    let b : Fin n → ℂ := fun i => G i.castSucc (Fin.last n)
    let u : Fin n → ℂ := -(R0 *ᵥ (R0.transpose *ᵥ b))
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j =>
        Fin.lastCases
          (Fin.lastCases (1 : ℂ) (fun _ => (0 : ℂ)) j)
          (fun i' => Fin.lastCases (u i') (fun j' => R0 i' j') j)
          i
    have hM_cc : ∀ i' j' : Fin n, M i'.castSucc j'.castSucc = R0 i' j' := by
      intro i' j'; simp [M]
    have hM_cl : ∀ i' : Fin n, M i'.castSucc (Fin.last n) = u i' := by
      intro i'; simp [M]
    have hM_lc : ∀ j' : Fin n, M (Fin.last n) j'.castSucc = 0 := by
      intro j'; simp [M]
    have hM_ll : M (Fin.last n) (Fin.last n) = 1 := by
      simp [M]
    have hMu : IsUpperTriangular M := by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hji; exact absurd hji (lt_irrefl _)
        · intro _; exact hM_lc j'
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hji; exact absurd hji (not_lt.mpr (Fin.le_last _))
        · intro hji
          rw [hM_cc]
          exact hR0u i' j' (Fin.castSucc_lt_castSucc_iff.mp hji)
    have hG_lc : ∀ i' : Fin n, G (Fin.last n) i'.castSucc = b i' := by
      intro i'
      have := congrFun (congrFun hGs (Fin.last n)) i'.castSucc
      simpa [b, Matrix.transpose_apply] using this.symm
    set H := M.transpose * G * M with hHdef
    have hHs : H.transpose = H := by
      rw [hHdef, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGs,
        Matrix.mul_assoc]
    have hH_cc : ∀ i' j' : Fin n, H i'.castSucc j'.castSucc = (1 : Matrix (Fin n) (Fin n) ℂ) i' j' := by
      intro i' j'
      have h1 := congrFun (congrFun hR0eq i') j'
      simp only [H, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc,
        hM_cc, hM_lc, zero_mul, mul_zero, add_zero] at h1 ⊢
      simpa [G0, Matrix.submatrix_apply] using h1
    have hH_cl : ∀ i' : Fin n, H i'.castSucc (Fin.last n) = 0 := by
      intro i'
      simp only [H, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc,
        hM_cc, hM_cl, hM_lc, hM_ll, zero_mul, add_zero, mul_one]
      have hstep :
          (∑ x : Fin n, (∑ y : Fin n, R0 y i' * G y.castSucc x.castSucc) * u x) +
            ∑ y : Fin n, R0 y i' * G y.castSucc (Fin.last n)
          = ((R0.transpose * G0) *ᵥ u + R0.transpose *ᵥ b) i' := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Pi.add_apply, G0, Matrix.submatrix_apply, b]
      rw [hstep]
      have hcalc : (R0.transpose * G0) *ᵥ u + R0.transpose *ᵥ b = 0 := by
        simp only [u, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
        rw [← Matrix.mul_assoc (R0.transpose * G0) R0 R0.transpose, hR0eq, Matrix.one_mul,
          neg_add_cancel]
      rw [hcalc, Pi.zero_apply]
    have hH_lc : ∀ j' : Fin n, H (Fin.last n) j'.castSucc = 0 := by
      intro j'
      have := congrFun (congrFun hHs (Fin.last n)) j'.castSucc
      rw [Matrix.transpose_apply] at this
      rw [← this, hH_cl j']
    set s : ℂ := H (Fin.last n) (Fin.last n) with hsdef
    have hHdiag : H = Matrix.diagonal (Fin.snoc (fun _ : Fin n => (1 : ℂ)) s) := by
      ext i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [hsdef]
        · rw [hH_lc j', Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j').symm]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [hH_cl i', Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last i')]
        · rw [hH_cc i' j']
          by_cases hij : i' = j'
          · subst hij; simp
          · have hij' : i'.castSucc ≠ j'.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
            rw [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij']
    have hR0det : R0.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hR0eq
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul,
        Matrix.det_one] at this
      exact zero_ne_one this
    have hMdet : M.det ≠ 0 := by
      rw [det_of_isUpperTriangular hMu, Fin.prod_univ_castSucc, hM_ll, mul_one]
      have : (∏ i' : Fin n, M i'.castSucc i'.castSucc) = R0.det := by
        rw [det_of_isUpperTriangular hR0u]
        exact Finset.prod_congr rfl fun i' _ => hM_cc i' i'
      rw [this]
      exact hR0det
    have hGdet : G.det ≠ 0 := by
      have h := hGmin (n + 1) le_rfl
      have hsub : G.submatrix (Fin.castLE (le_refl (n + 1))) (Fin.castLE (le_refl (n + 1))) = G := by
        ext i j; rfl
      rwa [hsub] at h
    have hsne : s ≠ 0 := by
      have hdetH : H.det = s := by
        rw [hHdiag, Matrix.det_diagonal, Fin.prod_univ_castSucc]
        simp
      rw [← hdetH, hHdef, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hMdet hGdet) hMdet
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
    have ht0 : t ≠ 0 := by
      intro h0; apply hsne; rw [← ht, h0]; ring
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.diagonal (Fin.snoc (fun _ : Fin n => (1 : ℂ)) t⁻¹)
    refine ⟨M * D, isUpperTriangular_mul hMu (isUpperTriangular_diagonal _), ?_⟩
    have hcalc : (M * D).transpose * G * (M * D) = D * H * D := by
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      simp only [hHdef, Matrix.mul_assoc]
      rfl
    rw [hcalc, hHdiag]
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Matrix.one_apply_eq]
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]
        rw [← ht]
        field_simp [ht0]
      · simp
    · rw [if_neg hij, Matrix.one_apply_ne hij]

/-! ### Part 1: Choudhury-Horn leading-principal-minor criterion -/

theorem part_choudhury_horn (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    AdmitsOrthSchur A ↔
      ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧
        IsUpperTriangular (P⁻¹ * A * P) ∧
        ∀ (k : ℕ) (hk : k ≤ n),
          ((P.transpose * P).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
  constructor
  · rintro ⟨Q, U, hQ, hU, hA⟩
    have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
    have hQu : IsUnit Q :=
      (Matrix.isUnit_iff_isUnit_det Q).mpr (Matrix.isUnit_det_of_left_inverse hQ')
    have hQinv : Q⁻¹ = Q.transpose := Matrix.inv_eq_left_inv hQ'
    refine ⟨Q, hQu, ?_, ?_⟩
    · rw [hQinv, hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ', Matrix.one_mul,
        Matrix.mul_assoc, hQ', Matrix.mul_one]
      exact hU
    · intro k hk
      rw [hQ']
      have hsub : ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix (Fin.castLE hk) (Fin.castLE hk)) = 1 := by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : Fin.castLE hk i ≠ Fin.castLE hk j := fun h => hij (Fin.castLE_injective hk h)
          simp [hij, hne]
      rw [hsub, Matrix.det_one]
      exact one_ne_zero
  · rintro ⟨P, hPu, hT, hmin⟩
    have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPu
    have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPd
    have hGs : (P.transpose * P).transpose = P.transpose * P := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    obtain ⟨R, hRu, hReq⟩ := exists_upperTriangular_congr_one n (P.transpose * P) hGs hmin
    have hRdet : R.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hReq
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul,
        Matrix.det_one] at this
      exact zero_ne_one this
    have hRunit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hRdet)
    have hRinv_u : IsUpperTriangular R⁻¹ := isUpperTriangular_inv hRunit hRu
    have hRinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hRdet)
    set Q := P * R with hQdef
    have hQ' : Q.transpose * Q = 1 := by
      rw [hQdef, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose,
        ← Matrix.mul_assoc]
      exact hReq
    have hQ : Q * Q.transpose = 1 := mul_eq_one_comm.1 hQ'
    have hQt_eq : Q.transpose = R⁻¹ * P⁻¹ := by
      have h1 : (R⁻¹ * P⁻¹) * Q = 1 := by
        rw [hQdef, Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹ P R, hPinv, Matrix.one_mul, hRinv]
      have h2 : Q * (R⁻¹ * P⁻¹) = 1 := mul_eq_one_comm.1 h1
      calc Q.transpose = Q.transpose * 1 := (Matrix.mul_one _).symm
        _ = Q.transpose * (Q * (R⁻¹ * P⁻¹)) := by rw [h2]
        _ = (Q.transpose * Q) * (R⁻¹ * P⁻¹) := (Matrix.mul_assoc _ _ _).symm
        _ = R⁻¹ * P⁻¹ := by rw [hQ', Matrix.one_mul]
    set U := Q.transpose * A * Q with hUdef
    have hUeq : U = R⁻¹ * (P⁻¹ * A * P) * R := by
      rw [hUdef, hQt_eq, hQdef]
      simp only [Matrix.mul_assoc]
    have hUu : IsUpperTriangular U := by
      rw [hUeq]
      exact isUpperTriangular_mul (isUpperTriangular_mul hRinv_u hT) hRu
    refine ⟨Q, U, hQ, hUu, ?_⟩
    calc A = (Q * Q.transpose) * A * (Q * Q.transpose) := by
            rw [hQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Q.transpose * A * Q) * Q.transpose := by
            simp only [Matrix.mul_assoc]

/-! ### Part 2: Nondegenerate complete A-invariant flag criterion -/

lemma dotProduct_linComb_left {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (v : ι → Fin n → ℂ) (w : Fin n → ℂ) :
    (∑ i ∈ s, c i • v i) ⬝ᵥ w = ∑ i ∈ s, c i * (v i ⬝ᵥ w) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_dotProduct, smul_dotProduct, smul_eq_mul, ih]

theorem part_flag (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    AdmitsOrthSchur A ↔
      ∃ V : Fin (n + 1) → Submodule ℂ (Fin n → ℂ),
        Monotone V ∧
        (∀ k : Fin (n + 1), Module.finrank ℂ (V k) = k.val) ∧
        (∀ k : Fin (n + 1), ∀ v ∈ V k, A *ᵥ v ∈ V k) ∧
        (∀ k : Fin (n + 1), ∀ v ∈ V k, (∀ w ∈ V k, v ⬝ᵥ w = 0) → v = 0) := by
  classical
  constructor
  · rintro ⟨Q, U, hQ, hU, hA⟩
    have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
    have hAQ : A * Q = Q * U := by
      rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hQ', Matrix.mul_one]
    let q : Fin n → Fin n → ℂ := fun j i => Q i j
    have hq_dot : ∀ j l : Fin n, q j ⬝ᵥ q l = if j = l then 1 else 0 := by
      intro j l
      have := congrFun (congrFun hQ' j) l
      simpa [q, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply] using this
    have hq_li : LinearIndependent ℂ q := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h0 : (∑ l : Fin n, c l • q l) ⬝ᵥ q j = 0 := by rw [hc, zero_dotProduct]
      rw [dotProduct_linComb_left] at h0
      have h1 : (∑ l : Fin n, c l * (q l ⬝ᵥ q j)) = c j := by
        rw [Finset.sum_eq_single j]
        · rw [hq_dot j j, if_pos rfl, mul_one]
        · intro l _ hlj
          rw [hq_dot l j, if_neg hlj, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rwa [h1] at h0
    let V : Fin (n + 1) → Submodule ℂ (Fin n → ℂ) := fun k =>
      Submodule.span ℂ (Set.range fun j : Fin k.val => q (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) j))
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · intro k1 k2 hk
      apply Submodule.span_mono
      rintro x ⟨j, rfl⟩
      refine ⟨Fin.castLE hk j, ?_⟩
      rfl
    · intro k
      have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
      have hli : LinearIndependent ℂ (fun j : Fin k.val => q (Fin.castLE hk j)) :=
        hq_li.comp (Fin.castLE hk) (Fin.castLE_injective hk)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    · intro k v hv
      have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
      induction hv using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨j, rfl⟩
        set jn : Fin n := Fin.castLE hk j
        have hAq : A *ᵥ q jn = ∑ i : Fin n, U i jn • q i := by
          funext r
          have h1 := congrFun (congrFun hAQ r) jn
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, q, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] at h1 ⊢
          rw [h1]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hAq]
        apply Submodule.sum_mem
        intro i _
        by_cases hij : i.val < k.val
        · apply Submodule.smul_mem
          apply Submodule.subset_span
          refine ⟨⟨i.val, hij⟩, ?_⟩
          rfl
        · have hlt : jn < i := by
            rw [Fin.lt_def]
            have : jn.val < k.val := j.isLt
            omega
          rw [hU i jn hlt, zero_smul]
          exact Submodule.zero_mem _
      | zero =>
        rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx
    · intro k v hv horth
      have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
      have hmem : v ∈ Submodule.span ℂ
          (Set.range fun j : Fin k.val => q (Fin.castLE hk j)) := hv
      rw [mem_span_range_iff_exists_sum] at hmem
      obtain ⟨c, rfl⟩ := hmem
      have hc0 : ∀ i : Fin k.val, c i = 0 := by
        intro i
        have hqi : q (Fin.castLE hk i) ∈ V k := Submodule.subset_span ⟨i, rfl⟩
        have h0 := horth (q (Fin.castLE hk i)) hqi
        rw [dotProduct_linComb_left] at h0
        have h1 : (∑ j : Fin k.val, c j * (q (Fin.castLE hk j) ⬝ᵥ q (Fin.castLE hk i))) = c i := by
          rw [Finset.sum_eq_single i]
          · rw [hq_dot, if_pos rfl, mul_one]
          · intro j _ hji
            have hne : Fin.castLE hk j ≠ Fin.castLE hk i :=
              fun h => hji (Fin.castLE_injective hk h)
            rw [hq_dot, if_neg hne, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rwa [h1] at h0
      simp [hc0]
  · rintro ⟨V, hmono, hdim, hinv, hnd⟩
    have hex : ∀ j : Fin n, ∃ x : Fin n → ℂ, x ∈ V j.succ ∧ x ∉ V j.castSucc := by
      intro j
      by_contra hall
      push Not at hall
      have hle : V j.succ ≤ V j.castSucc := fun x hx => hall x hx
      have hge : V j.castSucc ≤ V j.succ := hmono (Fin.castSucc_le_succ j)
      have heq : V j.succ = V j.castSucc := le_antisymm hle hge
      have h1 := hdim j.succ
      have h2 := hdim j.castSucc
      rw [heq] at h1
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
      omega
    choose p hp_in hp_out using hex
    have hspan_li : ∀ (k : ℕ) (hk : k ≤ n),
        Submodule.span ℂ (Set.range fun i : Fin k => p (Fin.castLE hk i)) =
          V ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        LinearIndependent ℂ (fun i : Fin k => p (Fin.castLE hk i)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        constructor
        · rw [Set.range_eq_empty, Submodule.span_empty]
          exact (Submodule.finrank_eq_zero.mp (hdim ⟨0, Nat.lt_succ_of_le hk⟩)).symm
        · rw [Fintype.linearIndependent_iff]
          intro c _ i; exact Fin.elim0 i
      | succ k ih =>
        intro hk
        have hk' : k ≤ n := Nat.le_of_succ_le hk
        obtain ⟨hsp, hli⟩ := ih hk'
        let kf : Fin n := ⟨k, hk⟩
        have hcast : (⟨k, Nat.lt_succ_of_le hk'⟩ : Fin (n + 1)) = kf.castSucc := rfl
        have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = kf.succ := rfl
        have hspan_le : Submodule.span ℂ
            (Set.range fun i : Fin (k + 1) => p (Fin.castLE hk i)) ≤ V kf.succ := by
          rw [Submodule.span_le]
          rintro x ⟨i, rfl⟩
          have hle : (Fin.castLE hk i).succ ≤ kf.succ := by
            rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castLE, kf]; omega
          exact hmono hle (hp_in (Fin.castLE hk i))
        have hli_succ : LinearIndependent ℂ (fun i : Fin (k + 1) => p (Fin.castLE hk i)) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          have hlast_eq : Fin.castLE hk (Fin.last k) = kf := by ext; rfl
          have hclast : c (Fin.last k) = 0 := by
            by_contra hc0
            have hmem1 : ∑ i : Fin k, c i.castSucc • p (Fin.castLE hk i.castSucc) ∈ V kf.castSucc := by
              rw [← hcast, ← hsp]
              apply Submodule.sum_mem
              intro i _
              apply Submodule.smul_mem
              apply Submodule.subset_span
              exact ⟨i, rfl⟩
            have hmem2 : c (Fin.last k) • p kf ∈ V kf.castSucc := by
              have : c (Fin.last k) • p kf =
                  -(∑ i : Fin k, c i.castSucc • p (Fin.castLE hk i.castSucc)) := by
                rw [← hlast_eq]
                exact eq_neg_of_add_eq_zero_right hc
              rw [this]
              exact Submodule.neg_mem _ hmem1
            have hmem3 : p kf ∈ V kf.castSucc := by
              have := Submodule.smul_mem (V kf.castSucc) (c (Fin.last k))⁻¹ hmem2
              rwa [inv_smul_smul₀ hc0] at this
            exact hp_out kf hmem3
          rw [hclast, zero_smul, add_zero] at hc
          have hrest : ∀ i : Fin k, c i.castSucc = 0 := by
            rw [Fintype.linearIndependent_iff] at hli
            exact hli (fun i => c i.castSucc) hc
          intro i
          refine Fin.lastCases hclast hrest i
        refine ⟨?_, hli_succ⟩
        rw [hsucc]
        apply Submodule.eq_of_le_of_finrank_eq hspan_le
        rw [finrank_span_eq_card hli_succ, Fintype.card_fin, hdim kf.succ]
        rfl
    have hli_all : LinearIndependent ℂ p := by
      have h := (hspan_li n le_rfl).2
      simpa using h
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => p j i
    have hPmulVec : ∀ x : Fin n → ℂ, P *ᵥ x = ∑ j : Fin n, x j • p j := by
      intro x
      funext i
      simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hPdet : P.det ≠ 0 := by
      intro h0
      obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      rw [hPmulVec] at hx
      rw [Fintype.linearIndependent_iff] at hli_all
      exact hx0 (funext (hli_all x hx))
    have hPu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hPdet)
    have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet)
    rw [part_choudhury_horn]
    refine ⟨P, hPu, ?_, ?_⟩
    · intro i j hji
      set T := P⁻¹ * A * P with hTdef
      have hAP : A * P = P * T := by
        rw [hTdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinv, Matrix.one_mul]
      have hApj : A *ᵥ p j = ∑ l : Fin n, T l j • p l := by
        funext r
        have h1 := congrFun (congrFun hAP r) j
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, Matrix.of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        rw [h1]
        refine Finset.sum_congr rfl fun l _ => mul_comm _ _
      have hj1 : j.val + 1 ≤ n := j.isLt
      have hmem : A *ᵥ p j ∈ V ⟨j.val + 1, Nat.lt_succ_of_le hj1⟩ :=
        hinv j.succ (p j) (hp_in j)
      rw [← (hspan_li (j.val + 1) hj1).1, mem_span_range_iff_exists_sum] at hmem
      obtain ⟨c, hc⟩ := hmem
      let c' : Fin n → ℂ := fun l => if h : l.val < j.val + 1 then c ⟨l.val, h⟩ else 0
      have hc' : (∑ l : Fin n, c' l • p l) = A *ᵥ p j := by
        rw [← hc]
        have h1 : (∑ l : Fin n, c' l • p l) =
            ∑ l : Fin n, if h : l.val < j.val + 1 then c ⟨l.val, h⟩ • p l else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases h : l.val < j.val + 1
          · dsimp only [c']; rw [dif_pos h, dif_pos h]
          · dsimp only [c']; rw [dif_neg h, dif_neg h, zero_smul]
        rw [h1]
        have h2 : (∑ l : Fin n, if h : l.val < j.val + 1 then c ⟨l.val, h⟩ • p l else 0) =
            ∑ l : {x : Fin n // x.val < j.val + 1}, c ⟨l.1.val, l.2⟩ • p l.1 := by
          rw [← Fintype.sum_subtype_add_sum_subtype (fun x : Fin n => x.val < j.val + 1)]
          have hz : (∑ x : {x : Fin n // ¬ x.val < j.val + 1},
              if h : x.1.val < j.val + 1 then c ⟨x.1.val, h⟩ • p x.1 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro x _; rw [dif_neg x.2]
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [dif_pos x.2]
        rw [h2]
        let e : Fin (j.val + 1) ≃ {x : Fin n // x.val < j.val + 1} :=
          { toFun := fun a => ⟨Fin.castLE hj1 a, a.isLt⟩
            invFun := fun a => ⟨a.1.val, a.2⟩
            left_inv := fun a => by ext; rfl
            right_inv := fun a => by ext; rfl }
        rw [← Equiv.sum_comp e]
        rfl
      have hdiff : ∑ l : Fin n, (T l j - c' l) • p l = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← hApj, hc', sub_self]
      rw [Fintype.linearIndependent_iff] at hli_all
      have hi0 := hli_all (fun l => T l j - c' l) hdiff i
      have hci : c' i = 0 := by
        have hnot : ¬ i.val < j.val + 1 := by
          have : j.val < i.val := hji
          omega
        dsimp only [c']
        exact dif_neg hnot
      rw [hci, sub_zero] at hi0
      exact hi0
    · intro k hk hdet0
      set Gk := (P.transpose * P).submatrix (Fin.castLE hk) (Fin.castLE hk)
      obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      let v : Fin n → ℂ := ∑ j : Fin k, c j • p (Fin.castLE hk j)
      have hv_mem : v ∈ V ⟨k, Nat.lt_succ_of_le hk⟩ := by
        rw [← (hspan_li k hk).1]
        apply Submodule.sum_mem
        intro j _
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact ⟨j, rfl⟩
      have hv_orth : ∀ w ∈ V ⟨k, Nat.lt_succ_of_le hk⟩, v ⬝ᵥ w = 0 := by
        intro w hw
        rw [← (hspan_li k hk).1] at hw
        induction hw using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨i, rfl⟩
          have hi := congrFun hc i
          simp only [Gk, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.mul_apply,
            Matrix.transpose_apply, P, Matrix.of_apply, Pi.zero_apply] at hi
          rw [dotProduct_linComb_left]
          have heq : (∑ j : Fin k, c j * (p (Fin.castLE hk j) ⬝ᵥ p (Fin.castLE hk i))) =
              ∑ j : Fin k, (∑ r : Fin n, p (Fin.castLE hk i) r * p (Fin.castLE hk j) r) * c j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [dotProduct, mul_comm]
            congr 1
            refine Finset.sum_congr rfl fun r _ => mul_comm _ _
          rw [heq, hi]
        | zero => simp
        | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
        | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
      have hv0 : v = 0 := hnd ⟨k, Nat.lt_succ_of_le hk⟩ v hv_mem hv_orth
      have hlik := (hspan_li k hk).2
      rw [Fintype.linearIndependent_iff] at hlik
      exact hc0 (funext (hlik c hv0))

/-! ### Part 3: Transpose invariance -/

lemma admitsOrthSchur_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : AdmitsOrthSchur A) : AdmitsOrthSchur A.transpose := by
  obtain ⟨Q, U, hQ, hU, hA⟩ := h
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if j = i.rev then 1 else 0
  have hJs : J.transpose = J := by
    ext i j
    simp only [J, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j.rev
    · have hj : j = i.rev := by rw [hij, Fin.rev_rev]
      rw [if_pos hij, if_pos hj]
    · have hj : j ≠ i.rev := fun h' => hij (by rw [h', Fin.rev_rev])
      rw [if_neg hij, if_neg hj]
  have hJJ : J * J = 1 := by
    ext i j
    simp only [J, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i.rev]
    · rw [if_pos rfl, one_mul, Fin.rev_rev]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg (Ne.symm hij), if_neg hij]
    · intro k _ hk
      rw [if_neg hk, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hQ' : (Q * J) * (Q * J).transpose = 1 := by
    rw [Matrix.transpose_mul, hJs, Matrix.mul_assoc, ← Matrix.mul_assoc J J, hJJ, Matrix.one_mul,
      hQ]
  have hUt : IsUpperTriangular (J * U.transpose * J) := by
    intro i j hji
    have hent : (J * U.transpose * J) i j = U j.rev i.rev := by
      simp only [J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single j.rev]
      · rw [Finset.sum_eq_single i.rev]
        · simp
        · intro k _ hk; rw [if_neg hk, zero_mul]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro l _ hl
        have : j ≠ l.rev := fun h' => hl (by rw [h', Fin.rev_rev])
        rw [if_neg this, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hent]
    exact hU j.rev i.rev (Fin.rev_lt_rev.mpr hji)
  refine ⟨Q * J, J * U.transpose * J, hQ', hUt, ?_⟩
  have hAt : A.transpose = Q * U.transpose * Q.transpose := by
    rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hAt, Matrix.transpose_mul, hJs]
  calc Q * U.transpose * Q.transpose
      = Q * (J * J) * U.transpose * (J * J) * Q.transpose := by
          rw [hJJ, Matrix.mul_one, Matrix.mul_one]
    _ = (Q * J) * (J * U.transpose * J) * (J * Q.transpose) := by
          simp only [Matrix.mul_assoc]

theorem part_transpose (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    AdmitsOrthSchur A ↔ AdmitsOrthSchur A.transpose :=
  ⟨admitsOrthSchur_transpose, fun h => by simpa using admitsOrthSchur_transpose h⟩

/-! ### Part 4: Symmetric, skew-symmetric, and complex-orthogonal matrices -/

-- Adapted from mo-377575-c2
lemma exists_congr_one {m : Type*} [Fintype m] [DecidableEq m] (H : Matrix m m ℂ)
    (hs : H.transpose = H) (hd : H.det ≠ 0) : ∃ R : Matrix m m ℂ, R.transpose * H * R = 1 := by
  classical
  set B : LinearMap.BilinForm ℂ (m → ℂ) := Matrix.toBilin' H with hBdef
  have hBapp : ∀ x y, B x y = ∑ i, ∑ j, x i * H i j * y j := fun x y => Matrix.toBilin'_apply H x y
  have hHs : ∀ i j, H j i = H i j := by
    intro i j
    have := congrFun (congrFun hs i) j
    simpa [Matrix.transpose_apply] using this
  have hB : B.IsSymm := by
    rw [LinearMap.BilinForm.isSymm_def]
    intro x y
    rw [hBapp, hBapp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hHs i j]; ring
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)
  have hcard : Module.finrank ℂ (m → ℂ) = Fintype.card m := Module.finrank_fintype_fun_eq_card ℂ
  let e : Fin (Module.finrank ℂ (m → ℂ)) ≃ m := (finCongr hcard).trans (Fintype.equivFin m).symm
  let w := v.reindex e
  have hw : ∀ i j, i ≠ j → B (w i) (w j) = 0 := by
    intro i j hij
    simp only [w, Module.Basis.reindex_apply]
    exact hv (fun h => hij (e.symm.injective h))
  have hnz : ∀ j, B (w j) (w j) ≠ 0 := by
    intro j h0
    have hall : ∀ k, B (w j) (w k) = (0 : (m → ℂ) →ₗ[ℂ] ℂ) (w k) := by
      intro k
      by_cases hk : j = k
      · subst hk; simpa using h0
      · simpa using hw j k hk
    have hzero : B (w j) = 0 := w.ext hall
    have hvec : (w j) ᵥ* H = 0 := by
      funext k
      have := congrArg (fun f => f (Pi.single k 1)) hzero
      simp only [LinearMap.zero_apply] at this
      rw [hBapp] at this
      simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using this
    have hmul : H *ᵥ (w j) = 0 := by
      have h1 : H.transpose *ᵥ (w j) = (w j) ᵥ* H := Matrix.mulVec_transpose H (w j)
      rw [hs] at h1
      rw [h1, hvec]
    exact hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w j, w.ne_zero j, hmul⟩)
  choose s hs2 using fun j => IsAlgClosed.exists_pow_nat_eq (B (w j) (w j)) two_pos
  have hs0 : ∀ j, s j ≠ 0 := by
    intro j h; have := hs2 j; rw [h] at this; simp at this; exact hnz j this.symm
  let R : Matrix m m ℂ := Matrix.of fun i j => w j i * (s j)⁻¹
  refine ⟨R, ?_⟩
  have key : ∀ i j, (R.transpose * H * R) i j = (s i)⁻¹ * (s j)⁻¹ * B (w i) (w j) := by
    intro i j
    rw [hBapp]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  ext i j
  rw [key]
  by_cases hij : i = j
  · subst hij
    rw [← hs2 i, Matrix.one_apply_eq]
    field_simp [hs0 i]
  · rw [hw i j hij, Matrix.one_apply_ne hij]; ring

-- Adapted from mo-377575-c2
lemma sum_dite_sub {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (g : {k // p k} → ℂ) :
    (∑ k, if h : p k then g ⟨k, h⟩ else 0) = ∑ x : {k // p k}, g x := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have h2 : (∑ x : {k // ¬ p k}, (if h : p x.1 then g ⟨x.1, h⟩ else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [dif_neg x.2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dif_pos x.2]

-- Adapted from mo-377575-c2
lemma exists_block_congr_one {n : ℕ} (d : Fin n → ℂ) (G : Matrix (Fin n) (Fin n) ℂ)
    (hs : G.transpose = G) (hdet : G.det ≠ 0) (hblk : ∀ i j, d i ≠ d j → G i j = 0) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, R.transpose * G * R = 1 ∧ ∀ i j, d i ≠ d j → R i j = 0 := by
  classical
  have hblock : ∀ c : ℂ, ∃ Rc : Matrix {i // d i = c} {i // d i = c} ℂ,
      Rc.transpose * (G.submatrix Subtype.val Subtype.val) * Rc = 1 := by
    intro c
    apply exists_congr_one
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
      have := congrFun (congrFun hs i.1) j.1
      rw [Matrix.transpose_apply] at this
      exact this
    · intro h0
      obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      let y : Fin n → ℂ := fun k => if h : d k = c then x ⟨k, h⟩ else 0
      have hy : G *ᵥ y = 0 := by
        funext k
        simp only [Matrix.mulVec, dotProduct, y, Pi.zero_apply]
        have e1 : (∑ l, G k l * (if h : d l = c then x ⟨l, h⟩ else 0))
            = ∑ l, (if h : d l = c then G k l * x ⟨l, h⟩ else 0) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> simp
        rw [e1, sum_dite_sub (fun l => d l = c) (fun l => G k l.1 * x l)]
        by_cases hk : d k = c
        · have := congrFun hx ⟨k, hk⟩
          simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this
        · apply Finset.sum_eq_zero
          intro l _
          rw [hblk k l.1 (by rw [l.2]; exact hk), zero_mul]
      have hy0 : y ≠ 0 := by
        intro h
        apply hx0
        funext l
        have := congrFun h l.1
        simp only [y, dif_pos l.2, Pi.zero_apply] at this
        simpa using this
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy0, hy⟩)
  choose Rb hRb using hblock
  let R : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => if h : d i = d j then Rb (d j) ⟨i, h⟩ ⟨j, rfl⟩ else 0
  have hcol : ∀ (c : ℂ) (i : Fin n) (hi : d i = c) (k : Fin n),
      R k i = if h : d k = c then Rb c ⟨k, h⟩ ⟨i, hi⟩ else 0 := by
    intro c i hi k
    subst hi
    rfl
  refine ⟨R, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hij : d i = d j
    · obtain ⟨c, hi, hj⟩ : ∃ c, d i = c ∧ d j = c := ⟨d j, hij, rfl⟩
      have inner : ∀ l, (∑ k, R k i * G k l)
          = ∑ x : {k // d k = c}, Rb c x ⟨i, hi⟩ * G x.1 l := by
        intro l
        rw [← sum_dite_sub (fun k => d k = c) (fun x => Rb c x ⟨i, hi⟩ * G x.1 l)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hcol c i hi k]
        split_ifs <;> simp
      have outer : (∑ l, (∑ k, R k i * G k l) * R l j)
          = ∑ y : {k // d k = c}, (∑ x : {k // d k = c}, Rb c x ⟨i, hi⟩ * G x.1 y.1) *
              Rb c y ⟨j, hj⟩ := by
        rw [← sum_dite_sub (fun l => d l = c)
          (fun y => (∑ x : {k // d k = c}, Rb c x ⟨i, hi⟩ * G x.1 y.1) * Rb c y ⟨j, hj⟩)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [inner l, hcol c j hj l]
        split_ifs <;> simp
      rw [outer]
      have := congrFun (congrFun (hRb c) ⟨i, hi⟩) ⟨j, hj⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply] at this
      rw [this]
      by_cases hij' : i = j
      · subst hij'; simp
      · rw [Matrix.one_apply_ne hij', Matrix.one_apply_ne]
        intro h; exact hij' (congrArg Subtype.val h)
    · have hne : i ≠ j := fun h => hij (h ▸ rfl)
      rw [Matrix.one_apply_ne hne]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : d l = d j
      · rw [Finset.sum_eq_zero, zero_mul]
        intro k _
        by_cases hk : d k = d i
        · rw [hblk k l (by rw [hk, hl]; exact hij), mul_zero]
        · simp [R, hk]
      · simp [R, hl]
  · intro i j hij
    simp [R, hij]

-- Adapted from mo-377575-c2
theorem part_symm (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hsym : A.transpose = A) :
    AdmitsOrthSchur A ↔ Diagonalizable A := by
  constructor
  · intro h
    obtain ⟨Q, U, hQ, hU, hA⟩ := h
    have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
    have hUeq : Q.transpose * A * Q = U := by
      rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ', Matrix.one_mul, Matrix.mul_assoc, hQ',
        Matrix.mul_one]
    have hUs : U.transpose = U := by
      rw [← hUeq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
        Matrix.mul_assoc]
    have hdiag : U = Matrix.diagonal (fun i => U i i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij]
        rcases lt_or_gt_of_ne hij with h | h
        · have := congrFun (congrFun hUs j) i
          rw [Matrix.transpose_apply] at this
          rw [this]; exact hU j i h
        · exact hU i j h
    refine ⟨Q, ?_, fun i => U i i, ?_⟩
    · exact (Matrix.isUnit_iff_isUnit_det Q).mpr (Matrix.isUnit_det_of_left_inverse hQ')
    · rw [Matrix.inv_eq_left_inv hQ', ← hdiag]; exact hA
  · intro h
    obtain ⟨P, hP, d, hA⟩ := h
    have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPd
    have hAP : A * P = P * Matrix.diagonal d := by
      rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hPinv, Matrix.mul_one]
    set G := P.transpose * P with hG
    have hGs : G.transpose = G := by
      rw [hG, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hGdet : G.det ≠ 0 := by
      rw [hG, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero hPd.ne_zero hPd.ne_zero
    have hGD : G * Matrix.diagonal d = Matrix.diagonal d * G := by
      have e1 : P.transpose * A * P = G * Matrix.diagonal d := by
        rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc]
      have e2 : (P.transpose * A * P).transpose = P.transpose * A * P := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
          Matrix.mul_assoc]
      rw [e1, Matrix.transpose_mul, Matrix.diagonal_transpose, hGs] at e2
      exact e2.symm
    have hblk : ∀ i j, d i ≠ d j → G i j = 0 := by
      intro i j hij
      have := congrFun (congrFun hGD i) j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
      have h2 : (d j - d i) * G i j = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (sub_eq_zero.mp h).symm hij
      · exact h
    obtain ⟨R, hR, hRblk⟩ := exists_block_congr_one d G hGs hGdet hblk
    have hRD : R * Matrix.diagonal d = Matrix.diagonal d * R := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : d i = d j
      · rw [hij]; ring
      · rw [hRblk i j hij]; ring
    set Q := P * R with hQdef
    have hQ' : Q.transpose * Q = 1 := by
      rw [hQdef, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose, ← hG,
        ← Matrix.mul_assoc]
      exact hR
    have hQ : Q * Q.transpose = 1 := mul_eq_one_comm.1 hQ'
    have hAQ : A * Q = Q * Matrix.diagonal d := by
      rw [hQdef, ← Matrix.mul_assoc, hAP, Matrix.mul_assoc, ← hRD, ← Matrix.mul_assoc]
    refine ⟨Q, Matrix.diagonal d, hQ, isUpperTriangular_diagonal d, ?_⟩
    calc A = A * (Q * Q.transpose) := by rw [hQ, Matrix.mul_one]
        _ = Q * Matrix.diagonal d * Q.transpose := by rw [← Matrix.mul_assoc, hAQ]

theorem part_skew (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hskew : A.transpose = -A) :
    AdmitsOrthSchur A ↔ A = 0 := by
  constructor
  · rintro ⟨Q, U, hQ, hU, hA⟩
    have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
    have hUeq : Q.transpose * A * Q = U := by
      rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ', Matrix.one_mul, Matrix.mul_assoc, hQ',
        Matrix.mul_one]
    have hUskew : U.transpose = -U := by
      rw [← hUeq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hskew,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have hU0 : U = 0 := by
      ext i j
      rw [Matrix.zero_apply]
      rcases lt_trichotomy j i with hlt | heq | hgt
      · exact hU i j hlt
      · subst heq
        have := congrFun (congrFun hUskew j) j
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
        have h2 : (2 : ℂ) * U j j = 0 := by linear_combination this
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      · have := congrFun (congrFun hUskew j) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
        rw [hU j i hgt] at this
        simpa using this
    rw [hA, hU0, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    refine ⟨1, 0, by simp, fun _ _ _ => rfl, by simp⟩

lemma diagonalizable_of_sq_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hsq : A ^ 2 = 1) :
    Diagonalizable A := by
  classical
  have hAA : A * A = 1 := by simpa [sq] using hsq
  let E1 : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (Matrix.toLin' (A - 1))
  let Em1 : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (Matrix.toLin' (A + 1))
  have hE1 : ∀ v : Fin n → ℂ, v ∈ E1 ↔ A *ᵥ v = v := by
    intro v
    simp only [E1, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
  have hEm1 : ∀ v : Fin n → ℂ, v ∈ Em1 ↔ A *ᵥ v = -v := by
    intro v
    simp only [Em1, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
      add_eq_zero_iff_eq_neg]
  have hcompl : IsCompl E1 Em1 := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_bot, hE1, hEm1]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : (2 : ℂ) • v = 0 := by
          ext i
          have := congrFun (h1.symm.trans h2) i
          simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
          linear_combination this
        exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
      · rintro rfl; simp
    · rw [codisjoint_iff]
      ext v
      simp only [Submodule.mem_top, iff_true, Submodule.mem_sup]
      refine ⟨(2 : ℂ)⁻¹ • (v + A *ᵥ v), ?_, (2 : ℂ)⁻¹ • (v - A *ᵥ v), ?_, ?_⟩
      · rw [hE1, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAA,
          Matrix.one_mulVec, add_comm]
      · rw [hEm1, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAA,
          Matrix.one_mulVec, ← smul_neg, neg_sub]
      · ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
  let b1 := Module.finBasis ℂ E1
  let bm1 := Module.finBasis ℂ Em1
  let bsum : Module.Basis (Fin (Module.finrank ℂ E1) ⊕ Fin (Module.finrank ℂ Em1)) ℂ (Fin n → ℂ) :=
    (b1.prod bm1).map (Submodule.prodEquivOfIsCompl E1 Em1 hcompl)
  have hcard : Fintype.card (Fin (Module.finrank ℂ E1) ⊕ Fin (Module.finrank ℂ Em1)) = n := by
    have h1 := Module.finrank_eq_card_basis bsum
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin (Module.finrank ℂ E1) ⊕ Fin (Module.finrank ℂ Em1) ≃ Fin n :=
    (Fintype.equivFin _).trans (finCongr hcard)
  let b := bsum.reindex e
  let d : Fin n → ℂ := fun j => Sum.elim (fun _ => (1 : ℂ)) (fun _ => (-1 : ℂ)) (e.symm j)
  have hAb : ∀ j : Fin n, A *ᵥ b j = d j • b j := by
    intro j
    simp only [b, Module.Basis.reindex_apply, d]
    rcases hx : e.symm j with i | i
    · simp only [Sum.elim_inl, one_smul]
      have hmem : bsum (Sum.inl i) ∈ E1 := by
        have heq : bsum (Sum.inl i) = (b1 i : Fin n → ℂ) := by
          simp only [bsum, Module.Basis.map_apply, Module.Basis.prod_apply]
          change (b1 i : Fin n → ℂ) + 0 = (b1 i : Fin n → ℂ)
          exact add_zero _
        rw [heq]
        exact (b1 i).2
      exact (hE1 _).mp hmem
    · simp only [Sum.elim_inr, neg_smul, one_smul]
      have hmem : bsum (Sum.inr i) ∈ Em1 := by
        have heq : bsum (Sum.inr i) = (bm1 i : Fin n → ℂ) := by
          simp only [bsum, Module.Basis.map_apply, Module.Basis.prod_apply]
          change (0 : Fin n → ℂ) + (bm1 i : Fin n → ℂ) = (bm1 i : Fin n → ℂ)
          exact zero_add _
        rw [heq]
        exact (bm1 i).2
      exact (hEm1 _).mp hmem
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => b j i
  have hPmulVec : ∀ x : Fin n → ℂ, P *ᵥ x = ∑ j : Fin n, x j • b j := by
    intro x; funext i
    simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hPdet : P.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rw [hPmulVec] at hx
    have hli := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    exact hx0 (funext (hli x hx))
  have hPu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hPdet)
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet)
  refine ⟨P, hPu, d, ?_⟩
  have hAP : A * P = P * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hj := congrFun (hAb j) i
    simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Pi.smul_apply, smul_eq_mul] at hj ⊢
    rw [hj, mul_comm]
  calc A = A * (P * P⁻¹) := by rw [hPinv, Matrix.mul_one]
    _ = P * Matrix.diagonal d * P⁻¹ := by rw [← Matrix.mul_assoc, hAP]

theorem part_orth (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (horth : A * A.transpose = 1) :
    AdmitsOrthSchur A ↔ A ^ 2 = 1 := by
  have hA' : A.transpose * A = 1 := mul_eq_one_comm.1 horth
  constructor
  · rintro ⟨Q, U, hQ, hU, hA⟩
    have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
    have hUeq : Q.transpose * A * Q = U := by
      rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ', Matrix.one_mul, Matrix.mul_assoc, hQ',
        Matrix.mul_one]
    have hUorth : U * U.transpose = 1 := by
      rw [← hUeq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Q.transpose * A * Q * (Q.transpose * (A.transpose * Q))
          = Q.transpose * A * (Q * Q.transpose) * A.transpose * Q := by simp only [Matrix.mul_assoc]
        _ = Q.transpose * (A * A.transpose) * Q := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [horth, Matrix.mul_one, hQ']
    have hUorth' : U.transpose * U = 1 := mul_eq_one_comm.1 hUorth
    have hUunit : IsUnit U :=
      (Matrix.isUnit_iff_isUnit_det U).mpr (Matrix.isUnit_det_of_left_inverse hUorth')
    have hUt_u : IsUpperTriangular U.transpose := by
      rw [← Matrix.inv_eq_left_inv hUorth']
      exact isUpperTriangular_inv hUunit hU
    have hUsym : U.transpose = U := by
      ext i j
      rw [Matrix.transpose_apply]
      rcases lt_trichotomy i j with hlt | heq | hgt
      · have h1 : U i j = 0 := by
          have := hUt_u j i hlt
          simpa [Matrix.transpose_apply] using this
        rw [h1, hU j i hlt]
      · subst heq; rfl
      · have h1 : U j i = 0 := by
          have := hUt_u i j hgt
          simpa [Matrix.transpose_apply] using this
        rw [h1, hU i j hgt]
    have hU2 : U * U = 1 := by
      calc U * U = U.transpose * U := by rw [hUsym]
        _ = 1 := hUorth'
    rw [sq, hA]
    calc Q * U * Q.transpose * (Q * U * Q.transpose)
        = Q * U * (Q.transpose * Q) * U * Q.transpose := by simp only [Matrix.mul_assoc]
      _ = Q * (U * U) * Q.transpose := by rw [hQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU2, Matrix.mul_one, hQ]
  · intro hsq
    have hAA : A * A = 1 := by simpa [sq] using hsq
    have hsym : A.transpose = A := by
      calc A.transpose = A.transpose * (A * A) := by rw [hAA, Matrix.mul_one]
        _ = (A.transpose * A) * A := by rw [Matrix.mul_assoc]
        _ = A := by rw [hA', Matrix.one_mul]
    exact (part_symm n A hsym).mpr (diagonalizable_of_sq_eq_one A hsq)

/-! ### Part 5: Simple-spectrum (distinct eigenvalues) characterization -/

lemma eigenvectors_linIndep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (v : Fin n → Fin n → ℂ) (hμ : Function.Injective μ)
    (hv : ∀ i, v i ≠ 0 ∧ A *ᵥ v i = μ i • v i) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  induction hcard : s.card generalizing s c with
  | zero =>
    intro i hi
    rw [Finset.card_eq_zero.mp hcard] at hi
    exact absurd hi (Finset.notMem_empty i)
  | succ m ih =>
    intro i hi
    rcases eq_or_ne m 0 with rfl | hm0
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.mem_singleton] at hi; subst hi
      rw [Finset.sum_singleton] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hv i).1
    · have hne : (s.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hi, hcard]
        omega
      obtain ⟨j, hj⟩ := hne
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hjs : j ∈ s := Finset.mem_of_mem_erase hj
      have hA_sum : A *ᵥ (∑ k ∈ s, c k • v k) = ∑ k ∈ s, (c k * μ k) • v k := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mulVec_smul, (hv k).2, smul_smul]
      have hcomb : ∑ k ∈ s.erase j, (c k * (μ k - μ j)) • v k = 0 := by
        have h1 : A *ᵥ (∑ k ∈ s, c k • v k) - μ j • (∑ k ∈ s, c k • v k) = 0 := by
          rw [hc, Matrix.mulVec_zero, smul_zero, sub_self]
        rw [hA_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
        have h2 : ∑ k ∈ s, ((c k * μ k) • v k - μ j • c k • v k) =
            ∑ k ∈ s, (c k * (μ k - μ j)) • v k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul, ← sub_smul]; congr 1; ring
        rw [h2, ← Finset.add_sum_erase s _ hjs] at h1
        simpa using h1
      have hcard' : (s.erase j).card = m := by
        rw [Finset.card_erase_of_mem hjs, hcard]; simp
      have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
      have hci := ih (s.erase j) (fun k => c k * (μ k - μ j)) hcomb hcard' i hi'
      have hμne : μ i - μ j ≠ 0 := sub_ne_zero.mpr (fun h => hji.symm (hμ h))
      exact (mul_eq_zero.mp hci).resolve_right hμne

lemma aeval_mulVec_invariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (W : Submodule ℂ (Fin n → ℂ)) (hW : ∀ w ∈ W, A *ᵥ w ∈ W) (p : Polynomial ℂ) :
    ∀ w ∈ W, (Polynomial.aeval A p) *ᵥ w ∈ W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro w hw
    rw [map_add, Matrix.add_mulVec]
    exact Submodule.add_mem _ (hp w hw) (hq w hw)
  | monomial k a =>
    intro w hw
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      Matrix.one_mul, Matrix.smul_mulVec]
    apply Submodule.smul_mem
    induction k with
    | zero => simpa using hw
    | succ k ihk =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hW _ ihk

lemma aeval_mulVec_eigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (v : Fin n → ℂ) (hv : A *ᵥ v = μ • v) (p : Polynomial ℂ) :
    (Polynomial.aeval A p) *ᵥ v = (p.eval μ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, hp, hq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, Matrix.one_mul, Matrix.smul_mulVec]
    have hpow : ∀ m : ℕ, (A ^ m) *ᵥ v = (μ ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
          pow_succ']
    rw [hpow k, smul_smul]

theorem part_simple_spectrum (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (v : Fin n → Fin n → ℂ) (hμ : Function.Injective μ)
    (hv : ∀ i, v i ≠ 0 ∧ A *ᵥ v i = μ i • v i) :
    AdmitsOrthSchur A ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k ≤ n),
        (Matrix.of fun (i j : Fin k) =>
          v (σ (Fin.castLE hk i)) ⬝ᵥ v (σ (Fin.castLE hk j))).det ≠ 0 := by
  classical
  have hli : LinearIndependent ℂ v := eigenvectors_linIndep A μ v hμ hv
  constructor
  · intro hA
    rw [part_flag] at hA
    obtain ⟨V, hmono, hdim, hinv, hnd⟩ := hA
    have hspan_top : Submodule.span ℂ (Set.range v) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
    let S : Fin (n + 1) → Finset (Fin n) := fun k => Finset.univ.filter (fun i => v i ∈ V k)
    have hV_eq : ∀ k : Fin (n + 1),
        V k = Submodule.span ℂ (Set.range fun i : {x : Fin n // x ∈ S k} => v i.1) := by
      intro k
      apply le_antisymm
      · intro w hw
        have hw_top : w ∈ Submodule.span ℂ (Set.range v) := hspan_top.symm ▸ Submodule.mem_top
        rw [mem_span_range_iff_exists_sum] at hw_top
        obtain ⟨c, rfl⟩ := hw_top
        have hci : ∀ i : Fin n, c i ≠ 0 → v i ∈ V k := by
          intro i hci0
          let p : Polynomial ℂ :=
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))
          have hmem : (Polynomial.aeval A p) *ᵥ (∑ j : Fin n, c j • v j) ∈ V k :=
            aeval_mulVec_invariant A (V k) (hinv k) p _ hw
          have heval : (Polynomial.aeval A p) *ᵥ (∑ j : Fin n, c j • v j) =
              (c i * p.eval (μ i)) • v i := by
            rw [Matrix.mulVec_sum, Finset.sum_eq_single i]
            · rw [Matrix.mulVec_smul, aeval_mulVec_eigenvector A (μ i) (v i) (hv i).2 p,
                smul_smul]
            · intro j _ hji
              rw [Matrix.mulVec_smul, aeval_mulVec_eigenvector A (μ j) (v j) (hv j).2 p]
              have hp0 : p.eval (μ j) = 0 := by
                simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C]
                exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (sub_self _)
              rw [hp0, zero_smul, smul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [heval] at hmem
          have hpi : p.eval (μ i) ≠ 0 := by
            simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
            rw [Finset.prod_ne_zero_iff]
            intro j hj
            exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj).symm (hμ h))
          have hmul0 : c i * p.eval (μ i) ≠ 0 := mul_ne_zero hci0 hpi
          have := Submodule.smul_mem (V k) (c i * p.eval (μ i))⁻¹ hmem
          rwa [inv_smul_smul₀ hmul0] at this
        apply Submodule.sum_mem
        intro i _
        by_cases h0 : c i = 0
        · rw [h0, zero_smul]; exact Submodule.zero_mem _
        · apply Submodule.smul_mem
          apply Submodule.subset_span
          exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci i h0⟩⟩, rfl⟩
      · rw [Submodule.span_le]
        rintro x ⟨⟨i, hi⟩, rfl⟩
        exact (Finset.mem_filter.mp hi).2
    have hScard : ∀ k : Fin (n + 1), (S k).card = k.val := by
      intro k
      have hlik : LinearIndependent ℂ (fun i : {x : Fin n // x ∈ S k} => v i.1) :=
        hli.comp Subtype.val Subtype.val_injective
      have h1 := hdim k
      rw [hV_eq k, finrank_span_eq_card hlik, Fintype.card_coe] at h1
      exact h1
    have hSmono : ∀ {k1 k2 : Fin (n + 1)}, k1 ≤ k2 → S k1 ⊆ S k2 := by
      intro k1 k2 hk i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmono hk (Finset.mem_filter.mp hi).2⟩
    have hex : ∀ j : Fin n, ∃ x : Fin n, x ∈ S j.succ ∧ x ∉ S j.castSucc := by
      intro j
      have hsub : S j.castSucc ⊆ S j.succ := hSmono (Fin.castSucc_le_succ j)
      have hpos : 0 < (S j.succ \ S j.castSucc).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hScard j.succ, hScard j.castSucc]
        simp
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    choose f hf_in hf_out using hex
    have hfinj : Function.Injective f := by
      intro j1 j2 heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : j1.succ ≤ j2.castSucc := by
          rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; exact hlt
        have h1 : f j1 ∈ S j2.castSucc := hSmono hle (hf_in j1)
        rw [heq] at h1
        exact hf_out j2 h1
      · have hle : j2.succ ≤ j1.castSucc := by
          rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; exact hgt
        have h1 : f j2 ∈ S j1.castSucc := hSmono hle (hf_in j2)
        rw [← heq] at h1
        exact hf_out j1 h1
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hσ_eq : ∀ j : Fin n, σ j = f j := fun _ => rfl
    have hS_img : ∀ (k : ℕ) (hk : k ≤ n),
        S ⟨k, Nat.lt_succ_of_le hk⟩ = Finset.univ.image (fun i : Fin k => σ (Fin.castLE hk i)) := by
      intro k hk
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rw [hσ_eq]
        have hle : (Fin.castLE hk i).succ ≤ ⟨k, Nat.lt_succ_of_le hk⟩ := by
          rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castLE]; exact i.isLt
        exact hSmono hle (hf_in (Fin.castLE hk i))
      · have hinj : Function.Injective (fun i : Fin k => σ (Fin.castLE hk i)) :=
          σ.injective.comp (Fin.castLE_injective hk)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hScard]
    refine ⟨σ, ?_⟩
    intro k hk hdet0
    set G := Matrix.of fun (i j : Fin k) => v (σ (Fin.castLE hk i)) ⬝ᵥ v (σ (Fin.castLE hk j))
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let w : Fin n → ℂ := ∑ j : Fin k, c j • v (σ (Fin.castLE hk j))
    have hw_mem : w ∈ V ⟨k, Nat.lt_succ_of_le hk⟩ := by
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      have hmem : σ (Fin.castLE hk j) ∈ S ⟨k, Nat.lt_succ_of_le hk⟩ := by
        rw [hS_img k hk]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      exact (Finset.mem_filter.mp hmem).2
    have hw_orth : ∀ u ∈ V ⟨k, Nat.lt_succ_of_le hk⟩, w ⬝ᵥ u = 0 := by
      intro u hu
      rw [hV_eq] at hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨⟨r, hr⟩, rfl⟩
        rw [hS_img k hk] at hr
        rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
        have hi := congrFun hc i
        change (∑ j : Fin k, G i j * c j) = 0 at hi
        simp only [G, Matrix.of_apply] at hi
        rw [dotProduct_linComb_left]
        have heq : (∑ j : Fin k, c j * (v (σ (Fin.castLE hk j)) ⬝ᵥ v (σ (Fin.castLE hk i)))) =
            ∑ j : Fin k, (v (σ (Fin.castLE hk i)) ⬝ᵥ v (σ (Fin.castLE hk j))) * c j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm, dotProduct_comm]
        rw [heq, hi]
      | zero => simp
      | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
      | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
    have hw0 : w = 0 := hnd ⟨k, Nat.lt_succ_of_le hk⟩ w hw_mem hw_orth
    have hlik : LinearIndependent ℂ (fun j : Fin k => v (σ (Fin.castLE hk j))) :=
      hli.comp (fun j => σ (Fin.castLE hk j)) (σ.injective.comp (Fin.castLE_injective hk))
    rw [Fintype.linearIndependent_iff] at hlik
    exact hc0 (funext (hlik c hw0))
  · rintro ⟨σ, hσ⟩
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => v (σ j) i
    have hPmulVec : ∀ x : Fin n → ℂ, P *ᵥ x = ∑ j : Fin n, x j • v (σ j) := by
      intro x; funext i
      simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hliσ : LinearIndependent ℂ (fun j => v (σ j)) := hli.comp σ σ.injective
    have hPdet : P.det ≠ 0 := by
      intro h0
      obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      rw [hPmulVec] at hx
      rw [Fintype.linearIndependent_iff] at hliσ
      exact hx0 (funext (hliσ x hx))
    have hPu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hPdet)
    have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hPdet)
    rw [part_choudhury_horn]
    refine ⟨P, hPu, ?_, ?_⟩
    · have hAP : A * P = P * Matrix.diagonal (fun j => μ (σ j)) := by
        ext i j
        rw [Matrix.mul_diagonal]
        have hj := congrFun (hv (σ j)).2 i
        simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.mulVec,
          dotProduct, Pi.smul_apply, smul_eq_mul] at hj ⊢
        rw [hj, mul_comm]
      have heq : P⁻¹ * A * P = Matrix.diagonal (fun j => μ (σ j)) := by
        rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hPinv, Matrix.one_mul]
      rw [heq]
      exact isUpperTriangular_diagonal _
    · intro k hk
      have hsub : (P.transpose * P).submatrix (Fin.castLE hk) (Fin.castLE hk) =
          Matrix.of fun (i j : Fin k) => v (σ (Fin.castLE hk i)) ⬝ᵥ v (σ (Fin.castLE hk j)) := by
        ext i j
        simp [P, Matrix.mul_apply, dotProduct]
      rw [hsub]
      exact hσ k hk

/-! ### Part 6: Small-dimension characterizations (`n = 2` and `n = 3`) -/

-- Adapted from mo-377575-c2
theorem part_dim2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    AdmitsOrthSchur A ↔ ∃ v : Fin 2 → ℂ, v ⬝ᵥ v ≠ 0 ∧ ∃ μ : ℂ, A *ᵥ v = μ • v := by
  constructor
  · rintro ⟨Q, U, hQ, hU, hA⟩
    have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
    have hAQ : A * Q = Q * U := by
      rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hQ', Matrix.mul_one]
    refine ⟨fun k => Q k 0, ?_, U 0 0, ?_⟩
    · have h0 := congrFun (congrFun hQ' 0) 0
      have h1 : (fun k => Q k 0) ⬝ᵥ (fun k => Q k 0) = 1 := by
        simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h0
      rw [h1]; exact one_ne_zero
    · funext k
      have h0 := congrFun (congrFun hAQ k) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      rw [h0, hU 1 0 (by decide)]
      ring
  · rintro ⟨v, hvv, μ, hv⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (v ⬝ᵥ v) two_pos
    have hs0 : s ≠ 0 := by
      intro h0; apply hvv; rw [← hs, h0]; ring
    have hsq : v 0 * v 0 + v 1 * v 1 = s ^ 2 := by
      rw [hs]; simp [dotProduct, Fin.sum_univ_two]
    have hv0 := congrFun hv 0
    have hv1 := congrFun hv 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv0 hv1
    obtain ⟨u0, hu0⟩ : ∃ x : ℂ, x = v 0 / s := ⟨_, rfl⟩
    obtain ⟨u1, hu1⟩ : ∃ x : ℂ, x = v 1 / s := ⟨_, rfl⟩
    have huu : u0 * u0 + u1 * u1 = 1 := by
      rw [hu0, hu1]; field_simp; linear_combination hsq
    have he0 : A 0 0 * u0 + A 0 1 * u1 = μ * u0 := by
      rw [hu0, hu1]; field_simp; linear_combination hv0
    have he1 : A 1 0 * u0 + A 1 1 * u1 = μ * u1 := by
      rw [hu0, hu1]; field_simp; linear_combination hv1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![u0, -u1; u1, u0]
    have hQ : Q * Q.transpose = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination huu | ring1
    refine ⟨Q, Q.transpose * A * Q, hQ, ?_, ?_⟩
    · intro i j hji
      fin_cases i <;> fin_cases j
      · exact absurd hji (lt_irrefl _)
      · exact absurd hji (by decide)
      · simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination (-u1) * he0 + u0 * he1
      · exact absurd hji (lt_irrefl _)
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_assoc, hQ,
        Matrix.mul_one]

theorem part_dim3 (A : Matrix (Fin 3) (Fin 3) ℂ) :
    AdmitsOrthSchur A ↔
      ∃ v w : Fin 3 → ℂ, v ⬝ᵥ v ≠ 0 ∧ w ⬝ᵥ w ≠ 0 ∧ v ⬝ᵥ w = 0 ∧
        (∃ μ₁ : ℂ, A *ᵥ v = μ₁ • v) ∧ (∃ μ₂ : ℂ, A.transpose *ᵥ w = μ₂ • w) := by
  constructor
  · rintro ⟨Q, U, hQ, hU, hA⟩
    have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
    have hAQ : A * Q = Q * U := by
      rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hQ', Matrix.mul_one]
    have hAtQ : A.transpose * Q = Q * U.transpose := by
      have hAt : A.transpose = Q * U.transpose * Q.transpose := by
        rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      rw [hAt, Matrix.mul_assoc, Matrix.mul_assoc, hQ', Matrix.mul_one]
    refine ⟨fun k => Q k 0, fun k => Q k 2, ?_, ?_, ?_, ⟨U 0 0, ?_⟩, ⟨U 2 2, ?_⟩⟩
    · have h0 := congrFun (congrFun hQ' 0) 0
      have h1 : (fun k => Q k 0) ⬝ᵥ (fun k => Q k 0) = 1 := by
        simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h0
      rw [h1]; exact one_ne_zero
    · have h0 := congrFun (congrFun hQ' 2) 2
      have h1 : (fun k => Q k 2) ⬝ᵥ (fun k => Q k 2) = 1 := by
        simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h0
      rw [h1]; exact one_ne_zero
    · have h0 := congrFun (congrFun hQ' 0) 2
      simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h0
    · funext k
      have h0 := congrFun (congrFun hAQ k) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three] at h0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      rw [h0, hU 1 0 (by decide), hU 2 0 (by decide)]
      ring
    · funext k
      have h0 := congrFun (congrFun hAtQ k) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Pi.smul_apply, smul_eq_mul]
      rw [h0, hU 2 0 (by decide), hU 2 1 (by decide)]
      ring
  · rintro ⟨v, w, hvv, hww, hvw, ⟨μ₁, hv⟩, ⟨μ₂, hw⟩⟩
    obtain ⟨sv, hsv⟩ := IsAlgClosed.exists_pow_nat_eq (v ⬝ᵥ v) two_pos
    obtain ⟨sw, hsw⟩ := IsAlgClosed.exists_pow_nat_eq (w ⬝ᵥ w) two_pos
    have hsv0 : sv ≠ 0 := by intro h; apply hvv; rw [← hsv, h]; ring
    have hsw0 : sw ≠ 0 := by intro h; apply hww; rw [← hsw, h]; ring
    let q0 : Fin 3 → ℂ := sv⁻¹ • v
    let q2 : Fin 3 → ℂ := sw⁻¹ • w
    let q1 : Fin 3 → ℂ :=
      ![q2 1 * q0 2 - q2 2 * q0 1, q2 2 * q0 0 - q2 0 * q0 2, q2 0 * q0 1 - q2 1 * q0 0]
    have hq00 : q0 ⬝ᵥ q0 = 1 := by
      simp only [q0, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hsv]
      field_simp [hsv0]
    have hq22 : q2 ⬝ᵥ q2 = 1 := by
      simp only [q2, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hsw]
      field_simp [hsw0]
    have hq02 : q0 ⬝ᵥ q2 = 0 := by
      simp only [q0, q2, smul_dotProduct, dotProduct_smul, smul_eq_mul, hvw, mul_zero]
    have hq10 : q1 ⬝ᵥ q0 = 0 := by
      simp only [q1, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hq12 : q1 ⬝ᵥ q2 = 0 := by
      simp only [q1, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hq11 : q1 ⬝ᵥ q1 = 1 := by
      have h00 : q0 0 * q0 0 + q0 1 * q0 1 + q0 2 * q0 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using hq00
      have h22 : q2 0 * q2 0 + q2 1 * q2 1 + q2 2 * q2 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using hq22
      have h02 : q0 0 * q2 0 + q0 1 * q2 1 + q0 2 * q2 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hq02
      simp only [q1, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (q2 0 ^ 2 + q2 1 ^ 2 + q2 2 ^ 2) * h00 + h22 -
        (q0 0 * q2 0 + q0 1 * q2 1 + q0 2 * q2 2) * h02
    have hAq0 : A *ᵥ q0 = μ₁ • q0 := by
      change A *ᵥ (sv⁻¹ • v) = μ₁ • (sv⁻¹ • v)
      rw [Matrix.mulVec_smul, hv, smul_comm]
    have hAtq2 : A.transpose *ᵥ q2 = μ₂ • q2 := by
      change A.transpose *ᵥ (sw⁻¹ • w) = μ₂ • (sw⁻¹ • w)
      rw [Matrix.mulVec_smul, hw, smul_comm]
    let Q : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j => ![q0, q1, q2] j i
    have hQ' : Q.transpose * Q = 1 := by
      ext i j
      have hent : (Q.transpose * Q) i j = ![q0, q1, q2] i ⬝ᵥ ![q0, q1, q2] j := by
        simp [Q, Matrix.mul_apply, dotProduct]
      rw [hent]
      fin_cases i <;> fin_cases j <;> simp only [Matrix.one_apply]
      · exact hq00
      · change q0 ⬝ᵥ q1 = 0; rw [dotProduct_comm]; exact hq10
      · exact hq02
      · exact hq10
      · exact hq11
      · exact hq12
      · change q2 ⬝ᵥ q0 = 0; rw [dotProduct_comm]; exact hq02
      · change q2 ⬝ᵥ q1 = 0; rw [dotProduct_comm]; exact hq12
      · exact hq22
    have hQ : Q * Q.transpose = 1 := mul_eq_one_comm.1 hQ'
    refine ⟨Q, Q.transpose * A * Q, hQ, ?_, ?_⟩
    · intro i j hji
      have hent : (Q.transpose * A * Q) i j = ![q0, q1, q2] i ⬝ᵥ (A *ᵥ ![q0, q1, q2] j) := by
        simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec,
          dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [hent]
      fin_cases i <;> fin_cases j
      · exact absurd hji (lt_irrefl _)
      · exact absurd hji (by decide)
      · exact absurd hji (by decide)
      · change q1 ⬝ᵥ (A *ᵥ q0) = 0
        rw [hAq0, dotProduct_smul, hq10, smul_zero]
      · exact absurd hji (lt_irrefl _)
      · exact absurd hji (by decide)
      · change q2 ⬝ᵥ (A *ᵥ q0) = 0
        rw [hAq0, dotProduct_smul, dotProduct_comm, hq02, smul_zero]
      · change q2 ⬝ᵥ (A *ᵥ q1) = 0
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAtq2, smul_dotProduct,
          dotProduct_comm, hq12, smul_zero]
      · exact absurd hji (lt_irrefl _)
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_assoc, hQ,
        Matrix.mul_one]

/-! ### Part 7: Topology (density for all `n`, neither open nor closed for `n ≥ 2`) -/

lemma exists_similar_upperTriangular :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      ∃ W T : Matrix (Fin n) (Fin n) ℂ, IsUnit W ∧ IsUpperTriangular T ∧ A = W * T * W⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro A
    refine ⟨1, A, isUnit_one, fun i => Fin.elim0 i, ?_⟩
    ext i; exact Fin.elim0 i
  | succ n ih =>
    intro A
    classical
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    have hAv : A *ᵥ v = μ • v := by
      simpa [Module.End.mem_eigenspace_iff] using hv_mem
    let L : Submodule ℂ (Fin (n + 1) → ℂ) := Submodule.span ℂ {v}
    obtain ⟨K, hLK⟩ := Submodule.exists_isCompl L
    have hLdim : Module.finrank ℂ L = 1 := finrank_span_singleton hv0
    have hKdim : Module.finrank ℂ K = n := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hLK
      rw [hLdim, Module.finrank_fin_fun] at hsum
      omega
    let bK := (Module.finBasis ℂ K).reindex (finCongr hKdim)
    let vL : L := ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩
    have hvL_li : LinearIndependent ℂ (fun _ : Fin 1 => vL) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hc
      have hc' : c 0 • v = 0 := congrArg Subtype.val hc
      exact (smul_eq_zero.mp hc').resolve_right hv0
    have hvL_sp : ⊤ ≤ Submodule.span ℂ (Set.range (fun _ : Fin 1 => vL)) := by
      intro x _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
      rw [mem_span_range_iff_exists_sum]
      refine ⟨fun _ => c, ?_⟩
      ext i
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, vL]
      exact congrFun hc i
    let bL : Module.Basis (Fin 1) ℂ L := Module.Basis.mk hvL_li hvL_sp
    let bsum : Module.Basis (Fin 1 ⊕ Fin n) ℂ (Fin (n + 1) → ℂ) :=
      (bL.prod bK).map (Submodule.prodEquivOfIsCompl L K hLK)
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl 0) Sum.inr
        left_inv := fun x => by cases x with | inl a => fin_cases a; rfl | inr b => rfl
        right_inv := fun x => by refine Fin.cases rfl (fun _ => rfl) x }
    let b := bsum.reindex e
    have hb0 : b 0 = v := by
      have he0 : e.symm 0 = Sum.inl 0 := rfl
      simp only [b, Module.Basis.reindex_apply, he0, bsum, Module.Basis.map_apply,
        Module.Basis.prod_apply]
      change (bL 0 : Fin (n + 1) → ℂ) + 0 = v
      rw [add_zero, Module.Basis.mk_apply]
    let P1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => b j i
    have hP1mulVec : ∀ x : Fin (n + 1) → ℂ, P1 *ᵥ x = ∑ j : Fin (n + 1), x j • b j := by
      intro x; funext i
      simp only [P1, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hP1det : P1.det ≠ 0 := by
      intro h0
      obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      rw [hP1mulVec] at hx
      have hli := b.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      exact hx0 (funext (hli x hx))
    have hP1u : IsUnit P1 := (Matrix.isUnit_iff_isUnit_det P1).mpr (isUnit_iff_ne_zero.mpr hP1det)
    have hP1inv : P1⁻¹ * P1 = 1 := Matrix.nonsing_inv_mul P1 (isUnit_iff_ne_zero.mpr hP1det)
    have hP1inv' : P1 * P1⁻¹ = 1 := Matrix.mul_nonsing_inv P1 (isUnit_iff_ne_zero.mpr hP1det)
    set M := P1⁻¹ * A * P1 with hMdef
    have hMcol0 : ∀ i : Fin n, M i.succ 0 = 0 := by
      have hAP1 : A * P1 = P1 * M := by
        rw [hMdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP1inv', Matrix.one_mul]
      have hcol : P1 *ᵥ (fun k => M k 0) = μ • b 0 := by
        funext r
        have h1 := congrFun (congrFun hAP1 r) 0
        have h2 := congrFun hAv r
        rw [← hb0] at h2
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P1, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        rw [← h1, h2]
      rw [hP1mulVec] at hcol
      have hdiff : ∑ j : Fin (n + 1), (M j 0 - if j = 0 then μ else 0) • b j = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, hcol]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp
        · intro j _ hj; simp [hj]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hli := b.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      intro i
      have hi := hli (fun j => M j 0 - if j = 0 then μ else 0) hdiff i.succ
      simpa using hi
    let B : Matrix (Fin n) (Fin n) ℂ := M.submatrix Fin.succ Fin.succ
    obtain ⟨W2, T2, hW2u, hT2u, hB⟩ := ih B
    have hW2d : IsUnit W2.det := (Matrix.isUnit_iff_isUnit_det W2).mp hW2u
    have hW2inv : W2⁻¹ * W2 = 1 := Matrix.nonsing_inv_mul W2 hW2d
    let P2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => W2 i' j') j) i
    let P2i : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => W2⁻¹ i' j') j) i
    have hP2mul : P2i * P2 = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [P2, P2i, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [P2, P2i, Matrix.mul_apply, Fin.sum_univ_succ,
          Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
      · simp [P2, P2i, Matrix.mul_apply, Fin.sum_univ_succ,
          Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      · have h1 := congrFun (congrFun hW2inv i') j'
        simpa [P2, P2i, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h1
    have hP2mul' : P2 * P2i = 1 := mul_eq_one_comm.1 hP2mul
    have hP2u : IsUnit P2 :=
      (Matrix.isUnit_iff_isUnit_det P2).mpr (Matrix.isUnit_det_of_left_inverse hP2mul)
    set W := P1 * P2 with hWdef
    have hWu : IsUnit W := hP1u.mul hP2u
    have hWmul : (P2i * P1⁻¹) * W = 1 := by
      rw [hWdef, Matrix.mul_assoc, ← Matrix.mul_assoc P1⁻¹ P1 P2, hP1inv, Matrix.one_mul, hP2mul]
    have hWinv : W⁻¹ = P2i * P1⁻¹ := Matrix.inv_eq_left_inv hWmul
    set T := P2i * M * P2 with hTdef
    have hTu : IsUpperTriangular T := by
      intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j hji
        exact absurd hji (Fin.not_lt_zero j)
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          simp only [T, Matrix.mul_apply, Fin.sum_univ_succ, P2i, P2, Matrix.of_apply,
            Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add, mul_one,
            Finset.sum_const_zero, add_zero]
          apply Finset.sum_eq_zero
          intro k _
          rw [hMcol0 k, mul_zero]
        · intro hji
          have hent : T i'.succ j'.succ = (W2⁻¹ * B * W2) i' j' := by
            simp only [T, Matrix.mul_apply, Fin.sum_univ_succ, P2i, P2, B, Matrix.of_apply,
              Matrix.submatrix_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero,
              zero_add]
          have hT2eq : W2⁻¹ * B * W2 = T2 := by
            rw [hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW2inv, Matrix.one_mul,
              Matrix.mul_assoc, hW2inv, Matrix.mul_one]
          rw [hent, hT2eq]
          exact hT2u i' j' (Fin.succ_lt_succ_iff.mp hji)
    refine ⟨W, T, hWu, hTu, ?_⟩
    rw [hWdef, hTdef, hWinv, hMdef]
    calc A = (P1 * P1⁻¹) * A * (P1 * P1⁻¹) := by rw [hP1inv', Matrix.one_mul, Matrix.mul_one]
      _ = P1 * (P2 * P2i) * (P1⁻¹ * A * P1) * (P2 * P2i) * P1⁻¹ := by
            rw [hP2mul', Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P1 * P2 * (P2i * (P1⁻¹ * A * P1) * P2) * (P2i * P1⁻¹) := by
            simp only [Matrix.mul_assoc]

lemma continuousAt_matrix_inv {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.det ≠ 0) :
    ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹) W := by
  have hdet : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.det) := by
    simp only [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
    refine continuous_finsetProd _ fun i _ => ?_
    exact (continuous_apply i).comp (continuous_apply (σ i))
  have hadj : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.adjugate) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
    refine continuous_finsetProd _ fun k _ => ?_
    by_cases hkj : σ k = j
    · simp [Matrix.updateRow_apply, hkj]; exact continuous_const
    · simp only [Matrix.updateRow_apply, if_neg hkj]
      exact (continuous_apply k).comp (continuous_apply (σ k))
  have hinv_eq : (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹) =
      fun M => (M.det)⁻¹ • M.adjugate := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact ((hdet.continuousAt).inv₀ hW).smul hadj.continuousAt

theorem part_dense (n : ℕ) :
    Dense {A : Matrix (Fin n) (Fin n) ℂ | AdmitsOrthSchur A} := by
  intro A
  obtain ⟨W, T, hWu, hTu, hA⟩ := exists_similar_upperTriangular n A
  have hWdet : W.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det W).mp hWu).ne_zero
  let Mpoly : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    (Polynomial.X : Polynomial ℂ) • W.map Polynomial.C +
      (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ))
  have hMeval : ∀ s : ℂ, Mpoly.map (Polynomial.evalRingHom s) = s • W + 1 := by
    intro s
    ext i j
    simp only [Mpoly, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Matrix.one_apply]
    split_ifs <;> simp <;> ring
  let qdet : Polynomial ℂ := Mpoly.det
  have hqdet0 : qdet ≠ 0 := by
    intro h0
    have h1 : Polynomial.eval 0 qdet = 1 := by
      change (Polynomial.evalRingHom 0) Mpoly.det = 1
      rw [RingHom.map_det]
      have hmap : (Polynomial.evalRingHom 0).mapMatrix Mpoly = (1 : Matrix (Fin n) (Fin n) ℂ) := by
        simpa using hMeval 0
      rw [hmap, Matrix.det_one]
    rw [h0, Polynomial.eval_zero] at h1
    exact zero_ne_one h1
  let qmin : Fin (n + 1) → Polynomial ℂ := fun k =>
    ((Mpoly.transpose * Mpoly).submatrix
      (Fin.castLE (Nat.lt_succ_iff.mp k.isLt))
      (Fin.castLE (Nat.lt_succ_iff.mp k.isLt))).det
  have hqmin0 : ∀ k : Fin (n + 1), qmin k ≠ 0 := by
    intro k h0
    have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    have h1 : Polynomial.eval 0 (qmin k) = 1 := by
      change (Polynomial.evalRingHom 0)
        (((Mpoly.transpose * Mpoly).submatrix (Fin.castLE hk) (Fin.castLE hk)).det) = 1
      rw [RingHom.map_det]
      have hsub : (Polynomial.evalRingHom 0).mapMatrix
          ((Mpoly.transpose * Mpoly).submatrix (Fin.castLE hk) (Fin.castLE hk)) = 1 := by
        ext i j
        have hM0 : ∀ a b, (Polynomial.evalRingHom 0) (Mpoly a b) =
            (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
          intro a b
          have := congrFun (congrFun (hMeval 0) a) b
          simpa using this
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul, hM0]
        rw [Finset.sum_eq_single (Fin.castLE hk i)]
        · by_cases hij : i = j
          · subst hij; simp
          · have hne : Fin.castLE hk i ≠ Fin.castLE hk j :=
              fun h => hij (Fin.castLE_injective hk h)
            simp [hij, hne]
        · intro r _ hr
          rw [Matrix.one_apply_ne hr, zero_mul]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsub, Matrix.det_one]
    rw [h0, Polynomial.eval_zero] at h1
    exact zero_ne_one h1
  let F : Polynomial ℂ := qdet * ∏ k : Fin (n + 1), qmin k
  have hF0 : F ≠ 0 :=
    mul_ne_zero hqdet0 (Finset.prod_ne_zero_iff.mpr fun k _ => hqmin0 k)
  have hfin : {m : ℕ | F.eval ((m + 1 : ℕ) : ℂ) = 0}.Finite := by
    have hroots : {z : ℂ | F.eval z = 0}.Finite := by
      have : {z : ℂ | F.eval z = 0} = (F.roots.toFinset : Set ℂ) := by
        ext z; simp [Polynomial.mem_roots hF0, Polynomial.IsRoot.def]
      rw [this]; exact Finset.finite_toSet _
    exact hroots.preimage (fun a _ b _ h => by
      have h' : (a + 1 : ℕ) = (b + 1 : ℕ) := Nat.cast_injective h
      omega)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  let seq : ℕ → Matrix (Fin n) (Fin n) ℂ := fun m =>
    let P := W + (((m + N + 2 : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ)
    P * T * P⁻¹
  have hseq_mem : ∀ m : ℕ, seq m ∈ {B : Matrix (Fin n) (Fin n) ℂ | AdmitsOrthSchur B} := by
    intro m
    set s : ℂ := ((m + N + 2 : ℕ) : ℂ) with hsdef
    have hs0 : s ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hFne : F.eval s ≠ 0 := by
      intro h0
      have h0' : F.eval (((m + N + 1) + 1 : ℕ) : ℂ) = 0 := h0
      have hle : m + N + 1 ≤ N := hN h0'
      omega
    have hqdet_ne : qdet.eval s ≠ 0 := fun h => hFne (by simp [F, h])
    have hqmin_ne : ∀ k : Fin (n + 1), (qmin k).eval s ≠ 0 := by
      intro k h
      apply hFne
      simp only [F, Polynomial.eval_mul, Polynomial.eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ k) h, mul_zero]
    set P : Matrix (Fin n) (Fin n) ℂ := W + s⁻¹ • 1 with hPdef
    have hPeq : P = s⁻¹ • (s • W + 1) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    have hMdet_s : (s • W + 1).det = qdet.eval s := by
      change (s • W + 1).det = (Polynomial.evalRingHom s) Mpoly.det
      rw [RingHom.map_det]
      have hmap : (Polynomial.evalRingHom s).mapMatrix Mpoly = s • W + 1 := hMeval s
      rw [hmap]
    have hPdet : P.det ≠ 0 := by
      rw [hPeq, Matrix.det_smul, Fintype.card_fin, hMdet_s]
      exact mul_ne_zero (pow_ne_zero n (inv_ne_zero hs0)) hqdet_ne
    have hPu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hPdet)
    have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hPdet)
    change AdmitsOrthSchur (P * T * P⁻¹)
    rw [part_choudhury_horn]
    refine ⟨P, hPu, ?_, ?_⟩
    · have : P⁻¹ * (P * T * P⁻¹) * P = T := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinv, Matrix.one_mul, Matrix.mul_assoc,
          hPinv, Matrix.mul_one]
      rw [this]; exact hTu
    · intro k hk
      have hsub : (P.transpose * P).submatrix (Fin.castLE hk) (Fin.castLE hk) =
          (s⁻¹ * s⁻¹) • (((s • W + 1).transpose * (s • W + 1)).submatrix
            (Fin.castLE hk) (Fin.castLE hk)) := by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.smul_apply, hPeq, Matrix.transpose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hsub, Matrix.det_smul, Fintype.card_fin]
      have hmin_s : (((s • W + 1).transpose * (s • W + 1)).submatrix
          (Fin.castLE hk) (Fin.castLE hk)).det =
          (qmin ⟨k, Nat.lt_succ_of_le hk⟩).eval s := by
        change _ = (Polynomial.evalRingHom s)
          (((Mpoly.transpose * Mpoly).submatrix (Fin.castLE hk) (Fin.castLE hk)).det)
        rw [RingHom.map_det]
        congr 1
        ext i j
        have hMs : ∀ a b, (Polynomial.evalRingHom s) (Mpoly a b) = (s • W + 1) a b := by
          intro a b
          have := congrFun (congrFun (hMeval s) a) b
          simpa using this
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul, hMs]
      rw [hmin_s]
      exact mul_ne_zero (pow_ne_zero k (mul_ne_zero (inv_ne_zero hs0) (inv_ne_zero hs0)))
        (hqmin_ne ⟨k, Nat.lt_succ_of_le hk⟩)
  have htend_inv : Filter.Tendsto (fun m : ℕ => (((m + N + 2 : ℕ) : ℂ)⁻¹))
      Filter.atTop (nhds (0 : ℂ)) := by
    have hreal : Filter.Tendsto (fun m : ℕ => (((m + N + 2 : ℕ) : ℝ)⁻¹))
        Filter.atTop (nhds (0 : ℝ)) := by
      have h1 : Filter.Tendsto (fun m : ℕ => ((m : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun m : ℕ => m + N + 2) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b, fun m hm => by omega⟩
      exact h1.comp h2
    have hcast := (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hfun : (Complex.ofReal ∘ fun m : ℕ => (((m + N + 2 : ℕ) : ℝ)⁻¹)) =
        fun m : ℕ => (((m + N + 2 : ℕ) : ℂ)⁻¹) := by
      funext m; simp
    rw [hfun] at hcast
    simpa using hcast
  have htend_P : Filter.Tendsto
      (fun m : ℕ => W + (((m + N + 2 : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ))
      Filter.atTop (nhds W) := by
    have := (tendsto_const_nhds (x := W)).add (htend_inv.smul (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℂ))))
    simpa using this
  have htend_Pinv : Filter.Tendsto
      (fun m : ℕ => (W + (((m + N + 2 : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)
      Filter.atTop (nhds W⁻¹) :=
    (continuousAt_matrix_inv hWdet).tendsto.comp htend_P
  have hcont_mul : Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ =>
      p.1 * p.2) := Continuous.matrix_mul continuous_fst continuous_snd
  have htend_seq : Filter.Tendsto seq Filter.atTop (nhds A) := by
    have h1 := hcont_mul.continuousAt.tendsto.comp
      (htend_P.prodMk_nhds (tendsto_const_nhds (x := T)))
    have h2 := hcont_mul.continuousAt.tendsto.comp (h1.prodMk_nhds htend_Pinv)
    rw [hA]
    exact h2
  exact mem_closure_of_tendsto htend_seq (Filter.Eventually.of_forall hseq_mem)

theorem part_not_open_not_closed (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsOpen {A : Matrix (Fin n) (Fin n) ℂ | AdmitsOrthSchur A} ∧
    ¬ IsClosed {A : Matrix (Fin n) (Fin n) ℂ | AdmitsOrthSchur A} := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let S : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => if i = i0 ∧ j = i1 then 1 else if i = i1 ∧ j = i0 then -1 else 0
  have hSskew : S.transpose = -S := by
    ext i j
    simp only [S, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases h1 : j = i0 ∧ i = i1
    · rcases h1 with ⟨rfl, rfl⟩
      simp [h01, h01.symm]
    · by_cases h2 : j = i1 ∧ i = i0
      · rcases h2 with ⟨rfl, rfl⟩
        simp [h01, h01.symm]
      · have h1' : ¬ (i = i0 ∧ j = i1) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
        have h2' : ¬ (i = i1 ∧ j = i0) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        simp [h1, h2, h1', h2']
  have hSne : S ≠ 0 := by
    intro h
    have := congrFun (congrFun h i0) i1
    simp [S] at this
  have hSnot : ¬ AdmitsOrthSchur S := by
    rw [part_skew n S hSskew]
    exact hSne
  constructor
  · intro hopen
    have h0mem : (0 : Matrix (Fin n) (Fin n) ℂ) ∈ {A | AdmitsOrthSchur A} :=
      ⟨1, 0, by simp, fun _ _ _ => rfl, by simp⟩
    have htend : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℂ)⁻¹) • S)
        Filter.atTop (nhds (0 : Matrix (Fin n) (Fin n) ℂ)) := by
      have hreal : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ)⁻¹))
          Filter.atTop (nhds (0 : ℝ)) := by
        have h1 : Filter.Tendsto (fun m : ℕ => ((m : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h2 : Filter.Tendsto (fun m : ℕ => m + 1) Filter.atTop Filter.atTop := by
          refine Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b, fun m hm => by omega⟩
        exact h1.comp h2
      have hcast := (Complex.continuous_ofReal.tendsto 0).comp hreal
      have hfun : (Complex.ofReal ∘ fun m : ℕ => (((m + 1 : ℕ) : ℝ)⁻¹)) =
          fun m : ℕ => (((m + 1 : ℕ) : ℂ)⁻¹) := by
        funext m; simp
      rw [hfun] at hcast
      have hsmul := hcast.smul (tendsto_const_nhds (x := S))
      simpa using hsmul
    have hev := (hopen.mem_nhds h0mem)
    obtain ⟨m, hm⟩ := (htend.eventually hev).exists
    have hcm : (((m + 1 : ℕ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hskew_m : ((((m + 1 : ℕ) : ℂ)⁻¹) • S).transpose = -((((m + 1 : ℕ) : ℂ)⁻¹) • S) := by
      rw [Matrix.transpose_smul, hSskew, smul_neg]
    have hne_m : (((m + 1 : ℕ) : ℂ)⁻¹) • S ≠ 0 := smul_ne_zero hcm hSne
    exact hne_m ((part_skew n _ hskew_m).mp hm)
  · intro hclosed
    have hcl : closure {A : Matrix (Fin n) (Fin n) ℂ | AdmitsOrthSchur A} = Set.univ :=
      (part_dense n).closure_eq
    rw [hclosed.closure_eq] at hcl
    have : S ∈ {A : Matrix (Fin n) (Fin n) ℂ | AdmitsOrthSchur A} := by
      rw [hcl]; trivial
    exact hSnot this

end OMA.P_mo_377575_c3

open OMA.P_mo_377575_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_377575_c3.main :=
  ⟨part_choudhury_horn, part_flag, part_transpose, part_symm, part_skew, part_orth,
    part_simple_spectrum, part_dim2, part_dim3, part_dense, part_not_open_not_closed⟩
