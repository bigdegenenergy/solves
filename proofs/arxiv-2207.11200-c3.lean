import OMAStatements.S_arxiv_2207_11200_c3
import Mathlib

open Real Filter Topology
open scoped Matrix
open OMA.S_arxiv_2207_11200_c3

namespace OMA.P_arxiv_2207_11200_c3

/-! ## Section 1: Reduction of grid to the 1D system f -/

def f : ℕ → ℕ → ℚ × ℚ
  | 0, _ => (1, 1)
  | s + 1, 0 =>
      let p := f s 0
      let a := p.1 * p.2 / (p.1 + 2 * p.2)
      let b := p.2 ^ 2 / (p.1 + 2 * p.2)
      let p1 := f s 1
      let a1 := p1.1 * p1.2 / (p1.1 + 2 * p1.2)
      (2 * a, 2 * b + a1)
  | s + 1, i + 1 =>
      let pm := f s i
      let bm := pm.2 ^ 2 / (pm.1 + 2 * pm.2)
      let p := f s (i + 1)
      let a := p.1 * p.2 / (p.1 + 2 * p.2)
      let b := p.2 ^ 2 / (p.1 + 2 * p.2)
      let p1 := f s (i + 2)
      let a1 := p1.1 * p1.2 / (p1.1 + 2 * p1.2)
      (2 * a + a ^ 2 / bm, 2 * b + a1)

lemma f_pos : ∀ s i, 0 < (f s i).1 ∧ 0 < (f s i).2
  | 0, _ => by simp [f]
  | s + 1, 0 => by
      obtain ⟨h01, h02⟩ := f_pos s 0
      obtain ⟨h11, h12⟩ := f_pos s 1
      dsimp [f]
      refine ⟨?_, ?_⟩ <;> positivity
  | s + 1, i + 1 => by
      obtain ⟨hm1, hm2⟩ := f_pos s i
      obtain ⟨h01, h02⟩ := f_pos s (i + 1)
      obtain ⟨h11, h12⟩ := f_pos s (i + 2)
      dsimp [f]
      refine ⟨?_, ?_⟩ <;> positivity

lemma f_ge_self : ∀ s i, s ≤ i → f s i = (1, 1)
  | 0, _, _ => rfl
  | s + 1, i, hi => by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h0 := f_ge_self s i' (by omega)
      have h1 := f_ge_self s (i' + 1) (by omega)
      have h2 := f_ge_self s (i' + 2) (by omega)
      dsimp [f]
      rw [h0, h1, h2]
      ext <;> norm_num

lemma grid_eq_f : ∀ s i k h, s ≤ k → s ≤ h →
    grid s i k h = ⟨(f s i).1, (f s i).2, (f s i).2⟩
  | 0, _, _, _, _, _ => rfl
  | s + 1, i, k, h, hk, hh => by
      have ht := grid_eq_f s i k (h + 1) (by omega) (by omega)
      have hl := grid_eq_f s i (k + 1) h (by omega) (by omega)
      have hr := grid_eq_f s (i + 1) k h (by omega) (by omega)
      have hgi := grid_eq_f s (i - 1) (k + 1) (h + 1) (by omega) (by omega)
      have hgk := grid_eq_f s (i + 1) (k - 1) (h + 1) (by omega) (by omega)
      have hgh := grid_eq_f s (i + 1) (k + 1) (h - 1) (by omega) (by omega)
      have hk0 : k ≠ 0 := by omega
      have hh0 : h ≠ 0 := by omega
      have hp0 := f_pos s i
      have hp1 := f_pos s (i + 1)
      have hden0 : (f s i).1 + 2 * (f s i).2 ≠ 0 := by linarith [hp0.1, hp0.2]
      have hden1 : (f s (i + 1)).1 + 2 * (f s (i + 1)).2 ≠ 0 := by linarith [hp1.1, hp1.2]
      cases i with
      | zero =>
          dsimp [grid, contract, link, topArm, leftArm, rightArm, f]
          rw [ht, hl, hr, hgk, hgh]
          simp only [if_neg hk0, if_neg hh0, if_true, show ∀ a b : ℚ, a + b + b = a + 2 * b by intros; ring]
          congr 1 <;> field_simp [hp0.1.ne', hp0.2.ne', hp1.1.ne', hp1.2.ne', hden0, hden1] <;> ring
      | succ i' =>
          have hpm := f_pos s i'
          have hdenm : (f s i').1 + 2 * (f s i').2 ≠ 0 := by linarith [hpm.1, hpm.2]
          have hgi' : grid s i' (k + 1) (h + 1) = ⟨(f s i').1, (f s i').2, (f s i').2⟩ := hgi
          dsimp [grid, contract, link, topArm, leftArm, rightArm, f]
          rw [ht, hl, hr, hgi', hgk, hgh]
          have hi0 : i' + 1 ≠ 0 := Nat.succ_ne_zero i'
          simp only [if_neg hi0, if_neg hk0, if_neg hh0, show ∀ a b : ℚ, a + b + b = a + 2 * b by intros; ring]
          congr 1 <;>
            field_simp [hpm.1.ne', hpm.2.ne', hp0.1.ne', hp0.2.ne', hp1.1.ne', hp1.2.ne',
              hdenm, hden0, hden1] <;> ring

lemma leftDiagonal_eq_f (s : ℕ) (hs : 1 ≤ s) : leftDiagonal s = (f s 0).1 := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp [leftDiagonal, grid, contract, link, topArm, leftArm, rightArm, f]
    ring
  · have h := grid_eq_f s 0 (2 * s - 2) (s + 1) (by omega) (by omega)
    simp [leftDiagonal, h]

/-! ## Section 2: Desnanot-Jacobi identity -/

section Desnanot

private def eRow (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr k => k.succ.succ
  invFun i :=
    if h0 : i.val = 0 then Sum.inl 0
    else if h1 : i.val = 1 then Sum.inl 1
    else Sum.inr ⟨i.val - 2, by omega⟩
  left_inv x := by
    rcases x with ⟨_ | _ | _, _⟩ | ⟨k, hk⟩
    · simp
    · simp
    · omega
    · simp
  right_inv i := by
    rcases i with ⟨v, hv⟩
    by_cases h0 : v = 0
    · subst h0; rfl
    · by_cases h1 : v = 1
      · subst h1; rfl
      · simp [h0, h1]
        omega

private def eCol (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => Fin.last (n + 1)
    | Sum.inr k => k.castSucc.succ
  invFun i :=
    if h0 : i.val = 0 then Sum.inl 0
    else if hlast : i.val = n + 1 then Sum.inl 1
    else Sum.inr ⟨i.val - 1, by omega⟩
  left_inv x := by
    rcases x with ⟨_ | _ | _, _⟩ | ⟨k, hk⟩
    · simp
    · simp
    · omega
    · simp only [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> try omega
      simp
  right_inv i := by
    rcases i with ⟨v, hv⟩
    by_cases h0 : v = 0
    · subst h0; rfl
    · by_cases h1 : v = n + 1
      · subst h1; simp [Fin.last]
      · simp [h0, h1]
        omega

private def splitUnit0 {n : ℕ} : Unit ⊕ (Unit ⊕ Fin n) ≃ Fin 2 ⊕ Fin n where
  toFun
    | Sum.inl () => Sum.inl 0
    | Sum.inr (Sum.inl ()) => Sum.inl 1
    | Sum.inr (Sum.inr k) => Sum.inr k
  invFun
    | Sum.inl 0 => Sum.inl ()
    | Sum.inl 1 => Sum.inr (Sum.inl ())
    | Sum.inr k => Sum.inr (Sum.inr k)
  left_inv x := by rcases x with ⟨⟩ | ⟨⟨⟩ | k⟩ <;> rfl
  right_inv x := by rcases x with ⟨_ | _ | _, _⟩ | k <;> [rfl; rfl; omega; rfl]

private def splitUnit1 {n : ℕ} : Unit ⊕ (Unit ⊕ Fin n) ≃ Fin 2 ⊕ Fin n where
  toFun
    | Sum.inl () => Sum.inl 1
    | Sum.inr (Sum.inl ()) => Sum.inl 0
    | Sum.inr (Sum.inr k) => Sum.inr k
  invFun
    | Sum.inl 1 => Sum.inl ()
    | Sum.inl 0 => Sum.inr (Sum.inl ())
    | Sum.inr k => Sum.inr (Sum.inr k)
  left_inv x := by rcases x with ⟨⟩ | ⟨⟨⟩ | k⟩ <;> rfl
  right_inv x := by rcases x with ⟨_ | _ | _, _⟩ | k <;> [rfl; rfl; omega; rfl]

private def minor2 {n : ℕ} {R : Type*} (i j : Fin 2)
    (A : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) R) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) R :=
  A.submatrix
    (fun x => match x with | Sum.inl _ => Sum.inl (Fin.rev i) | Sum.inr k => Sum.inr k)
    (fun y => match y with | Sum.inl _ => Sum.inl (Fin.rev j) | Sum.inr k => Sum.inr k)

private lemma adjugate_inl_eq {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) R) (i j : Fin 2) :
    Matrix.adjugate A (Sum.inl i) (Sum.inl j) =
      (if i = j then 1 else -1) * (minor2 j i A).det := by
  rw [Matrix.adjugate_apply]
  let er : Unit ⊕ (Unit ⊕ Fin n) ≃ Fin 2 ⊕ Fin n :=
    if j = 0 then splitUnit0 else splitUnit1
  let ec : Unit ⊕ (Unit ⊕ Fin n) ≃ Fin 2 ⊕ Fin n :=
    if i = 0 then splitUnit0 else splitUnit1
  let σ : Equiv.Perm (Unit ⊕ (Unit ⊕ Fin n)) := ec.trans er.symm
  have hsign : Equiv.Perm.sign σ = if i = j then (1 : ℤˣ) else -1 := by
    fin_cases i <;> fin_cases j
    · have hs : σ = 1 := by ext x; simp [σ, er, ec]
      simp [hs]
    · have hs : σ = Equiv.swap (Sum.inl ()) (Sum.inr (Sum.inl ())) := by
        ext x; rcases x with ⟨⟩ | ⟨⟨⟩ | k⟩ <;> simp [σ, er, ec, splitUnit0, splitUnit1, Equiv.swap_apply_def]
      rw [hs, Equiv.Perm.sign_swap (by intro h; cases h)]
      simp
    · have hs : σ = Equiv.swap (Sum.inl ()) (Sum.inr (Sum.inl ())) := by
        ext x; rcases x with ⟨⟩ | ⟨⟨⟩ | k⟩ <;> simp [σ, er, ec, splitUnit0, splitUnit1, Equiv.swap_apply_def]
      rw [hs, Equiv.Perm.sign_swap (by intro h; cases h)]
      simp
    · have hs : σ = 1 := by ext x; simp [σ, er, ec]
      simp [hs]
  have hdet : (A.updateRow (Sum.inl j) (Pi.single (Sum.inl i) 1)).det =
      (if i = j then 1 else -1) *
        ((A.updateRow (Sum.inl j) (Pi.single (Sum.inl i) 1)).submatrix er ec).det := by
    have h1 : (A.updateRow (Sum.inl j) (Pi.single (Sum.inl i) 1)).submatrix er ec =
        ((A.updateRow (Sum.inl j) (Pi.single (Sum.inl i) 1)).submatrix er er).submatrix
          id σ := by
      ext a b; simp [Matrix.submatrix_apply, σ]
    rw [h1, Matrix.det_permute' σ, Matrix.det_submatrix_equiv_self er, hsign]
    split_ifs <;> simp
  rw [hdet]
  congr 1
  have hblock : (A.updateRow (Sum.inl j) (Pi.single (Sum.inl i) 1)).submatrix er ec =
      Matrix.fromBlocks (1 : Matrix Unit Unit R) (0 : Matrix Unit (Unit ⊕ Fin n) R)
        (Matrix.of fun a _ => A (er (Sum.inr a)) (ec (Sum.inl ()))) (minor2 j i A) := by
    ext a b
    rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b
    · fin_cases i <;> fin_cases j <;>
        simp [er, ec, splitUnit0, splitUnit1, Matrix.updateRow_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fin.isValue]
    · fin_cases i <;> fin_cases j <;>
        rcases b with ⟨⟩ | k <;>
        simp [er, ec, splitUnit0, splitUnit1, Matrix.updateRow_apply, Pi.single_apply, Matrix.fromBlocks_apply₁₂, Fin.isValue]
    · fin_cases i <;> fin_cases j <;>
        rcases a with ⟨⟩ | k <;>
        simp [er, ec, splitUnit0, splitUnit1, Matrix.updateRow_apply, Matrix.fromBlocks_apply₂₁, Fin.isValue]
    · fin_cases i <;> fin_cases j <;>
        rcases a with ⟨⟩ | ka <;> rcases b with ⟨⟩ | kb <;>
        simp [er, ec, splitUnit0, splitUnit1, Matrix.updateRow_apply, minor2, Fin.rev, Matrix.fromBlocks_apply₂₂, Fin.isValue]
  rw [hblock]
  exact (Matrix.det_fromBlocks_zero₁₂ (1 : Matrix Unit Unit R)
    (Matrix.of fun a _ => A (er (Sum.inr a)) (ec (Sum.inl ()))) (minor2 j i A)).trans (by simp)

private lemma desnanot_sum_domain {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) R) (hA : A.det ≠ 0) :
    A.det * (A.submatrix Sum.inr Sum.inr).det =
      (minor2 0 0 A).det * (minor2 1 1 A).det -
        (minor2 0 1 A).det * (minor2 1 0 A).det := by
  let Y : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) R :=
    Matrix.fromBlocks
      (Matrix.of fun a b => Matrix.adjugate A (Sum.inl a) (Sum.inl b))
      0
      (Matrix.of fun a b => Matrix.adjugate A (Sum.inr a) (Sum.inl b))
      1
  have hMY : A * Y =
      Matrix.fromBlocks (A.det • (1 : Matrix (Fin 2) (Fin 2) R))
        (Matrix.of fun a b => A (Sum.inl a) (Sum.inr b))
        0
        (A.submatrix Sum.inr Sum.inr) := by
    have hmul := Matrix.mul_adjugate A
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · have := congrFun (congrFun hmul (Sum.inl a)) (Sum.inl b)
      simpa [Matrix.mul_apply, Y, Matrix.fromBlocks_apply₁₁, Fintype.sum_sum_type, Matrix.one_apply] using this
    · simp [Matrix.mul_apply, Y, Fintype.sum_sum_type, Matrix.one_apply]
    · have := congrFun (congrFun hmul (Sum.inr a)) (Sum.inl b)
      simpa [Matrix.mul_apply, Y, Matrix.fromBlocks_apply₂₁, Fintype.sum_sum_type, Matrix.one_apply] using this
    · simp [Matrix.mul_apply, Y, Fintype.sum_sum_type, Matrix.one_apply]
  have hdet_eq := congrArg Matrix.det hMY
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet_eq
  have hadj : (Matrix.of fun a b : Fin 2 => Matrix.adjugate A (Sum.inl a) (Sum.inl b)).det =
      (minor2 0 0 A).det * (minor2 1 1 A).det -
        (minor2 0 1 A).det * (minor2 1 0 A).det := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, adjugate_inl_eq]
    simp
    ring
  rw [hadj] at hdet_eq
  have hsq : A.det * ((minor2 0 0 A).det * (minor2 1 1 A).det -
      (minor2 0 1 A).det * (minor2 1 0 A).det) =
      A.det * (A.det * (A.submatrix Sum.inr Sum.inr).det) := by
    linear_combination hdet_eq
  exact mul_left_cancel₀ hA hsq.symm

private lemma desnanot_sum {n : ℕ} (A : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℚ) :
    A.det * (A.submatrix Sum.inr Sum.inr).det =
      (minor2 0 0 A).det * (minor2 1 1 A).det -
        (minor2 0 1 A).det * (minor2 1 0 A).det := by
  let P : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) (Polynomial ℚ) :=
    A.map Polynomial.C + (Polynomial.X : Polynomial ℚ) • (1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) (Polynomial ℚ))
  have hPne : P.det ≠ 0 := by
    have hcoeff : P.det.coeff (n + 2) = 1 := by
      have hcard : Fintype.card (Fin 2 ⊕ Fin n) = n + 2 := by simp; omega
      rw [Matrix.det_apply']
      simp only [Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 2 ⊕ Fin n))]
      · simp only [Equiv.Perm.sign_one, Units.val_one, one_smul, Equiv.Perm.coe_one, id_eq]
        have hdiag : ∀ x, P x x = Polynomial.X + Polynomial.C (A x x) := fun x => by
          simp [P, add_comm]
        simp_rw [hdiag]
        have hmon : (∏ x : Fin 2 ⊕ Fin n, (Polynomial.X + Polynomial.C (A x x))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_add_C (A x x)
        have hdeg : (∏ x : Fin 2 ⊕ Fin n, (Polynomial.X + Polynomial.C (A x x))).natDegree = n + 2 := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ => Polynomial.monic_X_add_C (A x x)]
          simp [hcard]
        rw [← hdeg]
        simpa using hmon.leadingCoeff
      · intro σ _ hσ
        have hex : ∃ x, σ x ≠ x := by
          by_contra h
          push_neg at h
          exact hσ (Equiv.ext h)
        rcases hex with ⟨x₀, hx₀⟩
        have hdeg_lt : (∏ x : Fin 2 ⊕ Fin n, P (σ x) x).natDegree < n + 2 := by
          have h1 : ∀ x, (P (σ x) x).natDegree ≤ if σ x = x then 1 else 0 := fun x => by
            by_cases hx : σ x = x
            · simp only [hx, ↓reduceIte, P, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
                Matrix.one_apply_eq, smul_eq_mul, mul_one]
              exact (Polynomial.natDegree_add_le _ _).trans (by simp)
            · simp only [hx, ↓reduceIte, P, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
                Matrix.one_apply_ne hx, smul_eq_mul, mul_zero, add_zero]
              simp
          calc (∏ x : Fin 2 ⊕ Fin n, P (σ x) x).natDegree
              ≤ ∑ x : Fin 2 ⊕ Fin n, (P (σ x) x).natDegree := Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ x : Fin 2 ⊕ Fin n, (if σ x = x then 1 else 0) := Finset.sum_le_sum fun x _ => h1 x
            _ < ∑ _x : Fin 2 ⊕ Fin n, 1 := by
                refine Finset.sum_lt_sum (fun x _ => by split_ifs <;> omega)
                  ⟨x₀, Finset.mem_univ x₀, by simp [hx₀]⟩
            _ = n + 2 := by simp [hcard]
        have hcoeff0 : (∏ x : Fin 2 ⊕ Fin n, P (σ x) x).coeff (n + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
        rw [Polynomial.coeff_intCast_mul, hcoeff0, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    intro h0
    rw [h0] at hcoeff
    simp at hcoeff
  have hpoly := desnanot_sum_domain P hPne
  have hev := congrArg (Polynomial.evalRingHom 0) hpoly
  have hP0 : P.map (Polynomial.eval 0) = A := by
    ext i j; simp [P]
  simp only [map_mul, map_sub, RingHom.map_det] at hev
  simpa [← Matrix.submatrix_map, minor2, hP0] using hev

private def eShift {n : ℕ} : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun
    | Sum.inl () => 0
    | Sum.inr k => k.succ
  invFun i := Fin.cases (Sum.inl ()) Sum.inr i
  left_inv x := by rcases x with ⟨⟩ | k <;> rfl
  right_inv i := by refine Fin.cases rfl (fun _ => rfl) i

private def eRotLast {n : ℕ} : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun
    | Sum.inl () => Fin.last n
    | Sum.inr k => k.castSucc
  invFun i := if h : i.val = n then Sum.inl () else Sum.inr ⟨i.val, by omega⟩
  left_inv x := by
    rcases x with ⟨⟩ | ⟨k, hk⟩
    · simp [Fin.last]
    · simp only [Fin.val_castSucc]; split_ifs with h <;> [omega; simp]
  right_inv i := by
    rcases i with ⟨v, hv⟩
    by_cases h : v = n
    · subst h; simp [Fin.last]
    · simp [h]

private lemma det_submatrix_eShift_eRotLast {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    (M.submatrix (eShift (n := n)) (eRotLast (n := n))).det =
      (Equiv.Perm.sign ((eRotLast (n := n)).trans (eShift (n := n)).symm : Equiv.Perm (Unit ⊕ Fin n)) : ℚ) * M.det := by
  let τ : Equiv.Perm (Unit ⊕ Fin n) := (eRotLast (n := n)).trans (eShift (n := n)).symm
  have h : M.submatrix (eShift (n := n)) (eRotLast (n := n)) =
      (M.submatrix (eShift (n := n)) (eShift (n := n))).submatrix id τ := by
    ext i j; simp [Matrix.submatrix_apply, τ]
  rw [h, Matrix.det_permute' τ, Matrix.det_submatrix_equiv_self]

private lemma det_submatrix_eRow_eCol {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℚ) :
    (M.submatrix (eRow n) (eCol n)).det =
      (Equiv.Perm.sign ((eRotLast (n := n)).trans (eShift (n := n)).symm : Equiv.Perm (Unit ⊕ Fin n)) : ℚ) * M.det := by
  let τ : Equiv.Perm (Unit ⊕ Fin n) := (eRotLast (n := n)).trans (eShift (n := n)).symm
  let f2 : Equiv.Perm (Unit ⊕ (Unit ⊕ Fin n)) := Equiv.sumCongr (Equiv.refl Unit) τ
  let I : Matrix (Unit ⊕ (Unit ⊕ Fin n)) (Unit ⊕ (Unit ⊕ Fin n)) ℚ := 1
  have hI : (I.submatrix id f2).det = (Equiv.Perm.sign f2 : ℚ) := by
    rw [Matrix.det_permute' f2, Matrix.det_one, mul_one]
  have hI2 : (I.submatrix id f2).det = (Equiv.Perm.sign τ : ℚ) := by
    have hb : I.submatrix id f2 =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) 0 0
          ((1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℚ).submatrix id τ) := by
      ext a b
      rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b <;> simp [I, f2, Matrix.one_apply]
    rw [hb, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_permute' τ,
      Matrix.det_one, mul_one]
  let σ : Equiv.Perm (Fin 2 ⊕ Fin n) := (eCol n).trans (eRow n).symm
  have hconj : ∀ x, σ (splitUnit0 (n := n) x) = splitUnit0 (n := n) (f2 x) := by
    intro x
    rcases x with ⟨⟩ | ⟨⟨⟩ | ⟨k, hk⟩⟩
    · rfl
    · cases n with
      | zero => rfl
      | succ m =>
          simp [σ, f2, τ, eRow, eCol, splitUnit0, eShift, eRotLast, Fin.last]
    · cases k with
      | zero =>
          simp [σ, f2, τ, eRow, eCol, splitUnit0, eShift, eRotLast]
      | succ k' =>
          simp [σ, f2, τ, eRow, eCol, splitUnit0, eShift, eRotLast]
  have hσ_det : ((1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℚ).submatrix id σ).det = (I.submatrix id f2).det := by
    rw [← Matrix.det_submatrix_equiv_self (splitUnit0 (n := n))]
    congr 1; ext a b
    simp [Matrix.submatrix_apply, Matrix.one_apply, I, hconj]
  have hσ_sign : (Equiv.Perm.sign σ : ℚ) = (Equiv.Perm.sign τ : ℚ) := by
    have h1 : ((1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℚ).submatrix id σ).det = (Equiv.Perm.sign σ : ℚ) := by
      rw [Matrix.det_permute' σ, Matrix.det_one, mul_one]
    rw [← h1, hσ_det, hI2]
  have h1 : M.submatrix (eRow n) (eCol n) =
      (M.submatrix (eRow n) (eRow n)).submatrix id σ := by
    ext a b; simp [Matrix.submatrix_apply, σ]
  rw [h1, Matrix.det_permute' σ, Matrix.det_submatrix_equiv_self (eRow n), hσ_sign]

lemma desnanot_edge {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℚ) :
    M.det * (M.submatrix (fun i : Fin n => i.succ.succ) (fun j : Fin n => j.castSucc.succ)).det =
      (M.submatrix Fin.succ Fin.succ).det *
        (M.submatrix (Fin.succAbove 1) Fin.castSucc).det -
      (M.submatrix Fin.succ Fin.castSucc).det *
        (M.submatrix (Fin.succAbove 1) Fin.succ).det := by
  let A := M.submatrix (eRow n) (eCol n)
  have hdj := desnanot_sum A
  let sgn : ℚ := Equiv.Perm.sign ((eRotLast (n := n)).trans (eShift (n := n)).symm : Equiv.Perm (Unit ⊕ Fin n))
  have hsgn2 : sgn * sgn = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ((eRotLast (n := n)).trans (eShift (n := n)).symm : Equiv.Perm (Unit ⊕ Fin n))) with h | h <;>
      simp [sgn, h]
  have hA : A.det = sgn * M.det := det_submatrix_eRow_eCol M
  have hIn : (A.submatrix Sum.inr Sum.inr).det =
      (M.submatrix (fun i : Fin n => i.succ.succ) (fun j : Fin n => j.castSucc.succ)).det := rfl
  have h00 : (minor2 0 0 A).det = sgn * (M.submatrix Fin.succ Fin.succ).det := by
    have hsub : minor2 0 0 A =
        (M.submatrix Fin.succ Fin.succ).submatrix (eShift (n := n)) (eRotLast (n := n)) := by
      ext a b
      rcases a with ⟨⟩ | ka <;> rcases b with ⟨⟩ | kb <;>
        simp [minor2, A, eRow, eCol, eShift, eRotLast, Fin.rev]
    rw [hsub, det_submatrix_eShift_eRotLast]
  have h11 : (minor2 1 1 A).det = (M.submatrix (Fin.succAbove 1) Fin.castSucc).det := by
    have hsub : minor2 1 1 A =
        (M.submatrix (Fin.succAbove 1) Fin.castSucc).submatrix (eShift (n := n)) (eShift (n := n)) := by
      ext a b
      rcases a with ⟨⟩ | ka <;> rcases b with ⟨⟩ | kb <;>
        simp [minor2, A, eRow, eCol, eShift, Fin.rev, Fin.succAbove]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have h01 : (minor2 0 1 A).det = (M.submatrix Fin.succ Fin.castSucc).det := by
    have hsub : minor2 0 1 A =
        (M.submatrix Fin.succ Fin.castSucc).submatrix (eShift (n := n)) (eShift (n := n)) := by
      ext a b
      rcases a with ⟨⟩ | ka <;> rcases b with ⟨⟩ | kb <;>
        simp [minor2, A, eRow, eCol, eShift, Fin.rev]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have h10 : (minor2 1 0 A).det = sgn * (M.submatrix (Fin.succAbove 1) Fin.succ).det := by
    have hsub : minor2 1 0 A =
        (M.submatrix (Fin.succAbove 1) Fin.succ).submatrix (eShift (n := n)) (eRotLast (n := n)) := by
      ext a b
      rcases a with ⟨⟩ | ka <;> rcases b with ⟨⟩ | kb <;>
        simp [minor2, A, eRow, eCol, eShift, eRotLast, Fin.rev, Fin.succAbove]
    rw [hsub, det_submatrix_eShift_eRotLast]
  rw [hA, hIn, h00, h11, h01, h10] at hdj
  have hmul := congrArg (fun x => sgn * x) hdj
  have h1 : sgn * (sgn * M.det * (M.submatrix (fun i : Fin n => i.succ.succ)
      (fun j : Fin n => j.castSucc.succ)).det) =
      M.det * (M.submatrix (fun i : Fin n => i.succ.succ)
      (fun j : Fin n => j.castSucc.succ)).det := by
    rw [← mul_assoc, ← mul_assoc, hsgn2, one_mul]
  have h2 : sgn * (sgn * (M.submatrix Fin.succ Fin.succ).det *
      (M.submatrix (Fin.succAbove 1) Fin.castSucc).det -
      (M.submatrix Fin.succ Fin.castSucc).det *
      (sgn * (M.submatrix (Fin.succAbove 1) Fin.succ).det)) =
      (M.submatrix Fin.succ Fin.succ).det * (M.submatrix (Fin.succAbove 1) Fin.castSucc).det -
      (M.submatrix Fin.succ Fin.castSucc).det * (M.submatrix (Fin.succAbove 1) Fin.succ).det := by
    have := hsgn2
    linear_combination (M.submatrix Fin.succ Fin.succ).det *
      (M.submatrix (Fin.succAbove 1) Fin.castSucc).det * this -
      (M.submatrix Fin.succ Fin.castSucc).det * (M.submatrix (Fin.succAbove 1) Fin.succ).det * this
  rw [h1, h2] at hmul
  exact hmul

end Desnanot

/-! ## Section 3: Power series SPlus, SMinus, F, u, v, and beta -/

def w (k : ℕ) : ℚ := (Nat.centralBinom k : ℚ) / 4 ^ k

lemma w_zero : w 0 = 1 := by simp [w]

lemma w_succ (k : ℕ) : ((k : ℚ) + 1) * w (k + 1) = (2 * (k : ℚ) + 1) / 2 * w k := by
  have hcb : (k + 1) * Nat.centralBinom (k + 1) = (4 * k + 2) * Nat.centralBinom k := by
    linarith [Nat.succ_mul_centralBinom_succ k]
  have hq : ((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ) =
      (4 * (k : ℚ) + 2) * (Nat.centralBinom k : ℚ) := by
    exact_mod_cast hcb
  dsimp [w]
  rw [pow_succ]
  field_simp
  linear_combination 2 * hq

lemma w_pos : ∀ k, 0 < w k := fun k => by
  dsimp [w]
  have : 0 < Nat.centralBinom k := Nat.centralBinom_pos k
  positivity

lemma w_le_one : ∀ k, w k ≤ 1
  | 0 => by simp [w]
  | k + 1 => by
      have hk := w_le_one k
      have hw : w (k + 1) = (2 * (k : ℚ) + 1) / (2 * ((k : ℚ) + 1)) * w k := by
        have h := w_succ k
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        field_simp [hk1] at h ⊢
        linarith
      rw [hw]
      have h1 : (2 * (k : ℚ) + 1) / (2 * ((k : ℚ) + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith [w_pos k]

def cHalf (m : ℕ) : ℚ := -(w m / ((2 * (m : ℚ) - 1) * 4 ^ m))

lemma cHalf_zero : cHalf 0 = 1 := by simp [cHalf, w]

def aTerm (m : ℕ) : ℚ := w m / ((2 * (m : ℚ) - 1) * 4 ^ m)

lemma cHalf_eq_neg_aTerm (m : ℕ) : cHalf m = -aTerm m := rfl

lemma aTerm_pos {m : ℕ} (hm : 1 ≤ m) : 0 < aTerm m := by
  dsimp [aTerm]
  have hw := w_pos m
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (2 * (m : ℚ) - 1) * 4 ^ m := mul_pos (by linarith) (by positivity)
  positivity

lemma aTerm_le {m : ℕ} (hm : 1 ≤ m) : aTerm m ≤ 1 / (2 * 4 ^ m) := by
  dsimp [aTerm]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [w, Nat.centralBinom]; norm_num
  · have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm2
    have h1 : (1 : ℚ) ≤ 2 * (m : ℚ) - 1 := by linarith
    have h2 : w m ≤ 1 / 2 := by
      have hw_dec : ∀ k, w (k + 1) ≤ w k := fun k => by
        have hs := w_succ k
        have hp : (0 : ℚ) < (k : ℚ) + 1 := by positivity
        nlinarith [w_pos k]
      have hw_le_half : ∀ k, 1 ≤ k → w k ≤ 1 / 2 := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
            rcases k with _ | k
            · simp [w, Nat.centralBinom]; norm_num
            · exact (hw_dec (k + 1)).trans (ih (by omega))
      exact hw_le_half m (by omega)
    have hden : 0 < (2 * (m : ℚ) - 1) * 4 ^ m := mul_pos (by linarith) (by positivity)
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [show (0 : ℚ) < 4 ^ m by positivity]

lemma cHalf_succ (m : ℕ) :
    ((m : ℚ) + 1) * cHalf (m + 1) = -w m / (8 * 4 ^ m) := by
  dsimp [cHalf]
  have hs := w_succ m
  have hden : 2 * ((m : ℚ) + 1) - 1 = 2 * (m : ℚ) + 1 := by ring
  rw [Nat.cast_add, Nat.cast_one, hden, pow_succ]
  field_simp
  linear_combination -8 * hs

noncomputable def SPlus : PowerSeries ℚ := PowerSeries.mk w
noncomputable def SMinus : PowerSeries ℚ := PowerSeries.mk cHalf

lemma SPlus_ode : 2 * (1 - PowerSeries.X) * PowerSeries.derivative ℚ SPlus = SPlus := by
  ext n
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
  rw [mul_assoc, sub_mul, one_mul, mul_sub, map_sub, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
      simp only [map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
        PowerSeries.coeff_derivative, PowerSeries.coeff_mk, SPlus, Nat.cast_zero, zero_add]
      have := w_succ 0
      simp [w_zero] at this
      rw [w_zero]
      linarith
  | succ k =>
      simp only [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_mk, SPlus]
      have hk := w_succ (k + 1)
      push_cast at hk ⊢
      linarith

lemma SPlus_sq : SPlus ^ 2 * (1 - PowerSeries.X) = 1 := by
  apply PowerSeries.derivative.ext
  · have hder : PowerSeries.derivative ℚ (SPlus ^ 2 * (1 - PowerSeries.X)) =
        SPlus * (2 * (1 - PowerSeries.X) * PowerSeries.derivative ℚ SPlus - SPlus) := by
      rw [Derivation.leibniz, PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_one,
          PowerSeries.derivative_X, zero_sub]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    rw [hder, SPlus_ode, sub_self, mul_zero, PowerSeries.derivative_one]
  · simp [SPlus, w_zero]

lemma SMinus_ode :
    2 * (1 - PowerSeries.C (1 / 4) * PowerSeries.X) * PowerSeries.derivative ℚ SMinus =
      -PowerSeries.C (1 / 4) * SMinus := by
  ext n
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
  rw [mul_assoc, sub_mul, one_mul, mul_sub, map_sub, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      neg_mul, map_neg, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
      simp only [map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, PowerSeries.coeff_derivative,
        PowerSeries.coeff_mk, SMinus, Nat.cast_zero, zero_add, cHalf_zero, mul_one]
      have := cHalf_succ 0
      simp [w_zero] at this
      linarith
  | succ k =>
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, SMinus]
      have h1 := cHalf_succ (k + 1)
      have h1' : cHalf (k + 1 + 1) * (((k + 1 : ℕ) : ℚ) + 1) = -w (k + 1) / (8 * 4 ^ (k + 1)) := by
        push_cast at h1 ⊢; linarith
      have hcc2 : cHalf (k + 1) = -(w (k + 1) / ((2 * (k : ℚ) + 1) * 4 ^ (k + 1))) := by
        dsimp [cHalf]; push_cast; ring_nf
      rw [h1', hcc2]
      have h2k1 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      ring

lemma SMinus_sq : SMinus ^ 2 = 1 - PowerSeries.C (1 / 4) * PowerSeries.X := by
  let D := SMinus ^ 2
  have hode : 4 * (1 - PowerSeries.C (1 / 4) * PowerSeries.X) * PowerSeries.derivative ℚ D + D = 0 := by
    have hD : PowerSeries.derivative ℚ D = 2 * SMinus * PowerSeries.derivative ℚ SMinus := by
      dsimp [D]; rw [PowerSeries.derivative_pow]; simp
    have h4 : 4 * (1 - PowerSeries.C (1 / 4) * PowerSeries.X) * PowerSeries.derivative ℚ D = -D := by
      calc 4 * (1 - PowerSeries.C (1 / 4) * PowerSeries.X) * PowerSeries.derivative ℚ D
          = 4 * SMinus * (2 * (1 - PowerSeries.C (1 / 4) * PowerSeries.X) * PowerSeries.derivative ℚ SMinus) := by
            rw [hD]; ring
        _ = 4 * SMinus * (-PowerSeries.C (1 / 4) * SMinus) := by rw [SMinus_ode]
        _ = -((4 : PowerSeries ℚ) * PowerSeries.C (1 / 4)) * D := by dsimp [D]; ring
        _ = -D := by
            have h41 : (4 : PowerSeries ℚ) * PowerSeries.C (1 / 4) = 1 := by
              rw [show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl, ← map_mul]; norm_num
            rw [h41]; ring
    rw [h4, neg_add_cancel]
  have hd0 : PowerSeries.coeff 0 D = 1 := by simp [D, SMinus, cHalf_zero]
  have hd1 : PowerSeries.coeff 1 D = -(1 / 4) := by
    have h0 := congrArg (PowerSeries.coeff 0) hode
    have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
    rw [map_add, mul_assoc, sub_mul, one_mul, mul_sub, map_sub, h4,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero,
        mul_zero, sub_zero, PowerSeries.coeff_derivative, hd0] at h0
    simp only [map_zero, Nat.cast_zero, zero_add, mul_one] at h0
    linarith
  have hd_ge2 : ∀ n, 2 ≤ n → PowerSeries.coeff n D = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    induction m with
    | zero =>
        have h1 := congrArg (PowerSeries.coeff 1) hode
        have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
        rw [map_add, mul_assoc, sub_mul, one_mul, mul_sub, map_sub, h4,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
            mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at h1
        simp only [map_zero, Nat.cast_one, Nat.cast_zero, zero_add, one_add_one_eq_two, mul_one] at h1
        rw [Nat.zero_add]
        linarith
    | succ m ih =>
        have hm := congrArg (PowerSeries.coeff (m + 2)) hode
        have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
        rw [map_add, mul_assoc, sub_mul, one_mul, mul_sub, map_sub, h4,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
            mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hm
        rw [ih (by omega)] at hm
        simp only [map_zero] at hm
        have hzero : 4 * (PowerSeries.coeff (m + 3) D * (((m + 2 : ℕ) : ℚ) + 1)) = 0 := by
          push_cast at hm ⊢; linarith
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by norm_num))).resolve_right (by positivity)
  ext n
  rcases n with _ | _ | n
  · simpa [D] using hd0
  · simpa [D] using hd1
  · have := hd_ge2 (n + 2) (by omega)
    simpa [D] using this

noncomputable def F : PowerSeries ℚ := 2 * SMinus * SPlus

lemma F_sq : F ^ 2 * (1 - PowerSeries.X) = 4 - PowerSeries.X := by
  have h : F ^ 2 * (1 - PowerSeries.X) = 4 * SMinus ^ 2 * (SPlus ^ 2 * (1 - PowerSeries.X)) := by
    dsimp [F]; ring
  rw [h, SMinus_sq, SPlus_sq, mul_one, mul_sub, mul_one, ← mul_assoc]
  have h41 : (4 : PowerSeries ℚ) * PowerSeries.C (1 / 4) = 1 := by
    rw [show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl, ← map_mul]; norm_num
  rw [h41, one_mul]

lemma coeff_zero_F : PowerSeries.coeff 0 F = 2 := by
  unfold F
  rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl]
  simp [SMinus, SPlus, cHalf_zero, w_zero]

lemma coeff_one_F : PowerSeries.coeff 1 F = 3 / 4 := by
  have h := congrArg (PowerSeries.coeff 1) F_sq
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X] at h
  have h0 : PowerSeries.coeff 0 (F ^ 2) = 4 := by
    rw [sq, PowerSeries.coeff_mul]
    simp [coeff_zero_F]; norm_num
  have h1 : PowerSeries.coeff 1 (F ^ 2) = 4 * PowerSeries.coeff 1 F := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, coeff_zero_F]; ring
  have h4X : PowerSeries.coeff 1 (4 - PowerSeries.X : PowerSeries ℚ) = -1 := by
    rw [map_sub, PowerSeries.coeff_X, show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl,
        PowerSeries.coeff_C]
    simp
  rw [h0, h1, h4X] at h
  linarith

lemma F_ode : 2 * (1 - PowerSeries.X) * (4 - PowerSeries.X) * PowerSeries.derivative ℚ F = 3 * F := by
  have hder := congrArg (PowerSeries.derivative ℚ) F_sq
  rw [Derivation.leibniz, PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_one,
      PowerSeries.derivative_X, zero_sub, map_sub, PowerSeries.derivative_X] at hder
  have h4 : PowerSeries.derivative ℚ (4 : PowerSeries ℚ) = 0 := PowerSeries.derivative_C
  rw [h4, zero_sub] at hder
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hder
  have h1 : 2 * F * PowerSeries.derivative ℚ F * (1 - PowerSeries.X) ^ 2 = 3 := by
    have hsq := F_sq
    linear_combination (1 - PowerSeries.X) * hder + hsq
  calc 2 * (1 - PowerSeries.X) * (4 - PowerSeries.X) * PowerSeries.derivative ℚ F
      = 2 * (1 - PowerSeries.X) * (F ^ 2 * (1 - PowerSeries.X)) * PowerSeries.derivative ℚ F := by
        rw [F_sq]
    _ = (2 * F * PowerSeries.derivative ℚ F * (1 - PowerSeries.X) ^ 2) * F := by ring
    _ = 3 * F := by rw [h1]

lemma coeff_F_conv (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n F =
      2 * (w n - ∑ m ∈ Finset.Icc 1 n, aTerm m * w (n - m)) := by
  dsimp [F]
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
  rw [mul_assoc, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [SMinus, SPlus, PowerSeries.coeff_mk]
  rw [Finset.sum_range_succ', Nat.sub_zero, cHalf_zero, one_mul]
  have hsum : ∑ x ∈ Finset.range n, cHalf (x + 1) * w (n - (x + 1)) =
      - ∑ m ∈ Finset.Icc 1 n, aTerm m * w (n - m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
    · intro x₁ _ x₂ _ h; omega
    · intro m hm; rw [Finset.mem_Icc] at hm; refine ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x _; simp [cHalf_eq_neg_aTerm]
  rw [hsum]; ring

noncomputable def u (k : ℕ) : ℚ := if k = 0 then 1 / 3 else (1 / 3) * PowerSeries.coeff k F
noncomputable def v (m : ℕ) : ℚ := u m - u (m + 1)

lemma u_zero : u 0 = 1 / 3 := by simp [u]
lemma u_one : u 1 = 1 / 4 := by simp [u, coeff_one_F]; norm_num
lemma v_zero : v 0 = 1 / 12 := by simp [v, u_zero, u_one]; norm_num

lemma u_rec (n : ℕ) (hn : 1 ≤ n) :
    8 * (n + 1 : ℚ) * u (n + 1) =
      (10 * (n + 1 : ℚ) - 7) * u n - 2 * ((n + 1 : ℚ) - 2) * (if n = 1 then 1 / 3 else u (n - 1)) := by
  have hode : 2 * (4 - 5 * PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.derivative ℚ F = 3 * F := by
    have := F_ode; linear_combination this
  have hcn := congrArg (PowerSeries.coeff n) hode
  have h3 : (3 : PowerSeries ℚ) = PowerSeries.C 3 := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hL : PowerSeries.coeff (m + 1)
      (2 * (4 - 5 * PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.derivative ℚ F) =
      8 * (m + 2 : ℚ) * PowerSeries.coeff (m + 2) F -
        10 * (m + 1 : ℚ) * PowerSeries.coeff (m + 1) F +
        2 * (m : ℚ) * PowerSeries.coeff m F := by
    have hexp : 2 * (4 - 5 * PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.derivative ℚ F =
        PowerSeries.C 8 * PowerSeries.derivative ℚ F -
        PowerSeries.C 10 * (PowerSeries.X * PowerSeries.derivative ℚ F) +
        PowerSeries.C 2 * (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative ℚ F)) := by
      have h8 : (PowerSeries.C 8 : PowerSeries ℚ) = 2 * 4 := by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl,
            show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl, ← map_mul]; norm_num
      have h10 : (PowerSeries.C 10 : PowerSeries ℚ) = 2 * 5 := by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl,
            show (5 : PowerSeries ℚ) = PowerSeries.C 5 from rfl, ← map_mul]; norm_num
      have h2c : (PowerSeries.C 2 : PowerSeries ℚ) = 2 := rfl
      linear_combination -(PowerSeries.derivative ℚ F) * h8 +
        (PowerSeries.X * PowerSeries.derivative ℚ F) * h10 -
        (PowerSeries.X * PowerSeries.X * PowerSeries.derivative ℚ F) * h2c
    rw [hexp, map_add, map_sub,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    cases m with
    | zero =>
        simp only [PowerSeries.coeff_zero_X_mul, mul_zero, PowerSeries.coeff_derivative,
          Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two]
        ring
    | succ m' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
            PowerSeries.coeff_derivative]
        push_cast; ring
  rw [hL, h3, PowerSeries.coeff_C_mul] at hcn
  rcases m with _ | m'
  · simp only [Nat.zero_add, Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two, ↓reduceIte]
    have hu1 : u 1 = (1 / 3) * PowerSeries.coeff 1 F := by simp [u]
    have hu2 : u 2 = (1 / 3) * PowerSeries.coeff 2 F := by simp [u]
    rw [hu1, hu2]
    simp only [Nat.zero_add, Nat.cast_zero, zero_add] at hcn
    linarith [coeff_zero_F]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, Nat.reduceEqDiff]
    have hu1 : u (m' + 1) = (1 / 3) * PowerSeries.coeff (m' + 1) F := by simp [u]
    have hu2 : u (m' + 2) = (1 / 3) * PowerSeries.coeff (m' + 2) F := by simp [u]
    have hu3 : u (m' + 3) = (1 / 3) * PowerSeries.coeff (m' + 3) F := by simp [u]
    rw [hu1, hu2, hu3]
    push_cast at hcn ⊢
    linarith

noncomputable def U0 : PowerSeries ℚ := PowerSeries.mk u
noncomputable def U1 : PowerSeries ℚ := PowerSeries.mk (fun k => u (k + 1))
noncomputable def V0 : PowerSeries ℚ := PowerSeries.mk v
noncomputable def V1 : PowerSeries ℚ := PowerSeries.mk (fun k => v (k + 1))

lemma U0_eq_F : 3 * U0 + 1 = F := by
  ext n
  have h3 : (3 : PowerSeries ℚ) = PowerSeries.C 3 := rfl
  rw [map_add, h3, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [U0, u_zero, coeff_zero_F]; norm_num
  | succ k => simp [U0, u, PowerSeries.coeff_one]

lemma U0_eq_U1 : U0 = PowerSeries.C (1 / 3) + PowerSeries.X * U1 := by
  ext n
  cases n with
  | zero => simp [U0, u_zero]
  | succ k => simp [U0, U1, PowerSeries.coeff_succ_X_mul]

lemma V0_eq_V1 : V0 = PowerSeries.C (v 0) + PowerSeries.X * V1 := by
  ext n
  cases n with
  | zero => simp [V0]
  | succ k => simp [V0, V1, PowerSeries.coeff_succ_X_mul]

lemma V0_eq_U0_U1 : V0 = U0 - U1 := by
  ext n; simp [V0, U0, U1, v]

noncomputable def beta : PowerSeries ℚ :=
  PowerSeries.C (1 / 2) * (1 - PowerSeries.C (5 / 8) * PowerSeries.X) -
    PowerSeries.C (1 / 4) * ((1 - PowerSeries.X) * F)

lemma beta_sq :
    beta ^ 2 - (1 - PowerSeries.C (5 / 8) * PowerSeries.X) * beta +
      PowerSeries.C (9 / 256) * PowerSeries.X ^ 2 = 0 := by
  have hF2 : ((1 - PowerSeries.X) * F) ^ 2 = (1 - PowerSeries.X) * (4 - PowerSeries.X) := by
    calc ((1 - PowerSeries.X) * F) ^ 2 = (1 - PowerSeries.X) * (F ^ 2 * (1 - PowerSeries.X)) := by ring
      _ = (1 - PowerSeries.X) * (4 - PowerSeries.X) := by rw [F_sq]
  have hsub : beta ^ 2 - (1 - PowerSeries.C (5 / 8) * PowerSeries.X) * beta +
      PowerSeries.C (9 / 256) * PowerSeries.X ^ 2 =
      PowerSeries.C (1 / 16) * (((1 - PowerSeries.X) * F) ^ 2 -
        (1 - PowerSeries.X) * (4 - PowerSeries.X)) := by
    dsimp [beta]
    have hc2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
    have hc4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
    have hc12 : (PowerSeries.C (1 / 2 : ℚ)) ^ 2 - PowerSeries.C (1 / 2) = -PowerSeries.C (1 / 4) := by
      rw [← map_pow, ← map_sub, ← map_neg]; congr 1; norm_num
    have hlin : 2 * PowerSeries.C (1 / 2 : ℚ) * PowerSeries.C (1 / 4) = PowerSeries.C (1 / 4) := by
      rw [hc2, ← map_mul, ← map_mul]; congr 1; norm_num
    have hq : (PowerSeries.C (1 / 4 : ℚ)) ^ 2 = PowerSeries.C (1 / 16) := by
      rw [← map_pow]; congr 1; norm_num
    have ha : PowerSeries.C (1 / 4 : ℚ) * PowerSeries.C (5 / 8) * 2 =
        PowerSeries.C (1 / 16) * PowerSeries.C 5 := by
      rw [hc2, ← map_mul, ← map_mul, ← map_mul]; congr 1; norm_num
    have hb : PowerSeries.C (1 / 4 : ℚ) * PowerSeries.C (5 / 8) ^ 2 -
        PowerSeries.C (9 / 256) = PowerSeries.C (1 / 16) := by
      rw [← map_pow, ← map_mul, ← map_sub]; congr 1; norm_num
    have hc' : PowerSeries.C (1 / 4 : ℚ) = PowerSeries.C (1 / 16) * 4 := by
      rw [hc4, ← map_mul]; congr 1; norm_num
    have h5 : PowerSeries.C (5 : ℚ) = 4 + 1 := by
      rw [← map_ofNat PowerSeries.C 4, ← map_one PowerSeries.C, ← map_add]; norm_num
    linear_combination ((1 - PowerSeries.X) * F) ^ 2 * hq +
      (1 - PowerSeries.C (5 / 8) * PowerSeries.X) ^ 2 * hc12 -
      (1 - PowerSeries.C (5 / 8) * PowerSeries.X) * ((1 - PowerSeries.X) * F) * hlin -
      hb * PowerSeries.X ^ 2 + ha * PowerSeries.X - hc' +
      PowerSeries.C (1 / 16) * PowerSeries.X * h5
  rw [hsub, hF2, sub_self, mul_zero]

lemma coeff_zero_beta : PowerSeries.coeff 0 beta = 0 := by
  dsimp [beta]
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [map_sub, map_mul, map_one, PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_F]
  norm_num

lemma coeff_one_beta : PowerSeries.coeff 1 beta = 0 := by
  dsimp [beta]
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
      coeff_zero_F, coeff_one_F]
  norm_num

lemma coeff_two_beta : PowerSeries.coeff 2 beta = 9 / 256 := by
  have h := congrArg (PowerSeries.coeff 2) beta_sq
  rw [map_add, map_sub, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, coeff_zero_beta, coeff_one_beta] at h
  have hm : PowerSeries.coeff 2 ((1 - PowerSeries.C (5 / 8 : ℚ) * PowerSeries.X) * beta) =
      PowerSeries.coeff 2 beta := by
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, coeff_one_beta, mul_zero, sub_zero]
  have hx2 : PowerSeries.coeff 2 (PowerSeries.C (9 / 256 : ℚ) * PowerSeries.X ^ 2) = 9 / 256 := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
  linarith

lemma beta_eq_V1 : PowerSeries.C (4 / 3) * beta = PowerSeries.X ^ 2 * V1 := by
  have hXU : (1 - PowerSeries.X) * (2 + 3 * PowerSeries.X * U1) = (1 - PowerSeries.X) * F := by
    rw [← U0_eq_F, U0_eq_U1]
    have h3 : (3 : PowerSeries ℚ) = PowerSeries.C 3 := rfl
    have h31 : (3 : PowerSeries ℚ) * PowerSeries.C (1 / 3) = 1 := by
      rw [h3, ← map_mul]; norm_num
    linear_combination -(1 - PowerSeries.X) * h31
  have hbeta : PowerSeries.C (4 / 3) * beta =
      PowerSeries.X * (PowerSeries.C (1 / 4) - (1 - PowerSeries.X) * U1) := by
    dsimp [beta]
    rw [← hXU]
    have h1 : PowerSeries.C (4 / 3 : ℚ) * PowerSeries.C (1 / 2) = PowerSeries.C (2 / 3) := by
      rw [← map_mul]; norm_num
    have h2 : PowerSeries.C (4 / 3 : ℚ) * PowerSeries.C (1 / 4) = PowerSeries.C (1 / 3) := by
      rw [← map_mul]; norm_num
    have h3 : PowerSeries.C (2 / 3 : ℚ) * PowerSeries.C (5 / 8) = PowerSeries.C (5 / 12) := by
      rw [← map_mul]; norm_num
    have h4 : PowerSeries.C (1 / 3 : ℚ) * 2 = PowerSeries.C (2 / 3) := by
      have : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
      rw [this, ← map_mul]; norm_num
    have h5 : PowerSeries.C (1 / 3 : ℚ) * 3 = 1 := by
      have : (3 : PowerSeries ℚ) = PowerSeries.C 3 := rfl
      rw [this, ← map_mul]; norm_num
    have h6 : PowerSeries.C (2 / 3 : ℚ) - PowerSeries.C (5 / 12) = PowerSeries.C (1 / 4) := by
      rw [← map_sub]; norm_num
    linear_combination (1 - PowerSeries.C (5 / 8) * PowerSeries.X) * h1 -
      ((1 - PowerSeries.X) * (2 + 3 * PowerSeries.X * U1)) * h2 -
      PowerSeries.X * h3 - (1 - PowerSeries.X) * h4 - (1 - PowerSeries.X) * PowerSeries.X * U1 * h5 +
      PowerSeries.X * h6
  have hUV : (1 - PowerSeries.X) * U1 = PowerSeries.C (1 / 4) - PowerSeries.X * V1 := by
    have h1 : U0 - U1 = V0 := V0_eq_U0_U1.symm
    rw [U0_eq_U1, V0_eq_V1] at h1
    have h12 : PowerSeries.C (1 / 3 : ℚ) - PowerSeries.C (v 0) = PowerSeries.C (1 / 4) := by
      rw [v_zero, ← map_sub]; norm_num
    linear_combination -h1 + h12
  rw [hbeta, hUV]
  ring

lemma U1_eq : (1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) * U1 = PowerSeries.C (1 / 4) := by
  have hV1 : PowerSeries.X ^ 2 * V1 = PowerSeries.C (4 / 3) * beta := beta_eq_V1.symm
  have hX : (1 - PowerSeries.X) * PowerSeries.X * U1 =
      PowerSeries.C (1 / 4) * PowerSeries.X - PowerSeries.C (4 / 3) * beta := by
    have h1' : U0 - U1 = V0 := V0_eq_U0_U1.symm
    rw [U0_eq_U1, V0_eq_V1] at h1'
    have h12 : PowerSeries.C (1 / 3 : ℚ) - PowerSeries.C (v 0) = PowerSeries.C (1 / 4) := by
      rw [v_zero, ← map_sub]; norm_num
    have hUV : (1 - PowerSeries.X) * U1 = PowerSeries.C (1 / 4) - PowerSeries.X * V1 := by
      linear_combination -h1' + h12
    have := congrArg (fun p => PowerSeries.X * p) hUV
    calc (1 - PowerSeries.X) * PowerSeries.X * U1
        = PowerSeries.X * ((1 - PowerSeries.X) * U1) := by ring
      _ = PowerSeries.X * (PowerSeries.C (1 / 4) - PowerSeries.X * V1) := this
      _ = PowerSeries.C (1 / 4) * PowerSeries.X - PowerSeries.X ^ 2 * V1 := by ring
      _ = PowerSeries.C (1 / 4) * PowerSeries.X - PowerSeries.C (4 / 3) * beta := by rw [hV1]
  have hprod : (1 - PowerSeries.X) * PowerSeries.X *
      ((1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) * U1) =
      (1 - PowerSeries.X) * PowerSeries.X * PowerSeries.C (1 / 4) := by
    calc (1 - PowerSeries.X) * PowerSeries.X * ((1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) * U1)
        = (1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) * ((1 - PowerSeries.X) * PowerSeries.X * U1) := by ring
      _ = (1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) *
            (PowerSeries.C (1 / 4) * PowerSeries.X - PowerSeries.C (4 / 3) * beta) := by rw [hX]
      _ = (1 - PowerSeries.X) * PowerSeries.X * PowerSeries.C (1 / 4) +
            PowerSeries.C (4 / 3) * (beta ^ 2 - (1 - PowerSeries.C (5 / 8) * PowerSeries.X) * beta +
            PowerSeries.C (9 / 256) * PowerSeries.X ^ 2) := by
          have ha : PowerSeries.C (1 / 4 : ℚ) * PowerSeries.C (13 / 16) +
              PowerSeries.C (4 / 3) * PowerSeries.C (9 / 256) = PowerSeries.C (1 / 4) := by
            rw [← map_mul, ← map_mul, ← map_add]; congr 1; norm_num
          have hb : PowerSeries.C (4 / 3 : ℚ) * PowerSeries.C (13 / 16) - PowerSeries.C (1 / 4) =
              PowerSeries.C (4 / 3) * PowerSeries.C (5 / 8) := by
            rw [← map_mul, ← map_sub, ← map_mul]; congr 1; norm_num
          linear_combination -PowerSeries.X ^ 2 * ha + PowerSeries.X * beta * hb
      _ = (1 - PowerSeries.X) * PowerSeries.X * PowerSeries.C (1 / 4) := by
          rw [beta_sq, mul_zero, add_zero]
  have hne : (1 - PowerSeries.X) * PowerSeries.X ≠ (0 : PowerSeries ℚ) := by
    intro h0
    have := congrArg (PowerSeries.coeff 1) h0
    simp [sub_mul] at this
  exact mul_left_cancel₀ hne hprod

lemma V1_eq : (1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) * V1 = PowerSeries.C (3 / 64) := by
  have hprod : PowerSeries.X ^ 2 * ((1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) * V1) =
      PowerSeries.X ^ 2 * PowerSeries.C (3 / 64) := by
    calc PowerSeries.X ^ 2 * ((1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) * V1)
        = (1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) * (PowerSeries.X ^ 2 * V1) := by ring
      _ = (1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) * (PowerSeries.C (4 / 3) * beta) := by
          rw [beta_eq_V1]
      _ = PowerSeries.X ^ 2 * PowerSeries.C (3 / 64) -
            PowerSeries.C (4 / 3) * (beta ^ 2 - (1 - PowerSeries.C (5 / 8) * PowerSeries.X) * beta +
              PowerSeries.C (9 / 256) * PowerSeries.X ^ 2) := by
          have ha : PowerSeries.C (4 / 3 : ℚ) * PowerSeries.C (9 / 256) = PowerSeries.C (3 / 64) := by
            rw [← map_mul]; congr 1; norm_num
          linear_combination PowerSeries.X ^ 2 * ha
      _ = PowerSeries.X ^ 2 * PowerSeries.C (3 / 64) := by rw [beta_sq, mul_zero, sub_zero]
  have hne : (PowerSeries.X : PowerSeries ℚ) ^ 2 ≠ 0 := by
    intro h0; have := congrArg (PowerSeries.coeff 2) h0; simp at this
  exact mul_left_cancel₀ hne hprod

lemma V0_eq : (1 - PowerSeries.C (9 / 16) * PowerSeries.X - beta) * V0 = PowerSeries.C (1 / 12) := by
  have hprod : PowerSeries.X ^ 2 * ((1 - PowerSeries.C (9 / 16) * PowerSeries.X - beta) * V0) =
      PowerSeries.X ^ 2 * PowerSeries.C (1 / 12) := by
    rw [V0_eq_V1, v_zero]
    have hV1 := V1_eq
    have hbeta : PowerSeries.X ^ 2 * V1 = PowerSeries.C (4 / 3) * beta := beta_eq_V1.symm
    have h1 : PowerSeries.C (1 / 12 : ℚ) * PowerSeries.C (9 / 16) = PowerSeries.C (3 / 64) := by
      rw [← map_mul]; congr 1; norm_num
    have h3 : (PowerSeries.C (5 / 8 : ℚ) - PowerSeries.C (9 / 16)) * PowerSeries.X =
        PowerSeries.C (1 / 16) * PowerSeries.X := by
      rw [← map_sub]; congr 1; norm_num
    have hc : PowerSeries.C (1 / 16 : ℚ) * PowerSeries.C (4 / 3) = PowerSeries.C (1 / 12) := by
      rw [← map_mul]; congr 1; norm_num
    calc PowerSeries.X ^ 2 * ((1 - PowerSeries.C (9 / 16) * PowerSeries.X - beta) *
            (PowerSeries.C (1 / 12) + PowerSeries.X * V1))
        = PowerSeries.X ^ 2 * PowerSeries.C (1 / 12) -
            PowerSeries.X ^ 3 * PowerSeries.C (3 / 64) -
            PowerSeries.C (1 / 12) * beta * PowerSeries.X ^ 2 +
            PowerSeries.X ^ 3 * ((1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) * V1 +
              PowerSeries.C (1 / 16) * PowerSeries.X * V1) := by
          linear_combination -PowerSeries.X ^ 3 * h1 + PowerSeries.X ^ 3 * V1 * h3
      _ = PowerSeries.X ^ 2 * PowerSeries.C (1 / 12) := by
          linear_combination PowerSeries.X ^ 3 * hV1 +
            PowerSeries.X ^ 2 * PowerSeries.C (1 / 16) * hbeta +
            PowerSeries.X ^ 2 * beta * hc
  have hne : (PowerSeries.X : PowerSeries ℚ) ^ 2 ≠ 0 := by
    intro h0; have := congrArg (PowerSeries.coeff 2) h0; simp at this
  exact mul_left_cancel₀ hne hprod

lemma U0_ode_beta :
    let E1 := (1 - PowerSeries.C (3 / 4) * PowerSeries.X) * U0 - PowerSeries.C (1 / 3)
    (1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) * E1 -
      PowerSeries.C (3 / 64) * PowerSeries.X ^ 2 * U0 = 0 := by
  intro E1
  have hU0 : (1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) * U0 =
      PowerSeries.C (1 / 3) * (1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) +
        PowerSeries.C (1 / 4) * PowerSeries.X := by
    rw [U0_eq_U1]; linear_combination PowerSeries.X * U1_eq
  have hE1 : (1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) * E1 =
      PowerSeries.C (1 / 4) * PowerSeries.X * beta + PowerSeries.C (1 / 64) * PowerSeries.X ^ 2 := by
    have hE : E1 = -PowerSeries.C (1 / 4) * PowerSeries.X +
        PowerSeries.X * (1 - PowerSeries.C (3 / 4) * PowerSeries.X) * U1 := by
      dsimp [E1]; rw [U0_eq_U1]
      have ha : PowerSeries.C (3 / 4 : ℚ) * PowerSeries.C (1 / 3) = PowerSeries.C (1 / 4) := by
        rw [← map_mul]; congr 1; norm_num
      linear_combination -PowerSeries.X * ha
    have ha : PowerSeries.C (1 / 4 : ℚ) * PowerSeries.C (13 / 16) -
        PowerSeries.C (1 / 4) * PowerSeries.C (3 / 4) = PowerSeries.C (1 / 64) := by
      rw [← map_mul, ← map_mul, ← map_sub]; congr 1; norm_num
    rw [hE]
    linear_combination PowerSeries.X * (1 - PowerSeries.C (3 / 4) * PowerSeries.X) * U1_eq +
      PowerSeries.X ^ 2 * ha
  have hmul : (1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) *
      ((1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) * E1 -
        PowerSeries.C (3 / 64) * PowerSeries.X ^ 2 * U0) = 0 := by
    have hc1 : PowerSeries.C (3 / 64 : ℚ) * PowerSeries.C (1 / 3) = PowerSeries.C (1 / 64) := by
      rw [← map_mul]; congr 1; norm_num
    have hc2 : PowerSeries.C (1 / 64 : ℚ) * PowerSeries.C (5 / 8) -
        PowerSeries.C (3 / 64) * PowerSeries.C (1 / 3) * PowerSeries.C (13 / 16) +
        PowerSeries.C (3 / 64) * PowerSeries.C (1 / 4) -
        PowerSeries.C (1 / 4) * PowerSeries.C (9 / 256) = 0 := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add, ← map_sub,
          ← map_zero PowerSeries.C]
      congr 1; norm_num
    calc (1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) *
          ((1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) * E1 -
            PowerSeries.C (3 / 64) * PowerSeries.X ^ 2 * U0)
        = (1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) *
            ((1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) * E1) -
            PowerSeries.C (3 / 64) * PowerSeries.X ^ 2 *
              ((1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) * U0) := by ring
      _ = (1 - PowerSeries.C (5 / 8) * PowerSeries.X - beta) *
            (PowerSeries.C (1 / 4) * PowerSeries.X * beta + PowerSeries.C (1 / 64) * PowerSeries.X ^ 2) -
            PowerSeries.C (3 / 64) * PowerSeries.X ^ 2 *
              (PowerSeries.C (1 / 3) * (1 - PowerSeries.C (13 / 16) * PowerSeries.X - beta) +
                PowerSeries.C (1 / 4) * PowerSeries.X) := by rw [hE1, hU0]
      _ = -(PowerSeries.C (1 / 4) * PowerSeries.X) *
            (beta ^ 2 - (1 - PowerSeries.C (5 / 8) * PowerSeries.X) * beta +
              PowerSeries.C (9 / 256) * PowerSeries.X ^ 2) := by
          linear_combination -PowerSeries.X ^ 2 * hc1 - PowerSeries.X ^ 3 * hc2 +
            PowerSeries.X ^ 2 * beta * hc1
      _ = 0 := by rw [beta_sq, mul_zero]
  have hne : (1 - PowerSeries.C (13 / 16 : ℚ) * PowerSeries.X - beta) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at this
    simp only [map_sub, map_mul, map_one, map_zero, PowerSeries.constantCoeff_X, mul_zero,
      sub_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_beta] at this
    norm_num at this
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-! ## Section 4: Orthogonal polynomials & Hankel determinant evaluations -/

noncomputable def Qrec (c₁ b₂ : ℚ) : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => 1 - Polynomial.C c₁ * Polynomial.X
  | n + 2 =>
      (1 - Polynomial.C (5 / 8) * Polynomial.X) * Qrec c₁ b₂ (n + 1) -
        Polynomial.C (if n = 0 then b₂ else 9 / 256) * Polynomial.X ^ 2 * Qrec c₁ b₂ n

noncomputable def Rrec (c₁ : ℚ) : ℕ → Polynomial ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      (1 - Polynomial.C (5 / 8) * Polynomial.X) * Rrec c₁ (n + 1) -
        Polynomial.C (9 / 256) * Polynomial.X ^ 2 * Rrec c₁ n

lemma natDegree_Qrec_le (c₁ b₂ : ℚ) : ∀ n, (Qrec c₁ b₂ n).natDegree ≤ n
  | 0 => by simp [Qrec]
  | 1 => by
      dsimp [Qrec]
      exact (Polynomial.natDegree_sub_le _ _).trans (by
        simp; exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp))
  | n + 2 => by
      dsimp [Qrec]
      have h1 := natDegree_Qrec_le c₁ b₂ (n + 1)
      have h2 := natDegree_Qrec_le c₁ b₂ n
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hd : (1 - Polynomial.C (5 / 8 : ℚ) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        omega
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hd : (Polynomial.C (if n = 0 then b₂ else 9 / 256 : ℚ) * Polynomial.X ^ 2).natDegree ≤ 2 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        omega

lemma coeff_zero_Qrec (c₁ b₂ : ℚ) : ∀ n, (Qrec c₁ b₂ n).coeff 0 = 1
  | 0 => by simp [Qrec]
  | 1 => by simp [Qrec]
  | n + 2 => by
      dsimp [Qrec]
      have h1 := coeff_zero_Qrec c₁ b₂ (n + 1)
      simp [Polynomial.coeff_X_pow, h1]

lemma natDegree_Rrec_lt (c₁ : ℚ) : ∀ n, 1 ≤ n → (Rrec c₁ n).natDegree < n
  | 0, h => by omega
  | 1, _ => by simp [Rrec]
  | 2, _ => by
      simp only [Rrec, mul_one, mul_zero, sub_zero]
      exact (Polynomial.natDegree_sub_le _ _).trans_lt (by simp)
  | n + 3, _ => by
      rw [Rrec]
      have h1 := natDegree_Rrec_lt c₁ (n + 1 + 1) (by omega)
      have h2 := natDegree_Rrec_lt c₁ (n + 1) (by omega)
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have hd : (1 - Polynomial.C (5 / 8 : ℚ) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        omega
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have hd : (Polynomial.C (9 / 256 : ℚ) * Polynomial.X ^ 2).natDegree ≤ 2 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        omega

lemma Qrec_mul_series {S : PowerSeries ℚ} {a₀ c₁ b₂ : ℚ}
    (h1 : ((1 - PowerSeries.C (5 / 8) * PowerSeries.X) *
      ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * S - PowerSeries.C a₀) -
      PowerSeries.C b₂ * PowerSeries.X ^ 2 * S) =
      beta * ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * S - PowerSeries.C a₀)) :
    ∀ n, 1 ≤ n →
      (Qrec c₁ b₂ n : PowerSeries ℚ) * S - PowerSeries.C a₀ * (Rrec c₁ n : PowerSeries ℚ) =
        beta ^ (n - 1) * ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * S - PowerSeries.C a₀) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases m with _ | _ | m
      · simp [Rrec]
      · dsimp [Qrec, Rrec]
        simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_C,
          Polynomial.coe_X, Polynomial.coe_pow]
        have hstep := h1
        dsimp [Qrec] at hstep ⊢
        simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X] at hstep ⊢
        linear_combination hstep
      · have ih1 := ih (m + 1) (by omega) (by omega)
        have ih2 := ih m (by omega) (by omega)
        have hQ3 : Qrec c₁ b₂ (m + 1 + 1 + 1) =
            (1 - Polynomial.C (5 / 8) * Polynomial.X) * Qrec c₁ b₂ (m + 1 + 1) -
              Polynomial.C (9 / 256) * Polynomial.X ^ 2 * Qrec c₁ b₂ (m + 1) := by
          rw [Qrec]; simp
        have hR3 : Rrec c₁ (m + 1 + 1 + 1) =
            (1 - Polynomial.C (5 / 8) * Polynomial.X) * Rrec c₁ (m + 1 + 1) -
              Polynomial.C (9 / 256) * Polynomial.X ^ 2 * Rrec c₁ (m + 1) := rfl
        rw [hQ3, hR3]
        simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_C,
          Polynomial.coe_X, Polynomial.coe_pow]
        have hpow : beta ^ (m + 2) = (1 - PowerSeries.C (5 / 8) * PowerSeries.X) * beta ^ (m + 1) -
            PowerSeries.C (9 / 256) * PowerSeries.X ^ 2 * beta ^ m := by
          have hb := beta_sq
          linear_combination beta ^ m * hb
        simp only [Nat.add_sub_cancel] at ih1 ih2 ⊢
        rw [hpow]
        linear_combination (1 - PowerSeries.C (5 / 8) * PowerSeries.X) * ih1 -
          PowerSeries.C (9 / 256) * PowerSeries.X ^ 2 * ih2

lemma coeff_lt_beta_pow : ∀ n k, k < 2 * n → PowerSeries.coeff k (beta ^ n) = 0
  | 0, k, hk => by omega
  | n + 1, k, hk => by
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      by_cases h1 : j < 2 * n
      · rw [coeff_lt_beta_pow n j h1, zero_mul]
      · have hk2 : k - j < 2 := by omega
        have : k - j = 0 ∨ k - j = 1 := by omega
        rcases this with h0 | h1'
        · rw [h0, coeff_zero_beta, mul_zero]
        · rw [h1', coeff_one_beta, mul_zero]

lemma coeff_two_mul_beta_pow : ∀ n, PowerSeries.coeff (2 * n) (beta ^ n) = (9 / 256) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsum : ∑ x ∈ Finset.range (2 * (n + 1) + 1),
          PowerSeries.coeff x (beta ^ n) * PowerSeries.coeff (2 * (n + 1) - x) beta =
          PowerSeries.coeff (2 * n) (beta ^ n) * PowerSeries.coeff (2 * (n + 1) - 2 * n) beta := by
        refine Finset.sum_eq_single (2 * n) ?_ ?_
        · intro x hx hne
          rw [Finset.mem_range] at hx
          by_cases hx1 : x < 2 * n
          · rw [coeff_lt_beta_pow n x hx1, zero_mul]
          · have : 2 * (n + 1) - x = 0 ∨ 2 * (n + 1) - x = 1 := by omega
            rcases this with h0 | h1
            · rw [h0, coeff_zero_beta, mul_zero]
            · rw [h1, coeff_one_beta, mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      rw [show 2 * (n + 1) - 2 * n = 2 by omega] at hsum
      rw [hsum, coeff_two_mul_beta_pow n, coeff_two_beta]

lemma coeff_Qrec_mul_series {seq : ℕ → ℚ} {a₀ c₁ b₂ d₁ : ℚ}
    (hS : (1 - PowerSeries.C (5 / 8) * PowerSeries.X) *
      ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀) -
      PowerSeries.C b₂ * PowerSeries.X ^ 2 * PowerSeries.mk seq =
      beta * ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀))
    (hc0 : PowerSeries.coeff 0 ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀) = 0)
    (hc1 : PowerSeries.coeff 1 ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀) = 0)
    (hc2 : PowerSeries.coeff 2 ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀) = d₁) :
    ∀ n m, m ≤ n →
      ∑ j ∈ Finset.range (n + 1), (Qrec c₁ b₂ n).coeff (n - j) * seq (m + j) =
        if m < n then 0 else if n = 0 then seq 0 else (9 / 256) ^ (n - 1) * d₁ := by
  intro n m hm
  have hconv : ∑ j ∈ Finset.range (n + 1), (Qrec c₁ b₂ n).coeff (n - j) * seq (m + j) =
      PowerSeries.coeff (n + m) ((Qrec c₁ b₂ n : PowerSeries ℚ) * PowerSeries.mk seq) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : ∑ x ∈ Finset.range (n + m + 1),
        PowerSeries.coeff x (Qrec c₁ b₂ n : PowerSeries ℚ) * PowerSeries.coeff (n + m - x) (PowerSeries.mk seq) =
        ∑ x ∈ Finset.range (n + 1),
          (Qrec c₁ b₂ n).coeff x * seq (n + m - x) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ n + m + 1))]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
      · intro x hx1 hx2
        rw [Finset.mem_range] at hx1 hx2
        have hgt : (Qrec c₁ b₂ n).natDegree < x := lt_of_le_of_lt (natDegree_Qrec_le c₁ b₂ n) (by omega)
        rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    rw [hsplit]
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro x hx; rw [Finset.mem_range] at hx; refine ⟨n - x, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_range] at hj; congr 2; omega
  rw [hconv]
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · have hm0 : m = 0 := by omega
    subst hm0; simp [Qrec]
  · have hQ := Qrec_mul_series hS n hn
    have hQ' : (Qrec c₁ b₂ n : PowerSeries ℚ) * PowerSeries.mk seq =
        PowerSeries.C a₀ * (Rrec c₁ n : PowerSeries ℚ) +
          beta ^ (n - 1) * ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀) := by
      linear_combination hQ
    rw [hQ', map_add]
    have hR0 : PowerSeries.coeff (n + m) (PowerSeries.C a₀ * (Rrec c₁ n : PowerSeries ℚ)) = 0 := by
      rw [PowerSeries.coeff_C_mul, Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_Rrec_lt c₁ n hn) (by omega)),
          mul_zero]
    rw [hR0, zero_add]
    let E := (Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀
    have hE_lt : ∀ k, k < 2 → PowerSeries.coeff k E = 0 := fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> assumption
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    by_cases hmn : m < n
    · simp only [hmn, ↓reduceIte]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_range] at hx
      by_cases hx1 : x < 2 * (n - 1)
      · rw [coeff_lt_beta_pow (n - 1) x hx1, zero_mul]
      · have hlt : n + m - x < 2 := by omega
        rw [hE_lt (n + m - x) hlt, mul_zero]
    · have hmeq : m = n := by omega
      rw [hmeq]
      have hne0 : n ≠ 0 := by omega
      simp only [lt_irrefl, ↓reduceIte, hne0]
      have hsum : ∑ x ∈ Finset.range (n + n + 1),
          PowerSeries.coeff x (beta ^ (n - 1)) * PowerSeries.coeff (n + n - x) E =
          PowerSeries.coeff (2 * (n - 1)) (beta ^ (n - 1)) * PowerSeries.coeff (n + n - 2 * (n - 1)) E := by
        refine Finset.sum_eq_single (2 * (n - 1)) ?_ ?_
        · intro x hx hne
          rw [Finset.mem_range] at hx
          by_cases hx1 : x < 2 * (n - 1)
          · rw [coeff_lt_beta_pow (n - 1) x hx1, zero_mul]
          · have hlt : n + n - x < 2 := by omega
            rw [hE_lt (n + n - x) hlt, mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      rw [hsum, show n + n - 2 * (n - 1) = 2 by omega, coeff_two_mul_beta_pow, hc2]

lemma hankel_eval_and_posDef {seq : ℕ → ℚ} {c₁ b₂ a₀ d₁ : ℚ}
    (ha₀ : 0 < seq 0) (hd₁ : 0 < d₁)
    (hS : (1 - PowerSeries.C (5 / 8) * PowerSeries.X) *
      ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀) -
      PowerSeries.C b₂ * PowerSeries.X ^ 2 * PowerSeries.mk seq =
      beta * ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀))
    (hc0 : PowerSeries.coeff 0 ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀) = 0)
    (hc1 : PowerSeries.coeff 1 ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀) = 0)
    (hc2 : PowerSeries.coeff 2 ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C a₀) = d₁) :
    ∀ k : ℕ,
      ((Matrix.of fun i j : Fin k => seq (i.val + j.val)).det =
        ∏ n ∈ Finset.range k, (if n = 0 then seq 0 else (9 / 256) ^ (n - 1) * d₁)) ∧
      (∀ (m r : ℕ), 2 * m + r ≤ k →
        0 < (Matrix.of fun i j : Fin r => seq (2 * m + i.val + j.val)).det) := by
  intro k
  let d : ℕ → ℚ := fun n => if n = 0 then seq 0 else (9 / 256) ^ (n - 1) * d₁
  have hd_pos : ∀ n, 0 < d n := fun n => by dsimp [d]; split_ifs <;> positivity
  let L : Matrix (Fin k) (Fin k) ℚ :=
    Matrix.of fun i j => if j.val ≤ i.val then (Qrec c₁ b₂ i.val).coeff (i.val - j.val) else 0
  let M : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => seq (i.val + j.val)
  have hL_tri : L.IsLowerTriangular := fun i j hij => by
    have hlt : i.val < j.val := hij
    dsimp [L]; rw [if_neg (by omega)]
  have hL_diag : ∀ i : Fin k, L i i = 1 := fun i => by
    dsimp [L]; rw [if_pos le_rfl, Nat.sub_self, coeff_zero_Qrec]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_eq_one fun i _ => hL_diag i
  have hsum : ∀ p q : Fin k, q.val ≤ p.val →
      ∑ a : Fin k, L p a * seq (a.val + q.val) =
        if q.val < p.val then 0 else d p.val := by
    intro p q hqp
    have hsub : ∑ a : Fin k, L p a * seq (a.val + q.val) =
        ∑ a ∈ Finset.range (p.val + 1), (Qrec c₁ b₂ p.val).coeff (p.val - a) * seq (q.val + a) := by
      rw [Finset.sum_fin_eq_sum_range]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : p.val + 1 ≤ k))]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx
        have hxk : x < k := by omega
        simp only [hxk, ↓reduceDIte, L, Matrix.of_apply]
        rw [if_pos (by omega), add_comm x q.val]
      · intro x hx1 hx2
        rw [Finset.mem_range] at hx1 hx2
        simp only [hx1, ↓reduceDIte, L, Matrix.of_apply]
        rw [if_neg (by omega), zero_mul]
    rw [hsub, coeff_Qrec_mul_series hS hc0 hc1 hc2 p.val q.val hqp]
  have hLML_entry : ∀ i j : Fin k, j.val ≤ i.val →
      (L * M * Lᵀ) i j = if i = j then d i.val else 0 := by
    intro i j hji
    have h1 : (L * M * Lᵀ) i j = ∑ q : Fin k, L j q * (∑ p : Fin k, L i p * seq (p.val + q.val)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, M,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
    rw [h1]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      refine (Finset.sum_eq_single i ?_ ?_).trans ?_
      · intro q _ hq
        by_cases hqi : q.val ≤ i.val
        · have hlt : q.val < i.val := lt_of_le_of_ne hqi (fun h => hq (Fin.ext h))
          rw [hsum i q hqi, if_pos hlt, mul_zero]
        · dsimp [L]; rw [if_neg hqi, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [hL_diag i, one_mul, hsum i i le_rfl, if_neg (lt_irrefl _)]
    · rw [if_neg hij]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hqj : q.val ≤ j.val
      · have hlt : q.val < i.val := lt_of_le_of_lt hqj (lt_of_le_of_ne hji (fun h => hij (Fin.ext h.symm)))
        rw [hsum i q (le_trans hqj hji), if_pos hlt, mul_zero]
      · dsimp [L]; rw [if_neg hqj, zero_mul]
  have hLML : L * M * Lᵀ = Matrix.diagonal (fun i : Fin k => d i.val) := by
    have hsym : (L * M * Lᵀ)ᵀ = L * M * Lᵀ := by
      have hM : Mᵀ = M := by ext a b; simp [M, add_comm]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM, mul_assoc]
    ext i j
    rw [Matrix.diagonal_apply]
    by_cases hji : j.val ≤ i.val
    · exact hLML_entry i j hji
    · have hij : i.val ≤ j.val := by omega
      have hne : j ≠ i := fun h => hji (by rw [h])
      have hne' : i ≠ j := hne.symm
      rw [if_neg hne']
      calc (L * M * Lᵀ) i j = (L * M * Lᵀ)ᵀ j i := rfl
        _ = (L * M * Lᵀ) j i := by rw [hsym]
        _ = 0 := by rw [hLML_entry j i hij, if_neg hne]
  refine ⟨?_, ?_⟩
  · have hdet := congrArg Matrix.det hLML
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one,
        Matrix.det_diagonal] at hdet
    exact hdet.trans (Fin.prod_univ_eq_prod_range d k)
  · intro m r hmr
    let emb : Fin r → Fin k := fun i => ⟨m + i.val, by omega⟩
    have hemb : Function.Injective emb := fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [emb] at this; omega)
    let M_sub : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => seq (2 * m + i.val + j.val)
    have hMsub : M_sub = M.submatrix emb emb := by
      ext i j; simp [M_sub, M, emb]; ring_nf
    let φ : ℚ →+* ℝ := Rat.castHom ℝ
    let Lℝ : Matrix (Fin k) (Fin k) ℝ := L.map φ
    let Mℝ : Matrix (Fin k) (Fin k) ℝ := M.map φ
    let Dℝ : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i : Fin k => (d i.val : ℝ))
    have hLℝ_det : Lℝ.det = 1 := by
      have := RingHom.map_det φ L
      rw [hL_det, map_one] at this
      exact this.symm
    have hLMLℝ : Lℝ * Mℝ * Lℝᵀ = Dℝ := by
      have hmap := congrArg (Matrix.map · φ) hLML
      simp only [Matrix.map_mul, Matrix.transpose_map] at hmap
      have hD : Dℝ = Matrix.map (Matrix.diagonal fun i : Fin k => d i.val) φ := by
        ext i j; by_cases h : i = j <;> simp [Dℝ, Matrix.diagonal_apply, Matrix.map_apply, φ, h]
      rw [hD, ← hmap]
    have hunit : IsUnit Lℝᵀ.det := by
      rw [Matrix.det_transpose, hLℝ_det]; exact isUnit_one
    let Linv := Lℝᵀ⁻¹
    have hLinv_mul : Linv * Lℝᵀ = 1 := Matrix.nonsing_inv_mul _ hunit
    have hMℝ_eq : Mℝ = (Lℝ⁻¹) * Dℝ * Linv := by
      have hunitL : IsUnit Lℝ.det := by rw [hLℝ_det]; exact isUnit_one
      have hLmul : Lℝ⁻¹ * Lℝ = 1 := Matrix.nonsing_inv_mul _ hunitL
      calc Mℝ = (Lℝ⁻¹ * Lℝ) * Mℝ * (Lℝᵀ * Linv) := by
              rw [hLmul, one_mul, Matrix.mul_nonsing_inv _ hunit, mul_one]
        _ = Lℝ⁻¹ * (Lℝ * Mℝ * Lℝᵀ) * Linv := by simp only [mul_assoc]
        _ = Lℝ⁻¹ * Dℝ * Linv := by rw [hLMLℝ]
    have hPD : (M_sub.map φ).PosDef := by
      refine ⟨?_, ?_⟩
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.map_apply, M_sub, Matrix.of_apply, star_trivial]
        congr 2
        omega
      · intro x hx
        let y : Fin k → ℝ := Function.extend emb x 0
        have hy : y ≠ 0 := by
          intro hy0
          apply hx
          ext i
          have := congrFun hy0 (emb i)
          simpa [y, hemb.extend_apply] using this
        let z : Fin k → ℝ := Linv *ᵥ y
        have hz : z ≠ 0 := by
          intro hz0
          apply hy
          calc y = (Lℝᵀ * Linv) *ᵥ y := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
            _ = Lℝᵀ *ᵥ z := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hz0, Matrix.mulVec_zero]
        have hdot : star x ⬝ᵥ ((M_sub.map φ) *ᵥ x) = ∑ i : Fin k, (d i.val : ℝ) * (z i) ^ 2 := by
          have hxy : star x ⬝ᵥ ((M_sub.map φ) *ᵥ x) = y ⬝ᵥ (Mℝ *ᵥ y) := by
            rw [hMsub]
            simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_map, Matrix.submatrix_apply,
              RCLike.star_def, conj_trivial]
            have hsum_y : ∀ a : Fin k, (∑ b : Fin k, Mℝ a b * y b) = ∑ j : Fin r, Mℝ a (emb j) * x j := by
              intro a
              have h1 : ∑ j : Fin r, Mℝ a (emb j) * x j = ∑ b ∈ Finset.univ.image emb, Mℝ a b * y b := by
                rw [Finset.sum_image (fun u _ v _ h => hemb h)]
                refine Finset.sum_congr rfl fun j _ => by simp [y, hemb.extend_apply]
              rw [h1]
              refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
              intro b _ hb
              have hnb : ¬ ∃ j, emb j = b := by
                intro ⟨j, hj⟩; exact hb (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
              have hy0 : y b = 0 := Function.extend_apply' _ _ _ hnb
              rw [hy0, mul_zero]
            have hsum_y' : (∑ a : Fin k, y a * ∑ b : Fin k, Mℝ a b * y b) =
                ∑ i : Fin r, x i * ∑ j : Fin r, Mℝ (emb i) (emb j) * x j := by
              have h1 : ∑ i : Fin r, x i * ∑ j : Fin r, Mℝ (emb i) (emb j) * x j =
                  ∑ a ∈ Finset.univ.image emb, y a * ∑ b : Fin k, Mℝ a b * y b := by
                rw [Finset.sum_image (fun u _ v _ h => hemb h)]
                refine Finset.sum_congr rfl fun i _ => by simp [y, hemb.extend_apply, hsum_y]
              rw [h1]
              refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
              intro a _ ha
              have hna : ¬ ∃ i, emb i = a := by
                intro ⟨i, hi⟩; exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
              have hy0 : y a = 0 := Function.extend_apply' _ _ _ hna
              rw [hy0, zero_mul]
            exact hsum_y'.symm
          rw [hxy, hMℝ_eq, mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          change y ⬝ᵥ (Lℝ⁻¹ *ᵥ (Dℝ *ᵥ z)) = _
          have hL_T : (Lℝ⁻¹)ᵀ = Linv := by
            have hsym_inv : Lℝᵀ * (Lℝ⁻¹)ᵀ = 1 := by
              rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (by rw [hLℝ_det]; exact isUnit_one),
                  Matrix.transpose_one]
            calc (Lℝ⁻¹)ᵀ = (Linv * Lℝᵀ) * (Lℝ⁻¹)ᵀ := by rw [hLinv_mul, one_mul]
              _ = Linv * (Lℝᵀ * (Lℝ⁻¹)ᵀ) := by rw [mul_assoc]
              _ = Linv := by rw [hsym_inv, mul_one]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL_T]
          simp only [dotProduct, Dℝ, Matrix.mulVec_diagonal, z]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hfins : (x.sum fun i xi => x.sum fun j xj => star xi * (M_sub.map φ) i j * xj) =
            star (⇑x) ⬝ᵥ ((M_sub.map φ) *ᵥ ⇑x) := by
          simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        rw [hfins, hdot]
        refine Finset.sum_pos' (fun i _ => by have := hd_pos i.val; positivity) ?_
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, z i₀ ≠ 0 := by
          by_contra h; push_neg at h; exact hz (funext h)
        exact ⟨i₀, Finset.mem_univ _, mul_pos (by exact_mod_cast hd_pos i₀.val) (sq_pos_of_ne_zero hi₀)⟩
    have hdet_pos : 0 < (M_sub.map φ).det := hPD.det_pos
    have hmapdet : φ M_sub.det = (M_sub.map φ).det := by
      simpa using RingHom.map_det φ M_sub
    have hdet_r : (0 : ℝ) < (M_sub.det : ℝ) := by
      change (0 : ℝ) < φ M_sub.det
      rw [hmapdet]
      exact hdet_pos
    exact_mod_cast hdet_r

noncomputable def HU (m k : ℕ) : ℚ := (Matrix.of fun i j : Fin k => u (m + i.val + j.val)).det
noncomputable def HV (m k : ℕ) : ℚ := (Matrix.of fun i j : Fin k => v (m + i.val + j.val)).det

lemma HU_zero (m : ℕ) : HU m 0 = 1 := by simp [HU]
lemma HV_zero (m : ℕ) : HV m 0 = 1 := by simp [HV]
lemma HU_one (m : ℕ) : HU m 1 = u m := by simp [HU]
lemma HV_one (m : ℕ) : HV m 1 = v m := by simp [HV]

lemma U0_series_cond :
    (1 - PowerSeries.C (5 / 8) * PowerSeries.X) *
      ((Qrec (3 / 4) (3 / 64) 1 : PowerSeries ℚ) * PowerSeries.mk u - PowerSeries.C (1 / 3)) -
      PowerSeries.C (3 / 64) * PowerSeries.X ^ 2 * PowerSeries.mk u =
      beta * ((Qrec (3 / 4) (3 / 64) 1 : PowerSeries ℚ) * PowerSeries.mk u - PowerSeries.C (1 / 3)) := by
  have h := U0_ode_beta
  dsimp [Qrec]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have hU : PowerSeries.mk u = U0 := rfl
  rw [hU]
  linear_combination h

lemma U1_series_cond :
    (1 - PowerSeries.C (5 / 8) * PowerSeries.X) *
      ((Qrec (13 / 16) (9 / 256) 1 : PowerSeries ℚ) * PowerSeries.mk (fun k => u (k + 1)) -
        PowerSeries.C (1 / 4)) -
      PowerSeries.C (9 / 256) * PowerSeries.X ^ 2 * PowerSeries.mk (fun k => u (k + 1)) =
      beta * ((Qrec (13 / 16) (9 / 256) 1 : PowerSeries ℚ) * PowerSeries.mk (fun k => u (k + 1)) -
        PowerSeries.C (1 / 4)) := by
  have hU : PowerSeries.mk (fun k => u (k + 1)) = U1 := rfl
  dsimp [Qrec]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, hU]
  have heq : (1 - PowerSeries.C (13 / 16) * PowerSeries.X) * U1 - PowerSeries.C (1 / 4) = beta * U1 := by
    linear_combination U1_eq
  rw [heq]
  linear_combination -U1 * beta_sq

lemma V0_series_cond :
    (1 - PowerSeries.C (5 / 8) * PowerSeries.X) *
      ((Qrec (9 / 16) (9 / 256) 1 : PowerSeries ℚ) * PowerSeries.mk v - PowerSeries.C (1 / 12)) -
      PowerSeries.C (9 / 256) * PowerSeries.X ^ 2 * PowerSeries.mk v =
      beta * ((Qrec (9 / 16) (9 / 256) 1 : PowerSeries ℚ) * PowerSeries.mk v - PowerSeries.C (1 / 12)) := by
  have hV : PowerSeries.mk v = V0 := rfl
  dsimp [Qrec]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, hV]
  have heq : (1 - PowerSeries.C (9 / 16) * PowerSeries.X) * V0 - PowerSeries.C (1 / 12) = beta * V0 := by
    linear_combination V0_eq
  rw [heq]
  linear_combination -V0 * beta_sq

lemma V1_series_cond :
    (1 - PowerSeries.C (5 / 8) * PowerSeries.X) *
      ((Qrec (5 / 8) (9 / 256) 1 : PowerSeries ℚ) * PowerSeries.mk (fun k => v (k + 1)) -
        PowerSeries.C (3 / 64)) -
      PowerSeries.C (9 / 256) * PowerSeries.X ^ 2 * PowerSeries.mk (fun k => v (k + 1)) =
      beta * ((Qrec (5 / 8) (9 / 256) 1 : PowerSeries ℚ) * PowerSeries.mk (fun k => v (k + 1)) -
        PowerSeries.C (3 / 64)) := by
  have hV : PowerSeries.mk (fun k => v (k + 1)) = V1 := rfl
  dsimp [Qrec]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, hV]
  have heq : (1 - PowerSeries.C (5 / 8) * PowerSeries.X) * V1 - PowerSeries.C (3 / 64) = beta * V1 := by
    linear_combination V1_eq
  rw [heq]
  linear_combination -V1 * beta_sq

lemma u_two : u 2 = 13 / 64 := by
  have h := u_rec 1 le_rfl
  rw [u_one] at h; norm_num at h; linarith

lemma u_three : u 3 = 89 / 512 := by
  have h := u_rec 2 (by norm_num)
  rw [u_two, u_one] at h; norm_num at h; linarith

lemma u_four : u 4 = 2521 / 16384 := by
  have h := u_rec 3 (by norm_num)
  rw [u_three, u_two] at h; norm_num at h; linarith

lemma v_one : v 1 = 3 / 64 := by simp [v, u_one, u_two]; norm_num
lemma v_two : v 2 = 15 / 512 := by simp [v, u_two, u_three]; norm_num
lemma v_three : v 3 = 327 / 16384 := by simp [v, u_three, u_four]; norm_num

private lemma Qrec_hc (seq : ℕ → ℚ) (c₁ b₂ : ℚ) :
    PowerSeries.coeff 0 ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C (seq 0)) = 0 ∧
    PowerSeries.coeff 1 ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C (seq 0)) =
      seq 1 - c₁ * seq 0 ∧
    PowerSeries.coeff 2 ((Qrec c₁ b₂ 1 : PowerSeries ℚ) * PowerSeries.mk seq - PowerSeries.C (seq 0)) =
      seq 2 - c₁ * seq 1 := by
  dsimp [Qrec]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C,
    PowerSeries.coeff_mk, mul_zero, sub_zero]
  refine ⟨by simp, by simp, by simp⟩

lemma HU_zero_eval (k : ℕ) :
    HU 0 k = ∏ n ∈ Finset.range k, (if n = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n - 1) * (1 / 64)) := by
  have hq := Qrec_hc u (3 / 4) (3 / 64)
  rw [u_zero] at hq
  have h := (hankel_eval_and_posDef (seq := u) (c₁ := 3 / 4) (b₂ := 3 / 64) (a₀ := 1 / 3) (d₁ := 1 / 64)
    (by rw [u_zero]; norm_num) (by norm_num) U0_series_cond
    hq.1 (by rw [hq.2.1, u_one]; norm_num) (by rw [hq.2.2, u_one, u_two]; norm_num) k).1
  have hsub : (Matrix.of fun i j : Fin k => u (0 + i.val + j.val)) =
      Matrix.of fun i j : Fin k => u (i.val + j.val) := by
    ext i j; simp only [Matrix.of_apply]; exact congrArg u (by omega)
  have hprod : (∏ n ∈ Finset.range k, if n = 0 then u 0 else (9 / 256) ^ (n - 1) * (1 / 64)) =
      ∏ n ∈ Finset.range k, if n = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n - 1) * (1 / 64) := by
    refine Finset.prod_congr rfl fun n _ => ?_
    split_ifs <;> simp [u_zero]
  rw [hprod] at h
  simpa [HU, hsub] using h

lemma HU_one_eval (k : ℕ) :
    HU 1 k = ∏ n ∈ Finset.range k, (if n = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n - 1) * (9 / 1024)) := by
  have hq := Qrec_hc (fun j => u (j + 1)) (13 / 16) (9 / 256)
  rw [show u (0 + 1) = 1 / 4 from u_one] at hq
  have h := (hankel_eval_and_posDef (seq := fun j => u (j + 1)) (c₁ := 13 / 16) (b₂ := 9 / 256)
    (a₀ := 1 / 4) (d₁ := 9 / 1024) (by rw [u_one]; norm_num) (by norm_num) U1_series_cond
    hq.1 (by rw [hq.2.1, show 1 + 1 = 2 by rfl, u_two]; norm_num)
    (by rw [hq.2.2, show 2 + 1 = 3 by rfl, show 1 + 1 = 2 by rfl, u_two, u_three]; norm_num) k).1
  have hsub : (Matrix.of fun i j : Fin k => u (1 + i.val + j.val)) =
      Matrix.of fun i j : Fin k => u (i.val + j.val + 1) := by
    ext i j; simp only [Matrix.of_apply]; exact congrArg u (by omega)
  have hprod : (∏ n ∈ Finset.range k, if n = 0 then u (0 + 1) else (9 / 256) ^ (n - 1) * (9 / 1024)) =
      ∏ n ∈ Finset.range k, if n = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n - 1) * (9 / 1024) := by
    refine Finset.prod_congr rfl fun n _ => ?_
    split_ifs <;> simp [u_one]
  rw [hprod] at h
  simpa [HU, hsub] using h

lemma HV_zero_eval (k : ℕ) :
    HV 0 k = ∏ n ∈ Finset.range k, (if n = 0 then (1 / 12 : ℚ) else (9 / 256) ^ (n - 1) * (3 / 1024)) := by
  have hq := Qrec_hc v (9 / 16) (9 / 256)
  rw [v_zero] at hq
  have h := (hankel_eval_and_posDef (seq := v) (c₁ := 9 / 16) (b₂ := 9 / 256) (a₀ := 1 / 12) (d₁ := 3 / 1024)
    (by rw [v_zero]; norm_num) (by norm_num) V0_series_cond
    hq.1 (by rw [hq.2.1, v_one]; norm_num) (by rw [hq.2.2, v_one, v_two]; norm_num) k).1
  have hsub : (Matrix.of fun i j : Fin k => v (0 + i.val + j.val)) =
      Matrix.of fun i j : Fin k => v (i.val + j.val) := by
    ext i j; simp only [Matrix.of_apply]; exact congrArg v (by omega)
  have hprod : (∏ n ∈ Finset.range k, if n = 0 then v 0 else (9 / 256) ^ (n - 1) * (3 / 1024)) =
      ∏ n ∈ Finset.range k, if n = 0 then (1 / 12 : ℚ) else (9 / 256) ^ (n - 1) * (3 / 1024) := by
    refine Finset.prod_congr rfl fun n _ => ?_
    split_ifs <;> simp [v_zero]
  rw [hprod] at h
  simpa [HV, hsub] using h

lemma HV_one_eval (k : ℕ) :
    HV 1 k = ∏ n ∈ Finset.range k, (if n = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n - 1) * (27 / 16384)) := by
  have hq := Qrec_hc (fun j => v (j + 1)) (5 / 8) (9 / 256)
  rw [show v (0 + 1) = 3 / 64 from v_one] at hq
  have h := (hankel_eval_and_posDef (seq := fun j => v (j + 1)) (c₁ := 5 / 8) (b₂ := 9 / 256)
    (a₀ := 3 / 64) (d₁ := 27 / 16384) (by rw [v_one]; norm_num) (by norm_num) V1_series_cond
    hq.1 (by rw [hq.2.1, show 1 + 1 = 2 by rfl, v_two]; norm_num)
    (by rw [hq.2.2, show 2 + 1 = 3 by rfl, show 1 + 1 = 2 by rfl, v_two, v_three]; norm_num) k).1
  have hsub : (Matrix.of fun i j : Fin k => v (1 + i.val + j.val)) =
      Matrix.of fun i j : Fin k => v (i.val + j.val + 1) := by
    ext i j; simp only [Matrix.of_apply]; exact congrArg v (by omega)
  have hprod : (∏ n ∈ Finset.range k, if n = 0 then v (0 + 1) else (9 / 256) ^ (n - 1) * (27 / 16384)) =
      ∏ n ∈ Finset.range k, if n = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n - 1) * (27 / 16384) := by
    refine Finset.prod_congr rfl fun n _ => ?_
    split_ifs <;> simp [v_one]
  rw [hprod] at h
  simpa [HV, hsub] using h

lemma HU_pos (m k : ℕ) : 0 < HU m k := by
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm : m = 2 * r := by omega
    subst hm
    have hq := Qrec_hc u (3 / 4) (3 / 64)
    rw [u_zero] at hq
    have h := (hankel_eval_and_posDef (seq := u) (c₁ := 3 / 4) (b₂ := 3 / 64) (a₀ := 1 / 3) (d₁ := 1 / 64)
      (by rw [u_zero]; norm_num) (by norm_num) U0_series_cond
      hq.1 (by rw [hq.2.1, u_one]; norm_num) (by rw [hq.2.2, u_one, u_two]; norm_num)
      (2 * r + k)).2 r k le_rfl
    simpa [HU, add_assoc] using h
  · have hm : m = 2 * r + 1 := by omega
    subst hm
    have hq := Qrec_hc (fun j => u (j + 1)) (13 / 16) (9 / 256)
    rw [show u (0 + 1) = 1 / 4 from u_one] at hq
    have h := (hankel_eval_and_posDef (seq := fun j => u (j + 1)) (c₁ := 13 / 16) (b₂ := 9 / 256)
      (a₀ := 1 / 4) (d₁ := 9 / 1024) (by rw [u_one]; norm_num) (by norm_num) U1_series_cond
      hq.1 (by rw [hq.2.1, show 1 + 1 = 2 by rfl, u_two]; norm_num)
      (by rw [hq.2.2, show 2 + 1 = 3 by rfl, show 1 + 1 = 2 by rfl, u_two, u_three]; norm_num)
      (2 * r + k)).2 r k le_rfl
    have hsub : (Matrix.of fun i j : Fin k => u (2 * r + 1 + i.val + j.val)) =
        Matrix.of fun i j : Fin k => u (2 * r + i.val + j.val + 1) := by
      ext i j; simp only [Matrix.of_apply]; exact congrArg u (by omega)
    simpa [HU, hsub] using h

lemma HV_pos (m k : ℕ) : 0 < HV m k := by
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm : m = 2 * r := by omega
    subst hm
    have hq := Qrec_hc v (9 / 16) (9 / 256)
    rw [v_zero] at hq
    have h := (hankel_eval_and_posDef (seq := v) (c₁ := 9 / 16) (b₂ := 9 / 256) (a₀ := 1 / 12) (d₁ := 3 / 1024)
      (by rw [v_zero]; norm_num) (by norm_num) V0_series_cond
      hq.1 (by rw [hq.2.1, v_one]; norm_num) (by rw [hq.2.2, v_one, v_two]; norm_num)
      (2 * r + k)).2 r k le_rfl
    simpa [HV, add_assoc] using h
  · have hm : m = 2 * r + 1 := by omega
    subst hm
    have hq := Qrec_hc (fun j => v (j + 1)) (5 / 8) (9 / 256)
    rw [show v (0 + 1) = 3 / 64 from v_one] at hq
    have h := (hankel_eval_and_posDef (seq := fun j => v (j + 1)) (c₁ := 5 / 8) (b₂ := 9 / 256)
      (a₀ := 3 / 64) (d₁ := 27 / 16384) (by rw [v_one]; norm_num) (by norm_num) V1_series_cond
      hq.1 (by rw [hq.2.1, show 1 + 1 = 2 by rfl, v_two]; norm_num)
      (by rw [hq.2.2, show 2 + 1 = 3 by rfl, show 1 + 1 = 2 by rfl, v_two, v_three]; norm_num)
      (2 * r + k)).2 r k le_rfl
    have hsub : (Matrix.of fun i j : Fin k => v (2 * r + 1 + i.val + j.val)) =
        Matrix.of fun i j : Fin k => v (2 * r + i.val + j.val + 1) := by
      ext i j; simp only [Matrix.of_apply]; exact congrArg v (by omega)
    simpa [HV, hsub] using h

lemma boundary_R_id (s : ℕ) (hs : 1 ≤ s) :
    HU 0 s * HU 1 s = HV 1 (s - 1) * HV 0 s := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  clear hs
  induction n with
  | zero =>
      simp [HU_zero_eval, HU_one_eval, HV_zero_eval, HV_one_eval, Finset.prod_range_succ]; norm_num
  | succ n ih =>
      rw [Nat.add_sub_cancel] at ih ⊢
      have hU0 : HU 0 (n + 2) =
          HU 0 (n + 1) * (if n + 1 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (1 / 64)) := by
        rw [HU_zero_eval, Finset.prod_range_succ, ← HU_zero_eval]
      have hU1 : HU 1 (n + 2) =
          HU 1 (n + 1) * (if n + 1 = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (9 / 1024)) := by
        rw [HU_one_eval, Finset.prod_range_succ, ← HU_one_eval]
      have hV1 : HV 1 (n + 1) =
          HV 1 n * (if n = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n - 1) * (27 / 16384)) := by
        rw [HV_one_eval, Finset.prod_range_succ, ← HV_one_eval]
      have hV0 : HV 0 (n + 2) =
          HV 0 (n + 1) * (if n + 1 = 0 then (1 / 12 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (3 / 1024)) := by
        rw [HV_zero_eval, Finset.prod_range_succ, ← HV_zero_eval]
      rw [show n + 1 + 1 = n + 2 by rfl]
      rw [hU0, hU1, hV1, hV0]
      have ih' : HU 0 (n + 1) * HU 1 (n + 1) = HV 1 n * HV 0 (n + 1) := ih
      have hfac : (if n + 1 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (1 / 64)) *
          (if n + 1 = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (9 / 1024)) =
          (if n = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n - 1) * (27 / 16384)) *
          (if n + 1 = 0 then (1 / 12 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (3 / 1024)) := by
        rcases n with _ | n
        · norm_num
        · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
            Nat.add_one_sub_one, Nat.succ_ne_zero]
          ring
      calc HU 0 (n + 1) * (if n + 1 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (1 / 64)) *
            (HU 1 (n + 1) * (if n + 1 = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (9 / 1024)))
          = (HU 0 (n + 1) * HU 1 (n + 1)) *
              ((if n + 1 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (1 / 64)) *
              (if n + 1 = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (9 / 1024))) := by ring
        _ = (HV 1 n * HV 0 (n + 1)) *
              ((if n = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n - 1) * (27 / 16384)) *
              (if n + 1 = 0 then (1 / 12 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (3 / 1024))) := by
            rw [ih', hfac]
        _ = HV 1 n * (if n = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n - 1) * (27 / 16384)) *
              (HV 0 (n + 1) * (if n + 1 = 0 then (1 / 12 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (3 / 1024))) := by
            ring

lemma boundary_R_next_id (s : ℕ) (hs : 1 ≤ s) :
    HV 0 s * HV 1 s = 3 * HU 1 s * HU 0 (s + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  clear hs
  induction n with
  | zero =>
      simp [HU_zero_eval, HU_one_eval, HV_zero_eval, HV_one_eval, Finset.prod_range_succ]; norm_num
  | succ n ih =>
      have hV0 : HV 0 (n + 2) =
          HV 0 (n + 1) * (if n + 1 = 0 then (1 / 12 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (3 / 1024)) := by
        rw [HV_zero_eval, Finset.prod_range_succ, ← HV_zero_eval]
      have hV1 : HV 1 (n + 2) =
          HV 1 (n + 1) * (if n + 1 = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (27 / 16384)) := by
        rw [HV_one_eval, Finset.prod_range_succ, ← HV_one_eval]
      have hU1 : HU 1 (n + 2) =
          HU 1 (n + 1) * (if n + 1 = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (9 / 1024)) := by
        rw [HU_one_eval, Finset.prod_range_succ, ← HU_one_eval]
      have hU0 : HU 0 (n + 3) =
          HU 0 (n + 2) * (if n + 2 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 2 - 1) * (1 / 64)) := by
        rw [HU_zero_eval, Finset.prod_range_succ, ← HU_zero_eval]
      rw [show n + 1 + 1 = n + 2 by rfl, show n + 2 + 1 = n + 3 by rfl]
      rw [hV0, hV1, hU1, hU0]
      have hfac : (if n + 1 = 0 then (1 / 12 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (3 / 1024)) *
          (if n + 1 = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (27 / 16384)) =
          (if n + 1 = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (9 / 1024)) *
          (if n + 2 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 2 - 1) * (1 / 64)) := by
        rcases n with _ | n <;>
        · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
            Nat.add_one_sub_one, Nat.succ_ne_zero]
          ring
      calc HV 0 (n + 1) * (if n + 1 = 0 then (1 / 12 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (3 / 1024)) *
            (HV 1 (n + 1) * (if n + 1 = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (27 / 16384)))
          = (HV 0 (n + 1) * HV 1 (n + 1)) *
              ((if n + 1 = 0 then (1 / 12 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (3 / 1024)) *
              (if n + 1 = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (27 / 16384))) := by ring
        _ = (3 * HU 1 (n + 1) * HU 0 (n + 2)) *
              ((if n + 1 = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (9 / 1024)) *
              (if n + 2 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 2 - 1) * (1 / 64))) := by
            rw [ih, hfac]
        _ = 3 * (HU 1 (n + 1) * (if n + 1 = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (9 / 1024))) *
              (HU 0 (n + 2) * (if n + 2 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 2 - 1) * (1 / 64))) := by
            ring

lemma coeff_Qrec_U1 : ∀ n : ℕ,
    (-1 : ℚ) ^ n * (Qrec (13 / 16) (9 / 256) n).coeff n = (3 ^ (2 * n + 1) - 1) / (2 * 16 ^ n)
  | 0 => by simp [Qrec]; norm_num
  | 1 => by simp [Qrec, Polynomial.coeff_one, Polynomial.coeff_X]; norm_num
  | n + 2 => by
      have ih1 := coeff_Qrec_U1 (n + 1)
      have ih2 := coeff_Qrec_U1 n
      have hrec : (Qrec (13 / 16) (9 / 256) (n + 2)).coeff (n + 2) =
          -(5 / 8) * (Qrec (13 / 16) (9 / 256) (n + 1)).coeff (n + 1) -
          (9 / 256) * (Qrec (13 / 16) (9 / 256) n).coeff n := by
        dsimp [Qrec]
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, ite_self,
          Polynomial.coeff_sub, sub_mul, one_mul, mul_assoc]
        have h1 : ((Qrec (13 / 16) (9 / 256) (n + 1))).coeff (n + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_Qrec_le _ _ _) (by omega))
        have h2 : (Polynomial.C (5 / 8 : ℚ) * (Polynomial.X * Qrec (13 / 16) (9 / 256) (n + 1))).coeff (n + 2) =
            (5 / 8) * (Qrec (13 / 16) (9 / 256) (n + 1)).coeff (n + 1) := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        have h3 : (Polynomial.C (9 / 256 : ℚ) * (Polynomial.X ^ 2 * Qrec (13 / 16) (9 / 256) n)).coeff (n + 2) =
            (9 / 256) * (Qrec (13 / 16) (9 / 256) n).coeff n := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul]
        rw [h1, zero_sub, h2, h3]; ring
      rw [hrec]
      have hmul : (-1 : ℚ) ^ (n + 2) * (-(5 / 8) * (Qrec (13 / 16) (9 / 256) (n + 1)).coeff (n + 1) -
          (9 / 256) * (Qrec (13 / 16) (9 / 256) n).coeff n) =
          (5 / 8) * ((-1 : ℚ) ^ (n + 1) * (Qrec (13 / 16) (9 / 256) (n + 1)).coeff (n + 1)) -
          (9 / 256) * ((-1 : ℚ) ^ n * (Qrec (13 / 16) (9 / 256) n).coeff n) := by
        rw [pow_succ (-1 : ℚ) (n + 1), pow_succ (-1 : ℚ) n]; ring
      rw [hmul, ih1, ih2]
      rw [show 2 * (n + 2) + 1 = (2 * n + 1) + 4 by omega,
          show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
          pow_add, pow_add, pow_succ 16 (n + 1), pow_succ 16 n]
      field_simp
      ring

lemma HU_two_eq (n : ℕ) :
    HU 2 n = (3 ^ (2 * n + 1) - 1) / (2 * 16 ^ n) * HU 1 n := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => u (1 + i.val + j.val)
  let c : Fin (n + 1) → ℚ := fun j => (Qrec (13 / 16) (9 / 256) n).coeff (n - j.val)
  let d : ℚ := if n = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n - 1) * (9 / 1024)
  have hMc : M *ᵥ c = Pi.single (Fin.last n) d := by
    ext i
    have hconv : (M *ᵥ c) i =
        ∑ j ∈ Finset.range (n + 1), (Qrec (13 / 16) (9 / 256) n).coeff (n - j) * u (i.val + j + 1) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp only [hj, ↓reduceDIte, M, Matrix.of_apply, c]
      ring_nf
    rw [hconv]
    have hq := Qrec_hc (fun j => u (j + 1)) (13 / 16) (9 / 256)
    rw [show u (0 + 1) = 1 / 4 from u_one] at hq
    have hco := coeff_Qrec_mul_series (d₁ := 9 / 1024) U1_series_cond
      hq.1 (by rw [hq.2.1, show 1 + 1 = 2 by rfl, u_two]; norm_num)
      (by rw [hq.2.2, show 2 + 1 = 3 by rfl, show 1 + 1 = 2 by rfl, u_two, u_three]; norm_num)
      n i.val (Nat.le_of_lt_succ i.isLt)
    have hco' : ∑ j ∈ Finset.range (n + 1),
        (Qrec (13 / 16) (9 / 256) n).coeff (n - j) * u (i.val + j + 1) =
        if i.val < n then 0 else d := by
      simpa [add_assoc, u_one, d] using hco
    rw [hco', Pi.single_apply]
    by_cases hi : i.val < n
    · rw [if_pos hi, if_neg (by intro h; rw [h] at hi; exact lt_irrefl n hi)]
    · have hieq : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      rw [if_neg hi, if_pos hieq]
  have hcramer := Matrix.cramer_eq_adjugate_mulVec M (M *ᵥ c)
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hcramer
  have h0 := congrFun hcramer 0
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul, hMc] at h0
  have hdet_upd : (M.updateCol 0 (Pi.single (Fin.last n) d)).det =
      (-1 : ℚ) ^ n * d * HU 2 n := by
    rw [Matrix.det_succ_column_zero]
    have hsum : ∑ i : Fin (n + 1),
        (-1 : ℚ) ^ (i : ℕ) * (M.updateCol 0 (Pi.single (Fin.last n) d) i 0) *
          ((M.updateCol 0 (Pi.single (Fin.last n) d)).submatrix i.succAbove Fin.succ).det =
        (-1 : ℚ) ^ (Fin.last n : ℕ) * (M.updateCol 0 (Pi.single (Fin.last n) d) (Fin.last n) 0) *
          ((M.updateCol 0 (Pi.single (Fin.last n) d)).submatrix (Fin.last n).succAbove Fin.succ).det := by
      refine Finset.sum_eq_single (Fin.last n) ?_ ?_
      · intro i _ hi
        rw [Matrix.updateCol_self, Pi.single_eq_of_ne hi, mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, Fin.val_last, Matrix.updateCol_self, Pi.single_eq_same]
    have hminor : ((M.updateCol 0 (Pi.single (Fin.last n) d)).submatrix (Fin.last n).succAbove Fin.succ) =
        Matrix.of fun i j : Fin n => u (2 + i.val + j.val) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succ_ne_zero j), M, Matrix.of_apply]
      have his : ((Fin.last n).succAbove i).val = i.val := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
        rfl
      rw [his]; exact congrArg u (by simp only [Fin.val_succ]; omega)
    rw [hminor]; rfl
  have hM_det : M.det = HU 1 (n + 1) := rfl
  have hM_eq : HU 1 (n + 1) = d * HU 1 n := by
    rw [HU_one_eval, HU_one_eval, Finset.prod_range_succ, mul_comm]
  rw [hdet_upd, hM_det, hM_eq] at h0
  have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> positivity
  have hc0 : (-1 : ℚ) ^ n * c 0 = (-1 : ℚ) ^ n * (Qrec (13 / 16) (9 / 256) n).coeff n := by
    simp [c]
  have hmul : (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * d * HU 2 n) = (-1 : ℚ) ^ n * (d * HU 1 n * c 0) :=
    congrArg ((-1 : ℚ) ^ n * ·) h0
  have hsq1 : (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * d * HU 2 n) = d * HU 2 n := by
    rw [← mul_assoc, ← mul_assoc, ← sq, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [hsq1] at hmul
  have hmul2 : d * HU 2 n = d * (HU 1 n * ((-1 : ℚ) ^ n * c 0)) := by
    linear_combination hmul
  have hcancel := mul_left_cancel₀ hd_pos.ne' hmul2
  rw [hcancel, hc0, coeff_Qrec_U1]
  ring

lemma boundary_L_id (s : ℕ) (hs : 1 ≤ s) :
    2 * HU 0 s * HU 2 (s - 1) / HV 1 (s - 1) ^ 2 = (3 ^ (2 * s - 1) - 1) / 3 ^ (2 * s - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  clear hs
  rw [Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, HU_two_eq n]
  have hratio : 2 * HU 0 (n + 1) * HU 1 n / (2 * 16 ^ n * HV 1 n ^ 2) = 1 / 3 ^ (2 * n + 1) := by
    induction n with
    | zero =>
        simp [HU_zero_eval, HU_one_eval, HV_one_eval, Finset.prod_range_succ]
    | succ n ih =>
        have hU0 : HU 0 (n + 2) =
            HU 0 (n + 1) * (if n + 1 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (1 / 64)) := by
          rw [HU_zero_eval, Finset.prod_range_succ, ← HU_zero_eval]
        have hU1 : HU 1 (n + 1) =
            HU 1 n * (if n = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n - 1) * (9 / 1024)) := by
          rw [HU_one_eval, Finset.prod_range_succ, ← HU_one_eval]
        have hV1 : HV 1 (n + 1) =
            HV 1 n * (if n = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n - 1) * (27 / 16384)) := by
          rw [HV_one_eval, Finset.prod_range_succ, ← HV_one_eval]
        rw [show n + 1 + 1 = n + 2 by rfl, hU0, hU1, hV1]
        have hstep : (if n + 1 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (1 / 64)) *
            (if n = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n - 1) * (9 / 1024)) /
            (16 * (if n = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n - 1) * (27 / 16384)) ^ 2) =
            1 / 9 := by
          rcases n with _ | n
          · norm_num
          · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
              Nat.add_one_sub_one, Nat.succ_ne_zero]
            field_simp; ring
        have hHV_ne : HV 1 n ≠ 0 := (HV_pos 1 n).ne'
        have h16_ne : (16 : ℚ) ^ n ≠ 0 := by positivity
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add 3 (2 * n + 1) 2, pow_succ' 16 n]
        have hfac : (2 * (HU 0 (n + 1) *
            (if n + 1 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (1 / 64))) *
            (HU 1 n * (if n = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n - 1) * (9 / 1024)))) /
            (2 * (16 * 16 ^ n) * (HV 1 n *
              (if n = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n - 1) * (27 / 16384))) ^ 2) =
            (2 * HU 0 (n + 1) * HU 1 n / (2 * 16 ^ n * HV 1 n ^ 2)) *
            ((if n + 1 = 0 then (1 / 3 : ℚ) else (9 / 256) ^ (n + 1 - 1) * (1 / 64)) *
              (if n = 0 then (1 / 4 : ℚ) else (9 / 256) ^ (n - 1) * (9 / 1024)) /
              (16 * (if n = 0 then (3 / 64 : ℚ) else (9 / 256) ^ (n - 1) * (27 / 16384)) ^ 2)) := by
          ring
        rw [hfac, ih, hstep]; norm_num; ring
  have hHV_ne : HV 1 n ≠ 0 := (HV_pos 1 n).ne'
  have h16_ne : (16 : ℚ) ^ n ≠ 0 := by positivity
  calc 2 * HU 0 (n + 1) * ((3 ^ (2 * n + 1) - 1) / (2 * 16 ^ n) * HU 1 n) / HV 1 n ^ 2
      = (3 ^ (2 * n + 1) - 1) * (2 * HU 0 (n + 1) * HU 1 n / (2 * 16 ^ n * HV 1 n ^ 2)) := by
        field_simp [hHV_ne, h16_ne]
    _ = (3 ^ (2 * n + 1) - 1) * (1 / 3 ^ (2 * n + 1)) := by rw [hratio]
    _ = (3 ^ (2 * n + 1) - 1) / 3 ^ (2 * n + 1) := by ring

/-! ## Section 5: Bordered Hankel identities 1 & 2 and exact formula for f -/

noncomputable def borderMat (m k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
  Matrix.of fun i j => if i.val = 0 then 1 else u (m + (i.val - 1) + j.val)

lemma det_borderMat (m k : ℕ) : (borderMat m k).det = (-1 : ℚ) ^ k * HV m k := by
  let T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
    Matrix.of fun i j => if i = j then 1 else if i.val = j.val + 1 then -1 else 0
  have hT_tri : T.IsLowerTriangular := fun i j hij => by
    have hlt : i.val < j.val := hij
    have hne : i ≠ j := fun h => by rw [h] at hlt; omega
    dsimp [T]; rw [if_neg hne, if_neg (by omega)]
  have hT_det : T.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular T hT_tri]
    exact Finset.prod_eq_one fun i _ => by dsimp [T]; rw [if_pos rfl]
  have hmul : (borderMat m k * T).det = (borderMat m k).det := by
    rw [Matrix.det_mul, hT_det, mul_one]
  rw [← hmul]
  have hrow0 : ∀ j : Fin (k + 1), (borderMat m k * T) 0 j = if j = Fin.last k then 1 else 0 := by
    intro j
    rw [Matrix.mul_apply]
    by_cases hj : j = Fin.last k
    · subst hj
      refine (Finset.sum_eq_single (Fin.last k) ?_ ?_).trans ?_
      · intro a _ ha
        have hne : a.val ≠ k + 1 := by omega
        dsimp [T]; rw [if_neg ha, if_neg hne]; simp
      · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [borderMat, T]
    · have hjlt : j.val < k := by
        have := j.isLt; contrapose! hj; exact Fin.ext (by simp only [Fin.val_last]; omega)
      let j1 : Fin (k + 1) := ⟨j.val + 1, by omega⟩
      have hj1ne : j1 ≠ j := fun h => by have := congrArg Fin.val h; simp [j1] at this
      have hsum : ∑ a : Fin (k + 1), borderMat m k 0 a * T a j =
          borderMat m k 0 j * T j j + borderMat m k 0 j1 * T j1 j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hj1_mem : j1 ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨hj1ne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hj1_mem]
        have hrest : ∑ a ∈ (Finset.univ.erase j).erase j1, borderMat m k 0 a * T a j = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at ha
          have hne1 : a ≠ j := ha.2.1
          have hne2 : a.val ≠ j.val + 1 := fun h => ha.1 (Fin.ext (by simpa [j1] using h))
          dsimp [T]; rw [if_neg hne1, if_neg hne2]; simp
        rw [hrest, add_zero]
      rw [hsum, if_neg hj]
      dsimp [T]
      rw [if_pos rfl, if_neg hj1ne, if_pos (by simp [j1])]
      simp [borderMat]
  have hsub : ∀ i j : Fin k, (borderMat m k * T) i.succ j.castSucc = v (m + i.val + j.val) := by
    intro i j
    rw [Matrix.mul_apply]
    let j1 : Fin (k + 1) := ⟨j.val + 1, by omega⟩
    have hjlt : j.castSucc ≠ j1 := fun h => by
      have := congrArg Fin.val h; simp [j1] at this
    have hsum : ∑ a : Fin (k + 1), borderMat m k i.succ a * T a j.castSucc =
        borderMat m k i.succ j.castSucc * T j.castSucc j.castSucc +
        borderMat m k i.succ j1 * T j1 j.castSucc := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
      have hj1_mem : j1 ∈ Finset.univ.erase j.castSucc :=
        Finset.mem_erase.mpr ⟨hjlt.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hj1_mem]
      have hrest : ∑ a ∈ (Finset.univ.erase j.castSucc).erase j1, borderMat m k i.succ a * T a j.castSucc = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at ha
        have hne1 : a ≠ j.castSucc := ha.2.1
        have hne2 : a.val ≠ j.val + 1 := fun h => ha.1 (Fin.ext (by simpa [j1] using h))
        dsimp [T]; rw [if_neg hne1, if_neg hne2]; simp
      rw [hrest, add_zero]
    rw [hsum]
    have hT1 : T j.castSucc j.castSucc = 1 := by dsimp [T]; rw [if_pos rfl]
    have hT2 : T j1 j.castSucc = -1 := by
      dsimp [T]; rw [if_neg hjlt.symm, if_pos rfl]
    have hb1 : borderMat m k i.succ j.castSucc = u (m + i.val + j.val) := rfl
    have hb2 : borderMat m k i.succ j1 = u (m + i.val + j.val + 1) := by
      dsimp [borderMat]
      exact congrArg u (by simp [j1]; omega)
    rw [hT1, hT2, hb1, hb2, v]
    ring
  rw [Matrix.det_succ_row_zero]
  have hexp : ∑ j : Fin (k + 1),
      (-1 : ℚ) ^ (j : ℕ) * (borderMat m k * T) 0 j *
        ((borderMat m k * T).submatrix Fin.succ j.succAbove).det =
      (-1 : ℚ) ^ ((Fin.last k : Fin (k + 1)) : ℕ) * (borderMat m k * T) 0 (Fin.last k) *
        ((borderMat m k * T).submatrix Fin.succ (Fin.last k).succAbove).det := by
    refine Finset.sum_eq_single (Fin.last k) ?_ ?_
    · intro j _ hj
      rw [hrow0 j, if_neg hj, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hexp, Fin.val_last, hrow0 (Fin.last k), if_pos rfl, mul_one]
  have hmat : ((borderMat m k * T).submatrix Fin.succ (Fin.last k).succAbove) =
      Matrix.of fun i j : Fin k => v (m + i.val + j.val) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    have hjs : (Fin.last k).succAbove j = j.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
    rw [hjs, hsub i j]
  rw [hmat]; rfl

lemma hankel_id1 (m k : ℕ) (hk : 1 ≤ k) :
    HU (m + 2) (k - 1) * HV m k + HU (m + 1) k * HV (m + 1) (k - 1) =
      HU m k * HV (m + 2) (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [HU_zero, HV_zero, HU_one, HV_one, v]
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have hdj := desnanot_edge (borderMat m (n + 2))
    have h0 : (borderMat m (n + 2)).det = (-1 : ℚ) ^ (n + 2) * HV m (n + 2) := det_borderMat m (n + 2)
    have hIn : ((borderMat m (n + 2)).submatrix (fun i : Fin (n + 1) => i.succ.succ)
        (fun j : Fin (n + 1) => j.castSucc.succ)).det = HU (m + 2) (n + 1) := by
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, borderMat, Matrix.of_apply]
      have hi0 : (i.succ.succ).val ≠ 0 := by simp
      rw [if_neg hi0]
      exact congrArg u (by simp; omega)
    have h00 : ((borderMat m (n + 2)).submatrix Fin.succ Fin.succ).det = HU (m + 1) (n + 2) := by
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, borderMat, Matrix.of_apply]
      have hi0 : (i.succ).val ≠ 0 := by simp
      rw [if_neg hi0]
      exact congrArg u (by simp; omega)
    have h11 : ((borderMat m (n + 2)).submatrix (Fin.succAbove 1) Fin.castSucc).det =
        (-1 : ℚ) ^ (n + 1) * HV (m + 1) (n + 1) := by
      rw [← det_borderMat (m + 1) (n + 1)]
      congr 1; ext i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp [borderMat]
      · have his : ((1 : Fin (n + 3)).succAbove i'.succ).val = i'.val + 2 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
          rfl
        simp only [Matrix.submatrix_apply, borderMat, Matrix.of_apply, his]
        have hi0 : i'.val + 2 ≠ 0 := by omega
        have hi0' : (i'.succ).val ≠ 0 := by simp
        rw [if_neg hi0, if_neg hi0']
        exact congrArg u (by simp; omega)
    have h01 : ((borderMat m (n + 2)).submatrix Fin.succ Fin.castSucc).det = HU m (n + 2) := rfl
    have h10 : ((borderMat m (n + 2)).submatrix (Fin.succAbove 1) Fin.succ).det =
        (-1 : ℚ) ^ (n + 1) * HV (m + 2) (n + 1) := by
      rw [← det_borderMat (m + 2) (n + 1)]
      congr 1; ext i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp [borderMat]
      · have his : ((1 : Fin (n + 3)).succAbove i'.succ).val = i'.val + 2 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
          rfl
        simp only [Matrix.submatrix_apply, borderMat, Matrix.of_apply, his]
        have hi0 : i'.val + 2 ≠ 0 := by omega
        have hi0' : (i'.succ).val ≠ 0 := by simp
        rw [if_neg hi0, if_neg hi0']
        exact congrArg u (by simp; omega)
    rw [h0, hIn, h00, h11, h01, h10] at hdj
    have hmul := congrArg (fun x => (-1 : ℚ) ^ (n + 1) * x) hdj
    have hs1 : (-1 : ℚ) ^ (n + 1) * ((-1 : ℚ) ^ (n + 2) * HV m (n + 2) * HU (m + 2) (n + 1)) =
        -(HV m (n + 2) * HU (m + 2) (n + 1)) := by
      rw [pow_succ (-1 : ℚ) (n + 1)]
      have h2 : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1) = 1 := by
        rw [← sq, ← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num
      linear_combination (HV m (n + 2) * HU (m + 2) (n + 1) * (-1 : ℚ)) * h2
    have hs2 : (-1 : ℚ) ^ (n + 1) * ((-1 : ℚ) ^ (n + 1)) = 1 := by
      rw [← sq, ← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num
    rw [hs1] at hmul
    have hmul2 : -(HV m (n + 2) * HU (m + 2) (n + 1)) =
        HU (m + 1) (n + 2) * HV (m + 1) (n + 1) - HU m (n + 2) * HV (m + 2) (n + 1) := by
      linear_combination hmul + (HU (m + 1) (n + 2) * HV (m + 1) (n + 1) -
        HU m (n + 2) * HV (m + 2) (n + 1)) * hs2
    change HU (m + 2) (n + 1) * HV m (n + 2) + HU (m + 1) (n + 2) * HV (m + 1) (n + 1) =
      HU m (n + 2) * HV (m + 2) (n + 1)
    linarith

noncomputable def borderMatLast (m k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
  Matrix.of fun i j => if i.val = k then 1 else u (m + i.val + j.val)

lemma det_borderMatLast (m k : ℕ) : (borderMatLast m k).det = HV m k := by
  have hsub : borderMatLast m k = (borderMat m k).submatrix (finRotate (k + 1)) id := by
    ext i j
    simp only [borderMatLast, borderMat, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    by_cases hi : i.val = k
    · have hil : i = Fin.last k := Fin.ext hi
      subst hil
      simp [finRotate_last]
    · have hilt : i.val < k := by have := i.isLt; omega
      have hr : finRotate (k + 1) i = ⟨i.val + 1, by omega⟩ := finRotate_of_lt hilt
      rw [hr]
      simp [hi]
  rw [hsub, Matrix.det_permute, det_borderMat]
  have hsgn : ((Equiv.Perm.sign (finRotate (k + 1)) : ℤ) : ℚ) = (-1 : ℚ) ^ k := by
    rw [sign_finRotate]
    simp [Nat.add_sub_cancel]
  have h2 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← sq, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  change ((Equiv.Perm.sign (finRotate (k + 1)) : ℤ) : ℚ) * ((-1 : ℚ) ^ k * HV m k) = HV m k
  rw [hsgn, ← mul_assoc, h2, one_mul]

noncomputable def M2Mat (m k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℚ :=
  Matrix.of fun i j =>
    if i.val = 0 then (if j.val = k then 1 else 0)
    else if j.val = k + 1 then 1
    else u (m + (i.val - 1) + j.val)

lemma hankel_id2 (m k : ℕ) (hk : 1 ≤ k) :
    HU (m + 1) k * HV (m + 1) k + HU m (k + 1) * HV (m + 2) (k - 1) =
      HV m k * HU (m + 2) k := by
  have hdj := desnanot_edge (M2Mat m k)
  have h0 : (M2Mat m k).det = (-1 : ℚ) ^ k * HV m k := by
    rw [Matrix.det_succ_row_zero]
    let ck : Fin (k + 2) := ⟨k, by omega⟩
    have hexp : ∑ j : Fin (k + 2),
        (-1 : ℚ) ^ (j : ℕ) * M2Mat m k 0 j * ((M2Mat m k).submatrix Fin.succ j.succAbove).det =
        (-1 : ℚ) ^ (ck : ℕ) * M2Mat m k 0 ck * ((M2Mat m k).submatrix Fin.succ ck.succAbove).det := by
      refine Finset.sum_eq_single ck ?_ ?_
      · intro j _ hj
        have hne : j.val ≠ k := fun h => hj (Fin.ext h)
        simp [M2Mat, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hck_val : (ck : ℕ) = k := rfl
    have hck_entry : M2Mat m k 0 ck = 1 := by simp [M2Mat, ck]
    have hsub : ((M2Mat m k).submatrix Fin.succ ck.succAbove) = (borderMatLast m k)ᵀ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, M2Mat, borderMatLast, Matrix.of_apply]
      by_cases hj : j.val = k
      · have hjl : j = Fin.last k := Fin.ext hj
        subst hjl
        have hcs : ck.succAbove (Fin.last k) = (Fin.last k).succ :=
          Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, ck])
        rw [hcs]
        have hi0 : (i.succ).val ≠ 0 := by simp
        have h1 : ((Fin.last k).succ).val = k + 1 := by simp
        rw [if_neg hi0, if_pos h1, if_pos (by simp)]
      · have hjlt : j.val < k := by have := j.isLt; omega
        have hcs : ck.succAbove j = j.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, ck, hjlt])
        rw [hcs]
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_one_sub_one]
        rw [if_neg (by omega : j.val ≠ k + 1), if_neg hj]
        exact congrArg u (by omega)
    rw [hexp, hck_val, hck_entry, mul_one, hsub, Matrix.det_transpose, det_borderMatLast]
  have hIn : ((M2Mat m k).submatrix (fun i : Fin k => i.succ.succ)
      (fun j : Fin k => j.castSucc.succ)).det = HU (m + 2) k := by
    congr 1; ext i j
    simp only [Matrix.submatrix_apply, M2Mat, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    rw [if_neg (by omega : j.val + 1 ≠ k + 1)]
    exact congrArg u (by omega)
  have h00 : ((M2Mat m k).submatrix Fin.succ Fin.succ).det = HV (m + 1) k := by
    have hsub : (M2Mat m k).submatrix Fin.succ Fin.succ = (borderMatLast (m + 1) k)ᵀ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, M2Mat, borderMatLast, Matrix.of_apply,
        Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
      by_cases hj : j.val = k
      · rw [if_pos (by omega : j.val + 1 = k + 1), if_pos hj]
      · rw [if_neg (by omega : j.val + 1 ≠ k + 1), if_neg hj]
        exact congrArg u (by omega)
    rw [hsub, Matrix.det_transpose, det_borderMatLast]
  have h01 : ((M2Mat m k).submatrix Fin.succ Fin.castSucc).det = HU m (k + 1) := by
    congr 1; ext i j
    simp only [Matrix.submatrix_apply, M2Mat, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    rw [if_neg (by omega : j.val ≠ k + 1)]
  have h11 : ((M2Mat m k).submatrix (Fin.succAbove 1) Fin.castSucc).det =
      (-1 : ℚ) ^ k * HU (m + 1) k := by
    rw [Matrix.det_succ_row_zero]
    have hrow0 : ∀ j : Fin (k + 1),
        ((M2Mat m k).submatrix (Fin.succAbove 1) Fin.castSucc) 0 j =
        if j = Fin.last k then 1 else 0 := by
      intro j
      have h0s : (1 : Fin (k + 2)).succAbove 0 = 0 :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
      simp only [Matrix.submatrix_apply, h0s, M2Mat, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
        Fin.val_castSucc]
      by_cases hj : j = Fin.last k
      · rw [if_pos hj, if_pos (by rw [hj]; simp)]
      · have hjne : j.val ≠ k := fun h => hj (Fin.ext (by simp [h]))
        rw [if_neg hj, if_neg hjne]
    have hexp : ∑ j : Fin (k + 1),
        (-1 : ℚ) ^ (j : ℕ) * ((M2Mat m k).submatrix (Fin.succAbove 1) Fin.castSucc) 0 j *
          (((M2Mat m k).submatrix (Fin.succAbove 1) Fin.castSucc).submatrix Fin.succ j.succAbove).det =
        (-1 : ℚ) ^ ((Fin.last k : Fin (k + 1)) : ℕ) *
          ((M2Mat m k).submatrix (Fin.succAbove 1) Fin.castSucc) 0 (Fin.last k) *
          (((M2Mat m k).submatrix (Fin.succAbove 1) Fin.castSucc).submatrix Fin.succ (Fin.last k).succAbove).det := by
      refine Finset.sum_eq_single (Fin.last k) ?_ ?_
      · intro j _ hj
        rw [hrow0 j, if_neg hj, mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsub : (((M2Mat m k).submatrix (Fin.succAbove 1) Fin.castSucc).submatrix Fin.succ (Fin.last k).succAbove) =
        Matrix.of fun i j : Fin k => u (m + 1 + i.val + j.val) := by
      ext i j
      have his : ((1 : Fin (k + 2)).succAbove i.succ).val = i.val + 2 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]; rfl
      have hjs : (Fin.last k).succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
      simp only [Matrix.submatrix_apply, hjs, M2Mat, Matrix.of_apply]
      have hi0 : ((1 : Fin (k + 2)).succAbove i.succ).val ≠ 0 := by rw [his]; omega
      have hj1 : (j.castSucc.castSucc).val ≠ k + 1 := by simp; omega
      rw [if_neg hi0, if_neg hj1, his]
      exact congrArg u (by simp; omega)
    rw [hexp, Fin.val_last, hrow0 (Fin.last k), if_pos rfl, mul_one, hsub]; rfl
  have h10 : ((M2Mat m k).submatrix (Fin.succAbove 1) Fin.succ).det =
      (-1 : ℚ) ^ (k - 1) * HV (m + 2) (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Matrix.det_succ_row_zero]
    let ck' : Fin (k' + 2) := ⟨k', by omega⟩
    have hrow0 : ∀ j : Fin (k' + 2),
        ((M2Mat m (k' + 1)).submatrix (Fin.succAbove 1) Fin.succ) 0 j =
        if j = ck' then 1 else 0 := by
      intro j
      have h0s : (1 : Fin (k' + 3)).succAbove 0 = 0 :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
      simp only [Matrix.submatrix_apply, h0s, M2Mat, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
        Fin.val_succ]
      by_cases hj : j = ck'
      · rw [if_pos hj, if_pos (by rw [hj])]
      · have hjne : j.val + 1 ≠ k' + 1 := fun h => hj (Fin.ext (by simp [ck']; omega))
        rw [if_neg hj, if_neg hjne]
    have hexp : ∑ j : Fin (k' + 2),
        (-1 : ℚ) ^ (j : ℕ) * ((M2Mat m (k' + 1)).submatrix (Fin.succAbove 1) Fin.succ) 0 j *
          (((M2Mat m (k' + 1)).submatrix (Fin.succAbove 1) Fin.succ).submatrix Fin.succ j.succAbove).det =
        (-1 : ℚ) ^ (ck' : ℕ) * ((M2Mat m (k' + 1)).submatrix (Fin.succAbove 1) Fin.succ) 0 ck' *
          (((M2Mat m (k' + 1)).submatrix (Fin.succAbove 1) Fin.succ).submatrix Fin.succ ck'.succAbove).det := by
      refine Finset.sum_eq_single ck' ?_ ?_
      · intro j _ hj
        rw [hrow0 j, if_neg hj, mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsub : (((M2Mat m (k' + 1)).submatrix (Fin.succAbove 1) Fin.succ).submatrix Fin.succ ck'.succAbove) =
        (borderMatLast (m + 2) k')ᵀ := by
      ext i j
      have his : ((1 : Fin (k' + 3)).succAbove i.succ).val = i.val + 2 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]; rfl
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, M2Mat, borderMatLast, Matrix.of_apply]
      have hi0 : ((1 : Fin (k' + 3)).succAbove i.succ).val ≠ 0 := by rw [his]; omega
      by_cases hj : j.val = k'
      · have hjl : j = Fin.last k' := Fin.ext hj
        subst hjl
        have hcs : ck'.succAbove (Fin.last k') = (Fin.last k').succ :=
          Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, ck'])
        rw [hcs, if_neg hi0]
        have h1 : (((Fin.last k').succ).succ).val = k' + 1 + 1 := by simp
        rw [if_pos h1, if_pos (by simp)]
      · have hjlt : j.val < k' := by have := j.isLt; omega
        have hcs : ck'.succAbove j = j.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, ck', hjlt])
        rw [hcs, if_neg hi0]
        have hj1 : ((j.castSucc).succ).val ≠ k' + 1 + 1 := by simp; omega
        rw [if_neg hj1, if_neg hj, his]
        exact congrArg u (by simp; omega)
    have hck'_val : (ck' : ℕ) = k' := rfl
    rw [hexp, hck'_val, hrow0 ck', if_pos rfl, mul_one, hsub, Matrix.det_transpose, det_borderMatLast]
  rw [h0, hIn, h00, h11, h01, h10] at hdj
  have hmul := congrArg (fun x => (-1 : ℚ) ^ k * x) hdj
  have hk2 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← sq, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hkm1 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k - 1) = -1 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    have h2 : (-1 : ℚ) ^ k' * (-1 : ℚ) ^ k' = 1 := by
      rw [← sq, ← pow_mul, mul_comm k' 2, pow_mul]; norm_num
    linear_combination -h2
  linear_combination -hmul + (HV m k * HU (m + 2) k - HU (m + 1) k * HV (m + 1) k) * hk2 +
    HU m (k + 1) * HV (m + 2) (k - 1) * hkm1

noncomputable def p1Expr (s i : ℕ) : ℚ :=
  2 * HU (s - 1 - i) (i + 1) * HU (s - i + 1) i / HV (s - i) i ^ 2

noncomputable def p2Expr (s i : ℕ) : ℚ :=
  HU (s - 1 - i) (i + 1) * HU (s - i) (i + 1) / (HV (s - i) i * HV (s - 1 - i) (i + 1))

private lemma step_a_b (m k : ℕ) :
    let p1 := 2 * HU m (k + 1) * HU (m + 2) k / HV (m + 1) k ^ 2
    let p2 := HU m (k + 1) * HU (m + 1) (k + 1) / (HV (m + 1) k * HV m (k + 1))
    p1 * p2 / (p1 + 2 * p2) = HU (m + 2) k * HU (m + 1) (k + 1) / (HV (m + 1) k * HV (m + 2) k) ∧
    p2 ^ 2 / (p1 + 2 * p2) = HU (m + 1) (k + 1) ^ 2 / (2 * HV (m + 2) k * HV m (k + 1)) := by
  intro p1 p2
  have hden : HU (m + 2) k * HV m (k + 1) + HU (m + 1) (k + 1) * HV (m + 1) k =
      HU m (k + 1) * HV (m + 2) k := by
    simpa using hankel_id1 m (k + 1) (by omega)
  have hU1 := (HU_pos m (k + 1)).ne'
  have hV1 := (HV_pos (m + 1) k).ne'
  have hV2 := (HV_pos m (k + 1)).ne'
  have hV3 := (HV_pos (m + 2) k).ne'
  have hsum : p1 + 2 * p2 =
      2 * HU m (k + 1) ^ 2 * HV (m + 2) k / (HV (m + 1) k ^ 2 * HV m (k + 1)) := by
    dsimp [p1, p2]
    calc 2 * HU m (k + 1) * HU (m + 2) k / HV (m + 1) k ^ 2 +
          2 * (HU m (k + 1) * HU (m + 1) (k + 1) / (HV (m + 1) k * HV m (k + 1)))
        = 2 * HU m (k + 1) * (HU (m + 2) k * HV m (k + 1) + HU (m + 1) (k + 1) * HV (m + 1) k) /
            (HV (m + 1) k ^ 2 * HV m (k + 1)) := by
          field_simp [hV1, hV2]
      _ = 2 * HU m (k + 1) ^ 2 * HV (m + 2) k / (HV (m + 1) k ^ 2 * HV m (k + 1)) := by
          rw [hden]; ring
  rw [hsum]
  constructor
  · dsimp [p1, p2]
    field_simp [hU1, hV1, hV2, hV3]
  · dsimp [p2]
    field_simp [hU1, hV1, hV2, hV3]

lemma f_eq_hankel : ∀ s i, i < s → f s i = (p1Expr s i, p2Expr s i)
  | 0, i, hi => (Nat.not_lt_zero i hi).elim
  | 1, i, hi => by
      obtain rfl : i = 0 := by omega
      simp [f, p1Expr, p2Expr, HU_zero, HV_zero, HU_one, HV_one, u_zero, u_one, v_zero]
      norm_num
  | s' + 2, i, hi => by
        have ih := fun j (hj : j < s' + 1) => f_eq_hankel (s' + 1) j hj
        have hstep2 : ∀ k (hk : k + 1 < s' + 1),
            2 * ((f (s' + 1) k).2 ^ 2 / ((f (s' + 1) k).1 + 2 * (f (s' + 1) k).2)) +
              (f (s' + 1) (k + 1)).1 * (f (s' + 1) (k + 1)).2 /
                ((f (s' + 1) (k + 1)).1 + 2 * (f (s' + 1) (k + 1)).2) =
              p2Expr (s' + 2) k := by
          intro k hk
          rw [ih k (by omega), ih (k + 1) hk]
          set m := s' - 1 - k
          have hm1 : s' + 1 - 1 - k = m + 1 := by omega
          have hm2 : s' + 1 - k = m + 2 := by omega
          have hm3 : s' + 1 - 1 - (k + 1) = m := by omega
          have hm4 : s' + 1 - (k + 1) = m + 1 := by omega
          have hm5 : s' + 2 - 1 - k = m + 2 := by omega
          have hm6 : s' + 2 - k = m + 3 := by omega
          simp only [p1Expr, p2Expr, hm1, hm2, hm3, hm4, hm5, hm6]
          have hba := (step_a_b (m + 1) k).2
          have haa := (step_a_b m (k + 1)).1
          rw [hba, haa]
          have hV1 := (HV_pos (m + 1) (k + 1)).ne'
          have hV2 := (HV_pos (m + 2) (k + 1)).ne'
          have hV3 := (HV_pos (m + 3) k).ne'
          have hid2 := hankel_id2 (m + 1) (k + 1) (by omega)
          rw [Nat.add_sub_cancel] at hid2
          calc 2 * (HU (m + 2) (k + 1) ^ 2 / (2 * HV (m + 3) k * HV (m + 1) (k + 1))) +
                HU (m + 2) (k + 1) * HU (m + 1) (k + 2) / (HV (m + 1) (k + 1) * HV (m + 2) (k + 1))
              = HU (m + 2) (k + 1) *
                  (HU (m + 2) (k + 1) * HV (m + 2) (k + 1) + HU (m + 1) (k + 2) * HV (m + 3) k) /
                  (HV (m + 3) k * HV (m + 1) (k + 1) * HV (m + 2) (k + 1)) := by
                field_simp [hV1, hV2, hV3]
            _ = HU (m + 2) (k + 1) * (HV (m + 1) (k + 1) * HU (m + 3) (k + 1)) /
                  (HV (m + 3) k * HV (m + 1) (k + 1) * HV (m + 2) (k + 1)) := by
                rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega,
                  show k + 1 + 1 = k + 2 by omega] at hid2
                rw [hid2]
            _ = HU (m + 2) (k + 1) * HU (m + 3) (k + 1) / (HV (m + 3) k * HV (m + 2) (k + 1)) := by
                field_simp [hV1, hV2, hV3]
        have hstep2_top : 2 * ((f (s' + 1) s').2 ^ 2 / ((f (s' + 1) s').1 + 2 * (f (s' + 1) s').2)) +
            (1 : ℚ) * 1 / (1 + 2 * 1) = p2Expr (s' + 2) s' := by
          rw [ih s' (by omega)]
          have hm1 : s' + 1 - 1 - s' = 0 := by omega
          have hm2 : s' + 1 - s' = 1 := by omega
          have hm3 : s' + 2 - 1 - s' = 1 := by omega
          have hm4 : s' + 2 - s' = 2 := by omega
          simp only [p1Expr, p2Expr, hm1, hm2, hm3, hm4]
          have hba := (step_a_b 0 s').2
          rw [hba]
          have hid2 := hankel_id2 0 (s' + 1) (by omega)
          rw [Nat.add_sub_cancel] at hid2
          have hbr := boundary_R_next_id (s' + 1) (by omega)
          have hU1 := (HU_pos 1 (s' + 1)).ne'
          have hV0 := (HV_pos 0 (s' + 1)).ne'
          have hV1 := (HV_pos 1 (s' + 1)).ne'
          have hV2 := (HV_pos 2 s').ne'
          calc 2 * (HU 1 (s' + 1) ^ 2 / (2 * HV 2 s' * HV 0 (s' + 1))) + 1 * 1 / (1 + 2 * 1)
              = (3 * HU 1 (s' + 1) ^ 2 * HV 1 (s' + 1) + HV 2 s' * (HV 0 (s' + 1) * HV 1 (s' + 1))) /
                  (3 * HV 2 s' * HV 0 (s' + 1) * HV 1 (s' + 1)) := by
                field_simp [hV0, hV1, hV2]; ring
            _ = (3 * HU 1 (s' + 1) * (HU 1 (s' + 1) * HV 1 (s' + 1) + HU 0 (s' + 2) * HV 2 s')) /
                  (3 * HV 2 s' * HV 0 (s' + 1) * HV 1 (s' + 1)) := by
                rw [show s' + 1 + 1 = s' + 2 by rfl] at hbr
                rw [hbr]; ring
            _ = (3 * HU 1 (s' + 1) * (HV 0 (s' + 1) * HU 2 (s' + 1))) /
                  (3 * HV 2 s' * HV 0 (s' + 1) * HV 1 (s' + 1)) := by
                rw [show (0 : ℕ) + 1 = 1 by rfl, show (0 : ℕ) + 2 = 2 by rfl,
                  show s' + 1 + 1 = s' + 2 by rfl] at hid2
                rw [hid2]
            _ = HU 1 (s' + 1) * HU 2 (s' + 1) / (HV 2 s' * HV 1 (s' + 1)) := by
                field_simp [hV0, hV1, hV2]
        cases i with
        | zero =>
            have hf0 : f (s' + 2) 0 =
                (2 * ((f (s' + 1) 0).1 * (f (s' + 1) 0).2 / ((f (s' + 1) 0).1 + 2 * (f (s' + 1) 0).2)),
                 2 * ((f (s' + 1) 0).2 ^ 2 / ((f (s' + 1) 0).1 + 2 * (f (s' + 1) 0).2)) +
                   (f (s' + 1) 1).1 * (f (s' + 1) 1).2 / ((f (s' + 1) 1).1 + 2 * (f (s' + 1) 1).2)) := rfl
            rw [hf0]
            ext
            · dsimp only
              rw [ih 0 (by omega)]
              have hm1 : s' + 1 - 1 - 0 = s' := by omega
              have hm2 : s' + 1 - 0 = s' + 1 := by omega
              have hm3 : s' + 2 - 1 - 0 = s' + 1 := by omega
              have hm4 : s' + 2 - 0 = s' + 2 := by omega
              simp only [p1Expr, p2Expr, hm1, hm2, hm3, hm4, HU_zero, HV_zero]
              have haa := (step_a_b s' 0).1
              simp only [HU_zero, HV_zero] at haa
              rw [haa]; ring
            · dsimp only
              rcases eq_or_lt_of_le (Nat.zero_le s') with hsz | hspos
              · rw [← hsz, f_ge_self (0 + 1) 1 (by omega)]
                have hs' : s' = 0 := hsz.symm
                subst hs'
                exact hstep2_top
              · exact hstep2 0 (by omega)
        | succ j =>
            rcases Nat.lt_trichotomy j s' with hlt | hjs | hgt
            · have hf1 := ih j (by omega)
              have hf2 := ih (j + 1) (by omega)
              have hfj : f (s' + 2) (j + 1) =
                  (2 * ((f (s' + 1) (j + 1)).1 * (f (s' + 1) (j + 1)).2 /
                      ((f (s' + 1) (j + 1)).1 + 2 * (f (s' + 1) (j + 1)).2)) +
                    ((f (s' + 1) (j + 1)).1 * (f (s' + 1) (j + 1)).2 /
                      ((f (s' + 1) (j + 1)).1 + 2 * (f (s' + 1) (j + 1)).2)) ^ 2 /
                      ((f (s' + 1) j).2 ^ 2 / ((f (s' + 1) j).1 + 2 * (f (s' + 1) j).2)),
                   2 * ((f (s' + 1) (j + 1)).2 ^ 2 /
                      ((f (s' + 1) (j + 1)).1 + 2 * (f (s' + 1) (j + 1)).2)) +
                    (f (s' + 1) (j + 2)).1 * (f (s' + 1) (j + 2)).2 /
                      ((f (s' + 1) (j + 2)).1 + 2 * (f (s' + 1) (j + 2)).2)) := rfl
              rw [hfj]
              ext
              · dsimp only
                rw [hf1, hf2]
                set m := s' - 1 - j
                have hm1 : s' + 1 - 1 - j = m + 1 := by omega
                have hm2 : s' + 1 - j = m + 2 := by omega
                have hm3 : s' + 1 - 1 - (j + 1) = m := by omega
                have hm4 : s' + 1 - (j + 1) = m + 1 := by omega
                have hm5 : s' + 2 - 1 - (j + 1) = m + 1 := by omega
                have hm6 : s' + 2 - (j + 1) = m + 2 := by omega
                simp only [p1Expr, p2Expr, hm1, hm2, hm3, hm4, hm5, hm6]
                have ha := (step_a_b m (j + 1)).1
                have hb := (step_a_b (m + 1) j).2
                rw [ha, hb]
                have hid2 := hankel_id2 (m + 1) (j + 1) (by omega)
                rw [Nat.add_sub_cancel] at hid2
                have hU2 := (HU_pos (m + 2) (j + 1)).ne'
                have hV1 := (HV_pos (m + 1) (j + 1)).ne'
                have hV2 := (HV_pos (m + 2) (j + 1)).ne'
                have hV3 := (HV_pos (m + 3) j).ne'
                calc 2 * (HU (m + 2) (j + 1) * HU (m + 1) (j + 2) / (HV (m + 1) (j + 1) * HV (m + 2) (j + 1))) +
                      (HU (m + 2) (j + 1) * HU (m + 1) (j + 2) / (HV (m + 1) (j + 1) * HV (m + 2) (j + 1))) ^ 2 /
                        (HU (m + 2) (j + 1) ^ 2 / (2 * HV (m + 3) j * HV (m + 1) (j + 1)))
                    = 2 * HU (m + 1) (j + 2) *
                        (HU (m + 2) (j + 1) * HV (m + 2) (j + 1) + HU (m + 1) (j + 2) * HV (m + 3) j) /
                        (HV (m + 1) (j + 1) * HV (m + 2) (j + 1) ^ 2) := by
                      field_simp [hU2, hV1, hV2, hV3]
                  _ = 2 * HU (m + 1) (j + 2) * (HV (m + 1) (j + 1) * HU (m + 3) (j + 1)) /
                        (HV (m + 1) (j + 1) * HV (m + 2) (j + 1) ^ 2) := by
                      rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega,
                        show j + 1 + 1 = j + 2 by omega] at hid2
                      rw [hid2]
                  _ = 2 * HU (m + 1) (j + 1 + 1) * HU (m + 2 + 1) (j + 1) / HV (m + 2) (j + 1) ^ 2 := by
                      field_simp [hV1, hV2]
              · dsimp only
                rcases eq_or_lt_of_le (show j + 1 ≤ s' by omega) with hjeq | hjlt
                · rw [show j + 2 = s' + 1 by omega, hjeq, f_ge_self (s' + 1) (s' + 1) (by omega)]
                  exact hstep2_top
                · exact hstep2 (j + 1) (by omega)
            · subst j
              have hf1 := ih s' (by omega)
              have hf2 : f (s' + 1) (s' + 1) = (1, 1) := f_ge_self (s' + 1) (s' + 1) le_rfl
              have hf3 : f (s' + 1) (s' + 2) = (1, 1) := f_ge_self (s' + 1) (s' + 2) (by omega)
              have hfs : f (s' + 2) (s' + 1) =
                  (2 * ((f (s' + 1) (s' + 1)).1 * (f (s' + 1) (s' + 1)).2 /
                      ((f (s' + 1) (s' + 1)).1 + 2 * (f (s' + 1) (s' + 1)).2)) +
                    ((f (s' + 1) (s' + 1)).1 * (f (s' + 1) (s' + 1)).2 /
                      ((f (s' + 1) (s' + 1)).1 + 2 * (f (s' + 1) (s' + 1)).2)) ^ 2 /
                      ((f (s' + 1) s').2 ^ 2 / ((f (s' + 1) s').1 + 2 * (f (s' + 1) s').2)),
                   2 * ((f (s' + 1) (s' + 1)).2 ^ 2 /
                      ((f (s' + 1) (s' + 1)).1 + 2 * (f (s' + 1) (s' + 1)).2)) +
                    (f (s' + 1) (s' + 2)).1 * (f (s' + 1) (s' + 2)).2 /
                      ((f (s' + 1) (s' + 2)).1 + 2 * (f (s' + 1) (s' + 2)).2)) := rfl
              rw [hfs, hf2, hf3, hf1]
              have hm1 : s' + 1 - 1 - s' = 0 := by omega
              have hm2 : s' + 1 - s' = 1 := by omega
              have hm3 : s' + 2 - 1 - (s' + 1) = 0 := by omega
              have hm4 : s' + 2 - (s' + 1) = 1 := by omega
              simp only [p1Expr, p2Expr, hm1, hm2, hm3, hm4]
              have hb := (step_a_b 0 s').2
              rw [hb]
              ext
              · dsimp
                have hid2 := hankel_id2 0 (s' + 1) (by omega)
                rw [Nat.add_sub_cancel] at hid2
                have hbr := boundary_R_next_id (s' + 1) (by omega)
                have hU1 := (HU_pos 1 (s' + 1)).ne'
                have hV0 := (HV_pos 0 (s' + 1)).ne'
                have hV1 := (HV_pos 1 (s' + 1)).ne'
                have hV2 := (HV_pos 2 s').ne'
                calc 2 * (1 * 1 / (1 + 2 * 1)) +
                      (1 * 1 / (1 + 2 * 1)) ^ 2 / (HU 1 (s' + 1) ^ 2 / (2 * HV 2 s' * HV 0 (s' + 1)))
                    = (6 * HU 1 (s' + 1) ^ 2 * HV 1 (s' + 1) ^ 2 +
                        2 * HV 2 s' * (HV 0 (s' + 1) * HV 1 (s' + 1)) * HV 1 (s' + 1)) /
                        (9 * HU 1 (s' + 1) ^ 2 * HV 1 (s' + 1) ^ 2) := by
                      field_simp [hU1, hV0, hV1, hV2]; ring
                  _ = 6 * HU 1 (s' + 1) * HV 1 (s' + 1) *
                        (HU 1 (s' + 1) * HV 1 (s' + 1) + HU 0 (s' + 2) * HV 2 s') /
                        (9 * HU 1 (s' + 1) ^ 2 * HV 1 (s' + 1) ^ 2) := by
                      rw [show s' + 1 + 1 = s' + 2 by rfl] at hbr
                      rw [hbr]; ring
                  _ = 6 * HU 1 (s' + 1) * HV 1 (s' + 1) * (HV 0 (s' + 1) * HU 2 (s' + 1)) /
                        (9 * HU 1 (s' + 1) ^ 2 * HV 1 (s' + 1) ^ 2) := by
                      rw [show (0 : ℕ) + 1 = 1 by rfl, show (0 : ℕ) + 2 = 2 by rfl,
                        show s' + 1 + 1 = s' + 2 by rfl] at hid2
                      rw [hid2]
                  _ = 2 * HU 0 (s' + 2) * HU 2 (s' + 1) / HV 1 (s' + 1) ^ 2 := by
                      rw [show s' + 1 + 1 = s' + 2 by rfl] at hbr
                      rw [show 6 * HU 1 (s' + 1) * HV 1 (s' + 1) * (HV 0 (s' + 1) * HU 2 (s' + 1)) =
                            6 * HU 1 (s' + 1) * (HV 0 (s' + 1) * HV 1 (s' + 1)) * HU 2 (s' + 1) by ring,
                          hbr]
                      field_simp [hU1, hV0, hV1]
                      ring
              · dsimp
                have hbr := boundary_R_id (s' + 2) (by omega)
                rw [show s' + 2 - 1 = s' + 1 by omega] at hbr
                have hV0 := (HV_pos 0 (s' + 2)).ne'
                have hV1 := (HV_pos 1 (s' + 1)).ne'
                calc 2 * (1 ^ 2 / (1 + 2 * 1)) + 1 * 1 / (1 + 2 * 1) = 1 := by norm_num
                  _ = HU 0 (s' + 2) * HU 1 (s' + 2) / (HV 1 (s' + 1) * HV 0 (s' + 2)) := by
                      rw [hbr]; field_simp [hV0, hV1]
            · omega

lemma edge_eq_two_mul_u (s : ℕ) (hs : 1 ≤ s) : edge s = ((2 * u (s - 1) : ℚ) : ℝ) := by
  unfold edge
  rw [leftDiagonal_eq_f s hs, f_eq_hankel s 0 hs]
  simp [p1Expr, HU_zero, HV_zero, HU_one]

/-! ## Section 6: Asymptotics, bounds, and monotonicity for main -/

lemma u_pos (k : ℕ) : 0 < u k := by
  simpa [HU_one] using HU_pos k 1

lemma edge_pos {s : ℕ} (hs : 1 ≤ s) : 0 < edge s := by
  rw [edge_eq_two_mul_u s hs]
  exact_mod_cast mul_pos (by norm_num : (0 : ℚ) < 2) (u_pos (s - 1))

lemma edge_one : edge 1 = 2 / 3 := by
  rw [edge_eq_two_mul_u 1 le_rfl]; norm_num [u_zero]

lemma edge_two : edge 2 = 1 / 2 := by
  rw [edge_eq_two_mul_u 2 (by omega)]; norm_num [u_one]

lemma edge_three : edge 3 = 13 / 32 := by
  rw [edge_eq_two_mul_u 3 (by omega)]; norm_num [u_two]

lemma edge_four : edge 4 = 89 / 256 := by
  rw [edge_eq_two_mul_u 4 (by omega)]; norm_num [u_three]

lemma approxA_one : approxA 1 = 2 / 3 := by
  simp [approxA]

lemma approxA_two : approxA 2 = 4 / 9 := by
  simp [approxA]; norm_num

lemma approxA_three : approxA 3 = 16 / 45 := by
  simp [approxA, Finset.prod_range_succ]; norm_num

lemma approxA_succ (s : ℕ) (hs : 1 ≤ s) :
    approxA (s + 1) = approxA s * ((2 * (s : ℝ)) / (2 * s + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  simp only [approxA, Nat.add_sub_cancel, Finset.prod_range_succ]
  push_cast
  ring

lemma approxA_pos {s : ℕ} (hs : 1 ≤ s) : 0 < approxA s := by
  unfold approxA
  refine mul_pos (by norm_num) (Finset.prod_pos fun i _ => by positivity)

lemma approxP_pos {s : ℕ} (hs : 1 ≤ s) : 0 < approxP s := by
  unfold approxP
  refine Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity))

def phi (k : ℕ) : ℚ := (2 * (k : ℚ) + 1) * w k

lemma phi_pos (k : ℕ) : 0 < phi k := by
  unfold phi
  exact mul_pos (by positivity) (w_pos k)

lemma phi_succ (k : ℕ) : phi (k + 1) = (2 * (k : ℚ) + 3) / (2 * (k : ℚ) + 2) * phi k := by
  have hk2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
  have h1 := w_succ k
  unfold phi
  push_cast
  have h2 : w (k + 1) = (2 * (k : ℚ) + 1) / (2 * (k : ℚ) + 2) * w k := by
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hk1, hk2]
    linarith
  rw [h2]
  field_simp [hk2]
  ring

lemma prod_ratio_eq (k : ℕ) :
    ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3) = ((phi k : ℚ) : ℝ)⁻¹ := by
  induction k with
  | zero => simp [phi, w_zero]
  | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      have hphi := congrArg (fun q : ℚ => (q : ℝ)) (phi_succ k)
      push_cast at hphi
      have hne1 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      have hne2 : ((phi k : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (phi_pos k).ne'
      rw [hphi]
      field_simp [hne1, hne2]

lemma approxA_eq (s : ℕ) (hs : 1 ≤ s) :
    approxA s = (2 / 3 : ℝ) / ((2 * ((s - 1 : ℕ) : ℝ) + 1) * (w (s - 1) : ℝ)) := by
  unfold approxA
  rw [prod_ratio_eq (s - 1)]
  unfold phi
  push_cast
  ring

lemma wallis_mul_w_sq (k : ℕ) :
    (2 * (k : ℝ) + 1) * (w k : ℝ) ^ 2 * Real.Wallis.W k = 1 := by
  induction k with
  | zero => simp [Real.Wallis.W, w_zero]
  | succ k ih =>
      rw [Real.Wallis.W_succ]
      have hw : (w (k + 1) : ℝ) = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (w k : ℝ) := by
        have hq := w_succ k
        have hqr := congrArg (fun q : ℚ => (q : ℝ)) hq
        push_cast at hqr
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]
        linarith
      rw [hw]
      have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hk2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have hk3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      push_cast
      calc (2 * ((k : ℝ) + 1) + 1) * (((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (w k : ℝ)) ^ 2) *
            (Real.Wallis.W k * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3))))
          = (2 * (k : ℝ) + 1) * (w k : ℝ) ^ 2 * Real.Wallis.W k := by
            field_simp [hk1, hk2, hk3]; ring
        _ = 1 := ih

lemma wallis_inv_le (k : ℕ) :
    (Real.Wallis.W k)⁻¹ ≤ (2 / π) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)) := by
  have hW : π / 2 * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ≤ Real.Wallis.W k := by
    have h := Real.Wallis.le_W k
    rw [mul_comm (π / 2)]
    simpa [mul_div_assoc] using h
  have hWp : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
  have hpi : 0 < π := Real.pi_pos
  have hk1 : 0 < 2 * (k : ℝ) + 1 := by positivity
  have hk2 : 0 < 2 * (k : ℝ) + 2 := by positivity
  rw [inv_le_iff_one_le_mul₀ hWp]
  calc (1 : ℝ) = ((2 / π) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1))) *
        (π / 2 * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))) := by
        field_simp [hpi.ne', hk1.ne', hk2.ne']
    _ ≤ ((2 / π) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1))) * Real.Wallis.W k := by
        exact mul_le_mul_of_nonneg_left hW (by positivity)

lemma approxA_div_approxP_sq (k : ℕ) :
    (approxA (k + 1) / approxP (k + 1)) ^ 2 =
      (4 * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * (Real.Wallis.W k / π) := by
  rw [approxA_eq (k + 1) (by omega), Nat.add_sub_cancel]
  unfold approxP
  push_cast
  have hsq : Real.sqrt (π / (9 * ((k : ℝ) + 1))) ^ 2 = π / (9 * ((k : ℝ) + 1)) :=
    Real.sq_sqrt (by positivity [Real.pi_pos])
  have hw := wallis_mul_w_sq k
  have hW : (Real.Wallis.W k) ≠ 0 := (Real.Wallis.W_pos k).ne'
  have hwpos : (w k : ℝ) ≠ 0 := by exact_mod_cast (w_pos k).ne'
  have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  rw [div_pow, div_pow, hsq]
  have hww : ((2 * (k : ℝ) + 1) * (w k : ℝ)) ^ 2 = (2 * (k : ℝ) + 1) * ((Real.Wallis.W k)⁻¹) := by
    have : (Real.Wallis.W k)⁻¹ = (2 * (k : ℝ) + 1) * (w k : ℝ) ^ 2 := by
      field_simp [hW]; linarith
    rw [this]; ring
  rw [hww]
  field_simp [hW, hk1, hpi]
  ring

lemma tendsto_approxA_div_approxP_shift :
    Tendsto (fun k : ℕ => approxA (k + 1) / approxP (k + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => 4 * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) atTop (𝓝 2) := by
    have hlim : Tendsto (fun x : ℝ => (4 + 4 / x) / (2 + 1 / x)) atTop (𝓝 ((4 + 0) / (2 + 0))) := by
      refine Tendsto.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    have hev : ∀ᶠ k : ℕ in atTop,
        (4 + 4 / (k : ℝ)) / (2 + 1 / (k : ℝ)) = 4 * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
      have hkp : (k : ℝ) ≠ 0 := by positivity
      field_simp [hkp]
    have hcomp := (hlim.comp tendsto_natCast_atTop_atTop).congr' hev
    rwa [show ((4 + 0) / (2 + 0) : ℝ) = 2 by norm_num] at hcomp
  have h2 : Tendsto (fun k : ℕ => Real.Wallis.W k / π) atTop (𝓝 (1 / 2)) := by
    have hw := Real.Wallis.tendsto_W_nhds_pi_div_two.div_const π
    have : (π / 2) / π = 1 / 2 := by field_simp [Real.pi_pos.ne']
    rwa [this] at hw
  have hsq : Tendsto (fun k : ℕ => (approxA (k + 1) / approxP (k + 1)) ^ 2) atTop (𝓝 1) := by
    have := (h1.mul h2).congr (fun k => (approxA_div_approxP_sq k).symm)
    simpa using this
  have hrt := hsq.sqrt
  rw [Real.sqrt_one] at hrt
  refine hrt.congr (fun k => ?_)
  exact Real.sqrt_sq (div_pos (approxA_pos (by omega)) (approxP_pos (by omega))).le

lemma tendsto_approxA_div_approxP :
    Tendsto (fun s : ℕ => approxA s / approxP s) atTop (𝓝 1) :=
  (Filter.tendsto_add_atTop_iff_nat 1).mp tendsto_approxA_div_approxP_shift

lemma approxA_div_approxP_lt (n : ℕ) :
    approxA (n + 2) / approxP (n + 2) < approxA (n + 1) / approxP (n + 1) := by
  have ha1 := approxA_pos (by omega : 1 ≤ n + 1)
  have ha2 := approxA_pos (by omega : 1 ≤ n + 2)
  have hp1 := approxP_pos (by omega : 1 ≤ n + 1)
  have hp2 := approxP_pos (by omega : 1 ≤ n + 2)
  rw [div_lt_div_iff₀ hp2 hp1]
  have hr : approxA (n + 2) * approxP (n + 1) < approxA (n + 1) * approxP (n + 2) := by
    rw [approxA_succ (n + 1) (by omega)]
    have hmul : (2 * ((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) * approxP (n + 1) <
        approxP (n + 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * ((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) * approxP (n + 1))]
      unfold approxP
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos])]
      push_cast
      have hpi : 0 < π := Real.pi_pos
      rw [div_pow, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (2 * ((n : ℝ) + 1) + 1) ^ 2 * (9 * ((n : ℝ) + 1)) -
          (2 * ((n : ℝ) + 1)) ^ 2 * (9 * ((n : ℝ) + 2)) = 9 * ((n : ℝ) + 1) := by ring
      have hpoly : (2 * ((n : ℝ) + 1)) ^ 2 * (9 * ((n : ℝ) + 2)) <
          (2 * ((n : ℝ) + 1) + 1) ^ 2 * (9 * ((n : ℝ) + 1)) := by linarith
      nlinarith [hpoly, hpi]
    calc approxA (n + 1) * (2 * ((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) * approxP (n + 1)
        = approxA (n + 1) * ((2 * ((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) * approxP (n + 1)) := by ring
      _ < approxA (n + 1) * approxP (n + 2) := mul_lt_mul_of_pos_left hmul ha1
  exact hr

lemma lt_of_strictAnti_tendsto {g : ℕ → ℝ} {L : ℝ}
    (hanti : ∀ n, g (n + 1) < g n) (htend : Tendsto g atTop (𝓝 L)) (n : ℕ) :
    L < g n := by
  have hge : ∀ m, L ≤ g m := by
    intro m
    by_contra hlt
    push_neg at hlt
    have heps : 0 < L - g m := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (L - g m) heps
    let M := max N (m + 1)
    have hm_lt : g M < g m := by
      have hle : ∀ d, g (m + d + 1) < g m := by
        intro d
        induction d with
        | zero => exact hanti m
        | succ d ih => exact (hanti (m + d + 1)).trans ih
      obtain ⟨d, hd⟩ : ∃ d, M = m + d + 1 := ⟨M - m - 1, by omega⟩
      rw [hd]
      exact hle d
    have hM := hN M (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hM
    linarith
  exact (hge (n + 1)).trans_lt (hanti n)

lemma approxP_lt_approxA (n : ℕ) : approxP (n + 1) < approxA (n + 1) := by
  have h := lt_of_strictAnti_tendsto approxA_div_approxP_lt tendsto_approxA_div_approxP_shift n
  exact (one_lt_div (approxP_pos (by omega))).mp h

lemma approxA_sub_approxP_lt (n : ℕ) :
    approxA (n + 2) - approxP (n + 2) < approxA (n + 1) - approxP (n + 1) := by
  have ha1 := approxA_pos (by omega : 1 ≤ n + 1)
  have hp1 := approxP_pos (by omega : 1 ≤ n + 1)
  have hp2 := approxP_pos (by omega : 1 ≤ n + 2)
  have hratio : approxA (n + 2) / approxP (n + 2) < approxA (n + 1) / approxP (n + 1) :=
    approxA_div_approxP_lt n
  have hr1 : approxP (n + 1) - approxP (n + 2) < approxP (n + 1) * (1 / (2 * (n : ℝ) + 3)) := by
    have hmul : (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 3)) * approxP (n + 1) < approxP (n + 2) := by
      have hdiv := approxA_div_approxP_lt n
      rw [approxA_succ (n + 1) (by omega), div_lt_div_iff₀ hp2 hp1] at hdiv
      have : approxA (n + 1) * ((2 * ((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) * approxP (n + 1)) <
          approxA (n + 1) * approxP (n + 2) := by linarith
      have hlt := lt_of_mul_lt_mul_left this ha1.le
      push_cast at hlt
      have : (2 * ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1) + 1)) * approxP (n + 1) =
          (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 3)) * approxP (n + 1) := by ring
      rwa [← this]
    have hsub : approxP (n + 1) - (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 3)) * approxP (n + 1) =
        approxP (n + 1) * (1 / (2 * (n : ℝ) + 3)) := by
      have hd : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hd]; ring
    linarith
  have hr2 : approxP (n + 1) * (1 / (2 * (n : ℝ) + 3)) < approxA (n + 1) - approxA (n + 2) := by
    have hdiff : approxA (n + 1) - approxA (n + 2) = approxA (n + 1) * (1 / (2 * (n : ℝ) + 3)) := by
      rw [approxA_succ (n + 1) (by omega)]
      push_cast
      have hn : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
      field_simp [hn]; ring
    rw [hdiff]
    exact mul_lt_mul_of_pos_right (approxP_lt_approxA n) (by positivity)
  linarith

lemma one_lt_ratioLimit : 1 < ratioLimit := by
  unfold ratioLimit
  rw [one_lt_div Real.pi_pos]
  have hpi : π < 3.15 := Real.pi_lt_d2
  have h3 : (3.15 : ℝ) < 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.15),
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt 3)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

lemma edge_ratio_lt (s : ℕ) (hs : 3 ≤ s) :
    edge (s + 1) / edge s < 2 * (s : ℝ) / (2 * (s : ℝ) + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 3 := ⟨s - 3, by omega⟩
  induction n with
  | zero =>
      rw [show 0 + 3 = 3 by rfl, edge_four, edge_three]
      norm_num
  | succ n ih =>
      have hk := ih (by omega)
      set m : ℕ := n + 3
      have hm_ge : 3 ≤ m := by omega
      have hu_rec_r :
          8 * ((m : ℝ) + 1) * ((u (m + 1) : ℚ) : ℝ) =
            (10 * ((m : ℝ) + 1) - 7) * ((u m : ℚ) : ℝ) -
              2 * (((m : ℝ) + 1) - 2) * ((u (m - 1) : ℚ) : ℝ) := by
        have hq := u_rec m (by omega)
        have hne1 : m ≠ 1 := by omega
        rw [if_neg hne1] at hq
        have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
        push_cast at hr
        exact hr
      have hm1 : 1 ≤ m := by omega
      have he0 : edge m = 2 * ((u (m - 1) : ℚ) : ℝ) := by
        simpa using edge_eq_two_mul_u m hm1
      have he1 : edge (m + 1) = 2 * ((u m : ℚ) : ℝ) := by
        simpa [Nat.add_sub_cancel] using edge_eq_two_mul_u (m + 1) (by omega)
      have he2 : edge (m + 2) = 2 * ((u (m + 1) : ℚ) : ℝ) := by
        simpa [Nat.add_sub_cancel] using edge_eq_two_mul_u (m + 2) (by omega)
      have hep0 : 0 < edge m := edge_pos hm1
      have hep1 : 0 < edge (m + 1) := edge_pos (by omega)
      have hrec_e :
          8 * ((m : ℝ) + 1) * edge (m + 2) =
            (10 * (m : ℝ) + 3) * edge (m + 1) - 2 * ((m : ℝ) - 1) * edge m := by
        rw [he0, he1, he2]; linarith
      have hk' : edge (m + 1) * (2 * (m : ℝ) + 1) < 2 * (m : ℝ) * edge m := by
        rwa [div_lt_div_iff₀ hep0 (by positivity : 0 < 2 * (m : ℝ) + 1)] at hk
      rw [show n + 1 + 3 = m + 1 by omega, div_lt_div_iff₀ hep1 (by positivity)]
      push_cast
      have hcomb :
          2 * (m : ℝ) * (8 * ((m : ℝ) + 1) * edge (m + 2)) <
            2 * (m : ℝ) * ((10 * (m : ℝ) + 3) * edge (m + 1)) -
              2 * ((m : ℝ) - 1) * (edge (m + 1) * (2 * (m : ℝ) + 1)) := by
        have hpos : 0 < 2 * ((m : ℝ) - 1) := by
          have : (3 : ℝ) ≤ m := by exact_mod_cast hm_ge
          linarith
        have hmul := mul_lt_mul_of_pos_left hk' hpos
        nlinarith [hrec_e]
      have hmp : (3 : ℝ) ≤ m := by exact_mod_cast hm_ge
      have hcomb2 : 2 * (m : ℝ) * (8 * ((m : ℝ) + 1) * edge (m + 2)) * (2 * (m : ℝ) + 3) <
          (2 * (m : ℝ) * ((10 * (m : ℝ) + 3) * edge (m + 1)) -
            2 * ((m : ℝ) - 1) * (edge (m + 1) * (2 * (m : ℝ) + 1))) * (2 * (m : ℝ) + 3) :=
        mul_lt_mul_of_pos_right hcomb (by linarith)
      have halg :
          (2 * (m : ℝ) * ((10 * (m : ℝ) + 3) * edge (m + 1)) -
            2 * ((m : ℝ) - 1) * (edge (m + 1) * (2 * (m : ℝ) + 1))) * (2 * (m : ℝ) + 3) ≤
            16 * (m : ℝ) * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) * edge (m + 1)) := by
        have hdiff :
            16 * (m : ℝ) * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) * edge (m + 1)) -
              (2 * (m : ℝ) * ((10 * (m : ℝ) + 3) * edge (m + 1)) -
                2 * ((m : ℝ) - 1) * (edge (m + 1) * (2 * (m : ℝ) + 1))) * (2 * (m : ℝ) + 3) =
              2 * (2 * (m : ℝ) - 3) * edge (m + 1) := by ring
        have hpos2 : 0 ≤ 2 * (2 * (m : ℝ) - 3) * edge (m + 1) := by
          have : 0 ≤ 2 * (m : ℝ) - 3 := by linarith
          exact mul_nonneg (mul_nonneg (by norm_num) this) hep1.le
        linarith
      have hfin : (16 * (m : ℝ) * ((m : ℝ) + 1)) * (edge (m + 2) * (2 * (m : ℝ) + 3)) <
          (16 * (m : ℝ) * ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 1) * edge (m + 1)) := by
        have hl : (16 * (m : ℝ) * ((m : ℝ) + 1)) * (edge (m + 2) * (2 * (m : ℝ) + 3)) =
            2 * (m : ℝ) * (8 * ((m : ℝ) + 1) * edge (m + 2)) * (2 * (m : ℝ) + 3) := by ring
        rw [hl]
        exact hcomb2.trans_le halg
      have hres := lt_of_mul_lt_mul_left hfin (by positivity : (0 : ℝ) ≤ 16 * (m : ℝ) * ((m : ℝ) + 1))
      linarith

lemma edge_div_approxA_lt (n : ℕ) :
    edge (n + 4) / approxA (n + 4) < edge (n + 3) / approxA (n + 3) := by
  have hr := edge_ratio_lt (n + 3) (by omega)
  have hep := edge_pos (by omega : 1 ≤ n + 3)
  have ha3 := approxA_pos (by omega : 1 ≤ n + 3)
  have ha4 := approxA_pos (by omega : 1 ≤ n + 4)
  rw [approxA_succ (n + 3) (by omega), div_lt_div_iff₀ (by positivity) ha3]
  rw [div_lt_div_iff₀ hep (by positivity)] at hr
  push_cast at hr ⊢
  have hd : 0 < 2 * ((n : ℝ) + 3) + 1 := by positivity
  rw [show edge (n + 3) * (approxA (n + 3) * (2 * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 3) + 1))) =
      (2 * ((n : ℝ) + 3) * edge (n + 3) * approxA (n + 3)) / (2 * ((n : ℝ) + 3) + 1) by ring,
      lt_div_iff₀ hd]
  nlinarith [ha3]

lemma edge_two_div_lt_three : edge 2 / approxA 2 < edge 3 / approxA 3 := by
  rw [edge_two, edge_three, approxA_two, approxA_three]; norm_num

lemma edge_three_sub_lt_two : edge 3 - approxA 3 < edge 2 - approxA 2 := by
  rw [edge_two, edge_three, approxA_two, approxA_three]; norm_num

def Psum (k : ℕ) : ℚ := ∑ m ∈ Finset.range (k + 1), cHalf m

lemma geom_four_sum (n : ℕ) :
    ∑ t ∈ Finset.range n, (1 / 4 : ℚ) ^ t = 4 / 3 * (1 - (1 / 4 : ℚ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

lemma Psum_ge (k : ℕ) : (5 / 6 : ℚ) ≤ Psum k := by
  unfold Psum
  rw [Finset.sum_range_succ', cHalf_zero]
  have hbound : ∑ x ∈ Finset.range k, cHalf (x + 1) ≥ - (1 / 6 : ℚ) := by
    have hsum : ∑ x ∈ Finset.range k, (-cHalf (x + 1)) ≤ 1 / 6 := by
      calc ∑ x ∈ Finset.range k, (-cHalf (x + 1))
          = ∑ x ∈ Finset.range k, aTerm (x + 1) := by
            refine Finset.sum_congr rfl fun x _ => by simp [cHalf_eq_neg_aTerm]
        _ ≤ ∑ x ∈ Finset.range k, (1 / (2 * 4 ^ (x + 1)) : ℚ) := by
            refine Finset.sum_le_sum fun x _ => aTerm_le (by omega)
        _ = (1 / 8 : ℚ) * ∑ x ∈ Finset.range k, (1 / 4 : ℚ) ^ x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by rw [pow_succ, one_div_pow]; ring
        _ = (1 / 8 : ℚ) * (4 / 3 * (1 - (1 / 4 : ℚ) ^ k)) := by rw [geom_four_sum]
        _ ≤ 1 / 6 := by
            have : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ k := by positivity
            linarith
    have hneg : ∑ x ∈ Finset.range k, (-cHalf (x + 1)) = - ∑ x ∈ Finset.range k, cHalf (x + 1) := by
      rw [Finset.sum_neg_distrib]
    linarith
  linarith

lemma coeff_SMinus_sq (n : ℕ) :
    PowerSeries.coeff n (SMinus ^ 2) = if n = 0 then 1 else if n = 1 then -1 / 4 else 0 := by
  rw [SMinus_sq]
  rcases n with _ | _ | n
  · simp
  · simp; ring
  · simp [PowerSeries.coeff_succ_X_mul]

lemma Psum_sq_sub (k : ℕ) (hk : 1 ≤ k) :
    Psum k ^ 2 - 3 / 4 =
      ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p => k < p.1 + p.2),
        aTerm p.1 * aTerm p.2 := by
  let S := Finset.range (k + 1) ×ˢ Finset.range (k + 1)
  have hsq : Psum k ^ 2 = ∑ p ∈ S, cHalf p.1 * cHalf p.2 := by
    dsimp [S]
    rw [Finset.sum_product, sq, Psum, Finset.sum_mul_sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 ≤ k)
      (fun p => cHalf p.1 * cHalf p.2)
  have hlow : ∑ p ∈ S.filter (fun p => p.1 + p.2 ≤ k), cHalf p.1 * cHalf p.2 = 3 / 4 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S.filter (fun p => p.1 + p.2 ≤ k))
      (t := Finset.range (k + 1)) (g := fun p => p.1 + p.2)
      (fun p hp => Finset.mem_range.mpr (by rw [Finset.mem_filter] at hp; omega))
      (fun p => cHalf p.1 * cHalf p.2)
    rw [← hfib]
    have hterm : ∀ n ∈ Finset.range (k + 1),
        ∑ p ∈ (S.filter (fun p => p.1 + p.2 ≤ k)).filter (fun p => p.1 + p.2 = n),
          cHalf p.1 * cHalf p.2 = PowerSeries.coeff n (SMinus ^ 2) := by
      intro n hn
      rw [Finset.mem_range] at hn
      rw [sq, PowerSeries.coeff_mul]
      simp only [SMinus, PowerSeries.coeff_mk]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · rintro ⟨⟨_, _⟩, h⟩; exact h
      · intro h; refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, h⟩
    rw [Finset.sum_congr rfl hterm]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hz' : ∑ x ∈ Finset.range k', PowerSeries.coeff (x + 1 + 1) (SMinus ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun x _ => by rw [coeff_SMinus_sq]; simp
    have hs1 : ∑ x ∈ Finset.range (k' + 1 + 1), PowerSeries.coeff x (SMinus ^ 2) =
        PowerSeries.coeff 0 (SMinus ^ 2) +
          (∑ x ∈ Finset.range k', PowerSeries.coeff (x + 1 + 1) (SMinus ^ 2) +
            PowerSeries.coeff 1 (SMinus ^ 2)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      ring
    rw [hs1, hz', coeff_SMinus_sq, coeff_SMinus_sq]
    norm_num
  have hhigh : ∑ p ∈ S.filter (fun p => ¬ p.1 + p.2 ≤ k), cHalf p.1 * cHalf p.2 =
      ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p => k < p.1 + p.2),
        aTerm p.1 * aTerm p.2 := by
    have hset : S.filter (fun p => ¬ p.1 + p.2 ≤ k) =
        (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p => k < p.1 + p.2) := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hset]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [cHalf_eq_neg_aTerm]
  linarith [hsq, hsplit, hlow, hhigh]

lemma Psum_sq_bound (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ Psum k ^ 2 - 3 / 4 ∧ Psum k ^ 2 - 3 / 4 ≤ (k : ℚ) / (12 * 4 ^ k) := by
  rw [Psum_sq_sub k hk]
  constructor
  · refine Finset.sum_nonneg fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact mul_nonneg (aTerm_pos hp.1.1.1).le (aTerm_pos hp.1.2.1).le
  · calc ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p => k < p.1 + p.2),
          aTerm p.1 * aTerm p.2
        ≤ ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p => k < p.1 + p.2),
            (1 / (2 * 4 ^ p.1) : ℚ) * (1 / (2 * 4 ^ p.2)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          exact mul_le_mul (aTerm_le hp.1.1.1) (aTerm_le hp.1.2.1)
            (aTerm_pos hp.1.2.1).le (by positivity)
      _ = ∑ i ∈ Finset.Icc 1 k,
            (1 / (2 * 4 ^ i) : ℚ) *
              ∑ j ∈ Finset.Icc 1 k, (if k < i + j then (1 / (2 * 4 ^ j) : ℚ) else 0) := by
          rw [Finset.sum_filter]
          have hif : ∀ p : ℕ × ℕ,
              (if k < p.1 + p.2 then (1 / (2 * 4 ^ p.1) : ℚ) * (1 / (2 * 4 ^ p.2)) else 0) =
              (1 / (2 * 4 ^ p.1) : ℚ) * (if k < p.1 + p.2 then (1 / (2 * 4 ^ p.2) : ℚ) else 0) := by
            intro p; split_ifs <;> ring
          simp_rw [hif, Finset.sum_product, ← Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.Icc 1 k, (1 / (12 * 4 ^ k) : ℚ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          have hinner : ∑ j ∈ Finset.Icc 1 k, (if k < i + j then (1 / (2 * 4 ^ j) : ℚ) else 0) ≤
              2 / (3 * 4 ^ (k + 1 - i)) := by
            rw [← Finset.sum_filter]
            have hset : (Finset.Icc 1 k).filter (fun j => k < i + j) = Finset.Icc (k + 1 - i) k := by
              ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hset]
            have hbij : ∑ j ∈ Finset.Icc (k + 1 - i) k, (1 / (2 * 4 ^ j) : ℚ) =
                (1 / (2 * 4 ^ (k + 1 - i)) : ℚ) * ∑ t ∈ Finset.range i, (1 / 4 : ℚ) ^ t := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun j _ => j - (k + 1 - i)) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
              · intro j₁ hj₁ j₂ hj₂ h
                rw [Finset.mem_Icc] at hj₁ hj₂; omega
              · intro t ht
                rw [Finset.mem_range] at ht
                refine ⟨k + 1 - i + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j hj
                rw [Finset.mem_Icc] at hj
                have hjadd : j = (k + 1 - i) + (j - (k + 1 - i)) := by omega
                conv_lhs => rw [hjadd, pow_add]
                rw [one_div_pow]
                ring
            rw [hbij, geom_four_sum]
            have h4 : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ i := by positivity
            have h4p : (0 : ℚ) < (4 : ℚ) ^ (k + 1 - i) := by positivity
            calc (1 / (2 * 4 ^ (k + 1 - i)) : ℚ) * (4 / 3 * (1 - (1 / 4 : ℚ) ^ i))
                ≤ (1 / (2 * 4 ^ (k + 1 - i)) : ℚ) * (4 / 3 * 1) := by gcongr; linarith
              _ = 2 / (3 * 4 ^ (k + 1 - i)) := by ring
          calc (1 / (2 * 4 ^ i) : ℚ) *
                ∑ j ∈ Finset.Icc 1 k, (if k < i + j then (1 / (2 * 4 ^ j) : ℚ) else 0)
              ≤ (1 / (2 * 4 ^ i) : ℚ) * (2 / (3 * 4 ^ (k + 1 - i))) := by gcongr
            _ = 1 / (12 * 4 ^ k) := by
                have hpow : (4 : ℚ) ^ i * (4 : ℚ) ^ (k + 1 - i) = 4 * (4 : ℚ) ^ k := by
                  rw [← pow_add, show i + (k + 1 - i) = k + 1 by omega, pow_succ']
                have hi4 : (4 : ℚ) ^ i ≠ 0 := by positivity
                have hki4 : (4 : ℚ) ^ (k + 1 - i) ≠ 0 := by positivity
                have hk4 : (4 : ℚ) ^ k ≠ 0 := by positivity
                calc (1 / (2 * (4 : ℚ) ^ i)) * (2 / (3 * (4 : ℚ) ^ (k + 1 - i)))
                    = 2 / (6 * ((4 : ℚ) ^ i * (4 : ℚ) ^ (k + 1 - i))) := by ring
                  _ = 2 / (6 * (4 * (4 : ℚ) ^ k)) := by rw [hpow]
                  _ = 1 / (12 * (4 : ℚ) ^ k) := by ring
      _ = (k : ℚ) / (12 * 4 ^ k) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring

lemma Psum_ge_sqrt3_div_2 (k : ℕ) (hk : 1 ≤ k) : Real.sqrt 3 / 2 ≤ (Psum k : ℝ) := by
  have hsq : (3 / 4 : ℝ) ≤ (Psum k : ℝ) ^ 2 := by
    have hq := (Psum_sq_bound k hk).1
    have hr := congrArg (fun q : ℚ => (q : ℝ)) (sub_add_cancel (Psum k ^ 2) (3 / 4 : ℚ))
    have hqr : (0 : ℝ) ≤ ((Psum k ^ 2 - 3 / 4 : ℚ) : ℝ) := by exact_mod_cast hq
    push_cast at hqr
    linarith
  have hpos : 0 ≤ (Psum k : ℝ) := by
    have : ((5 / 6 : ℚ) : ℝ) ≤ (Psum k : ℝ) := by exact_mod_cast Psum_ge k
    linarith
  rw [← Real.sqrt_sq hpos]
  calc Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt ((Psum k : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq

lemma Psum_sub_le (k : ℕ) (hk : 1 ≤ k) :
    (Psum k : ℝ) - Real.sqrt 3 / 2 ≤ (k : ℝ) / (12 * Real.sqrt 3 * 4 ^ k) := by
  have hge := Psum_ge_sqrt3_div_2 k hk
  have hsum : Real.sqrt 3 ≤ (Psum k : ℝ) + Real.sqrt 3 / 2 := by linarith
  have hsq : (Psum k : ℝ) ^ 2 - 3 / 4 ≤ (k : ℝ) / (12 * 4 ^ k) := by
    have hq := (Psum_sq_bound k hk).2
    have hr : ((Psum k ^ 2 - 3 / 4 : ℚ) : ℝ) ≤ (((k : ℚ) / (12 * 4 ^ k) : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    exact hr
  have hdiff : ((Psum k : ℝ) - Real.sqrt 3 / 2) * ((Psum k : ℝ) + Real.sqrt 3 / 2) =
      (Psum k : ℝ) ^ 2 - 3 / 4 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [h3]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  calc (Psum k : ℝ) - Real.sqrt 3 / 2
      = ((Psum k : ℝ) ^ 2 - 3 / 4) / ((Psum k : ℝ) + Real.sqrt 3 / 2) := by
        rw [eq_div_iff (show (Psum k : ℝ) + Real.sqrt 3 / 2 ≠ 0 by linarith)]
        exact hdiff
    _ ≤ ((k : ℝ) / (12 * 4 ^ k)) / ((Psum k : ℝ) + Real.sqrt 3 / 2) :=
        div_le_div_of_nonneg_right hsq (by linarith)
    _ ≤ ((k : ℝ) / (12 * 4 ^ k)) / Real.sqrt 3 :=
        div_le_div_of_nonneg_left (by positivity) hs3 hsum
    _ = (k : ℝ) / (12 * Real.sqrt 3 * 4 ^ k) := by ring

lemma nat_k_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rcases k with _ | k
      · norm_num
      · calc k + 1 + 1 ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := by
              have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
              omega
          _ = 2 ^ (k + 1 + 1) := by rw [pow_succ]; ring

lemma tendsto_Psum : Tendsto (fun k : ℕ => (Psum k : ℝ)) atTop (𝓝 (Real.sqrt 3 / 2)) := by
  have hzero : Tendsto (fun k : ℕ => (k : ℝ) / (12 * Real.sqrt 3 * 4 ^ k)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k / (12 * Real.sqrt 3)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.div_const (12 * Real.sqrt 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow ?_ ?_
    · intro k; positivity
    · intro k
      have hk : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast nat_k_le_two_pow k
      have hs3 : (0 : ℝ) < 12 * Real.sqrt 3 := by positivity
      calc (k : ℝ) / (12 * Real.sqrt 3 * 4 ^ k)
          ≤ (2 : ℝ) ^ k / (12 * Real.sqrt 3 * 4 ^ k) := by gcongr
        _ = (1 / 2 : ℝ) ^ k / (12 * Real.sqrt 3) := by
            have : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
            rw [this]
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            rw [one_div_pow]
            field_simp [h2k, hs3.ne']
  have hsub : Tendsto (fun k : ℕ => (Psum k : ℝ) - Real.sqrt 3 / 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨1, fun k hk => sub_nonneg.mpr (Psum_ge_sqrt3_div_2 k hk)⟩
    · refine Filter.eventually_atTop.mpr ⟨1, fun k hk => Psum_sub_le k hk⟩
  simpa using hsub.add_const (Real.sqrt 3 / 2)

lemma w_ratio_step (j : ℕ) (hj : 1 ≤ j) :
    (w (j - 1) : ℝ) / (w j : ℝ) = 2 * (j : ℝ) / (2 * (j : ℝ) - 1) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hq := congrArg (fun q : ℚ => (q : ℝ)) (w_succ j')
  push_cast at hq
  have hwj : (w (j' + 1) : ℝ) ≠ 0 := by exact_mod_cast (w_pos (j' + 1)).ne'
  have hden : 2 * ((j' : ℝ) + 1) - 1 ≠ 0 := by
    have : (0 : ℝ) ≤ j' := Nat.cast_nonneg j'
    linarith
  push_cast
  field_simp [hwj, hden]
  linear_combination -2 * hq

lemma w_le_shift (k m : ℕ) (hm : m ≤ k) : w k ≤ w (k - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hk := ih (by omega)
      have hpos : 1 ≤ k - m := by omega
      obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
      have hnext : w (j + 1) ≤ w j := by
        have hw := w_succ j
        have hwpos := w_pos j
        have hjpos : (0 : ℚ) < (j : ℚ) + 1 := by positivity
        nlinarith [hw, hwpos, hjpos]
      have hsub : k - (m + 1) = j := by omega
      rw [hsub]
      rw [hj] at hk
      exact hk.trans hnext

lemma w_div_w_le : ∀ m k, m ≤ k → (w (k - m) : ℝ) / (w k : ℝ) ≤ (2 : ℝ) ^ m
  | 0, k, _ => by simp [(show (w k : ℝ) ≠ 0 by exact_mod_cast (w_pos k).ne')]
  | m + 1, k, hm => by
      have hk := w_div_w_le m k (by omega)
      have hj : 1 ≤ k - m := by omega
      have hstep := w_ratio_step (k - m) hj
      have hstep_le : (w (k - m - 1) : ℝ) / (w (k - m) : ℝ) ≤ 2 := by
        rw [hstep]
        have hkm : (1 : ℝ) ≤ (k - m : ℕ) := by exact_mod_cast hj
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hsub : k - (m + 1) = k - m - 1 := by omega
      rw [hsub, pow_succ]
      have hwn : (w (k - m) : ℝ) ≠ 0 := by exact_mod_cast (w_pos (k - m)).ne'
      have hwk : 0 ≤ (w (k - m - 1) : ℝ) / (w (k - m) : ℝ) := by
        exact div_nonneg (by exact_mod_cast (w_pos _).le) (by exact_mod_cast (w_pos _).le)
      calc (w (k - m - 1) : ℝ) / (w k : ℝ)
          = ((w (k - m - 1) : ℝ) / (w (k - m) : ℝ)) * ((w (k - m) : ℝ) / (w k : ℝ)) := by
            field_simp [hwn]
        _ ≤ 2 * (2 : ℝ) ^ m := mul_le_mul hstep_le hk
              (div_nonneg (by exact_mod_cast (w_pos _).le) (by exact_mod_cast (w_pos _).le)) (by norm_num)
        _ = (2 : ℝ) ^ m * 2 := by ring

lemma tendsto_w_shift : ∀ m : ℕ, Tendsto (fun k => (w (k - m) : ℝ) / (w k : ℝ)) atTop (𝓝 1)
  | 0 => by
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨0, fun k _ => ?_⟩)
      have hw : (w k : ℝ) ≠ 0 := by exact_mod_cast (w_pos k).ne'
      simp [hw]
  | m + 1 => by
      have ih := tendsto_w_shift m
      have hstep : Tendsto (fun k : ℕ => (w (k - (m + 1)) : ℝ) / (w (k - m) : ℝ)) atTop (𝓝 1) := by
        have hlim : Tendsto (fun x : ℝ => (2 * x) / (2 * x - 1)) atTop (𝓝 1) := by
          have h2 : Tendsto (fun x : ℝ => 2 / (2 - 1 / x)) atTop (𝓝 (2 / (2 - 0))) :=
            tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id))
              (by norm_num)
          have hev : ∀ᶠ x : ℝ in atTop, 2 / (2 - 1 / x) = (2 * x) / (2 * x - 1) := by
            refine Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
            have hx0 : x ≠ 0 := by linarith
            field_simp [hx0]
          simpa using h2.congr' hev
        have hshift : Tendsto (fun k : ℕ => ((k - m : ℕ) : ℝ)) atTop atTop := by
          refine Filter.tendsto_atTop.mpr fun B => ?_
          obtain ⟨K, hK⟩ := exists_nat_gt B
          refine Filter.eventually_atTop.mpr ⟨K + m, fun k hk => ?_⟩
          have : (K : ℝ) ≤ ((k - m : ℕ) : ℝ) := by exact_mod_cast (show K ≤ k - m by omega)
          linarith
        have hcomp := hlim.comp hshift
        refine hcomp.congr' (Filter.eventually_atTop.mpr ⟨m + 1, fun k hk => ?_⟩)
        dsimp only [Function.comp_apply]
        have hsub : k - (m + 1) = k - m - 1 := by omega
        rw [hsub]
        exact (w_ratio_step (k - m) (by omega)).symm
      have hev : ∀ᶠ k : ℕ in atTop,
          ((w (k - (m + 1)) : ℝ) / (w (k - m) : ℝ)) * ((w (k - m) : ℝ) / (w k : ℝ)) =
            (w (k - (m + 1)) : ℝ) / (w k : ℝ) := by
        refine Filter.eventually_atTop.mpr ⟨m + 1, fun k hk => ?_⟩
        have hwn : (w (k - m) : ℝ) ≠ 0 := by exact_mod_cast (w_pos (k - m)).ne'
        field_simp [hwn]
      simpa using (hstep.mul ih).congr' hev

noncomputable def Dsum (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 k, (aTerm m : ℝ) * ((w (k - m) : ℝ) / (w k : ℝ) - 1)

lemma Dsum_nonneg (k : ℕ) : 0 ≤ Dsum k := by
  unfold Dsum
  refine Finset.sum_nonneg fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have ha : (0 : ℝ) ≤ (aTerm m : ℝ) := by exact_mod_cast (aTerm_pos hm.1).le
  have hwle : (w k : ℝ) ≤ (w (k - m) : ℝ) := by exact_mod_cast w_le_shift k m hm.2
  have hwk : 0 < (w k : ℝ) := by exact_mod_cast w_pos k
  have hdiv : 1 ≤ (w (k - m) : ℝ) / (w k : ℝ) := (one_le_div hwk).mpr hwle
  exact mul_nonneg ha (sub_nonneg.mpr hdiv)

lemma geom_half_tail (M k : ℕ) (hMk : M ≤ k) :
    ∑ m ∈ Finset.Icc (M + 1) k, (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (M + 1) := by
  induction k with
  | zero =>
      obtain rfl : M = 0 := by omega
      simp
  | succ k ih =>
      rcases eq_or_lt_of_le hMk with rfl | hlt
      · simp
      · have hsplit : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc (M + 1) k := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have hsum : ∀ n, M ≤ n →
            ∑ m ∈ Finset.Icc (M + 1) n, (1 / 2 : ℝ) ^ (m + 1) =
              (1 / 2 : ℝ) ^ (M + 1) - (1 / 2 : ℝ) ^ (n + 1) := by
          intro n hn
          induction n with
          | zero =>
              obtain rfl : M = 0 := by omega
              simp
          | succ n ihn =>
              rcases eq_or_lt_of_le hn with rfl | hlt'
              · simp
              · have hsp : Finset.Icc (M + 1) (n + 1) = insert (n + 1) (Finset.Icc (M + 1) n) := by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsp, Finset.sum_insert (by simp), ihn (by omega), pow_succ (1 / 2 : ℝ) (n + 1)]
                ring
        rw [hsum k (by omega), pow_succ (1 / 2 : ℝ) (k + 1)]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
        linarith

lemma tendsto_Dsum : Tendsto Dsum atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpre : Tendsto (fun k : ℕ =>
      ∑ m ∈ Finset.Icc 1 M, (aTerm m : ℝ) * ((w (k - m) : ℝ) / (w k : ℝ) - 1)) atTop (𝓝 0) := by
    have hz : ∑ m ∈ Finset.Icc 1 M, (0 : ℝ) = 0 := Finset.sum_const_zero
    rw [← hz]
    refine tendsto_finset_sum _ fun m _ => ?_
    have ht := (tendsto_w_shift m).sub_const 1
    simpa using tendsto_const_nhds.mul ht
  obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp hpre (ε / 2) (by positivity)
  refine ⟨max M K0, fun k hk => ?_⟩
  have hMk : M ≤ k := (le_max_left M K0).trans hk
  have hKk : K0 ≤ k := (le_max_right M K0).trans hk
  have hD0 := Dsum_nonneg k
  have hsplit : Finset.Icc 1 k = Finset.Icc 1 M ∪ Finset.Icc (M + 1) k := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) k) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_Icc] at hm1 hm2; omega
  have hDeq : Dsum k =
      (∑ m ∈ Finset.Icc 1 M, (aTerm m : ℝ) * ((w (k - m) : ℝ) / (w k : ℝ) - 1)) +
      (∑ m ∈ Finset.Icc (M + 1) k, (aTerm m : ℝ) * ((w (k - m) : ℝ) / (w k : ℝ) - 1)) := by
    unfold Dsum
    rw [hsplit, Finset.sum_union hdisj]
  have hpre_lt : ∑ m ∈ Finset.Icc 1 M, (aTerm m : ℝ) * ((w (k - m) : ℝ) / (w k : ℝ) - 1) < ε / 2 := by
    have := hK0 k hKk
    rw [Real.dist_eq, sub_zero, abs_lt] at this
    exact this.2
  have htail_le :
      ∑ m ∈ Finset.Icc (M + 1) k, (aTerm m : ℝ) * ((w (k - m) : ℝ) / (w k : ℝ) - 1) ≤
        (1 / 2 : ℝ) ^ (M + 1) := by
    calc ∑ m ∈ Finset.Icc (M + 1) k, (aTerm m : ℝ) * ((w (k - m) : ℝ) / (w k : ℝ) - 1)
        ≤ ∑ m ∈ Finset.Icc (M + 1) k, (1 / 2 : ℝ) ^ (m + 1) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          have ha : (aTerm m : ℝ) ≤ (1 / (2 * (4 : ℝ) ^ m)) := by
            have := aTerm_le (by omega : 1 ≤ m)
            have hr : ((aTerm m : ℚ) : ℝ) ≤ ((1 / (2 * 4 ^ m) : ℚ) : ℝ) := by exact_mod_cast this
            simpa using hr
          have hw : (w (k - m) : ℝ) / (w k : ℝ) - 1 ≤ (2 : ℝ) ^ m := by
            have := w_div_w_le m k hm.2
            linarith
          have hapos : 0 ≤ (aTerm m : ℝ) := by exact_mod_cast (aTerm_pos (by omega)).le
          have hwpos : 0 ≤ (w (k - m) : ℝ) / (w k : ℝ) - 1 := by
            have hwle : (w k : ℝ) ≤ (w (k - m) : ℝ) := by exact_mod_cast w_le_shift k m hm.2
            have hwk : 0 < (w k : ℝ) := by exact_mod_cast w_pos k
            linarith [(one_le_div hwk).mpr hwle]
          calc (aTerm m : ℝ) * ((w (k - m) : ℝ) / (w k : ℝ) - 1)
              ≤ (1 / (2 * (4 : ℝ) ^ m)) * (2 : ℝ) ^ m := mul_le_mul ha hw hwpos (by positivity)
            _ = (1 / 2 : ℝ) ^ (m + 1) := by
                have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
                  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
                have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
                rw [h4, pow_succ', one_div_pow]
                field_simp [h2m]
      _ ≤ (1 / 2 : ℝ) ^ (M + 1) := geom_half_tail M k hMk
  have hM1 : (1 / 2 : ℝ) ^ (M + 1) < ε / 2 := by
    rw [pow_succ']
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hD0, hDeq]
  linarith

lemma edge_div_approxA_eq (k : ℕ) (hk : 1 ≤ k) :
    edge (k + 1) / approxA (k + 1) =
      2 * (Real.Wallis.W k)⁻¹ * ((Psum k : ℝ) - Dsum k) := by
  rw [edge_eq_two_mul_u (k + 1) (by omega), approxA_eq (k + 1) (by omega), Nat.add_sub_cancel]
  have hu : u k = (1 / 3 : ℚ) * PowerSeries.coeff k F := by
    simp [u, show k ≠ 0 by omega]
  rw [hu, coeff_F_conv k hk]
  have h23 : (((2 * ((1 / 3 : ℚ) * (2 * (w k - ∑ m ∈ Finset.Icc 1 k, aTerm m * w (k - m)))) : ℚ) : ℝ)) =
      (4 / 3 : ℝ) * ((w k : ℝ) - ∑ m ∈ Finset.Icc 1 k, (aTerm m : ℝ) * (w (k - m) : ℝ)) := by
    push_cast; ring
  rw [h23]
  have hwk : (w k : ℝ) ≠ 0 := by exact_mod_cast (w_pos k).ne'
  have hW : Real.Wallis.W k ≠ 0 := (Real.Wallis.W_pos k).ne'
  have hwallis := wallis_mul_w_sq k
  have hP : (Psum k : ℝ) - Dsum k =
      ((w k : ℝ) - ∑ m ∈ Finset.Icc 1 k, (aTerm m : ℝ) * (w (k - m) : ℝ)) / (w k : ℝ) := by
    unfold Psum Dsum
    rw [Finset.sum_range_succ', cHalf_zero]
    have hshift : ∑ x ∈ Finset.range k, (cHalf (x + 1) : ℝ) =
        - ∑ m ∈ Finset.Icc 1 k, (aTerm m : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
      · intro x₁ _ x₂ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro x _; simp [cHalf_eq_neg_aTerm]
    push_cast
    rw [hshift]
    have hsub : ∀ m ∈ Finset.Icc 1 k,
        (aTerm m : ℝ) * ((w (k - m) : ℝ) / (w k : ℝ) - 1) =
          (aTerm m : ℝ) * (w (k - m) : ℝ) / (w k : ℝ) - (aTerm m : ℝ) := by
      intro m _; ring
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.sum_div]
    field_simp [hwk]
    ring
  rw [hP]
  have hinv : (Real.Wallis.W k)⁻¹ = (2 * (k : ℝ) + 1) * (w k : ℝ) ^ 2 := by
    field_simp [hW]; linarith
  rw [hinv]
  field_simp [hwk]
  ring

lemma tendsto_edge_div_approxA_shift :
    Tendsto (fun k : ℕ => edge (k + 1) / approxA (k + 1)) atTop (𝓝 ratioLimit) := by
  have hW : Tendsto (fun k : ℕ => 2 * (Real.Wallis.W k)⁻¹) atTop (𝓝 (2 * (π / 2)⁻¹)) := by
    exact tendsto_const_nhds.mul (Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity [Real.pi_pos]))
  have hPD : Tendsto (fun k : ℕ => (Psum k : ℝ) - Dsum k) atTop (𝓝 (Real.sqrt 3 / 2 - 0)) :=
    tendsto_Psum.sub tendsto_Dsum
  have hprod := hW.mul hPD
  have hlim : 2 * (π / 2)⁻¹ * (Real.sqrt 3 / 2 - 0) = ratioLimit := by
    unfold ratioLimit
    field_simp [Real.pi_pos.ne']
    ring
  rw [hlim] at hprod
  refine hprod.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
  exact (edge_div_approxA_eq k hk).symm

lemma tendsto_edge_div_approxA :
    Tendsto (fun s : ℕ => edge s / approxA s) atTop (𝓝 ratioLimit) :=
  (Filter.tendsto_add_atTop_iff_nat 1).mp tendsto_edge_div_approxA_shift

lemma tendsto_edge_div_approxP :
    Tendsto (fun s : ℕ => edge s / approxP s) atTop (𝓝 ratioLimit) := by
  have hprod := tendsto_edge_div_approxA.mul tendsto_approxA_div_approxP
  rw [mul_one] at hprod
  refine hprod.congr' (Filter.eventually_atTop.mpr ⟨1, fun s hs => ?_⟩)
  have ha : approxA s ≠ 0 := (approxA_pos hs).ne'
  field_simp [ha]

lemma ratioLimit_lt_edge_div_approxA (n : ℕ) :
    ratioLimit < edge (n + 3) / approxA (n + 3) := by
  have ht : Tendsto (fun k : ℕ => edge (k + 3) / approxA (k + 3)) atTop (𝓝 ratioLimit) :=
    (Filter.tendsto_add_atTop_iff_nat 3).mpr tendsto_edge_div_approxA
  exact lt_of_strictAnti_tendsto edge_div_approxA_lt ht n

lemma edge_sub_approxA_lt (n : ℕ) :
    edge (n + 4) - approxA (n + 4) < edge (n + 3) - approxA (n + 3) := by
  have hr := edge_ratio_lt (n + 3) (by omega)
  have hep := edge_pos (by omega : 1 ≤ n + 3)
  have hap := approxA_pos (by omega : 1 ≤ n + 3)
  have hgt : approxA (n + 3) < edge (n + 3) := by
    have h1 := one_lt_ratioLimit.trans (ratioLimit_lt_edge_div_approxA n)
    exact (one_lt_div hap).mp h1
  have hsub1 : approxA (n + 3) - approxA (n + 4) = approxA (n + 3) / (2 * ((n : ℝ) + 3) + 1) := by
    rw [approxA_succ (n + 3) (by omega)]
    push_cast
    have hd : 2 * ((n : ℝ) + 3) + 1 ≠ 0 := by positivity
    field_simp [hd]; ring
  have hsub2 : edge (n + 3) / (2 * ((n : ℝ) + 3) + 1) < edge (n + 3) - edge (n + 4) := by
    rw [div_lt_div_iff₀ hep (by positivity : 0 < 2 * ((n + 3 : ℕ) : ℝ) + 1)] at hr
    push_cast at hr
    have hd : 0 < 2 * ((n : ℝ) + 3) + 1 := by positivity
    rw [div_lt_iff₀ hd]
    linarith
  have hsub3 : approxA (n + 3) / (2 * ((n : ℝ) + 3) + 1) < edge (n + 3) / (2 * ((n : ℝ) + 3) + 1) :=
    div_lt_div_of_pos_right hgt (by positivity)
  linarith

lemma poly_four_pow_bound (k : ℕ) (hk : 1 ≤ k) :
    2 * k ^ 2 * (k + 1) ≤ 9 * 4 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases k with _ | k
      · norm_num
      · rcases k with _ | k
        · norm_num
        · have ihk := ih (by omega)
          have hstep : 2 * (k + 2 + 1) ^ 2 * (k + 2 + 2) ≤ 4 * (2 * (k + 2) ^ 2 * (k + 2 + 1)) := by
            nlinarith
          calc 2 * (k + 1 + 1 + 1) ^ 2 * (k + 1 + 1 + 1 + 1)
              ≤ 4 * (2 * (k + 2) ^ 2 * (k + 2 + 1)) := by exact hstep
            _ ≤ 4 * (9 * 4 ^ (k + 2)) := Nat.mul_le_mul_left 4 ihk
            _ = 9 * 4 ^ (k + 1 + 1 + 1) := by rw [pow_succ]; ring

lemma edge_div_approxA_bounds (n : ℕ) :
    ratioLimit * (1 - 1 / (6 * (n : ℝ) + 6)) ≤ edge (n + 2) / approxA (n + 2) ∧
      edge (n + 2) / approxA (n + 2) ≤ ratioLimit * (1 + 1 / (2 * (n : ℝ) + 2)) := by
  have hrl_pos : 0 < ratioLimit := (zero_lt_one).trans one_lt_ratioLimit
  have hlow_ge : ratioLimit ≤ edge (n + 2) / approxA (n + 2) := by
    rcases n with _ | n
    · rw [edge_two, approxA_two]
      unfold ratioLimit
      rw [div_le_iff₀ Real.pi_pos]
      have hpi : 3.14 < π := Real.pi_gt_d2
      have h3 : 2 * Real.sqrt 3 ≤ 9 / 8 * 3.14 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 8 * 3.14),
            ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt 3)]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith
    · exact (ratioLimit_lt_edge_div_approxA n).le
  constructor
  · calc ratioLimit * (1 - 1 / (6 * (n : ℝ) + 6))
        ≤ ratioLimit * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hrl_pos.le
          have : 0 ≤ 1 / (6 * (n : ℝ) + 6) := by positivity
          linarith
      _ = ratioLimit := mul_one _
      _ ≤ edge (n + 2) / approxA (n + 2) := hlow_ge
  · rcases n with _ | n
    · rw [edge_two, approxA_two]
      unfold ratioLimit
      norm_num
      rw [show 2 * Real.sqrt 3 / π * (3 / 2) = 3 * Real.sqrt 3 / π by ring, le_div_iff₀ Real.pi_pos]
      have hpi : π < 3.15 := Real.pi_lt_d2
      have h3 : (9 / 8 : ℝ) * 3.15 ≤ 3 * Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (9 / 8 : ℝ) * 3.15),
            ← Real.sqrt_sq (by positivity : 0 ≤ 3 * Real.sqrt 3)]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith
    · set k : ℕ := n + 2
      have hk : 1 ≤ k := by omega
      rw [show n + 1 + 2 = k + 1 by omega, edge_div_approxA_eq k hk]
      have hW_pos : 0 ≤ 2 * (Real.Wallis.W k)⁻¹ := by positivity [Real.Wallis.W_pos k]
      have hD_pos : 0 ≤ Dsum k := Dsum_nonneg k
      have hP_pos : 0 ≤ (Psum k : ℝ) := by
        have : ((5 / 6 : ℚ) : ℝ) ≤ (Psum k : ℝ) := by exact_mod_cast Psum_ge k
        linarith
      have hdrop : 2 * (Real.Wallis.W k)⁻¹ * ((Psum k : ℝ) - Dsum k) ≤
          2 * (Real.Wallis.W k)⁻¹ * (Psum k : ℝ) := by
        refine mul_le_mul_of_nonneg_left (by linarith) hW_pos
      have hW_le : 2 * (Real.Wallis.W k)⁻¹ ≤ (4 / π) * (1 + 1 / (2 * (k : ℝ) + 1)) := by
        have h1 := mul_le_mul_of_nonneg_left (wallis_inv_le k) (by norm_num : (0 : ℝ) ≤ 2)
        have h2 : (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) = 1 + 1 / (2 * (k : ℝ) + 1) := by
          have hd : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hd]; ring
        rw [h2] at h1
        rw [show 2 * (2 / π * (1 + 1 / (2 * (k : ℝ) + 1))) = 4 / π * (1 + 1 / (2 * (k : ℝ) + 1)) by ring] at h1
        exact h1
      have hP_le : (Psum k : ℝ) ≤ (Real.sqrt 3 / 2) * (1 + (k : ℝ) / (18 * 4 ^ k)) := by
        have hs := Psum_sub_le k hk
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hid : (Real.sqrt 3 / 2) * ((k : ℝ) / (18 * 4 ^ k)) =
            (k : ℝ) / (12 * Real.sqrt 3 * 4 ^ k) := by
          have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [hs3, h4k]
          rw [Real.sq_sqrt (by norm_num)]
          norm_num
        linarith [hid]
      have hprod_bound :
          (1 + 1 / (2 * (k : ℝ) + 1)) * (1 + (k : ℝ) / (18 * 4 ^ k)) ≤
            1 + 1 / (2 * (k : ℝ)) := by
        have hkpos : (0 : ℝ) < k := by positivity
        have hk1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
        have h4k : (0 : ℝ) < 18 * (4 : ℝ) ^ k := by positivity
        have hpoly : 2 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ≤ 9 * (4 : ℝ) ^ k := by
          exact_mod_cast poly_four_pow_bound k hk
        have hexp : (1 + 1 / (2 * (k : ℝ) + 1)) * (1 + (k : ℝ) / (18 * 4 ^ k)) =
            1 + (1 / (2 * (k : ℝ) + 1) + (k : ℝ) / (18 * 4 ^ k) +
              1 / (2 * (k : ℝ) + 1) * ((k : ℝ) / (18 * 4 ^ k))) := by ring
        have hdiff : 1 / (2 * (k : ℝ)) -
            (1 / (2 * (k : ℝ) + 1) + (k : ℝ) / (18 * 4 ^ k) +
              1 / (2 * (k : ℝ) + 1) * ((k : ℝ) / (18 * 4 ^ k))) =
            (9 * (4 : ℝ) ^ k - 2 * (k : ℝ) ^ 2 * ((k : ℝ) + 1)) /
              (2 * (k : ℝ) * (2 * (k : ℝ) + 1) * (9 * (4 : ℝ) ^ k)) := by
          field_simp [hkpos.ne', hk1.ne', h4k.ne']
          ring
        have hnonneg : 0 ≤ (9 * (4 : ℝ) ^ k - 2 * (k : ℝ) ^ 2 * ((k : ℝ) + 1)) /
            (2 * (k : ℝ) * (2 * (k : ℝ) + 1) * (9 * (4 : ℝ) ^ k)) := by
          exact div_nonneg (by linarith) (by positivity)
        rw [hexp]
        linarith [hdiff, hnonneg]
      calc 2 * (Real.Wallis.W k)⁻¹ * ((Psum k : ℝ) - Dsum k)
          ≤ 2 * (Real.Wallis.W k)⁻¹ * (Psum k : ℝ) := hdrop
        _ ≤ ((4 / π) * (1 + 1 / (2 * (k : ℝ) + 1))) *
              ((Real.sqrt 3 / 2) * (1 + (k : ℝ) / (18 * 4 ^ k))) := by
            exact mul_le_mul hW_le hP_le hP_pos (by positivity [Real.pi_pos])
        _ = ratioLimit * ((1 + 1 / (2 * (k : ℝ) + 1)) * (1 + (k : ℝ) / (18 * 4 ^ k))) := by
            unfold ratioLimit
            have hpi : π ≠ 0 := Real.pi_pos.ne'
            field_simp [hpi]
            ring
        _ ≤ ratioLimit * (1 + 1 / (2 * (k : ℝ))) := by
            exact mul_le_mul_of_nonneg_left hprod_bound hrl_pos.le
        _ = ratioLimit * (1 + 1 / (2 * ((n + 1 : ℕ) : ℝ) + 2)) := by
            congr 2; push_cast [k]; ring

lemma edge_div_approxP_lt (n : ℕ) :
    edge (n + 3) / approxP (n + 3) < edge (n + 2) / approxP (n + 2) ∧
      edge (n + 3) - approxP (n + 3) < edge (n + 2) - approxP (n + 2) := by
  rcases n with _ | n
  · constructor
    · rw [edge_two, edge_three]
      have hp2 := approxP_pos (by omega : 1 ≤ 2)
      have hp3 := approxP_pos (by omega : 1 ≤ 3)
      rw [div_lt_div_iff₀ hp3 hp2]
      have hsq : ((13 / 32 : ℝ) * approxP 2) ^ 2 < ((1 / 2 : ℝ) * approxP 3) ^ 2 := by
        unfold approxP
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos]),
            Real.sq_sqrt (by positivity [Real.pi_pos])]
        push_cast
        have hpi := Real.pi_pos
        linarith
      have hl := Real.sqrt_lt_sqrt (by positivity) hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hl
    · rw [edge_two, edge_three]
      have hdiff : approxP 2 - approxP 3 < 3 / 32 := by
        have h2 : approxP 2 = Real.sqrt π / Real.sqrt 18 := by
          unfold approxP
          push_cast
          rw [show (9 : ℝ) * 2 = 18 by norm_num, Real.sqrt_div Real.pi_pos.le]
        have h3 : approxP 3 = Real.sqrt π / Real.sqrt 27 := by
          unfold approxP
          push_cast
          rw [show (9 : ℝ) * 3 = 27 by norm_num, Real.sqrt_div Real.pi_pos.le]
        have hpi_rt : Real.sqrt π < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_d2])
        have h18 : (21 / 5 : ℝ) < Real.sqrt 18 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 5)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have h27 : Real.sqrt 27 < (26 / 5 : ℝ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26 / 5)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have hinv18 : (1 / Real.sqrt 18 : ℝ) < 5 / 21 := by
          rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          linarith
        have hinv27 : (5 / 26 : ℝ) < 1 / Real.sqrt 27 := by
          rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          linarith
        have hpi_pos : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
        have hsub_inv : 1 / Real.sqrt 18 - 1 / Real.sqrt 27 < 5 / 21 - 5 / 26 := by linarith
        have hsub_pos : 0 < 1 / Real.sqrt 18 - 1 / Real.sqrt 27 := by
          rw [sub_pos]
          exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num))
            (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
        rw [h2, h3]
        calc Real.sqrt π / Real.sqrt 18 - Real.sqrt π / Real.sqrt 27
            = Real.sqrt π * (1 / Real.sqrt 18 - 1 / Real.sqrt 27) := by ring
          _ < 2 * (5 / 21 - 5 / 26) := mul_lt_mul'' hpi_rt hsub_inv hpi_pos.le hsub_pos.le
          _ < 3 / 32 := by norm_num
      linarith
  · constructor
    · have h1 := edge_div_approxA_lt n
      have h2 := approxA_div_approxP_lt (n + 2)
      have ha3 : 0 < edge (n + 4) / approxA (n + 4) :=
        div_pos (edge_pos (by omega)) (approxA_pos (by omega))
      have hb2 : 0 < approxA (n + 3) / approxP (n + 3) :=
        div_pos (approxA_pos (by omega)) (approxP_pos (by omega))
      have hb3 : 0 < approxA (n + 4) / approxP (n + 4) :=
        div_pos (approxA_pos (by omega)) (approxP_pos (by omega))
      have hmul := mul_lt_mul'' h1 h2 ha3.le hb3.le
      have heq3 : edge (n + 3) / approxP (n + 3) =
          (edge (n + 3) / approxA (n + 3)) * (approxA (n + 3) / approxP (n + 3)) := by
        have ha : approxA (n + 3) ≠ 0 := (approxA_pos (by omega)).ne'
        field_simp [ha]
      have heq4 : edge (n + 4) / approxP (n + 4) =
          (edge (n + 4) / approxA (n + 4)) * (approxA (n + 4) / approxP (n + 4)) := by
        have ha : approxA (n + 4) ≠ 0 := (approxA_pos (by omega)).ne'
        field_simp [ha]
      rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega, heq4, heq3]
      exact hmul
    · have h1 := edge_sub_approxA_lt n
      have h2 := approxA_sub_approxP_lt (n + 2)
      linarith

theorem main_proof :
    Tendsto (fun s => edge s / approxP s) atTop (𝓝 ratioLimit) ∧
    Tendsto (fun s => edge s / approxA s) atTop (𝓝 ratioLimit) ∧
    Tendsto (fun s => approxA s / approxP s) atTop (𝓝 1) ∧
    1 < ratioLimit ∧
    (∀ n : ℕ, ratioLimit * (1 - 1 / (6 * (n : ℝ) + 6)) ≤ edge (n+2) / approxA (n+2) ∧
      edge (n+2) / approxA (n+2) ≤ ratioLimit * (1 + 1 / (2 * (n : ℝ) + 2))) ∧
    edge 2 / approxA 2 < edge 3 / approxA 3 ∧
    edge 3 - approxA 3 < edge 2 - approxA 2 ∧
    (∀ n : ℕ, edge (n+4) / approxA (n+4) < edge (n+3) / approxA (n+3) ∧
      edge (n+4) - approxA (n+4) < edge (n+3) - approxA (n+3)) ∧
    (∀ n : ℕ, edge (n+3) / approxP (n+3) < edge (n+2) / approxP (n+2) ∧
      edge (n+3) - approxP (n+3) < edge (n+2) - approxP (n+2)) ∧
    (∀ n : ℕ, approxA (n+2) / approxP (n+2) < approxA (n+1) / approxP (n+1) ∧
      approxA (n+2) - approxP (n+2) < approxA (n+1) - approxP (n+1)) := by
  refine ⟨tendsto_edge_div_approxP, tendsto_edge_div_approxA, tendsto_approxA_div_approxP,
    one_lt_ratioLimit, edge_div_approxA_bounds, edge_two_div_lt_three, edge_three_sub_lt_two,
    fun n => ⟨edge_div_approxA_lt n, edge_sub_approxA_lt n⟩, edge_div_approxP_lt,
    fun n => ⟨approxA_div_approxP_lt n, approxA_sub_approxP_lt n⟩⟩

end OMA.P_arxiv_2207_11200_c3

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11200_c3.main :=
  OMA.P_arxiv_2207_11200_c3.main_proof
