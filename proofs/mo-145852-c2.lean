import OMAStatements.S_mo_145852_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_145852_c2

namespace OMA.P_mo_145852_c2

open Matrix
open scoped ComplexOrder

private lemma complex_pos_im {z : ℂ} (hz : 0 < z) : z.im = 0 :=
  (Complex.lt_def.mp hz).2.symm

private lemma complex_pos_re {z : ℂ} (hz : 0 < z) : 0 < z.re :=
  (Complex.lt_def.mp hz).1

private lemma complex_pos_star {z : ℂ} (hz : 0 < z) : star z = z := by
  rw [Complex.star_def, Complex.conj_eq_iff_im]
  exact complex_pos_im hz

private lemma complex_pos_inv {z : ℂ} (hz : 0 < z) : 0 < z⁻¹ := by
  rw [Complex.lt_def]
  have hre : 0 < z.re := complex_pos_re hz
  have him : z.im = 0 := complex_pos_im hz
  constructor
  · rw [Complex.inv_re]
    have hns : 0 < Complex.normSq z := by
      rw [Complex.normSq_apply, him]
      nlinarith
    exact div_pos hre hns
  · rw [Complex.inv_im, him]
    simp

private lemma complex_star_mul_self_nonneg (z : ℂ) : 0 ≤ star z * z := by
  rw [Complex.le_def]
  constructor
  · simp [Complex.mul_re]
    nlinarith
  · simp [Complex.mul_im]
    ring

private lemma complex_star_mul_self_pos {z : ℂ} (hz : z ≠ 0) : 0 < star z * z := by
  rw [Complex.lt_def]
  constructor
  · simp [Complex.mul_re]
    have hnorm : 0 < z.re * z.re + z.im * z.im := by
      have : z.re ≠ 0 ∨ z.im ≠ 0 := by
        by_contra h
        push Not at h
        exact hz (Complex.ext h.1 h.2)
      rcases this with hr | hi
      · have : 0 < z.re * z.re := mul_self_pos.mpr hr
        have : 0 ≤ z.im * z.im := mul_self_nonneg _
        linarith
      · have : 0 ≤ z.re * z.re := mul_self_nonneg _
        have : 0 < z.im * z.im := mul_self_pos.mpr hi
        linarith
    linarith
  · simp [Complex.mul_im]
    ring

private lemma dotProduct_star_self_pos {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0) :
    0 < star v ⬝ᵥ v := by
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  change 0 < ∑ j : Fin n, star (v j) * v j
  exact Finset.sum_pos' (fun j _ => complex_star_mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, complex_star_mul_self_pos hi⟩

private lemma isHermitian_real_smul_one {n : ℕ} (r : ℝ) :
    (r • (1 : Mat n)).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [conjTranspose_apply, one_apply]
  · simp [conjTranspose_apply, one_apply, h, Ne.symm h]

private lemma posDef_add_pos_smul_one {n : ℕ} {G : Mat n} {lam : ℝ}
    (hG : G.PosSemidef) (hlam : 0 < lam) :
    (G + lam • (1 : Mat n)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · exact hG.1.add (isHermitian_real_smul_one lam)
  · intro v hv
    have h1 : 0 ≤ star v ⬝ᵥ (G *ᵥ v) := hG.dotProduct_mulVec_nonneg v
    have h2 : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos hv
    have hlamC : (0 : ℂ) < (lam : ℂ) := by
      rw [Complex.lt_def]
      exact ⟨by simpa using hlam, by simp⟩
    have h3 : 0 < (lam : ℂ) * (star v ⬝ᵥ v) := mul_pos hlamC h2
    have hEq : star v ⬝ᵥ ((G + lam • (1 : Mat n)) *ᵥ v) =
        star v ⬝ᵥ (G *ᵥ v) + (lam : ℂ) * (star v ⬝ᵥ v) := by
      rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, Complex.real_smul]
    rw [hEq]
    exact add_pos_of_nonneg_of_pos h1 h3

private lemma blockX_posDef {n k : ℕ} {X : Mat n} (hX : X.PosDef) (i : Fin n) :
    (blockX k X i).PosDef :=
  hX.submatrix Subtype.val_injective

private lemma rowsX_eq_zero_of_not_inWindow {n k : ℕ} (X : Mat n) {i j : Fin n}
    (h : ¬ InWindow k i j) : rowsX k X i j = 0 := by
  simp [rowsX, h]

private lemma rowsX_eq_zero_of_gt {n k : ℕ} (X : Mat n) {i j : Fin n}
    (h : j < i) : rowsX k X i j = 0 :=
  rowsX_eq_zero_of_not_inWindow X fun hw => not_le_of_gt h hw.1

private lemma rowsX_diag_pos {n k : ℕ} {X : Mat n} (hX : X.PosDef) (i : Fin n) :
    0 < rowsX k X i i := by
  have hw : InWindow k i i := ⟨le_rfl, Nat.le_add_right _ _⟩
  change 0 < (if h : InWindow k i i then (blockX k X i)⁻¹ (firstIdx k i) ⟨i, h⟩ else 0)
  rw [dif_pos hw]
  exact (blockX_posDef hX i).inv.diag_pos

private lemma rowsX_diag_ne_zero {n k : ℕ} {X : Mat n} (hX : X.PosDef) (i : Fin n) :
    rowsX k X i i ≠ 0 :=
  ne_of_gt (rowsX_diag_pos hX i)

private lemma rowsX_diag_star {n k : ℕ} {X : Mat n} (hX : X.PosDef) (i : Fin n) :
    star (rowsX k X i i) = rowsX k X i i :=
  complex_pos_star (rowsX_diag_pos hX i)

private lemma weights_isHermitian {n k : ℕ} {X : Mat n} (hX : X.PosDef) :
    (weights (rowsX k X)).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [weights, conjTranspose_apply, rowsX_diag_star hX i]
  · simp [weights, conjTranspose_apply, h, Ne.symm h]

private lemma weights_posDef {n k : ℕ} {X : Mat n} (hX : X.PosDef) :
    (weights (rowsX k X)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (weights_isHermitian hX) ?_
  intro v hv
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hsum : star v ⬝ᵥ (weights (rowsX k X) *ᵥ v) =
      ∑ j : Fin n, (rowsX k X j j)⁻¹ * (star (v j) * v j) := by
    simp only [dotProduct, Pi.star_apply, weights, mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  exact Finset.sum_pos'
    (fun j _ => mul_nonneg (le_of_lt (complex_pos_inv (rowsX_diag_pos hX j)))
      (complex_star_mul_self_nonneg (v j)))
    ⟨i, Finset.mem_univ i, mul_pos (complex_pos_inv (rowsX_diag_pos hX i))
      (complex_star_mul_self_pos hi)⟩

private lemma rowsX_mulVec_injective {n k : ℕ} {X : Mat n} (hX : X.PosDef) :
    Function.Injective (rowsX k X).mulVec := by
  intro u v huv
  have hzero : rowsX k X *ᵥ (u - v) = 0 := by
    rw [mulVec_sub, huv, sub_self]
  have haux : ∀ d : ℕ, ∀ i : Fin n, n ≤ i.val + d → (u - v) i = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact absurd i.isLt (not_lt_of_ge hi)
    | succ d ih =>
      intro i hi
      have hrow : (rowsX k X *ᵥ (u - v)) i = 0 := by rw [hzero]; rfl
      rw [mulVec, dotProduct] at hrow
      have hsplit : ∑ j : Fin n, rowsX k X i j * (u - v) j = rowsX k X i i * (u - v) i := by
        refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)
        by_cases hlt : j < i
        · rw [rowsX_eq_zero_of_gt X hlt, zero_mul]
        · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) hji.symm
          have hj : n ≤ j.val + d := by
            have : i.val + 1 ≤ j.val := hgt
            omega
          rw [ih j hj, mul_zero]
      rw [hsplit] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (rowsX_diag_ne_zero hX i)
  ext i
  exact sub_eq_zero.mp (haux n i (Nat.le_add_left n i.val))

private lemma model_posDef {n k : ℕ} {X : Mat n} (hX : X.PosDef) :
    ((rowsX k X)ᴴ * weights (rowsX k X) * rowsX k X).PosDef :=
  (weights_posDef hX).conjTranspose_mul_mul_same (rowsX_mulVec_injective hX)

private lemma model_banded {n k : ℕ} (X : Mat n) :
    Banded k ((rowsX k X)ᴴ * weights (rowsX k X) * rowsX k X) := by
  intro p q hpq
  simp only [mul_apply, conjTranspose_apply, weights, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hp : InWindow k i p
  · have hq : ¬ InWindow k i q := fun hq => hpq ⟨by omega, by omega⟩
    rw [rowsX_eq_zero_of_not_inWindow X hq, mul_zero]
  · rw [rowsX_eq_zero_of_not_inWindow X hp, star_zero, zero_mul, zero_mul]

private lemma rowsX_mul_eq_one_of_inWindow {n k : ℕ} {X : Mat n} (hX : X.PosDef)
    {i j : Fin n} (hij : InWindow k i j) :
    (rowsX k X * X) i j = if i = j then 1 else 0 := by
  have hB : IsUnit (blockX k X i) := (blockX_posDef hX i).isUnit
  have hmul := Matrix.nonsing_inv_mul (blockX k X i) (Matrix.isUnit_iff_isUnit_det _ |>.mp hB)
  have hent := congrFun (congrFun hmul (firstIdx k i)) ⟨j, hij⟩
  simp only [mul_apply, one_apply, Subtype.ext_iff] at hent
  rw [mul_apply]
  have hsum : ∑ l : Fin n, rowsX k X i l * X l j =
      ∑ l : Window k i, (blockX k X i)⁻¹ (firstIdx k i) l * blockX k X i l ⟨j, hij⟩ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n => InWindow k i l)]
    have hrest : ∑ l ∈ Finset.univ.filter (fun l : Fin n => ¬ InWindow k i l),
        rowsX k X i l * X l j = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_filter] at hl
      rw [rowsX_eq_zero_of_not_inWindow X hl.2, zero_mul]
    rw [hrest, add_zero]
    refine Finset.sum_bij (fun l hl => ⟨l, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨l, hl⟩ _ => ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩)
      (fun l hl => ?_)
    have hwl : InWindow k i l := (Finset.mem_filter.mp hl).2
    change (if h : InWindow k i l then (blockX k X i)⁻¹ (firstIdx k i) ⟨l, h⟩ else 0) * X l j =
      (blockX k X i)⁻¹ (firstIdx k i) ⟨l, hwl⟩ * X l j
    rw [dif_pos hwl]
  rw [hsum]
  exact hent

private lemma rowsX_mul_inv_eq_one_of_le {n k : ℕ} {X : Mat n} (hX : X.PosDef)
    {i j : Fin n} (hij : i ≤ j) :
    (rowsX k X * ((rowsX k X)ᴴ * weights (rowsX k X) * rowsX k X)⁻¹) i j =
      if i = j then 1 else 0 := by
  let R := rowsX k X
  let D := weights R
  let M := Rᴴ * D * R
  let Y := M⁻¹
  let L := D * (R * Y)
  have hM : IsUnit M := (model_posDef hX).isUnit
  have hRL : Rᴴ * L = 1 := by
    change Rᴴ * (D * (R * M⁻¹)) = 1
    have hassoc : Rᴴ * (D * (R * M⁻¹)) = M * M⁻¹ := by
      simp [M, Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det _ |>.mp hM)]
  have hL : ∀ m : ℕ, ∀ a b : Fin n, a.val = m → a ≤ b →
      L a b = if a = b then (R a a)⁻¹ else 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a b ham hab
      have hent := congrFun (congrFun hRL a) b
      rw [mul_apply, one_apply] at hent
      have hsplit : ∑ l : Fin n, Rᴴ a l * L l b = Rᴴ a a * L a b := by
        refine Finset.sum_eq_single a (fun l _ hla => ?_) (fun h => absurd (Finset.mem_univ a) h)
        by_cases hlt : l < a
        · have hlb : l ≤ b := le_of_lt (lt_of_lt_of_le hlt hab)
          have hlne : l ≠ b := ne_of_lt (lt_of_lt_of_le hlt hab)
          have hlval : l.val < m := by omega
          rw [ih l.val hlval l b rfl hlb, if_neg hlne, mul_zero]
        · have hgt : a < l := lt_of_le_of_ne (not_lt.mp hlt) hla.symm
          rw [conjTranspose_apply]
          have h0 : R l a = 0 := rowsX_eq_zero_of_gt X hgt
          rw [h0, star_zero, zero_mul]
      rw [hsplit, conjTranspose_apply, rowsX_diag_star hX a] at hent
      have hne : R a a ≠ 0 := rowsX_diag_ne_zero hX a
      by_cases heq : a = b
      · rw [if_pos heq] at hent ⊢
        calc L a b = (R a a)⁻¹ * (R a a * L a b) := by
              rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
          _ = (R a a)⁻¹ * 1 := by rw [hent]
          _ = (R a a)⁻¹ := mul_one _
      · rw [if_neg heq] at hent ⊢
        exact (mul_eq_zero.mp hent).resolve_left hne
  have hLi := hL i.val i j rfl hij
  have hD : L i j = (R i i)⁻¹ * (R * Y) i j := by
    simp [L, D, weights, mul_apply, diagonal_apply]
  rw [hD] at hLi
  have hne : R i i ≠ 0 := rowsX_diag_ne_zero hX i
  calc (R * Y) i j = R i i * ((R i i)⁻¹ * (R * Y) i j) := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    _ = R i i * (if i = j then (R i i)⁻¹ else 0) := by rw [hLi]
    _ = if i = j then 1 else 0 := by
        split_ifs
        · exact mul_inv_cancel₀ hne
        · exact mul_zero _

private lemma model_matches {n k : ℕ} {X : Mat n} (hX : X.PosDef) :
    Matches k X ((rowsX k X)ᴴ * weights (rowsX k X) * rowsX k X)⁻¹ := by
  let R := rowsX k X
  let M := Rᴴ * weights R * R
  let Y := M⁻¹
  let Z := Y - X
  have hZherm : Z.IsHermitian := (model_posDef hX).inv.1.sub hX.1
  have hRZ : ∀ i j : Fin n, InWindow k i j → (R * Z) i j = 0 := by
    intro i j hij
    change (R * (Y - X)) i j = 0
    rw [Matrix.mul_sub, Matrix.sub_apply,
      rowsX_mul_inv_eq_one_of_le hX hij.1,
      rowsX_mul_eq_one_of_inWindow hX hij,
      sub_self]
  have haux : ∀ d : ℕ, ∀ a b : Fin n, n ≤ a.val + d → n ≤ b.val + d →
      a.val ≤ b.val + k → b.val ≤ a.val + k → Z a b = 0 := by
    intro d
    induction d with
    | zero =>
      intro a _ ha _ _ _
      exact absurd a.isLt (not_lt_of_ge ha)
    | succ d ih =>
      have hgt_case : ∀ a b : Fin n, n ≤ a.val + (d + 1) → n ≤ b.val + (d + 1) →
          a < b → b.val ≤ a.val + k → Z a b = 0 := by
        intro a b ha hb hab hbk
        have hwin : InWindow k a b := ⟨le_of_lt hab, hbk⟩
        have hrow := hRZ a b hwin
        rw [mul_apply] at hrow
        have hsplit : ∑ l : Fin n, R a l * Z l b = R a a * Z a b := by
          refine Finset.sum_eq_single a (fun l _ hla => ?_) (fun h => absurd (Finset.mem_univ a) h)
          by_cases hwl : InWindow k a l
          · have hlt : a < l := lt_of_le_of_ne hwl.1 hla.symm
            have hld : n ≤ l.val + d := by
              have : a.val + 1 ≤ l.val := hlt
              omega
            have hbd : n ≤ b.val + d := by
              have : a.val + 1 ≤ b.val := hab
              omega
            have hlb : l.val ≤ b.val + k := by omega
            have hbl : b.val ≤ l.val + k := by omega
            rw [ih l b hld hbd hlb hbl, mul_zero]
          · have h0 : R a l = 0 := rowsX_eq_zero_of_not_inWindow X hwl
            rw [h0, zero_mul]
        rw [hsplit] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (rowsX_diag_ne_zero hX a)
      intro a b ha hb hab hba
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact hgt_case a b ha hb hlt hba
      · subst heq
        have hwin : InWindow k a a := ⟨le_rfl, Nat.le_add_right _ _⟩
        have hrow := hRZ a a hwin
        rw [mul_apply] at hrow
        have hsplit : ∑ l : Fin n, R a l * Z l a = R a a * Z a a := by
          refine Finset.sum_eq_single a (fun l _ hla => ?_) (fun h => absurd (Finset.mem_univ a) h)
          by_cases hwl : InWindow k a l
          · have hlt : a < l := lt_of_le_of_ne hwl.1 hla.symm
            have hld : n ≤ l.val + (d + 1) := by omega
            have hZal : Z a l = 0 := hgt_case a l ha hld hlt hwl.2
            have hZla : Z l a = 0 := by
              have := congrFun (congrFun hZherm.eq l) a
              rw [conjTranspose_apply, hZal, star_zero] at this
              exact this.symm
            rw [hZla, mul_zero]
          · have h0 : R a l = 0 := rowsX_eq_zero_of_not_inWindow X hwl
            rw [h0, zero_mul]
        rw [hsplit] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (rowsX_diag_ne_zero hX a)
      · have hZba : Z b a = 0 := hgt_case b a hb ha hgt hab
        have := congrFun (congrFun hZherm.eq a) b
        rw [conjTranspose_apply, hZba, star_zero] at this
        exact this.symm
  intro i j hij hji
  have hZij : Z i j = 0 := haux n i j (Nat.le_add_left n i.val) (Nat.le_add_left n j.val) hij hji
  exact (sub_eq_zero.mp hZij).symm

private lemma inv_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℂ) (hA : IsUnit A) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  refine Matrix.inv_eq_right_inv ?_
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (Matrix.isUnit_iff_isUnit_det _ |>.mp hA)
  ext a b
  have hent := congrFun (congrFun hmul (e a)) (e b)
  rw [mul_apply, one_apply] at hent
  rw [mul_apply, one_apply]
  calc ∑ c : α, A (e a) (e c) * A⁻¹ (e c) (e b)
      = ∑ d : β, A (e a) d * A⁻¹ d (e b) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = if e a = e b then 1 else 0 := hent
    _ = if a = b then 1 else 0 := by simp [e.apply_eq_iff_eq]

private lemma rowsX_succ {m k : ℕ} {X : Mat (m + 1)} (hX : X.PosDef) (i j : Fin m) :
    rowsX k (X.submatrix Fin.succ Fin.succ) i j = rowsX k X i.succ j.succ := by
  have hiff : InWindow k i j ↔ InWindow k i.succ j.succ := by
    simp only [InWindow, Fin.le_def, Fin.val_succ]
    omega
  by_cases hw : InWindow k i j
  · have hws : InWindow k i.succ j.succ := hiff.mp hw
    change (if h : InWindow k i j then
        (blockX k (X.submatrix Fin.succ Fin.succ) i)⁻¹ (firstIdx k i) ⟨j, h⟩ else 0) =
      (if h : InWindow k i.succ j.succ then
        (blockX k X i.succ)⁻¹ (firstIdx k i.succ) ⟨j.succ, h⟩ else 0)
    rw [dif_pos hw, dif_pos hws]
    let e : Window k i ≃ Window k i.succ :=
      { toFun := fun t => ⟨t.1.succ, by
          have ht := t.2
          simp only [InWindow, Fin.le_def, Fin.val_succ] at ht ⊢
          omega⟩
        invFun := fun s =>
          have hne : s.1 ≠ 0 := by
            intro hs
            have hs1 := s.2.1
            rw [hs] at hs1
            exact Fin.succ_ne_zero i (le_antisymm hs1 (Fin.zero_le _))
          ⟨s.1.pred hne, by
            have hs := s.2
            simp only [InWindow, Fin.le_def, Fin.val_succ, Fin.val_pred] at hs ⊢
            omega⟩
        left_inv := fun t => Subtype.ext (Fin.ext (by simp [Fin.val_pred, Fin.val_succ]))
        right_inv := fun s => Subtype.ext (Fin.succ_pred s.1 (by
          intro hs
          have hs1 := s.2.1
          rw [hs] at hs1
          exact Fin.succ_ne_zero i (le_antisymm hs1 (Fin.zero_le _)))) }
    have hB : blockX k (X.submatrix Fin.succ Fin.succ) i =
        (blockX k X i.succ).submatrix e e := by
      ext a b
      rfl
    rw [hB, inv_submatrix_equiv e (blockX k X i.succ) (blockX_posDef hX i.succ).isUnit]
    rfl
  · have hws : ¬ InWindow k i.succ j.succ := fun h => hw (hiff.mpr h)
    simp [rowsX, hw, hws]

private lemma model_zero_row {m k : ℕ} {X : Mat (m + 1)} (hX : X.PosDef) (j : Fin (m + 1)) :
    ((rowsX k X)ᴴ * weights (rowsX k X) * rowsX k X) 0 j = rowsX k X 0 j := by
  simp only [mul_apply, conjTranspose_apply, weights, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [rowsX_diag_star hX 0, mul_inv_cancel₀ (rowsX_diag_ne_zero hX 0), one_mul]
  · intro i _ hi
    have hgt : (0 : Fin (m + 1)) < i := lt_of_le_of_ne (Fin.zero_le i) hi.symm
    rw [rowsX_eq_zero_of_gt X hgt, star_zero, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ 0) h

private lemma model_unique : ∀ (n k : ℕ) (X : Mat n), X.PosDef →
    ∀ M₂ : Mat n, M₂.IsHermitian → Banded k M₂ → IsUnit M₂ → Matches k X M₂⁻¹ →
      M₂ = (rowsX k X)ᴴ * weights (rowsX k X) * rowsX k X := by
  intro n
  induction n with
  | zero =>
    intro k X _ M₂ _ _ _ _
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    intro k X hX M₂ hM2H hM2B hM2U hM2M
    let R := rowsX k X
    have hM2_zero : ∀ j : Fin (m + 1), M₂ 0 j = R 0 j := by
      let Y := M₂⁻¹
      have hmulY : M₂ * Y = 1 :=
        Matrix.mul_nonsing_inv M₂ (Matrix.isUnit_iff_isUnit_det _ |>.mp hM2U)
      let u : Window k (0 : Fin (m + 1)) → ℂ := fun t => M₂ 0 t.1
      have hvec : u ᵥ* blockX k X 0 = Pi.single (firstIdx k (0 : Fin (m + 1))) 1 := by
        ext l
        rw [vecMul, dotProduct, Pi.single_apply]
        have hent := congrFun (congrFun hmulY 0) l.1
        rw [mul_apply, one_apply] at hent
        have hsum : ∑ t : Fin (m + 1), M₂ 0 t * Y t l.1 =
            ∑ t : Window k (0 : Fin (m + 1)), M₂ 0 t.1 * blockX k X 0 t l := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun t : Fin (m + 1) => InWindow k 0 t)]
          have hrest : ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => ¬ InWindow k 0 t),
              M₂ 0 t * Y t l.1 = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            rw [Finset.mem_filter] at ht
            have hband :
                ¬ ((0 : Fin (m + 1)).val ≤ t.val + k ∧ t.val ≤ (0 : Fin (m + 1)).val + k) :=
              fun hb => ht.2 ⟨Fin.zero_le t, hb.2⟩
            rw [hM2B 0 t hband, zero_mul]
          rw [hrest, add_zero]
          refine Finset.sum_bij (fun t ht => ⟨t, (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨t, ht⟩ _ => ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩)
            (fun t ht => ?_)
          have hwt : InWindow k 0 t := (Finset.mem_filter.mp ht).2
          have hwl : InWindow k 0 l.1 := l.2
          have hmatch : X t l.1 = Y t l.1 := hM2M t l.1 (by omega) (by omega)
          simp [blockX, hmatch]
        rw [hsum] at hent
        rw [hent]
        simp [firstIdx, Subtype.ext_iff, eq_comm]
      have hB : IsUnit (blockX k X 0) := (blockX_posDef hX 0).isUnit
      have hu_eq : u = (blockX k X 0)⁻¹ (firstIdx k (0 : Fin (m + 1))) := by
        have h := congrArg (fun w => w ᵥ* (blockX k X 0)⁻¹) hvec
        rw [vecMul_vecMul,
          Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hB),
          vecMul_one] at h
        rw [h]
        ext t
        simp [vecMul, dotProduct, Pi.single_apply]
      intro j
      by_cases hw : InWindow k 0 j
      · have h := congrFun hu_eq ⟨j, hw⟩
        change M₂ 0 j = if h : InWindow k 0 j then (blockX k X 0)⁻¹ (firstIdx k 0) ⟨j, h⟩ else 0
        rw [dif_pos hw]
        exact h
      · have hband :
            ¬ ((0 : Fin (m + 1)).val ≤ j.val + k ∧ j.val ≤ (0 : Fin (m + 1)).val + k) :=
          fun hb => hw ⟨Fin.zero_le j, hb.2⟩
        rw [hM2B 0 j hband]
        exact (rowsX_eq_zero_of_not_inWindow X hw).symm
    have hM2_col0 : ∀ j : Fin (m + 1), M₂ j 0 = star (R 0 j) := by
      intro j
      have h := congrFun (congrFun hM2H.eq j) 0
      rw [conjTranspose_apply, hM2_zero j] at h
      exact h.symm
    let a : ℂ := R 0 0
    have ha_pos : 0 < a := rowsX_diag_pos hX 0
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have ha_star : star a = a := complex_pos_star ha_pos
    have hainv_star : star a⁻¹ = a⁻¹ := by rw [star_inv₀, ha_star]
    let c : Fin m → ℂ := fun j => star (R 0 j.succ)
    let M₂' : Mat m := Matrix.of fun j l => M₂ j.succ l.succ - a⁻¹ * c j * star (c l)
    let X₁ : Mat m := X.submatrix Fin.succ Fin.succ
    let Y := M₂⁻¹
    let Y₁ : Mat m := Y.submatrix Fin.succ Fin.succ
    have hM2'_herm : M₂'.IsHermitian := by
      ext j l
      simp only [conjTranspose_apply, M₂', Matrix.of_apply, star_sub, star_mul', star_star,
        hainv_star]
      have hsub := congrFun (congrFun hM2H.eq j.succ) l.succ
      rw [conjTranspose_apply] at hsub
      rw [hsub]
      ring
    have hM2'_band : Banded k M₂' := by
      intro j l hjl
      simp only [M₂', Matrix.of_apply]
      have hjl' : ¬ (j.succ.val ≤ l.succ.val + k ∧ l.succ.val ≤ j.succ.val + k) := by
        simp only [Fin.val_succ]; omega
      rw [hM2B j.succ l.succ hjl', zero_sub, neg_eq_zero]
      by_cases h1 : j.val ≤ l.val + k
      · have h2 : ¬ l.val ≤ j.val + k := fun h => hjl ⟨h1, h⟩
        have hwl : ¬ InWindow k 0 l.succ := by
          simp only [InWindow, Fin.le_def, Fin.val_zero, Fin.val_succ]; omega
        simp [c, R, rowsX_eq_zero_of_not_inWindow X hwl]
      · have hwj : ¬ InWindow k 0 j.succ := by
          simp only [InWindow, Fin.le_def, Fin.val_zero, Fin.val_succ]; omega
        simp [c, R, rowsX_eq_zero_of_not_inWindow X hwj]
    have hmulY : M₂ * Y = 1 :=
      Matrix.mul_nonsing_inv M₂ (Matrix.isUnit_iff_isUnit_det _ |>.mp hM2U)
    have hM2'_mul : M₂' * Y₁ = 1 := by
      ext j l
      rw [mul_apply, one_apply]
      have hrow0 := congrFun (congrFun hmulY 0) l.succ
      rw [mul_apply, one_apply, if_neg (Fin.succ_ne_zero l).symm, Fin.sum_univ_succ] at hrow0
      have hrow0' : a * Y 0 l.succ + ∑ t : Fin m, star (c t) * Y t.succ l.succ = 0 := by
        simpa [hM2_zero, a, c] using hrow0
      have hsum_elim : -a⁻¹ * ∑ t : Fin m, star (c t) * Y t.succ l.succ = Y 0 l.succ := by
        have h1 : ∑ t : Fin m, star (c t) * Y t.succ l.succ = -(a * Y 0 l.succ) :=
          eq_neg_of_add_eq_zero_right hrow0'
        rw [h1]
        field_simp [ha_ne]
      have hrowj := congrFun (congrFun hmulY j.succ) l.succ
      rw [mul_apply, one_apply, Fin.sum_univ_succ] at hrowj
      have hrowj' : c j * Y 0 l.succ + ∑ t : Fin m, M₂ j.succ t.succ * Y t.succ l.succ =
          if j = l then 1 else 0 := by
        simpa [hM2_col0, c, Fin.succ_inj] using hrowj
      calc ∑ t : Fin m, M₂' j t * Y₁ t l
          = ∑ t : Fin m, (M₂ j.succ t.succ * Y t.succ l.succ -
              a⁻¹ * c j * (star (c t) * Y t.succ l.succ)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [M₂', Y₁, Matrix.of_apply, Matrix.submatrix_apply]
            ring
        _ = (∑ t : Fin m, M₂ j.succ t.succ * Y t.succ l.succ) +
            c j * (-a⁻¹ * ∑ t : Fin m, star (c t) * Y t.succ l.succ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            ring
        _ = (∑ t : Fin m, M₂ j.succ t.succ * Y t.succ l.succ) + c j * Y 0 l.succ := by
            rw [hsum_elim]
        _ = if j = l then 1 else 0 := by rw [add_comm]; exact hrowj'
    have hM2'_unit : IsUnit M₂' :=
      isUnit_iff_exists_inv.mpr ⟨Y₁, hM2'_mul⟩
    have hM2'_inv : M₂'⁻¹ = Y₁ :=
      Matrix.inv_eq_right_inv hM2'_mul
    have hM2'_match : Matches k X₁ M₂'⁻¹ := by
      rw [hM2'_inv]
      intro j l hjl hlj
      exact hM2M j.succ l.succ (by simp [Fin.val_succ]; omega) (by simp [Fin.val_succ]; omega)
    have hX1 : X₁.PosDef := hX.submatrix (Fin.succ_injective m)
    have hih : M₂' = (rowsX k X₁)ᴴ * weights (rowsX k X₁) * rowsX k X₁ :=
      ih k X₁ hX1 M₂' hM2'_herm hM2'_band hM2'_unit hM2'_match
    ext p q
    refine Fin.cases ?_ (fun j => ?_) p
    · rw [hM2_zero q, model_zero_row hX q]
    · refine Fin.cases ?_ (fun l => ?_) q
      · have hM_herm := (model_posDef (k := k) hX).1
        have h := congrFun (congrFun hM_herm.eq j.succ) 0
        rw [conjTranspose_apply, model_zero_row hX j.succ] at h
        rw [hM2_col0 j.succ, ← h]
      · have hent : M₂ j.succ l.succ - a⁻¹ * c j * star (c l) =
            ((rowsX k X₁)ᴴ * weights (rowsX k X₁) * rowsX k X₁) j l :=
          congrFun (congrFun hih j) l
        have hMj : (Rᴴ * weights R * R) j.succ l.succ = a⁻¹ * c j * star (c l) +
            ((rowsX k X₁)ᴴ * weights (rowsX k X₁) * rowsX k X₁) j l := by
          simp only [mul_apply, conjTranspose_apply, weights, diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_succ]
          congr 1
          · change star (R 0 j.succ) * (R 0 0)⁻¹ * R 0 l.succ = (R 0 0)⁻¹ * star (R 0 j.succ) * star (star (R 0 l.succ))
            rw [star_star]
            ring
          · refine Finset.sum_congr rfl fun t _ => ?_
            have h1 := rowsX_succ (k := k) hX t j
            have h2 := rowsX_succ (k := k) hX t t
            have h3 := rowsX_succ (k := k) hX t l
            change star (rowsX k X t.succ j.succ) * (rowsX k X t.succ t.succ)⁻¹ * rowsX k X t.succ l.succ =
              star (rowsX k (X.submatrix Fin.succ Fin.succ) t j) *
                (rowsX k (X.submatrix Fin.succ Fin.succ) t t)⁻¹ *
                rowsX k (X.submatrix Fin.succ Fin.succ) t l
            rw [h1, h2, h3]
        change M₂ j.succ l.succ = (Rᴴ * weights R * R) j.succ l.succ
        rw [hMj, ← hent]
        ring

end OMA.P_mo_145852_c2

section
open Matrix
open scoped ComplexOrder
open OMA.P_mo_145852_c2

theorem OMA.solution : type_of% @OMA.S_mo_145852_c2.main := by
  intro n k G₁ lam μ hG₁ hlam hμ
  dsimp only
  set X : Mat n := (G₁ + lam • (1 : Mat n))⁻¹
  set R : Mat n := rowsX k X
  set M : Mat n := Rᴴ * weights R * R
  have hX : X.PosDef := (posDef_add_pos_smul_one hG₁ hlam).inv
  have hM_pd : M.PosDef := model_posDef hX
  have hM_band : Banded k M := model_banded X
  have hM_match : Matches k X M⁻¹ := model_matches hX
  have hsol_iff : ∀ G₂ : Mat n, Solves k μ X G₂ ↔ G₂ = M - μ • (1 : Mat n) := by
    intro G₂
    constructor
    · rintro ⟨hH, hB, hU, hMat⟩
      have hG2μ_H : (G₂ + μ • (1 : Mat n)).IsHermitian :=
        hH.add (isHermitian_real_smul_one μ)
      have hG2μ_B : Banded k (G₂ + μ • (1 : Mat n)) := by
        intro i j hij
        have hne : i ≠ j := by
          intro h
          subst h
          exact hij ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
        simp [hB i j hij, hne]
      have hEq : G₂ + μ • (1 : Mat n) = M :=
        model_unique n k X hX (G₂ + μ • (1 : Mat n)) hG2μ_H hG2μ_B hU hMat
      exact eq_sub_of_add_eq hEq
    · rintro rfl
      have hadd : M - μ • (1 : Mat n) + μ • (1 : Mat n) = M := sub_add_cancel _ _
      refine ⟨hM_pd.1.sub (isHermitian_real_smul_one μ), ?_, ?_, ?_⟩
      · intro i j hij
        have hne : i ≠ j := by
          intro h
          subst h
          exact hij ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
        simp [hM_band i j hij, hne]
      · rw [hadd]; exact hM_pd.isUnit
      · rw [hadd]; exact hM_match
  refine ⟨hsol_iff, ?_⟩
  constructor
  · rintro ⟨G₂, hSol, hPSD⟩ v
    have hEq := (hsol_iff G₂).mp hSol
    rw [hEq] at hPSD
    have hnn := hPSD.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, sub_nonneg] at hnn
    have hquad : star v ⬝ᵥ (M *ᵥ v) = star (R *ᵥ v) ⬝ᵥ (weights R *ᵥ (R *ᵥ v)) := by
      simp only [M, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rwa [hquad] at hnn
  · intro hv
    refine ⟨M - μ • (1 : Mat n), (hsol_iff _).mpr rfl, ?_⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hM_pd.1.sub (isHermitian_real_smul_one μ)) fun v => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, sub_nonneg]
    have hquad : star v ⬝ᵥ (M *ᵥ v) = star (R *ᵥ v) ⬝ᵥ (weights R *ᵥ (R *ᵥ v)) := by
      simp only [M, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [hquad]
    exact hv v

end
