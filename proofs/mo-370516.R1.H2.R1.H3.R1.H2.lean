import OMAReductions.R_mo_370516_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_370516_R1_H2_R1_H3_R1_H2

open OMA.S_mo_370516
open scoped BigOperators TensorProduct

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

noncomputable def algSqrt (x : AlgReal) (hx : 0 ≤ (x : ℝ)) : AlgReal :=
  ⟨Real.sqrt (x : ℝ), sqrt_mem_algReal hx⟩

def ot (x y z : ℝ) : RTet :=
  ![![0, 0, 0], ![x, 0, 0], ![x, y, 0], ![x, y, z]]

def applyIsoTet (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (t : RTet) : RTet :=
  fun i => applyIso R b (t i)

def IsAlgIso (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) : Prop :=
  IsOrthogonal R ∧ (∀ i j, R i j ∈ AlgReal) ∧ (∀ i, b i ∈ AlgReal)

lemma isOrth_fin3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : R 0 0 * R 0 0 + R 1 0 * R 1 0 + R 2 0 * R 2 0 = 1)
    (h01 : R 0 0 * R 0 1 + R 1 0 * R 1 1 + R 2 0 * R 2 1 = 0)
    (h02 : R 0 0 * R 0 2 + R 1 0 * R 1 2 + R 2 0 * R 2 2 = 0)
    (h11 : R 0 1 * R 0 1 + R 1 1 * R 1 1 + R 2 1 * R 2 1 = 1)
    (h12 : R 0 1 * R 0 2 + R 1 1 * R 1 2 + R 2 1 * R 2 2 = 0)
    (h22 : R 0 2 * R 0 2 + R 1 2 * R 1 2 + R 2 2 * R 2 2 = 1) :
    IsOrthogonal R := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte]
  · exact h00
  · exact h01
  · exact h02
  · show R 0 1 * R 0 0 + R 1 1 * R 1 0 + R 2 1 * R 2 0 = 0; rw [← h01]; ring
  · exact h11
  · exact h12
  · show R 0 2 * R 0 0 + R 1 2 * R 1 0 + R 2 2 * R 2 0 = 0; rw [← h02]; ring
  · show R 0 2 * R 0 1 + R 1 2 * R 1 1 + R 2 2 * R 2 1 = 0; rw [← h12]; ring
  · exact h22

lemma vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
lemma vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
lemma vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
lemma vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

lemma fin4_ext {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext i; fin_cases i <;> assumption

lemma fin3_ext {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i; fin_cases i <;> assumption

lemma oth_01 : otherVertices 0 1 = (2, 3) := rfl
lemma oth_02 : otherVertices 0 2 = (1, 3) := rfl
lemma oth_03 : otherVertices 0 3 = (1, 2) := rfl
lemma oth_12 : otherVertices 1 2 = (0, 3) := rfl
lemma oth_13 : otherVertices 1 3 = (0, 2) := rfl
lemma oth_23 : otherVertices 2 3 = (0, 1) := rfl

/-! ### Part 1: 3D Vector, Signed Volume, and Dehn Invariant Lemmas -/

def signedVol (a b c d : R3) : ℝ :=
  dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a)

lemma dot3_expand (u v : R3) :
    dot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  unfold dot3; rw [Fin.sum_univ_three]

lemma dot3_comm (u v : R3) : dot3 u v = dot3 v u := by
  simp only [dot3_expand]; ring

lemma dot3_self_nonneg (u : R3) : 0 ≤ dot3 u u := by
  rw [dot3_expand]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

lemma dot3_self_eq_zero {u : R3} : dot3 u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [dot3_expand] at h
    have h0 : u 0 ^ 2 = 0 := by nlinarith
    have h1 : u 1 ^ 2 = 0 := by nlinarith
    have h2 : u 2 ^ 2 = 0 := by nlinarith
    ext k; fin_cases k <;> simp [sq_eq_zero_iff.mp h0, sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2]
  · rintro rfl; simp [dot3_expand]

lemma dot3_self_pos {u : R3} (hu : u ≠ 0) : 0 < dot3 u u :=
  lt_of_le_of_ne (dot3_self_nonneg u) (fun h => hu (dot3_self_eq_zero.mp h.symm))

lemma norm3_nonneg (u : R3) : 0 ≤ norm3 u := Real.sqrt_nonneg _

lemma norm3_pos {u : R3} (hu : u ≠ 0) : 0 < norm3 u :=
  Real.sqrt_pos.mpr (dot3_self_pos hu)

lemma norm3_sq (u : R3) : norm3 u ^ 2 = dot3 u u :=
  Real.sq_sqrt (dot3_self_nonneg u)

lemma norm3_neg (u : R3) : norm3 (fun k => -u k) = norm3 u := by
  unfold norm3; congr 1; simp only [dot3_expand]; ring

lemma norm3_smul_pos {c : ℝ} (hc : 0 < c) (u : R3) :
    norm3 (fun k => c * u k) = c * norm3 u := by
  unfold norm3
  have heq : dot3 (fun k => c * u k) (fun k => c * u k) = c ^ 2 * dot3 u u := by
    simp only [dot3_expand]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

lemma norm3_sub_comm (u v : R3) : norm3 (sub3 u v) = norm3 (sub3 v u) := by
  have h : sub3 u v = fun k => -(sub3 v u k) := by ext k; simp [sub3]
  rw [h, norm3_neg]

lemma dot3_smul_left (c : ℝ) (u v : R3) : dot3 (fun k => c * u k) v = c * dot3 u v := by
  simp only [dot3_expand]; ring

lemma dot3_smul_right (c : ℝ) (u v : R3) : dot3 u (fun k => c * v k) = c * dot3 u v := by
  simp only [dot3_expand]; ring

lemma dot3_neg_left (u v : R3) : dot3 (fun k => -u k) v = -dot3 u v := by
  simp only [dot3_expand]; ring

lemma dot3_neg_right (u v : R3) : dot3 u (fun k => -v k) = -dot3 u v := by
  simp only [dot3_expand]; ring

lemma signedVol_tetDet (t : RTet) : signedVol (t 0) (t 1) (t 2) (t 3) = tetDet t := by
  unfold signedVol tetDet
  rw [Matrix.det_fin_three, dot3_expand]
  simp only [cross3, sub3, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [h2]; ring

lemma signedVol_swap_ab (a b c d : R3) : signedVol b a c d = -signedVol a b c d := by
  unfold signedVol; simp only [dot3_expand, cross3, sub3]; ring

lemma signedVol_swap_bc (a b c d : R3) : signedVol a c b d = -signedVol a b c d := by
  unfold signedVol; simp only [dot3_expand, cross3, sub3]; ring

lemma signedVol_swap_cd (a b c d : R3) : signedVol a b d c = -signedVol a b c d := by
  unfold signedVol; simp only [dot3_expand, cross3, sub3]; ring

lemma abs_signedVol_swap (u : RTet) (x y : Fin 4) :
    |signedVol (u (Equiv.swap x y 0)) (u (Equiv.swap x y 1))
      (u (Equiv.swap x y 2)) (u (Equiv.swap x y 3))| = |signedVol (u 0) (u 1) (u 2) (u 3)| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by fin_cases x <;> simp
    have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by fin_cases y <;> simp
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      try exact (hxy rfl).elim
    all_goals
      simp only [Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      unfold signedVol; simp only [dot3_expand, cross3, sub3]
      rw [← abs_neg]; congr 1; ring

lemma abs_signedVol_perm (t : RTet) (σ : Equiv.Perm (Fin 4)) :
    |signedVol (t (σ 0)) (t (σ 1)) (t (σ 2)) (t (σ 3))| = |tetDet t| := by
  rw [← signedVol_tetDet]
  induction σ using Equiv.Perm.swap_induction_on generalizing t with
  | one => simp
  | swap_mul f x y hxy ih =>
    have h1 := ih (t ∘ Equiv.swap x y)
    have h2 := abs_signedVol_swap t x y
    simpa [Equiv.Perm.mul_apply, Function.comp_apply] using h1.trans h2

lemma abs_tetDet_perm (t : RTet) (σ : Equiv.Perm (Fin 4)) :
    |tetDet (t ∘ σ)| = |tetDet t| := by
  rw [← signedVol_tetDet]
  exact abs_signedVol_perm t σ

lemma signedVol_otherVertices_ne_zero {t : RTet} (ht : tetDet t ≠ 0) {i j : Fin 4} (hij : i ≠ j) :
    let (c, d) := otherVertices i j
    signedVol (t i) (t j) (t c) (t d) ≠ 0 ∧ signedVol (t i) (t j) (t d) (t c) ≠ 0 := by
  have h1 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      signedVol (t a) (t b) (t c) (t d) ≠ 0 := by
    intro a b c d hab hac had hbc hbd hcd
    let f : Fin 4 → Fin 4 := ![a, b, c, d]
    have hfinj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [f]
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
    have h := abs_signedVol_perm t σ
    have h0 : σ 0 = a := rfl; have h1' : σ 1 = b := rfl
    have h2 : σ 2 = c := rfl; have h3 : σ 3 = d := rfl
    rw [h0, h1', h2, h3] at h
    intro hzero; rw [hzero, abs_zero] at h
    exact ht (abs_eq_zero.mp h.symm)
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    simp only [otherVertices, Fin.val_zero, Fin.val_one, Fin.val_two]
    constructor <;> apply h1 <;> decide

lemma cross3_ne_zero_of_signedVol {a b c d : R3} (h : signedVol a b c d ≠ 0) :
    cross3 (sub3 b a) (sub3 c a) ≠ 0 := by
  intro hz
  apply h
  unfold signedVol; rw [hz]; simp [dot3_expand]

lemma inwardNormal_ne_zero {a b c d : R3} (h : signedVol a b c d ≠ 0) :
    inwardNormal a b c d ≠ 0 := by
  have hn := cross3_ne_zero_of_signedVol h
  unfold inwardNormal; dsimp only
  split_ifs
  · intro hz; apply hn; ext k; have := congr_fun hz k; simp at this; exact this
  · exact hn

/-! ### Orthogonal Isometries preserve `tetDehn` -/

lemma mulVec_dot3 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (u v : R3) :
    dot3 (R.mulVec u) (R.mulVec v) = dot3 u v := by
  have h1 : dot3 (R.mulVec u) (R.mulVec v) = dot3 ((R.transpose * R).mulVec u) v := by
    simp only [dot3_expand, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]; ring
  rw [h1, show R.transpose * R = 1 from hR, Matrix.one_mulVec]

lemma mulVec_norm3 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (u : R3) :
    norm3 (R.mulVec u) = norm3 u := by
  unfold norm3; rw [mulVec_dot3 hR]

lemma cross3_mulVec_transpose (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : R3) :
    M.transpose.mulVec (cross3 (M.mulVec u) (M.mulVec v)) = fun k => M.det * cross3 u v k := by
  ext k; rw [Matrix.det_fin_three]
  rcases k with ⟨_ | _ | _ | n, hn⟩
  · change M.transpose.mulVec (cross3 (M.mulVec u) (M.mulVec v)) 0 = _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cross3, Fin.sum_univ_three, Fin.isValue]; ring
  · change M.transpose.mulVec (cross3 (M.mulVec u) (M.mulVec v)) 1 = _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cross3, Fin.sum_univ_three, Fin.isValue]; ring
  · change M.transpose.mulVec (cross3 (M.mulVec u) (M.mulVec v)) 2 = _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cross3, Fin.sum_univ_three, Fin.isValue]; ring
  · omega

lemma det_orth_eq_one_or_neg_one {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) :
    R.det = 1 ∨ R.det = -1 := by
  have h1 : (R.transpose * R).det = 1 := by rw [hR, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_transpose] at h1
  exact sq_eq_one_iff.mp (by nlinarith)

lemma orth_mul_transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) :
    R * R.transpose = 1 := by
  have hU : IsUnit R.det := by
    rcases det_orth_eq_one_or_neg_one hR with h | h <;> simp [h]
  have hinv : R.transpose = R⁻¹ := by
    calc R.transpose = R.transpose * 1 := (Matrix.mul_one _).symm
      _ = R.transpose * (R * R⁻¹) := by rw [Matrix.mul_nonsing_inv R hU]
      _ = (R.transpose * R) * R⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * R⁻¹ := by rw [show R.transpose * R = 1 from hR]
      _ = R⁻¹ := Matrix.one_mul _
  rw [hinv, Matrix.mul_nonsing_inv R hU]

lemma cross3_mulVec_orth {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (u v : R3) :
    cross3 (R.mulVec u) (R.mulVec v) = fun k => R.det * R.mulVec (cross3 u v) k := by
  have hRRt : R * R.transpose = 1 := orth_mul_transpose hR
  have h1 := congr_arg R.mulVec (cross3_mulVec_transpose R u v)
  rw [Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec] at h1
  rw [h1]
  ext k; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

lemma sub3_applyIso (R : Matrix (Fin 3) (Fin 3) ℝ) (b u v : R3) :
    sub3 (applyIso R b u) (applyIso R b v) = R.mulVec (sub3 u v) := by
  ext k
  simp only [sub3, applyIso, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

lemma inwardNormal_applyIso {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b a b' c d : R3)
    (hvol : signedVol a b' c d ≠ 0) :
    inwardNormal (applyIso R b a) (applyIso R b b') (applyIso R b c) (applyIso R b d) =
      R.mulVec (inwardNormal a b' c d) := by
  unfold inwardNormal; dsimp only
  rw [sub3_applyIso, sub3_applyIso, sub3_applyIso, cross3_mulVec_orth hR]
  set n := cross3 (sub3 b' a) (sub3 c a)
  set w := sub3 d a
  have hdot : dot3 (fun k => R.det * R.mulVec n k) (R.mulVec w) = R.det * dot3 n w := by
    rw [dot3_smul_left, mulVec_dot3 hR]
  rw [hdot]
  rcases det_orth_eq_one_or_neg_one hR with hdet | hdet
  · rw [hdet, one_mul]
    have heq : (fun k => 1 * R.mulVec n k) = R.mulVec n := by ext k; ring
    rw [heq]
    split_ifs
    · ext k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rfl
  · rw [hdet]
    have hneq : dot3 n w ≠ 0 := hvol
    split_ifs with h1 h2
    · exfalso; linarith
    · ext k; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · ext k; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · exfalso
      have : dot3 n w = 0 := by linarith
      exact hneq this

lemma tetDehn_iso {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsOrthogonal R) (b : R3)
    {t : RTet} (ht : tetDet t ≠ 0) :
    tetDehn (applyIsoTet R b t) = tetDehn t := by
  unfold tetDehn
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · have hne : i ≠ j := ne_of_lt hij
    have hvol := signedVol_otherVertices_ne_zero ht hne
    have hlen : norm3 (sub3 (applyIsoTet R b t j) (applyIsoTet R b t i)) = norm3 (sub3 (t j) (t i)) := by
      simp only [applyIsoTet, sub3_applyIso, mulVec_norm3 hR]
    have hang : dihedralAngle (applyIsoTet R b t) i j = dihedralAngle t i j := by
      unfold dihedralAngle
      rcases hcd : otherVertices i j with ⟨c, d⟩
      rw [hcd] at hvol
      simp only [applyIsoTet, inwardNormal_applyIso hR b _ _ _ _ hvol.1,
        inwardNormal_applyIso hR b _ _ _ _ hvol.2, mulVec_dot3 hR, mulVec_norm3 hR]
    rw [hlen, hang]
  · rfl

/-! ### Vertex Permutations preserve `tetDehn` -/

lemma inwardNormal_swap_ab {a b c d : R3} (hvol : signedVol a b c d ≠ 0) :
    inwardNormal b a c d = inwardNormal a b c d := by
  have hcr : cross3 (sub3 a b) (sub3 c b) = fun k => -(cross3 (sub3 b a) (sub3 c a) k) := by
    ext k; fin_cases k <;> (simp only [cross3, sub3]; ring)
  have hdot : dot3 (cross3 (sub3 a b) (sub3 c b)) (sub3 d b) = -dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) := by
    simp only [dot3_expand, cross3, sub3]; ring
  unfold inwardNormal; dsimp only
  rw [hdot, hcr]
  have hneq : dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) ≠ 0 := hvol
  split_ifs with h1 h2
  · exfalso; linarith
  · ext k; simp
  · rfl
  · exfalso; exact hneq (by linarith)

lemma dihedralAngle_symm {t : RTet} (ht : tetDet t ≠ 0) {i j : Fin 4} (hij : i ≠ j) :
    dihedralAngle t i j = dihedralAngle t j i := by
  have hoth : otherVertices j i = otherVertices i j := by
    fin_cases i <;> fin_cases j <;> rfl
  have hvol := signedVol_otherVertices_ne_zero ht hij
  unfold dihedralAngle
  rw [hoth]
  rcases hcd : otherVertices i j with ⟨c, d⟩
  rw [hcd] at hvol
  simp only [inwardNormal_swap_ab hvol.1, inwardNormal_swap_ab hvol.2]

lemma dihedralAngle_perm {t : RTet} (ht : tetDet t ≠ 0) (σ : Equiv.Perm (Fin 4))
    {i j : Fin 4} (hij : i ≠ j) :
    dihedralAngle (t ∘ σ) i j = dihedralAngle t (σ i) (σ j) := by
  have hσij : σ i ≠ σ j := fun h => hij (σ.injective h)
  rcases hcd1 : otherVertices i j with ⟨c, d⟩
  rcases hcd2 : otherVertices (σ i) (σ j) with ⟨c', d'⟩
  -- Prove {σ c, σ d} = {c', d'}
  have hmem : ∀ a b x y : Fin 4, a ≠ b → otherVertices a b = (x, y) →
      x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y := by
    intro a b x y hab h
    fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
    all_goals simp only [otherVertices, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; decide
  have hm1 := hmem i j c d hij hcd1
  have hm2 := hmem (σ i) (σ j) c' d' hσij hcd2
  have hfin4 : ∀ a b x y z : Fin 4, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x ≠ y →
      z ≠ a → z ≠ b → z = x ∨ z = y := by
    intro a b x y z; fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  have hσc : σ c = c' ∨ σ c = d' := hfin4 (σ i) (σ j) c' d' (σ c) hσij hm2.1 hm2.2.1 hm2.2.2.1 hm2.2.2.2.1
    hm2.2.2.2.2 (fun h => hm1.1 (σ.injective h)) (fun h => hm1.2.1 (σ.injective h))
  have hσd : σ d = c' ∨ σ d = d' := hfin4 (σ i) (σ j) c' d' (σ d) hσij hm2.1 hm2.2.1 hm2.2.2.1 hm2.2.2.2.1
    hm2.2.2.2.2 (fun h => hm1.2.2.1 (σ.injective h)) (fun h => hm1.2.2.2.1 (σ.injective h))
  have hσcd : σ c ≠ σ d := fun h => hm1.2.2.2.2 (σ.injective h)
  unfold dihedralAngle
  rw [hcd1, hcd2]
  simp only [Function.comp_apply]
  rcases hσc with hc1 | hc2 <;> rcases hσd with hd1 | hd2
  · exact (hσcd (hc1.trans hd1.symm)).elim
  · rw [hc1, hd2]
  · rw [hc2, hd1, dot3_comm, mul_comm (norm3 _)]
  · exact (hσcd (hc2.trans hd2.symm)).elim

lemma tetDehn_perm {t : RTet} (ht : tetDet t ≠ 0) (σ : Equiv.Perm (Fin 4)) :
    tetDehn (t ∘ σ) = tetDehn t := by
  let edges : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => p.1 < p.2)
  have hrewrite : ∀ u : RTet, tetDehn u =
      ∑ p ∈ edges, TensorProduct.tmul ℤ (norm3 (sub3 (u p.2) (u p.1)))
        (QuotientAddGroup.mk (dihedralAngle u p.1 p.2)) := by
    intro u
    unfold tetDehn
    rw [← Finset.sum_product']
    change (∑ p : Fin 4 × Fin 4, if p.1 < p.2 then _ else 0) = _
    rw [← Finset.sum_filter]
  rw [hrewrite, hrewrite]
  let f : Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun p =>
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  refine Finset.sum_nbij f ?_ ?_ ?_ ?_
  · intro p hp
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : σ p.1 ≠ σ p.2 := fun h => (ne_of_lt hp) (σ.injective h)
    dsimp only [f]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) hne.symm
  · intro p hp q hq heq
    simp only [edges, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    dsimp only [f] at heq
    split_ifs at heq with h1 h2 h2
    · rcases Prod.mk.inj heq with ⟨e1, e2⟩
      exact Prod.ext (σ.injective e1) (σ.injective e2)
    · rcases Prod.mk.inj heq with ⟨e1, e2⟩
      have h3 : p.1 = q.2 := σ.injective e1
      have h4 : p.2 = q.1 := σ.injective e2
      exfalso; exact lt_asymm (by rw [← h3, ← h4]; exact hp) hq
    · rcases Prod.mk.inj heq with ⟨e1, e2⟩
      have h3 : p.2 = q.1 := σ.injective e1
      have h4 : p.1 = q.2 := σ.injective e2
      exfalso; exact lt_asymm (by rw [← h4, ← h3]; exact hp) hq
    · rcases Prod.mk.inj heq with ⟨e1, e2⟩
      exact Prod.ext (σ.injective e2) (σ.injective e1)
  · intro q hq
    simp only [edges, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hne : σ.symm q.1 ≠ σ.symm q.2 := fun h => (ne_of_lt hq) (σ.symm.injective h)
    by_cases hlt : σ.symm q.1 < σ.symm q.2
    · refine ⟨(σ.symm q.1, σ.symm q.2), by simp [edges, hlt], ?_⟩
      simp [f, hq]
    · have hgt : σ.symm q.2 < σ.symm q.1 := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      refine ⟨(σ.symm q.2, σ.symm q.1), by simp [edges, hgt], ?_⟩
      have hnot : ¬(q.2 < q.1) := not_lt.mpr (le_of_lt hq)
      simp [f, hnot]
  · intro p hp
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp
    have hσne : σ p.1 ≠ σ p.2 := fun h => hne (σ.injective h)
    rw [dihedralAngle_perm ht σ hne]
    dsimp only [f, Function.comp_apply]
    split_ifs
    · rfl
    · rw [norm3_sub_comm, dihedralAngle_symm ht hσne]

/-! ### Edge-Cut Additivity of `tetDehn` -/

lemma dihedral_eq_of_pos_scale {u1 v1 u2 v2 : R3} {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hu : u2 = fun k => c1 * u1 k) (hv : v2 = fun k => c2 * v1 k) :
    Real.arccos (-(dot3 u2 v2) / (norm3 u2 * norm3 v2)) =
      Real.arccos (-(dot3 u1 v1) / (norm3 u1 * norm3 v1)) := by
  rw [hu, hv, dot3_smul_left, dot3_smul_right, norm3_smul_pos hc1, norm3_smul_pos hc2]
  congr 1
  have h1 : c1 ≠ 0 := hc1.ne'
  have h2 : c2 ≠ 0 := hc2.ne'
  by_cases hn : norm3 u1 * norm3 v1 = 0
  · have : c1 * norm3 u1 * (c2 * norm3 v1) = 0 := by
      have : c1 * norm3 u1 * (c2 * norm3 v1) = c1 * c2 * (norm3 u1 * norm3 v1) := by ring
      rw [this, hn, mul_zero]
    rw [hn, this, div_zero, div_zero]
  · field_simp [h1, h2]

lemma inwardNormal_lin_c {a b c c' d : R3} {s1 s2 : ℝ} (hs2 : 0 < s2)
    (hc' : ∀ k, c' k - a k = s1 * (b k - a k) + s2 * (c k - a k)) :
    inwardNormal a b c' d = fun k => s2 * inwardNormal a b c d k := by
  have hcr : cross3 (sub3 b a) (sub3 c' a) = fun k => s2 * cross3 (sub3 b a) (sub3 c a) k := by
    ext k; fin_cases k <;> (simp only [cross3, sub3, hc']; ring)
  by_cases h : dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0
  · have h' : s2 * dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0 := mul_neg_of_pos_of_neg hs2 h
    ext k; simp only [inwardNormal, hcr, dot3_smul_left, h, h', ↓reduceIte]; ring
  · have h' : ¬(s2 * dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0) :=
      not_lt.mpr (mul_nonneg hs2.le (le_of_not_gt h))
    ext k; simp only [inwardNormal, hcr, dot3_smul_left, h, h', ↓reduceIte]

lemma inwardNormal_lin_c_neg {a b c c' d : R3} {s1 s2 : ℝ} (hs2 : s2 < 0)
    (hvol : signedVol a b c d ≠ 0)
    (hc' : ∀ k, c' k - a k = s1 * (b k - a k) + s2 * (c k - a k)) :
    inwardNormal a b c' d = fun k => (-s2) * inwardNormal a b c d k := by
  have hcr : cross3 (sub3 b a) (sub3 c' a) = fun k => s2 * cross3 (sub3 b a) (sub3 c a) k := by
    ext k; fin_cases k <;> (simp only [cross3, sub3, hc']; ring)
  have hx : dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) ≠ 0 := hvol
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h' : ¬(s2 * dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0) :=
      not_lt.mpr (mul_pos_of_neg_of_neg hs2 hneg).le
    ext k; simp only [inwardNormal, hcr, dot3_smul_left, hneg, h', ↓reduceIte]; ring
  · have h' : s2 * dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0 := mul_neg_of_neg_of_pos hs2 hpos
    have hnot : ¬(dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0) := not_lt.mpr hpos.le
    ext k; simp only [inwardNormal, hcr, dot3_smul_left, h', hnot, ↓reduceIte]; ring

lemma inwardNormal_lin_d_pos {a b c d d' : R3} {s1 s2 s3 : ℝ} (hs3 : 0 < s3)
    (hd' : ∀ k, d' k - a k = s1 * (b k - a k) + s2 * (c k - a k) + s3 * (d k - a k)) :
    inwardNormal a b c d' = inwardNormal a b c d := by
  have hdot : dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d' a) =
      s3 * dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) := by
    simp only [dot3_expand, cross3, sub3, hd']; ring
  by_cases h : dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0
  · have h' : s3 * dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0 := mul_neg_of_pos_of_neg hs3 h
    ext k; simp only [inwardNormal, hdot, h, h', ↓reduceIte]
  · have h' : ¬(s3 * dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0) :=
      not_lt.mpr (mul_nonneg hs3.le (le_of_not_gt h))
    ext k; simp only [inwardNormal, hdot, h, h', ↓reduceIte]

lemma inwardNormal_lin_d_neg {a b c d d' : R3} {s1 s2 s3 : ℝ} (hs3 : s3 < 0)
    (hvol : signedVol a b c d ≠ 0)
    (hd' : ∀ k, d' k - a k = s1 * (b k - a k) + s2 * (c k - a k) + s3 * (d k - a k)) :
    inwardNormal a b c d' = fun k => -(inwardNormal a b c d k) := by
  have hdot : dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d' a) =
      s3 * dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) := by
    simp only [dot3_expand, cross3, sub3, hd']; ring
  have hx : dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) ≠ 0 := hvol
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h' : ¬(s3 * dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0) :=
      not_lt.mpr (mul_pos_of_neg_of_neg hs3 hneg).le
    ext k; simp only [inwardNormal, hdot, hneg, h', ↓reduceIte]; ring
  · have h' : s3 * dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0 := mul_neg_of_neg_of_pos hs3 hpos
    have hnot : ¬(dot3 (cross3 (sub3 b a) (sub3 c a)) (sub3 d a) < 0) := not_lt.mpr hpos.le
    ext k; simp only [inwardNormal, hdot, h', hnot, ↓reduceIte]

lemma arccos_pos_comb_aux {a b d L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hd_gt : -1 < d) (hd_lt : d < 1) (hL2 : L ^ 2 = a ^ 2 + 2 * a * b * d + b ^ 2) :
    Real.arccos ((a + b * d) / L) + Real.arccos ((a * d + b) / L) = Real.arccos d := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h1_c1 : 1 - ((a + b * d) / L) ^ 2 = (b / L) ^ 2 * (1 - d ^ 2) := by
    field_simp [hL.ne']; rw [hL2]; ring
  have h1_c2 : 1 - ((a * d + b) / L) ^ 2 = (a / L) ^ 2 * (1 - d ^ 2) := by
    field_simp [hL.ne']; rw [hL2]; ring
  have hs1 : Real.sqrt (1 - ((a + b * d) / L) ^ 2) = b * Real.sqrt (1 - d ^ 2) / L := by
    rw [h1_c1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hb.le hL.le)]; ring
  have hs2 : Real.sqrt (1 - ((a * d + b) / L) ^ 2) = a * Real.sqrt (1 - d ^ 2) / L := by
    rw [h1_c2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg ha.le hL.le)]; ring
  have hc1_b : -1 ≤ (a + b * d) / L ∧ (a + b * d) / L ≤ 1 := by
    have : ((a + b * d) / L) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (b / L), h1_c1]
    exact ⟨by nlinarith, by nlinarith⟩
  have hc2_b : -1 ≤ (a * d + b) / L ∧ (a * d + b) / L ≤ 1 := by
    have : ((a * d + b) / L) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a / L), h1_c2]
    exact ⟨by nlinarith, by nlinarith⟩
  set θ1 := Real.arccos ((a + b * d) / L)
  set θ2 := Real.arccos ((a * d + b) / L)
  set θ := Real.arccos d
  have hcos : Real.cos (θ1 + θ2) = Real.cos θ := by
    rw [Real.cos_add, Real.cos_arccos hc1_b.1 hc1_b.2, Real.cos_arccos hc2_b.1 hc2_b.2,
      Real.cos_arccos hd_gt.le hd_lt.le, Real.sin_arccos, Real.sin_arccos, hs1, hs2]
    have hsq : Real.sqrt (1 - d ^ 2) ^ 2 = 1 - d ^ 2 := Real.sq_sqrt h1d2.le
    have h1 : (a + b * d) / L * ((a * d + b) / L) -
        b * Real.sqrt (1 - d ^ 2) / L * (a * Real.sqrt (1 - d ^ 2) / L) =
        ((a + b * d) * (a * d + b) - a * b * Real.sqrt (1 - d ^ 2) ^ 2) / L ^ 2 := by ring
    rw [h1, hsq]
    have h2 : (a + b * d) * (a * d + b) - a * b * (1 - d ^ 2) =
        d * (a ^ 2 + 2 * a * b * d + b ^ 2) := by ring
    rw [h2, ← hL2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hL.ne')]
  have hsin_pos : 0 < Real.sin (θ1 + θ2) := by
    rw [Real.sin_add, Real.cos_arccos hc1_b.1 hc1_b.2, Real.cos_arccos hc2_b.1 hc2_b.2,
      Real.sin_arccos, Real.sin_arccos, hs1, hs2]
    have hnum : (b * Real.sqrt (1 - d ^ 2) / L) * ((a * d + b) / L) +
        ((a + b * d) / L) * (a * Real.sqrt (1 - d ^ 2) / L) =
        Real.sqrt (1 - d ^ 2) * (a ^ 2 + 2 * a * b * d + b ^ 2) / L ^ 2 := by ring
    rw [hnum, ← hL2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hL.ne')]
    exact Real.sqrt_pos.mpr h1d2
  have hsum_le : θ1 + θ2 ≤ Real.pi := by
    by_contra hgt; push_neg at hgt
    have h1 : Real.sin (θ1 + θ2) = -Real.sin (θ1 + θ2 - Real.pi) := by rw [Real.sin_sub_pi]; ring
    have h2 : 0 ≤ Real.sin (θ1 + θ2 - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.arccos_le_pi ((a + b * d) / L), Real.arccos_le_pi ((a * d + b) / L)])
    linarith
  exact Real.injOn_cos ⟨by linarith [Real.arccos_nonneg ((a + b * d) / L), Real.arccos_nonneg ((a * d + b) / L)], hsum_le⟩
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hcos

lemma arccos_pos_comb {u v : R3} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hnc : |dot3 u v| < norm3 u * norm3 v) :
    let w : R3 := fun k => p * u k + q * v k
    Real.arccos (dot3 u w / (norm3 u * norm3 w)) +
    Real.arccos (dot3 w v / (norm3 w * norm3 v)) =
    Real.arccos (dot3 u v / (norm3 u * norm3 v)) := by
  intro w
  set nu := norm3 u; set nv := norm3 v
  have hnu : 0 < nu := norm3_pos hu
  have hnv : 0 < nv := norm3_pos hv
  set d := dot3 u v / (nu * nv)
  have hd_abs : |d| < 1 := by
    rw [abs_div, abs_of_pos (mul_pos hnu hnv), div_lt_one (mul_pos hnu hnv)]
    exact hnc
  have hd_gt : -1 < d := (abs_lt.mp hd_abs).1
  have hd_lt : d < 1 := (abs_lt.mp hd_abs).2
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  set a := p * nu; set b := q * nv
  have ha : 0 < a := mul_pos hp hnu
  have hb : 0 < b := mul_pos hq hnv
  have hduv : dot3 u v = d * nu * nv := by dsimp only [d]; field_simp [hnu.ne', hnv.ne']
  have hu2 : dot3 u u = nu ^ 2 := (norm3_sq u).symm
  have hv2 : dot3 v v = nv ^ 2 := (norm3_sq v).symm
  have hw_dot : dot3 w w = a ^ 2 + 2 * a * b * d + b ^ 2 := by
    have h1 : dot3 w w = p ^ 2 * dot3 u u + 2 * p * q * dot3 u v + q ^ 2 * dot3 v v := by
      simp only [w, dot3_expand]; ring
    rw [h1, hu2, hv2, hduv]; dsimp only [a, b]; ring
  have hL2_pos : 0 < a ^ 2 + 2 * a * b * d + b ^ 2 := by
    have : a ^ 2 + 2 * a * b * d + b ^ 2 = (a + b * d) ^ 2 + b ^ 2 * (1 - d ^ 2) := by ring
    rw [this]; positivity
  set L := norm3 w
  have hL : 0 < L := Real.sqrt_pos.mpr (by rw [hw_dot]; exact hL2_pos)
  have hL2 : L ^ 2 = a ^ 2 + 2 * a * b * d + b ^ 2 := by rw [norm3_sq, hw_dot]
  have hduw : dot3 u w = nu * (a + b * d) := by
    have h1 : dot3 u w = p * dot3 u u + q * dot3 u v := by simp only [w, dot3_expand]; ring
    rw [h1, hu2, hduv]; dsimp only [a, b]; ring
  have hdwv : dot3 w v = nv * (a * d + b) := by
    have h1 : dot3 w v = p * dot3 u v + q * dot3 v v := by simp only [w, dot3_expand]; ring
    rw [h1, hv2, hduv]; dsimp only [a, b]; ring
  have hc1_eq : dot3 u w / (nu * L) = (a + b * d) / L := by rw [hduw]; field_simp [hnu.ne', hL.ne']
  have hc2_eq : dot3 w v / (L * nv) = (a * d + b) / L := by rw [hdwv]; field_simp [hnv.ne', hL.ne']
  rw [hc1_eq, hc2_eq]
  exact arccos_pos_comb_aux ha hb hL hd_gt hd_lt hL2

lemma tmul_supplementary (L θ1 θ2 : ℝ) (h : θ1 + θ2 = Real.pi) :
    TensorProduct.tmul ℤ L (QuotientAddGroup.mk θ1 : AngleModPi) +
    TensorProduct.tmul ℤ L (QuotientAddGroup.mk θ2 : AngleModPi) = 0 := by
  rw [← TensorProduct.tmul_add, ← QuotientAddGroup.mk_add, h]
  have hz : (QuotientAddGroup.mk Real.pi : AngleModPi) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples Real.pi)
  rw [hz, TensorProduct.tmul_zero]

lemma tetDehn_six (t : RTet) :
    tetDehn t =
      TensorProduct.tmul ℤ (norm3 (sub3 (t 1) (t 0))) (QuotientAddGroup.mk (dihedralAngle t 0 1)) +
      TensorProduct.tmul ℤ (norm3 (sub3 (t 2) (t 0))) (QuotientAddGroup.mk (dihedralAngle t 0 2)) +
      TensorProduct.tmul ℤ (norm3 (sub3 (t 3) (t 0))) (QuotientAddGroup.mk (dihedralAngle t 0 3)) +
      TensorProduct.tmul ℤ (norm3 (sub3 (t 2) (t 1))) (QuotientAddGroup.mk (dihedralAngle t 1 2)) +
      TensorProduct.tmul ℤ (norm3 (sub3 (t 3) (t 1))) (QuotientAddGroup.mk (dihedralAngle t 1 3)) +
      TensorProduct.tmul ℤ (norm3 (sub3 (t 3) (t 2))) (QuotientAddGroup.mk (dihedralAngle t 2 3)) := by
  unfold tetDehn
  simp only [Fin.sum_univ_four, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  abel

lemma CutEdge_dehn {P Q R S : R3} (hdet : tetDet ![P, Q, R, S] ≠ 0)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    let M : R3 := fun k => (1 - u) * Q k + u * R k
    tetDehn ![P, Q, R, S] = tetDehn ![P, Q, M, S] + tetDehn ![P, M, R, S] := by
  intro M
  set T0 : RTet := ![P, Q, R, S]
  set T1 : RTet := ![P, Q, M, S]
  set T2 : RTet := ![P, M, R, S]
  have h1u : 0 < 1 - u := by linarith
  have hvol0 : signedVol P Q R S ≠ 0 := by
    rw [← signedVol_tetDet T0] at hdet; exact hdet
  -- Signed volume helpers for all needed permutations
  have hvol_PQSR : signedVol P Q S R ≠ 0 := fun h => hvol0 (by rw [signedVol_swap_cd]; linarith)
  have hvol_PRQS : signedVol P R Q S ≠ 0 := fun h => hvol0 (by rw [signedVol_swap_bc]; linarith)
  have hvol_PRSQ : signedVol P R S Q ≠ 0 := fun h => hvol_PRQS (by rw [signedVol_swap_cd]; linarith)
  have hvol_PSQR : signedVol P S Q R ≠ 0 := fun h => hvol_PQSR (by rw [signedVol_swap_bc]; linarith)
  have hvol_PSRQ : signedVol P S R Q ≠ 0 := fun h => hvol_PSQR (by rw [signedVol_swap_cd]; linarith)
  have hvol_QRPS : signedVol Q R P S ≠ 0 := fun h => hvol0 (by
    have heq : signedVol Q R P S = signedVol P Q R S := by unfold signedVol; simp only [dot3_expand, cross3, sub3]; ring
    linarith)
  have hvol_QRSP : signedVol Q R S P ≠ 0 := fun h => hvol_QRPS (by rw [signedVol_swap_cd]; linarith)
  have hvol_QSPR : signedVol Q S P R ≠ 0 := fun h => hvol_QRPS (by
    have heq : signedVol Q S P R = -signedVol Q R P S := by unfold signedVol; simp only [dot3_expand, cross3, sub3]; ring
    linarith)
  have hvol_QSRP : signedVol Q S R P ≠ 0 := fun h => hvol_QSPR (by rw [signedVol_swap_cd]; linarith)
  have hvol_RSPQ : signedVol R S P Q ≠ 0 := fun h => hvol_QRSP (by
    have heq : signedVol R S P Q = -signedVol Q R S P := by unfold signedVol; simp only [dot3_expand, cross3, sub3]; ring
    linarith)
  have hvol_RSQP : signedVol R S Q P ≠ 0 := fun h => hvol_RSPQ (by rw [signedVol_swap_cd]; linarith)
  -- 1. Edge PQ: T0(0,1) = T1(0,1)
  have h_PQ : dihedralAngle T1 0 1 = dihedralAngle T0 0 1 := by
    unfold dihedralAngle; simp only [oth_01, T0, T1, vec4_0, vec4_1, vec4_2, vec4_3]
    have h1 := inwardNormal_lin_c (a := P) (b := Q) (c := R) (c' := M) (d := S) (s1 := 1 - u) (s2 := u) hu0
      (fun k => by simp only [M]; ring)
    have h2 := inwardNormal_lin_d_pos (a := P) (b := Q) (c := S) (d := R) (d' := M) (s1 := 1 - u) (s2 := 0) (s3 := u) hu0
      (fun k => by simp only [M]; ring)
    exact dihedral_eq_of_pos_scale hu0 zero_lt_one h1 (by rw [h2]; ext k; ring)
  -- 2. Edge PR: T0(0,2) = T2(0,2)
  have h_PR : dihedralAngle T2 0 2 = dihedralAngle T0 0 2 := by
    unfold dihedralAngle; simp only [oth_02, T0, T2, vec4_0, vec4_1, vec4_2, vec4_3]
    have h1 := inwardNormal_lin_c (a := P) (b := R) (c := Q) (c' := M) (d := S) (s1 := u) (s2 := 1 - u) h1u
      (fun k => by simp only [M]; ring)
    have h2 := inwardNormal_lin_d_pos (a := P) (b := R) (c := S) (d := Q) (d' := M) (s1 := u) (s2 := 0) (s3 := 1 - u) h1u
      (fun k => by simp only [M]; ring)
    exact dihedral_eq_of_pos_scale h1u zero_lt_one h1 (by rw [h2]; ext k; ring)
  -- 3. Edge QS: T0(1,3) = T1(1,3)
  have h_QS : dihedralAngle T1 1 3 = dihedralAngle T0 1 3 := by
    unfold dihedralAngle; simp only [oth_13, T0, T1, vec4_0, vec4_1, vec4_2, vec4_3]
    have h1 := inwardNormal_lin_d_pos (a := Q) (b := S) (c := P) (d := R) (d' := M) (s1 := 0) (s2 := 0) (s3 := u) hu0
      (fun k => by simp only [M]; ring)
    have h2 := inwardNormal_lin_c (a := Q) (b := S) (c := R) (c' := M) (d := P) (s1 := 0) (s2 := u) hu0
      (fun k => by simp only [M]; ring)
    exact dihedral_eq_of_pos_scale zero_lt_one hu0 (by rw [h1]; ext k; ring) h2
  -- 4. Edge RS: T0(2,3) = T2(2,3)
  have h_RS : dihedralAngle T2 2 3 = dihedralAngle T0 2 3 := by
    unfold dihedralAngle; simp only [oth_23, T0, T2, vec4_0, vec4_1, vec4_2, vec4_3]
    have h1 := inwardNormal_lin_d_pos (a := R) (b := S) (c := P) (d := Q) (d' := M) (s1 := 0) (s2 := 0) (s3 := 1 - u) h1u
      (fun k => by simp only [M]; ring)
    have h2 := inwardNormal_lin_c (a := R) (b := S) (c := Q) (c' := M) (d := P) (s1 := 0) (s2 := 1 - u) h1u
      (fun k => by simp only [M]; ring)
    exact dihedral_eq_of_pos_scale zero_lt_one h1u (by rw [h1]; ext k; ring) h2
  -- 5. Split edge QR: T1(1,2) + T2(1,2) = T0(1,2)
  have h_QR1 : dihedralAngle T1 1 2 = dihedralAngle T0 1 2 := by
    unfold dihedralAngle; simp only [oth_12, T0, T1, vec4_0, vec4_1, vec4_2, vec4_3]
    have h1 : inwardNormal Q M P S = fun k => u * inwardNormal Q R P S k := by
      have hcr : cross3 (sub3 M Q) (sub3 P Q) = fun k => u * cross3 (sub3 R Q) (sub3 P Q) k := by
        ext k; fin_cases k <;> (simp only [cross3, sub3, M]; ring)
      by_cases h : dot3 (cross3 (sub3 R Q) (sub3 P Q)) (sub3 S Q) < 0
      · have h' : u * dot3 (cross3 (sub3 R Q) (sub3 P Q)) (sub3 S Q) < 0 := mul_neg_of_pos_of_neg hu0 h
        ext k; simp only [inwardNormal, hcr, dot3_smul_left, h, h', ↓reduceIte]; ring
      · have h' : ¬(u * dot3 (cross3 (sub3 R Q) (sub3 P Q)) (sub3 S Q) < 0) :=
          not_lt.mpr (mul_nonneg hu0.le (le_of_not_gt h))
        ext k; simp only [inwardNormal, hcr, dot3_smul_left, h, h', ↓reduceIte]
    have h2 : inwardNormal Q M S P = fun k => u * inwardNormal Q R S P k := by
      have hcr : cross3 (sub3 M Q) (sub3 S Q) = fun k => u * cross3 (sub3 R Q) (sub3 S Q) k := by
        ext k; fin_cases k <;> (simp only [cross3, sub3, M]; ring)
      by_cases h : dot3 (cross3 (sub3 R Q) (sub3 S Q)) (sub3 P Q) < 0
      · have h' : u * dot3 (cross3 (sub3 R Q) (sub3 S Q)) (sub3 P Q) < 0 := mul_neg_of_pos_of_neg hu0 h
        ext k; simp only [inwardNormal, hcr, dot3_smul_left, h, h', ↓reduceIte]; ring
      · have h' : ¬(u * dot3 (cross3 (sub3 R Q) (sub3 S Q)) (sub3 P Q) < 0) :=
          not_lt.mpr (mul_nonneg hu0.le (le_of_not_gt h))
        ext k; simp only [inwardNormal, hcr, dot3_smul_left, h, h', ↓reduceIte]
    exact dihedral_eq_of_pos_scale hu0 hu0 h1 h2
  have h_QR2 : dihedralAngle T2 1 2 = dihedralAngle T0 1 2 := by
    unfold dihedralAngle; simp only [oth_12, T0, T2, vec4_0, vec4_1, vec4_2, vec4_3]
    have h1 : inwardNormal M R P S = fun k => (1 - u) * inwardNormal Q R P S k := by
      have hcr : cross3 (sub3 R M) (sub3 P M) = fun k => (1 - u) * cross3 (sub3 R Q) (sub3 P Q) k := by
        ext k; fin_cases k <;> (simp only [cross3, sub3, M]; ring)
      have hdot : dot3 (cross3 (sub3 R M) (sub3 P M)) (sub3 S M) =
          (1 - u) * dot3 (cross3 (sub3 R Q) (sub3 P Q)) (sub3 S Q) := by
        simp only [dot3_expand, cross3, sub3, M]; ring
      by_cases h : dot3 (cross3 (sub3 R Q) (sub3 P Q)) (sub3 S Q) < 0
      · have h' : (1 - u) * dot3 (cross3 (sub3 R Q) (sub3 P Q)) (sub3 S Q) < 0 := mul_neg_of_pos_of_neg h1u h
        ext k; simp only [inwardNormal]; rw [hdot, hcr]; simp only [h, h', ↓reduceIte]; ring
      · have h' : ¬((1 - u) * dot3 (cross3 (sub3 R Q) (sub3 P Q)) (sub3 S Q) < 0) :=
          not_lt.mpr (mul_nonneg h1u.le (le_of_not_gt h))
        ext k; simp only [inwardNormal]; rw [hdot, hcr]; simp only [h, h', ↓reduceIte]
    have h2 : inwardNormal M R S P = fun k => (1 - u) * inwardNormal Q R S P k := by
      have hcr : cross3 (sub3 R M) (sub3 S M) = fun k => (1 - u) * cross3 (sub3 R Q) (sub3 S Q) k := by
        ext k; fin_cases k <;> (simp only [cross3, sub3, M]; ring)
      have hdot : dot3 (cross3 (sub3 R M) (sub3 S M)) (sub3 P M) =
          (1 - u) * dot3 (cross3 (sub3 R Q) (sub3 S Q)) (sub3 P Q) := by
        simp only [dot3_expand, cross3, sub3, M]; ring
      by_cases h : dot3 (cross3 (sub3 R Q) (sub3 S Q)) (sub3 P Q) < 0
      · have h' : (1 - u) * dot3 (cross3 (sub3 R Q) (sub3 S Q)) (sub3 P Q) < 0 := mul_neg_of_pos_of_neg h1u h
        ext k; simp only [inwardNormal]; rw [hdot, hcr]; simp only [h, h', ↓reduceIte]; ring
      · have h' : ¬((1 - u) * dot3 (cross3 (sub3 R Q) (sub3 S Q)) (sub3 P Q) < 0) :=
          not_lt.mpr (mul_nonneg h1u.le (le_of_not_gt h))
        ext k; simp only [inwardNormal]; rw [hdot, hcr]; simp only [h, h', ↓reduceIte]
    exact dihedral_eq_of_pos_scale h1u h1u h1 h2
  have h_QR_len : norm3 (sub3 M Q) + norm3 (sub3 R M) = norm3 (sub3 R Q) := by
    have hMQ : sub3 M Q = fun k => u * sub3 R Q k := by ext k; simp only [sub3, M]; ring
    have hRM : sub3 R M = fun k => (1 - u) * sub3 R Q k := by ext k; simp only [sub3, M]; ring
    rw [hMQ, hRM, norm3_smul_pos hu0, norm3_smul_pos h1u]; ring
  -- 6. Interior edge PM: T1(0,2) + T2(0,1) = pi
  have h_PM : dihedralAngle T1 0 2 + dihedralAngle T2 0 1 = Real.pi := by
    unfold dihedralAngle; simp only [oth_02, oth_01, T1, T2, vec4_0, vec4_1, vec4_2, vec4_3]
    have hvol_PMQS : signedVol P M Q S ≠ 0 := by
      have heq : signedVol P M Q S = -u * signedVol P Q R S := by
        unfold signedVol; simp only [dot3_expand, cross3, sub3, M]; ring
      rw [heq]; exact mul_ne_zero (neg_ne_zero.mpr hu0.ne') hvol0
    have hvol_PMSQ : signedVol P M S Q ≠ 0 := fun h => hvol_PMQS (by rw [signedVol_swap_cd]; linarith)
    have hs_neg : -(1 - u) / u < 0 := div_neg_of_neg_of_pos (by linarith) hu0
    have hRlin : ∀ k, R k - P k = (1 / u) * (M k - P k) + (-(1 - u) / u) * (Q k - P k) := by
      intro k; simp only [M]; field_simp [hu0.ne']; ring
    have h1 := inwardNormal_lin_c_neg hs_neg hvol_PMQS hRlin
    have h2 := inwardNormal_lin_d_neg (s1 := 1 / u) (s2 := 0) (s3 := -(1 - u) / u) hs_neg hvol_PMSQ
      (fun k => by rw [hRlin]; ring)
    set u1 := inwardNormal P M Q S; set v1 := inwardNormal P M S Q
    have hc_pos : 0 < -(-(1 - u) / u) := by linarith
    have heq_ang : Real.arccos (-(dot3 (inwardNormal P M R S) (inwardNormal P M S R)) /
        (norm3 (inwardNormal P M R S) * norm3 (inwardNormal P M S R))) =
        Real.arccos (-(-(dot3 u1 v1) / (norm3 u1 * norm3 v1))) := by
      rw [h1, h2, dot3_smul_left, dot3_neg_right, norm3_smul_pos hc_pos, norm3_neg]
      congr 1
      by_cases hn : norm3 u1 * norm3 v1 = 0
      · have : -(-(1 - u) / u) * norm3 u1 * norm3 v1 = 0 := by
          have : -(-(1 - u) / u) * norm3 u1 * norm3 v1 = -(-(1 - u) / u) * (norm3 u1 * norm3 v1) := by ring
          rw [this, hn, mul_zero]
        rw [hn, this, div_zero, div_zero, neg_zero]
      · field_simp [hc_pos.ne']
    rw [heq_ang, Real.arccos_neg]; ring
  -- 7. Interior edge MS: T1(2,3) + T2(1,3) = pi
  have h_MS : dihedralAngle T1 2 3 + dihedralAngle T2 1 3 = Real.pi := by
    unfold dihedralAngle; simp only [oth_23, oth_13, T1, T2, vec4_0, vec4_1, vec4_2, vec4_3]
    have hvol_MSPQ : signedVol M S P Q ≠ 0 := by
      have heq : signedVol M S P Q = u * signedVol R S P Q := by
        unfold signedVol; simp only [dot3_expand, cross3, sub3, M]; ring
      rw [heq]; exact mul_ne_zero hu0.ne' hvol_RSPQ
    have hvol_MSQP : signedVol M S Q P ≠ 0 := fun h => hvol_MSPQ (by rw [signedVol_swap_cd]; linarith)
    have hs_neg : -(1 - u) / u < 0 := div_neg_of_neg_of_pos (by linarith) hu0
    have hRlin : ∀ k, R k - M k = 0 * (S k - M k) + (-(1 - u) / u) * (Q k - M k) := by
      intro k; simp only [M]; field_simp [hu0.ne']; ring
    have h1 := inwardNormal_lin_d_neg (s1 := 0) (s2 := 0) (s3 := -(1 - u) / u) hs_neg hvol_MSPQ
      (fun k => by rw [hRlin]; ring)
    have h2 := inwardNormal_lin_c_neg hs_neg hvol_MSQP hRlin
    set u1 := inwardNormal M S P Q; set v1 := inwardNormal M S Q P
    have hc_pos : 0 < -(-(1 - u) / u) := by linarith
    have heq_ang : Real.arccos (-(dot3 (inwardNormal M S P R) (inwardNormal M S R P)) /
        (norm3 (inwardNormal M S P R) * norm3 (inwardNormal M S R P))) =
        Real.arccos (-(-(dot3 u1 v1) / (norm3 u1 * norm3 v1))) := by
      rw [h1, h2, dot3_neg_left, dot3_smul_right, norm3_neg, norm3_smul_pos hc_pos]
      congr 1
      by_cases hn : norm3 u1 * norm3 v1 = 0
      · have : norm3 u1 * (-(-(1 - u) / u) * norm3 v1) = 0 := by
          have : norm3 u1 * (-(-(1 - u) / u) * norm3 v1) = -(-(1 - u) / u) * (norm3 u1 * norm3 v1) := by ring
          rw [this, hn, mul_zero]
        rw [hn, this, div_zero, div_zero, neg_zero]
      · field_simp [hc_pos.ne']
    rw [heq_ang, Real.arccos_neg]; ring
  -- 8. Hinge edge PS: T1(0,3) + T2(0,3) = T0(0,3)
  have h_PS : dihedralAngle T1 0 3 + dihedralAngle T2 0 3 = dihedralAngle T0 0 3 := by
    unfold dihedralAngle; simp only [oth_03, T0, T1, T2, vec4_0, vec4_1, vec4_2, vec4_3]
    have hu1_eq : inwardNormal P S Q M = inwardNormal P S Q R :=
      inwardNormal_lin_d_pos (s1 := 0) (s2 := 1 - u) (s3 := u) hu0 (fun k => by simp only [M]; ring)
    have hv2_eq : inwardNormal P S R M = inwardNormal P S R Q :=
      inwardNormal_lin_d_pos (s1 := 0) (s2 := u) (s3 := 1 - u) h1u (fun k => by simp only [M]; ring)
    have hvol_PSMR : signedVol P S M R ≠ 0 := by
      have heq : signedVol P S M R = (1 - u) * signedVol P S Q R := by
        unfold signedVol; simp only [dot3_expand, cross3, sub3, M]; ring
      rw [heq]; exact mul_ne_zero h1u.ne' hvol_PSQR
    have hv1_eq : inwardNormal P S M Q = fun k => -(inwardNormal P S M R k) := by
      have hs_neg : -u / (1 - u) < 0 := div_neg_of_neg_of_pos (by linarith) h1u
      exact inwardNormal_lin_d_neg (s1 := 0) (s2 := 1 / (1 - u)) (s3 := -u / (1 - u)) hs_neg hvol_PSMR
        (fun k => by simp only [M]; field_simp [h1u.ne']; ring)
    set u0 := inwardNormal P S Q R
    set v0 := inwardNormal P S R Q
    set m0 := inwardNormal P S M R
    -- Show -m0 = (1 - u) * (-u0) + u * v0
    have hm_lin : (fun k => -m0 k) = fun k => (1 - u) * (-u0 k) + u * v0 k := by
      set nQ := cross3 (sub3 S P) (sub3 Q P)
      set nR := cross3 (sub3 S P) (sub3 R P)
      set nM := cross3 (sub3 S P) (sub3 M P)
      have hnM : ∀ k, nM k = (1 - u) * nQ k + u * nR k := by
        intro k; fin_cases k <;> (simp only [nM, nQ, nR, cross3, sub3, M]; ring)
      have hdot_symm : dot3 nR (sub3 Q P) = -dot3 nQ (sub3 R P) := by
        simp only [nR, nQ, dot3_expand, cross3, sub3]; ring
      have hdot_M : dot3 nM (sub3 R P) = (1 - u) * dot3 nQ (sub3 R P) := by
        simp only [nM, nQ, dot3_expand, cross3, sub3, M]; ring
      have hnz : dot3 nQ (sub3 R P) ≠ 0 := hvol_PSQR
      have hu0_def : u0 = if dot3 nQ (sub3 R P) < 0 then fun k => -nQ k else nQ := rfl
      have hv0_def : v0 = if dot3 nR (sub3 Q P) < 0 then fun k => -nR k else nR := rfl
      have hm0_def : m0 = if dot3 nM (sub3 R P) < 0 then fun k => -nM k else nM := rfl
      rw [hu0_def, hv0_def, hm0_def, hdot_symm, hdot_M]
      rcases lt_or_gt_of_ne hnz with hneg | hpos
      · have h1 : (1 - u) * dot3 nQ (sub3 R P) < 0 := mul_neg_of_pos_of_neg h1u hneg
        have h2 : ¬(-dot3 nQ (sub3 R P) < 0) := by linarith
        simp only [hneg, h1, h2, ↓reduceIte]
        ext k; rw [hnM]; ring
      · have h1 : ¬((1 - u) * dot3 nQ (sub3 R P) < 0) := not_lt.mpr (mul_nonneg h1u.le hpos.le)
        have h2 : -dot3 nQ (sub3 R P) < 0 := by linarith
        have h3 : ¬(dot3 nQ (sub3 R P) < 0) := not_lt.mpr hpos.le
        simp only [h1, h2, h3, ↓reduceIte]
        ext k; rw [hnM]; ring
    set e1 : R3 := fun k => -u0 k
    have he1_ne : e1 ≠ 0 := by
      have := inwardNormal_ne_zero hvol_PSQR
      intro hz; apply this; ext k; have := congr_fun hz k; simp [e1] at this; exact this
    have hv0_ne : v0 ≠ 0 := inwardNormal_ne_zero hvol_PSRQ
    have hnc : |dot3 e1 v0| < norm3 e1 * norm3 v0 := by
      -- Lagrange identity: (norm3 e1 * norm3 v0)^2 - (dot3 e1 v0)^2 = dot3 (cross3 e1 v0) (cross3 e1 v0)
      have hlag : (norm3 e1 * norm3 v0) ^ 2 - (dot3 e1 v0) ^ 2 = dot3 (cross3 e1 v0) (cross3 e1 v0) := by
        rw [mul_pow, norm3_sq, norm3_sq]
        simp only [dot3_expand, cross3]; ring
      have hcr_ne : cross3 e1 v0 ≠ 0 := by
        have hcr_id : ∀ k, cross3 (cross3 (sub3 S P) (sub3 Q P)) (cross3 (sub3 S P) (sub3 R P)) k =
            signedVol P S Q R * (S k - P k) := by
          intro k
          have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
          rcases hk with rfl | rfl | rfl <;> (unfold signedVol; simp only [dot3_expand, cross3, sub3]; ring)
        have hSP_ne : sub3 S P ≠ 0 := by
          intro hz; apply hvol_PSQR; unfold signedVol; rw [hz]; simp [dot3_expand, cross3]
        have hcr_nQnR : cross3 (cross3 (sub3 S P) (sub3 Q P)) (cross3 (sub3 S P) (sub3 R P)) ≠ 0 := by
          intro hz; apply hSP_ne; ext k
          have hk := congr_fun hz k; rw [hcr_id] at hk
          exact (mul_eq_zero.mp hk).resolve_left hvol_PSQR
        intro hz
        apply hcr_nQnR
        dsimp only [e1, u0, v0, inwardNormal] at hz
        split_ifs at hz
        all_goals
          ext k; have hk := congr_fun hz k
          have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
          rcases hk3 with rfl | rfl | rfl <;> (simp only [cross3, Pi.zero_apply] at hk ⊢; linarith)
      have hpos_diff : 0 < (norm3 e1 * norm3 v0) ^ 2 - (dot3 e1 v0) ^ 2 := by
        rw [hlag]; exact dot3_self_pos hcr_ne
      have hprod_pos : 0 < norm3 e1 * norm3 v0 := mul_pos (norm3_pos he1_ne) (norm3_pos hv0_ne)
      rw [abs_lt]
      constructor <;> nlinarith
    have hadd := arccos_pos_comb h1u hu0 he1_ne hv0_ne hnc
    dsimp only at hadd
    rw [← hm_lin] at hadd
    rw [hu1_eq, hv1_eq, hv2_eq]
    have ht1 : -(dot3 u0 (fun k => -m0 k)) / (norm3 u0 * norm3 (fun k => -m0 k)) =
        dot3 e1 (fun k => -m0 k) / (norm3 e1 * norm3 (fun k => -m0 k)) := by
      simp only [e1, dot3_neg_left, norm3_neg]
    have ht2 : -(dot3 m0 v0) / (norm3 m0 * norm3 v0) =
        dot3 (fun k => -m0 k) v0 / (norm3 (fun k => -m0 k) * norm3 v0) := by
      simp only [dot3_neg_left, norm3_neg]
    have ht0 : -(dot3 u0 v0) / (norm3 u0 * norm3 v0) =
        dot3 e1 v0 / (norm3 e1 * norm3 v0) := by
      simp only [e1, dot3_neg_left, norm3_neg]
    rw [ht1, ht2, ht0]
    exact hadd
  -- Combine all 6 edges!
  rw [tetDehn_six T0, tetDehn_six T1, tetDehn_six T2]
  simp only [T0, T1, T2, vec4_0, vec4_1, vec4_2, vec4_3]
  have hQR_comb :
      TensorProduct.tmul ℤ (norm3 (sub3 M Q)) (QuotientAddGroup.mk (dihedralAngle T1 1 2) : AngleModPi) +
      TensorProduct.tmul ℤ (norm3 (sub3 R M)) (QuotientAddGroup.mk (dihedralAngle T2 1 2) : AngleModPi) =
      TensorProduct.tmul ℤ (norm3 (sub3 R Q)) (QuotientAddGroup.mk (dihedralAngle T0 1 2) : AngleModPi) := by
    rw [h_QR1, h_QR2, ← TensorProduct.add_tmul, h_QR_len]
  have hPS_comb :
      TensorProduct.tmul ℤ (norm3 (sub3 S P)) (QuotientAddGroup.mk (dihedralAngle T1 0 3) : AngleModPi) +
      TensorProduct.tmul ℤ (norm3 (sub3 S P)) (QuotientAddGroup.mk (dihedralAngle T2 0 3) : AngleModPi) =
      TensorProduct.tmul ℤ (norm3 (sub3 S P)) (QuotientAddGroup.mk (dihedralAngle T0 0 3) : AngleModPi) := by
    rw [← TensorProduct.tmul_add, ← QuotientAddGroup.mk_add, h_PS]
  have hPM_zero := tmul_supplementary (norm3 (sub3 M P)) (dihedralAngle T1 0 2) (dihedralAngle T2 0 1) h_PM
  have hMS_zero := tmul_supplementary (norm3 (sub3 S M)) (dihedralAngle T1 2 3) (dihedralAngle T2 1 3) h_MS
  rw [h_PQ, h_PR, h_QS, h_RS]
  calc
    _ = (TensorProduct.tmul ℤ (norm3 (sub3 Q P)) (QuotientAddGroup.mk (dihedralAngle T0 0 1)) +
         TensorProduct.tmul ℤ (norm3 (sub3 R P)) (QuotientAddGroup.mk (dihedralAngle T0 0 2)) +
         (TensorProduct.tmul ℤ (norm3 (sub3 S P)) (QuotientAddGroup.mk (dihedralAngle T1 0 3)) +
          TensorProduct.tmul ℤ (norm3 (sub3 S P)) (QuotientAddGroup.mk (dihedralAngle T2 0 3))) +
         (TensorProduct.tmul ℤ (norm3 (sub3 M Q)) (QuotientAddGroup.mk (dihedralAngle T1 1 2)) +
          TensorProduct.tmul ℤ (norm3 (sub3 R M)) (QuotientAddGroup.mk (dihedralAngle T2 1 2))) +
         TensorProduct.tmul ℤ (norm3 (sub3 S Q)) (QuotientAddGroup.mk (dihedralAngle T0 1 3)) +
         TensorProduct.tmul ℤ (norm3 (sub3 S R)) (QuotientAddGroup.mk (dihedralAngle T0 2 3))) +
        (TensorProduct.tmul ℤ (norm3 (sub3 M P)) (QuotientAddGroup.mk (dihedralAngle T1 0 2)) +
         TensorProduct.tmul ℤ (norm3 (sub3 M P)) (QuotientAddGroup.mk (dihedralAngle T2 0 1))) +
        (TensorProduct.tmul ℤ (norm3 (sub3 S M)) (QuotientAddGroup.mk (dihedralAngle T1 2 3)) +
         TensorProduct.tmul ℤ (norm3 (sub3 S M)) (QuotientAddGroup.mk (dihedralAngle T2 1 3))) := by
      rw [hQR_comb, hPS_comb, hPM_zero, hMS_zero, add_zero, add_zero]
    _ = _ := by abel

/-! ### Part 2: Signed Orthoscheme Decomposition -/

section Decomp

variable {X : Type} [AddCommGroup X] (cls : RTet → X)

def Decompable (t : RTet) : Prop :=
  ∃ ps : List (ℤ × AlgReal × AlgReal × AlgReal),
    (∀ p ∈ ps, 0 < (p.2.1 : ℝ) ∧ 0 < (p.2.2.1 : ℝ) ∧ 0 < (p.2.2.2 : ℝ)) ∧
    cls t = (ps.map fun p => p.1 • cls (ot p.2.1 p.2.2.1 p.2.2.2)).sum ∧
    tetDehn t = (ps.map fun p => p.1 • tetDehn (ot p.2.1 p.2.2.1 p.2.2.2)).sum

lemma decompable_ot (x y z : AlgReal) (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) (hz : 0 < (z : ℝ)) :
    Decompable cls (ot x y z) :=
  ⟨[(1, x, y, z)], by simp [hx, hy, hz], by simp, by simp⟩

lemma decompable_of_add {t0 t1 t2 : RTet}
    (hc : cls t0 = cls t1 + cls t2) (hd : tetDehn t0 = tetDehn t1 + tetDehn t2)
    (h1 : Decompable cls t1) (h2 : Decompable cls t2) : Decompable cls t0 := by
  rcases h1 with ⟨ps1, hp1, hc1, hd1⟩
  rcases h2 with ⟨ps2, hp2, hc2, hd2⟩
  refine ⟨ps1 ++ ps2, ?_, ?_, ?_⟩
  · intro p hp; rcases List.mem_append.mp hp with h | h; exact hp1 p h; exact hp2 p h
  · simp [List.map_append, List.sum_append, hc, hc1, hc2]
  · simp [List.map_append, List.sum_append, hd, hd1, hd2]

lemma decompable_of_sub {t0 t1 t2 : RTet}
    (hc : cls t0 = cls t1 - cls t2) (hd : tetDehn t0 = tetDehn t1 - tetDehn t2)
    (h1 : Decompable cls t1) (h2 : Decompable cls t2) : Decompable cls t0 := by
  rcases h1 with ⟨ps1, hp1, hc1, hd1⟩
  rcases h2 with ⟨ps2, hp2, hc2, hd2⟩
  have hneg_map : ∀ {Y : Type} [AddCommGroup Y] (f : AlgReal × AlgReal × AlgReal → Y)
      (l : List (ℤ × AlgReal × AlgReal × AlgReal)),
      ((l.map fun p => (-p.1, p.2)).map fun p => p.1 • f p.2).sum =
      -(l.map fun p => p.1 • f p.2).sum := by
    intro Y _ f l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, neg_zsmul]
      abel
  refine ⟨ps1 ++ ps2.map (fun p => (-p.1, p.2)), ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hp1 p h
    · rcases List.mem_map.mp h with ⟨q, hq, rfl⟩; exact hp2 q hq
  · rw [List.map_append, List.sum_append,
      hneg_map (fun p => cls (ot p.1 p.2.1 p.2.2)) ps2, ← hc1, ← hc2, hc, sub_eq_add_neg]
  · rw [List.map_append, List.sum_append,
      hneg_map (fun p => tetDehn (ot p.1 p.2.1 p.2.2)) ps2, ← hd1, ← hd2, hd, sub_eq_add_neg]

variable (hcls_iso : ∀ {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3}, IsAlgIso R b →
    ∀ {t : RTet}, (∀ i j, t i j ∈ AlgReal) → tetDet t ≠ 0 → cls (applyIsoTet R b t) = cls t)
variable (hcls_perm : ∀ {t : RTet} (σ : Equiv.Perm (Fin 4)),
    (∀ i j, t i j ∈ AlgReal) → tetDet t ≠ 0 → cls (t ∘ σ) = cls t)
variable (hcls_cut : ∀ {P Q R S : R3}, tetDet ![P, Q, R, S] ≠ 0 →
    (∀ i j, (![P, Q, R, S] : RTet) i j ∈ AlgReal) →
    ∀ {u : AlgReal}, 0 < (u : ℝ) → (u : ℝ) < 1 →
    cls ![P, Q, R, S] =
      cls ![P, Q, fun k => (1 - (u : ℝ)) * Q k + (u : ℝ) * R k, S] +
      cls ![P, fun k => (1 - (u : ℝ)) * Q k + (u : ℝ) * R k, R, S])

include hcls_iso in
lemma decompable_iso {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3} (hiso : IsAlgIso R b)
    {t : RTet} (halg : ∀ i j, t i j ∈ AlgReal) (hdet : tetDet t ≠ 0)
    (hd : Decompable cls t) : Decompable cls (applyIsoTet R b t) := by
  rcases hd with ⟨ps, hpos, hcls, hdehn⟩
  exact ⟨ps, hpos, by rw [hcls_iso hiso halg hdet, hcls], by rw [tetDehn_iso hiso.1 b hdet, hdehn]⟩

include hcls_perm in
lemma decompable_perm {t : RTet} (σ : Equiv.Perm (Fin 4))
    (halg : ∀ i j, t i j ∈ AlgReal) (hdet : tetDet t ≠ 0)
    (hd : Decompable cls t) : Decompable cls (t ∘ σ) := by
  rcases hd with ⟨ps, hpos, hcls, hdehn⟩
  exact ⟨ps, hpos, by rw [hcls_perm σ halg hdet, hcls], by rw [tetDehn_perm hdet σ, hdehn]⟩

include hcls_perm hcls_cut in
lemma decompable_collinear_cut {P Q R S : R3} (hdet : tetDet ![P, Q, R, S] ≠ 0)
    (halg : ∀ i j, (![P, Q, R, S] : RTet) i j ∈ AlgReal)
    (u : AlgReal) (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1) :
    let M : R3 := fun k => (1 - (u : ℝ)) * Q k + (u : ℝ) * R k
    Decompable cls ![P, Q, M, S] → Decompable cls ![P, M, R, S] →
    Decompable cls ![P, Q, R, S] := by
  intro M h1 h2
  have halg_Q : ∀ j, Q j ∈ AlgReal := fun j => halg 1 j
  have halg_R : ∀ j, R j ∈ AlgReal := fun j => halg 2 j
  have halg_M : ∀ j, M j ∈ AlgReal := fun j =>
    AlgReal.add_mem (AlgReal.mul_mem (AlgReal.sub_mem AlgReal.one_mem u.2) (halg_Q j))
      (AlgReal.mul_mem u.2 (halg_R j))
  have hdet_PMRS : tetDet ![P, M, R, S] = (1 - (u : ℝ)) * tetDet ![P, Q, R, S] := by
    rw [← signedVol_tetDet, ← signedVol_tetDet]
    unfold signedVol; simp only [dot3_expand, cross3, sub3, M, vec4_0, vec4_1, vec4_2, vec4_3]; ring
  have hdet_PQMS : tetDet ![P, Q, M, S] = (u : ℝ) * tetDet ![P, Q, R, S] := by
    rw [← signedVol_tetDet, ← signedVol_tetDet]
    unfold signedVol; simp only [dot3_expand, cross3, sub3, M, vec4_0, vec4_1, vec4_2, vec4_3]; ring
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · -- u < 0: Q = (1 - v) M + v R with v = (-u) / (1 - u) in (0, 1)
    let v : AlgReal := -u / (1 - u)
    have h1u : 0 < 1 - (u : ℝ) := by linarith
    have hv0 : 0 < (v : ℝ) := by
      change 0 < -(u : ℝ) / (1 - (u : ℝ)); exact div_pos (by linarith) h1u
    have hv1 : (v : ℝ) < 1 := by
      change -(u : ℝ) / (1 - (u : ℝ)) < 1; rw [div_lt_one h1u]; linarith
    have hQeq : (fun k => (1 - (v : ℝ)) * M k + (v : ℝ) * R k) = Q := by
      ext k; change (1 - -(u : ℝ) / (1 - (u : ℝ))) * ((1 - (u : ℝ)) * Q k + (u : ℝ) * R k) +
        (-(u : ℝ) / (1 - (u : ℝ))) * R k = Q k
      field_simp [h1u.ne']; ring
    have hdetM : tetDet ![P, M, R, S] ≠ 0 := by rw [hdet_PMRS]; exact mul_ne_zero h1u.ne' hdet
    have halgM : ∀ i j, (![P, M, R, S] : RTet) i j ∈ AlgReal := by
      intro i j; fin_cases i
      · exact halg 0 j
      · exact halg_M j
      · exact halg 2 j
      · exact halg 3 j
    have hc := hcls_cut hdetM halgM hv0 hv1
    have hd := CutEdge_dehn hdetM hv0 hv1
    rw [hQeq] at hc hd
    have hPMQS : Decompable cls ![P, M, Q, S] := by
      have hdet1 : tetDet ![P, Q, M, S] ≠ 0 := by rw [hdet_PQMS]; exact mul_ne_zero hu0 hdet
      have halg1 : ∀ i j, (![P, Q, M, S] : RTet) i j ∈ AlgReal := by
        intro i j; fin_cases i
        · exact halg 0 j
        · exact halg 1 j
        · exact halg_M j
        · exact halg 3 j
      have heq : (![P, M, Q, S] : RTet) = (![P, Q, M, S] : RTet) ∘ Equiv.swap (1 : Fin 4) 2 := by
        funext i; fin_cases i <;> rfl
      rw [heq]
      exact decompable_perm cls hcls_perm (Equiv.swap 1 2) halg1 hdet1 h1
    exact decompable_of_sub cls (by rw [hc]; abel) (by rw [hd]; abel) h2 hPMQS
  · rcases lt_or_gt_of_ne hu1 with hlt1 | hgt1
    · -- 0 < u < 1: direct cut!
      exact decompable_of_add cls (hcls_cut hdet halg hpos hlt1) (CutEdge_dehn hdet hpos hlt1) h1 h2
    · -- 1 < u: R = (1 - v) Q + v M with v = 1 / u in (0, 1)
      let v : AlgReal := 1 / u
      have hv0 : 0 < (v : ℝ) := by change 0 < 1 / (u : ℝ); positivity
      have hv1 : (v : ℝ) < 1 := by change 1 / (u : ℝ) < 1; rw [div_lt_one hpos]; exact hgt1
      have hReq : (fun k => (1 - (v : ℝ)) * Q k + (v : ℝ) * M k) = R := by
        ext k; change (1 - 1 / (u : ℝ)) * Q k + (1 / (u : ℝ)) * ((1 - (u : ℝ)) * Q k + (u : ℝ) * R k) = R k
        field_simp [hpos.ne']; ring
      have hdet1 : tetDet ![P, Q, M, S] ≠ 0 := by rw [hdet_PQMS]; exact mul_ne_zero hpos.ne' hdet
      have halg1 : ∀ i j, (![P, Q, M, S] : RTet) i j ∈ AlgReal := by
        intro i j; fin_cases i
        · exact halg 0 j
        · exact halg 1 j
        · exact halg_M j
        · exact halg 3 j
      have hc := hcls_cut hdet1 halg1 hv0 hv1
      have hd := CutEdge_dehn hdet1 hv0 hv1
      rw [hReq] at hc hd
      have hPRMS : Decompable cls ![P, R, M, S] := by
        have hdet2 : tetDet ![P, M, R, S] ≠ 0 := by rw [hdet_PMRS]; exact mul_ne_zero (by linarith) hdet
        have halg2 : ∀ i j, (![P, M, R, S] : RTet) i j ∈ AlgReal := by
          intro i j; fin_cases i
          · exact halg 0 j
          · exact halg_M j
          · exact halg 2 j
          · exact halg 3 j
        have heq : (![P, R, M, S] : RTet) = (![P, M, R, S] : RTet) ∘ Equiv.swap (1 : Fin 4) 2 := by
          funext i; fin_cases i <;> rfl
        rw [heq]
        exact decompable_perm cls hcls_perm (Equiv.swap 1 2) halg2 hdet2 h2
      exact decompable_of_sub cls (by rw [hc]; abel) (by rw [hd]; abel) h1 hPRMS

/-! ### Level 1: Right-Triangle Vertical Cone = Orthoscheme -/

include hcls_iso hcls_perm in
lemma decompable_level1 (p q h : AlgReal) (hp : (p : ℝ) ≠ 0) (hq : (q : ℝ) ≠ 0) (hh : 0 < (h : ℝ)) :
    Decompable cls ![![0, 0, 0], ![(p : ℝ), 0, 0], ![(p : ℝ), (q : ℝ), 0], ![0, 0, (h : ℝ)]] := by
  let sp : ℝ := if 0 < (p : ℝ) then 1 else -1
  let sq : ℝ := if 0 < (q : ℝ) then 1 else -1
  let ap : AlgReal := if 0 < (p : ℝ) then p else -p
  let aq : AlgReal := if 0 < (q : ℝ) then q else -q
  have hap : 0 < (ap : ℝ) := by
    dsimp only [ap]; split_ifs with h1; exact h1; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h1) hp)
  have haq : 0 < (aq : ℝ) := by
    dsimp only [aq]; split_ifs with h1; exact h1; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h1) hq)
  have hsp2 : sp * sp = 1 := by dsimp only [sp]; split_ifs <;> norm_num
  have hsq2 : sq * sq = 1 := by dsimp only [sq]; split_ifs <;> norm_num
  have hsp_ap : sp * (ap : ℝ) = (p : ℝ) := by dsimp only [sp, ap]; split_ifs <;> simp
  have hsq_aq : sq * (aq : ℝ) = (q : ℝ) := by dsimp only [sq, aq]; split_ifs <;> simp
  have hsp_mem : sp ∈ AlgReal := by dsimp only [sp]; split_ifs; exact AlgReal.one_mem; exact AlgReal.neg_mem AlgReal.one_mem
  have hsq_mem : sq ∈ AlgReal := by dsimp only [sq]; split_ifs; exact AlgReal.one_mem; exact AlgReal.neg_mem AlgReal.one_mem
  -- Map ot h ap aq via R = ![![0, sp, 0], ![0, 0, sq], ![-1, 0, 0]] and b = ![0, 0, h]
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![0, sp, 0], ![0, 0, sq], ![-1, 0, 0]]
  let b : R3 := ![0, 0, (h : ℝ)]
  have hiso : IsAlgIso R b := by
    refine ⟨isOrth_fin3 (by simp [R]) (by simp [R]) (by simp [R])
      (by simp [R, hsp2]) (by simp [R]) (by simp [R, hsq2]), ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;>
        simp [R, AlgReal.zero_mem, AlgReal.one_mem, AlgReal.neg_mem, hsp_mem, hsq_mem]
    · intro i; fin_cases i <;> simp [b, AlgReal.zero_mem, hh, h.2]
  have hot_alg : ∀ i j, ot (h : ℝ) (ap : ℝ) (aq : ℝ) i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [ot, AlgReal.zero_mem, h.2, ap.2, aq.2]
  have hot_det : tetDet (ot (h : ℝ) (ap : ℝ) (aq : ℝ)) ≠ 0 := by
    have heq : tetDet (ot (h : ℝ) (ap : ℝ) (aq : ℝ)) = (h : ℝ) * ap * aq := by
      unfold tetDet ot; rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    rw [heq]; positivity
  have h1 := decompable_iso cls hcls_iso hiso hot_alg hot_det (decompable_ot cls h ap aq hh hap haq)
  -- Permute vertices: applyIsoTet R b (ot h ap aq) = ![D, O, P, Q], want ![O, P, Q, D]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have himg_alg : ∀ i j, applyIsoTet R b (ot (h : ℝ) (ap : ℝ) (aq : ℝ)) i j ∈ AlgReal := by
    intro i j
    simp only [applyIsoTet, applyIso]
    exact AlgReal.add_mem (AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hiso.2.1 j k) (hot_alg i k)) (hiso.2.2 j)
  have himg_det : tetDet (applyIsoTet R b (ot (h : ℝ) (ap : ℝ) (aq : ℝ))) ≠ 0 := by
    have hM : (Matrix.of fun i j : Fin 3 => applyIsoTet R b (ot h ap aq) i.succ j -
        applyIsoTet R b (ot h ap aq) 0 j) =
        (Matrix.of fun i j : Fin 3 => ot h ap aq i.succ j - ot h ap aq 0 j) * R.transpose := by
      ext i j; simp only [applyIsoTet, applyIso, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    unfold tetDet at hot_det ⊢; rw [hM, Matrix.det_mul, Matrix.det_transpose]
    rcases det_orth_eq_one_or_neg_one hiso.1 with hd | hd <;> simp [hd, hot_det]
  have h2 := decompable_perm cls hcls_perm σ himg_alg himg_det h1
  have heq : applyIsoTet R b (ot (h : ℝ) (ap : ℝ) (aq : ℝ)) ∘ σ =
      ![![0, 0, 0], ![(p : ℝ), 0, 0], ![(p : ℝ), (q : ℝ), 0], ![0, 0, (h : ℝ)]] := by
    funext i j
    have hσ0 : σ 0 = 1 := by decide
    have hσ1 : σ 1 = 2 := by decide
    have hσ2 : σ 2 = 3 := by decide
    have hσ3 : σ 3 = 0 := by decide
    fin_cases i
    · change applyIsoTet R b (ot h ap aq) (σ 0) j = _; rw [hσ0]
      fin_cases j <;> simp [applyIsoTet, applyIso, R, b, ot, Fin.sum_univ_three]
    · change applyIsoTet R b (ot h ap aq) (σ 1) j = _; rw [hσ1]
      fin_cases j <;> simp [applyIsoTet, applyIso, R, b, ot, Fin.sum_univ_three, hsp_ap]
    · change applyIsoTet R b (ot h ap aq) (σ 2) j = _; rw [hσ2]
      fin_cases j <;> simp [applyIsoTet, applyIso, R, b, ot, Fin.sum_univ_three, hsp_ap, hsq_aq]
    · change applyIsoTet R b (ot h ap aq) (σ 3) j = _; rw [hσ3]
      fin_cases j <;> simp [applyIsoTet, applyIso, R, b, ot, Fin.sum_univ_three]
  rwa [heq] at h2

/-! ### Level 2: Vertical Cone over Arbitrary Base Triangle in z = 0 -/

include hcls_iso hcls_perm hcls_cut in
lemma decompable_level2 (hx hy ux uy vx vy h : AlgReal) (hh : 0 < (h : ℝ))
    (hdet : tetDet ![![(hx : ℝ), (hy : ℝ), 0], ![(ux : ℝ), (uy : ℝ), 0],
      ![(vx : ℝ), (vy : ℝ), 0], ![(hx : ℝ), (hy : ℝ), (h : ℝ)]] ≠ 0) :
    Decompable cls ![![(hx : ℝ), (hy : ℝ), 0], ![(ux : ℝ), (uy : ℝ), 0],
      ![(vx : ℝ), (vy : ℝ), 0], ![(hx : ℝ), (hy : ℝ), (h : ℝ)]] := by
  let dx : AlgReal := vx - ux
  let dy : AlgReal := vy - uy
  have hdet_val : tetDet ![![(hx : ℝ), (hy : ℝ), 0], ![(ux : ℝ), (uy : ℝ), 0],
      ![(vx : ℝ), (vy : ℝ), 0], ![(hx : ℝ), (hy : ℝ), (h : ℝ)]] =
      ((ux : ℝ) - hx) * ((vy : ℝ) - hy) * h - ((uy : ℝ) - hy) * ((vx : ℝ) - hx) * h := by
    unfold tetDet; rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
  have hd2_pos : 0 < (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 := by
    by_contra hle; push_neg at hle
    have hdx0 : (dx : ℝ) = 0 := by nlinarith
    have hdy0 : (dy : ℝ) = 0 := by nlinarith
    apply hdet; rw [hdet_val]
    have : (vx : ℝ) = ux := by change (vx : ℝ) - ux = 0 at hdx0; linarith
    have : (vy : ℝ) = uy := by change (vy : ℝ) - uy = 0 at hdy0; linarith
    rw [‹(vx : ℝ) = ux›, ‹(vy : ℝ) = uy›]; ring
  let len : AlgReal := algSqrt (dx ^ 2 + dy ^ 2) hd2_pos.le
  have hlen : 0 < (len : ℝ) := Real.sqrt_pos.mpr hd2_pos
  have hlen2 : (len : ℝ) ^ 2 = (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 := Real.sq_sqrt hd2_pos.le
  -- 2D orthonormal frame: e2 = (dx, dy) / len, e1 = (-dy, dx) / len
  let c1 : AlgReal := -dy / len
  let s1 : AlgReal := dx / len
  have hcs : (c1 : ℝ) ^ 2 + (s1 : ℝ) ^ 2 = 1 := by
    change (-(dy : ℝ) / len) ^ 2 + ((dx : ℝ) / len) ^ 2 = 1
    field_simp [hlen.ne']; linarith [hlen2]
  -- Coordinates in (e1, e2, e3) centered at (hx, hy, 0)
  let p : AlgReal := (ux - hx) * c1 + (uy - hy) * s1
  let y1 : AlgReal := (ux - hx) * (-s1) + (uy - hy) * c1
  let y2 : AlgReal := (vx - hx) * (-s1) + (vy - hy) * c1
  -- Wait: e2 = (dx/len, dy/len) = (s1, -c1)!
  -- Let's check: R = ![![c1, s1, 0], ![s1, -c1, 0], ![0, 0, 1]]!
  -- Column 0 = (c1, s1, 0) = (-dy, dx, 0)/len; Column 1 = (s1, -c1, 0) = (dx, dy, 0)/len!
  -- Check: (vx - ux) * c1 + (vy - uy) * s1 = dx * (-dy/len) + dy * (dx/len) = 0!
  -- So p_V = (vx - hx)*c1 + (vy - hy)*s1 = p!
  let y1' : AlgReal := (ux - hx) * s1 + (uy - hy) * (-c1)
  let y2' : AlgReal := (vx - hx) * s1 + (vy - hy) * (-c1)
  have hp_ne : (p : ℝ) ≠ 0 := by
    intro hp0
    apply hdet; rw [hdet_val]
    have h1 : ((ux : ℝ) - hx) * (-(dy : ℝ) / len) + ((uy : ℝ) - hy) * ((dx : ℝ) / len) = 0 := hp0
    have h2 : -((ux : ℝ) - hx) * ((vy : ℝ) - uy) + ((uy : ℝ) - hy) * ((vx : ℝ) - ux) = 0 := by
      have := mul_eq_zero_of_left h1 (len : ℝ)
      field_simp [hlen.ne'] at this
      change -(((ux : ℝ) - hx) * ((vy : ℝ) - uy)) + ((uy : ℝ) - hy) * ((vx : ℝ) - ux) = 0 at this
      linarith
    have h3 : ((ux : ℝ) - hx) * ((vy : ℝ) - hy) - ((uy : ℝ) - hy) * ((vx : ℝ) - hx) =
        ((ux : ℝ) - hx) * ((vy : ℝ) - uy) - ((uy : ℝ) - hy) * ((vx : ℝ) - ux) := by ring
    nlinarith
  have hy_diff : (y2' : ℝ) - y1' = len := by
    change ((vx : ℝ) - hx) * ((dx : ℝ) / len) + ((vy : ℝ) - hy) * -(-(dy : ℝ) / len) -
      (((ux : ℝ) - hx) * ((dx : ℝ) / len) + ((uy : ℝ) - hy) * -(-(dy : ℝ) / len)) = len
    have h1 : ((vx : ℝ) - hx) * (dx : ℝ) + ((vy : ℝ) - hy) * (dy : ℝ) -
        (((ux : ℝ) - hx) * (dx : ℝ) + ((uy : ℝ) - hy) * (dy : ℝ)) = (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 := by
      change ((vx : ℝ) - hx) * ((vx : ℝ) - ux) + ((vy : ℝ) - hy) * ((vy : ℝ) - uy) -
        (((ux : ℝ) - hx) * ((vx : ℝ) - ux) + ((uy : ℝ) - hy) * ((vy : ℝ) - uy)) =
        ((vx : ℝ) - ux) ^ 2 + ((vy : ℝ) - uy) ^ 2; ring
    field_simp [hlen.ne']; linarith [hlen2, h1]
  have hy_ne : (y2' : ℝ) ≠ y1' := by linarith
  -- First prove Decompable for canonical ![0, ![p, y1', 0], ![p, y2', 0], ![0, 0, h]]
  have hcan : Decompable cls ![![0, 0, 0], ![(p : ℝ), (y1' : ℝ), 0],
      ![(p : ℝ), (y2' : ℝ), 0], ![0, 0, (h : ℝ)]] := by
    by_cases hy1 : (y1' : ℝ) = 0
    · rw [hy1]
      have hy2 : (y2' : ℝ) ≠ 0 := by linarith
      exact decompable_level1 cls hcls_iso hcls_perm p y2' h hp_ne hy2 hh
    · by_cases hy2 : (y2' : ℝ) = 0
      · rw [hy2]
        have h1 := decompable_level1 cls hcls_iso hcls_perm p y1' h hp_ne hy1 hh
        have hdet1 : tetDet ![![0, 0, 0], ![(p : ℝ), 0, 0], ![(p : ℝ), (y1' : ℝ), 0], ![0, 0, (h : ℝ)]] ≠ 0 := by
          have heq : tetDet ![![0, 0, 0], ![(p : ℝ), 0, 0], ![(p : ℝ), (y1' : ℝ), 0], ![0, 0, (h : ℝ)]] =
              (p : ℝ) * y1' * h := by
            unfold tetDet; rw [Matrix.det_fin_three]
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
          rw [heq]; exact mul_ne_zero (mul_ne_zero hp_ne hy1) hh.ne'
        have halg1 : ∀ i j, (![![0, 0, 0], ![(p : ℝ), 0, 0], ![(p : ℝ), (y1' : ℝ), 0], ![0, 0, (h : ℝ)]] : RTet) i j ∈ AlgReal := by
          intro i j; fin_cases i <;> fin_cases j <;> simp [AlgReal.zero_mem, p.2, y1'.2, h.2]
        have h2 := decompable_perm cls hcls_perm (Equiv.swap 1 2) halg1 hdet1 h1
        have heq : (![![0, 0, 0], ![(p : ℝ), 0, 0], ![(p : ℝ), (y1' : ℝ), 0], ![0, 0, (h : ℝ)]] : RTet) ∘
            Equiv.swap 1 2 = ![![0, 0, 0], ![(p : ℝ), (y1' : ℝ), 0], ![(p : ℝ), 0, 0], ![0, 0, (h : ℝ)]] := by
          funext i; fin_cases i <;> rfl
        rwa [heq] at h2
      · -- Both y1' and y2' are nonzero: cut at M = ![p, 0, 0] with u = -y1' / (y2' - y1')
        let u : AlgReal := -y1' / (y2' - y1')
        have hu0 : (u : ℝ) ≠ 0 := by
          change -(y1' : ℝ) / ((y2' : ℝ) - y1') ≠ 0
          exact div_ne_zero (neg_ne_zero.mpr hy1) (sub_ne_zero.mpr hy_ne)
        have hu1 : (u : ℝ) ≠ 1 := by
          intro h1
          have h2 : -(y1' : ℝ) / ((y2' : ℝ) - y1') = 1 := h1
          rw [div_eq_one_iff_eq (sub_ne_zero.mpr hy_ne)] at h2
          exact hy2 (by linarith)
        have hdetc : tetDet ![![0, 0, 0], ![(p : ℝ), (y1' : ℝ), 0],
            ![(p : ℝ), (y2' : ℝ), 0], ![0, 0, (h : ℝ)]] ≠ 0 := by
          have heq : tetDet ![![0, 0, 0], ![(p : ℝ), (y1' : ℝ), 0],
              ![(p : ℝ), (y2' : ℝ), 0], ![0, 0, (h : ℝ)]] = (p : ℝ) * ((y2' : ℝ) - y1') * h := by
            unfold tetDet; rw [Matrix.det_fin_three]
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
          rw [heq]; exact mul_ne_zero (mul_ne_zero hp_ne (sub_ne_zero.mpr hy_ne)) hh.ne'
        have halgc : ∀ i j, (![![0, 0, 0], ![(p : ℝ), (y1' : ℝ), 0],
            ![(p : ℝ), (y2' : ℝ), 0], ![0, 0, (h : ℝ)]] : RTet) i j ∈ AlgReal := by
          intro i j; fin_cases i <;> fin_cases j <;> simp [AlgReal.zero_mem, p.2, y1'.2, y2'.2, h.2]
        have hMeq : (fun k => (1 - (u : ℝ)) * (![(p : ℝ), (y1' : ℝ), 0] : R3) k +
            (u : ℝ) * (![(p : ℝ), (y2' : ℝ), 0] : R3) k) = ![(p : ℝ), 0, 0] := by
          ext k; fin_cases k
          · simp; ring
          · change (1 - -(y1' : ℝ) / ((y2' : ℝ) - y1')) * y1' + (-(y1' : ℝ) / ((y2' : ℝ) - y1')) * y2' = 0
            field_simp [sub_ne_zero.mpr hy_ne]; ring
          · simp
        apply decompable_collinear_cut cls hcls_perm hcls_cut hdetc halgc u hu0 hu1
        · rw [hMeq]
          have h1 := decompable_level1 cls hcls_iso hcls_perm p y1' h hp_ne hy1 hh
          have hdet1 : tetDet ![![0, 0, 0], ![(p : ℝ), 0, 0], ![(p : ℝ), (y1' : ℝ), 0], ![0, 0, (h : ℝ)]] ≠ 0 := by
            have heq : tetDet ![![0, 0, 0], ![(p : ℝ), 0, 0], ![(p : ℝ), (y1' : ℝ), 0], ![0, 0, (h : ℝ)]] =
                (p : ℝ) * y1' * h := by
              unfold tetDet; rw [Matrix.det_fin_three]
              simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
            rw [heq]; exact mul_ne_zero (mul_ne_zero hp_ne hy1) hh.ne'
          have halg1 : ∀ i j, (![![0, 0, 0], ![(p : ℝ), 0, 0], ![(p : ℝ), (y1' : ℝ), 0], ![0, 0, (h : ℝ)]] : RTet) i j ∈ AlgReal := by
            intro i j; fin_cases i <;> fin_cases j <;> simp [AlgReal.zero_mem, p.2, y1'.2, h.2]
          have h2 := decompable_perm cls hcls_perm (Equiv.swap 1 2) halg1 hdet1 h1
          have heq : (![![0, 0, 0], ![(p : ℝ), 0, 0], ![(p : ℝ), (y1' : ℝ), 0], ![0, 0, (h : ℝ)]] : RTet) ∘
              Equiv.swap 1 2 = ![![0, 0, 0], ![(p : ℝ), (y1' : ℝ), 0], ![(p : ℝ), 0, 0], ![0, 0, (h : ℝ)]] := by
            funext i; fin_cases i <;> rfl
          rwa [heq] at h2
        · rw [hMeq]
          exact decompable_level1 cls hcls_iso hcls_perm p y2' h hp_ne hy2 hh
  -- Push forward canonical tetrahedron by R = ![![c1, s1, 0], ![s1, -c1, 0], ![0, 0, 1]], b = ![hx, hy, 0]
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![(c1 : ℝ), (s1 : ℝ), 0], ![(s1 : ℝ), -(c1 : ℝ), 0], ![0, 0, 1]]
  let b : R3 := ![(hx : ℝ), (hy : ℝ), 0]
  have hiso : IsAlgIso R b := by
    refine ⟨isOrth_fin3 (by simp [R]; linarith [hcs]) (by simp [R]; ring) (by simp [R])
      (by simp [R]; linarith [hcs]) (by simp [R]) (by simp [R]), ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;>
        simp [R, AlgReal.zero_mem, AlgReal.one_mem, AlgReal.neg_mem, c1.2, s1.2]
    · intro i; fin_cases i <;> simp [b, AlgReal.zero_mem, hx.2, hy.2]
  have hcan_alg : ∀ i j, (![![0, 0, 0], ![(p : ℝ), (y1' : ℝ), 0],
      ![(p : ℝ), (y2' : ℝ), 0], ![0, 0, (h : ℝ)]] : RTet) i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [AlgReal.zero_mem, p.2, y1'.2, y2'.2, h.2]
  have hcan_det : tetDet ![![0, 0, 0], ![(p : ℝ), (y1' : ℝ), 0],
      ![(p : ℝ), (y2' : ℝ), 0], ![0, 0, (h : ℝ)]] ≠ 0 := by
    have heq : tetDet ![![0, 0, 0], ![(p : ℝ), (y1' : ℝ), 0],
        ![(p : ℝ), (y2' : ℝ), 0], ![0, 0, (h : ℝ)]] = (p : ℝ) * ((y2' : ℝ) - y1') * h := by
      unfold tetDet; rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    rw [heq]; exact mul_ne_zero (mul_ne_zero hp_ne (sub_ne_zero.mpr hy_ne)) hh.ne'
  have hpush := decompable_iso cls hcls_iso hiso hcan_alg hcan_det hcan
  have hp_V : (p : ℝ) = ((vx : ℝ) - hx) * c1 + ((vy : ℝ) - hy) * s1 := by
    change ((ux : ℝ) - hx) * (-(dy : ℝ) / len) + ((uy : ℝ) - hy) * ((dx : ℝ) / len) =
      ((vx : ℝ) - hx) * (-(dy : ℝ) / len) + ((vy : ℝ) - hy) * ((dx : ℝ) / len)
    have : ((vx : ℝ) - ux) * (-(dy : ℝ) / len) + ((vy : ℝ) - uy) * ((dx : ℝ) / len) = 0 := by
      change (dx : ℝ) * (-(dy : ℝ) / len) + (dy : ℝ) * ((dx : ℝ) / len) = 0; ring
    linarith
  have heq : applyIsoTet R b ![![0, 0, 0], ![(p : ℝ), (y1' : ℝ), 0],
      ![(p : ℝ), (y2' : ℝ), 0], ![0, 0, (h : ℝ)]] =
      ![![(hx : ℝ), (hy : ℝ), 0], ![(ux : ℝ), (uy : ℝ), 0],
        ![(vx : ℝ), (vy : ℝ), 0], ![(hx : ℝ), (hy : ℝ), (h : ℝ)]] := by
    apply fin4_ext <;> apply fin3_ext <;>
      simp only [applyIsoTet, applyIso, R, b, Fin.sum_univ_three, vec4_0, vec4_1, vec4_2, vec4_3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.isValue]
    all_goals try ring
    · -- i=1, j=0
      have h1 : (p : ℝ) * c1 + (y1' : ℝ) * s1 = (ux : ℝ) - hx := by
        change (((ux : ℝ) - hx) * c1 + ((uy : ℝ) - hy) * s1) * c1 +
          (((ux : ℝ) - hx) * s1 + ((uy : ℝ) - hy) * -c1) * s1 = (ux : ℝ) - hx
        have : (((ux : ℝ) - hx) * c1 + ((uy : ℝ) - hy) * s1) * c1 +
            (((ux : ℝ) - hx) * s1 + ((uy : ℝ) - hy) * -c1) * s1 =
            ((ux : ℝ) - hx) * ((c1 : ℝ) ^ 2 + (s1 : ℝ) ^ 2) := by ring
        rw [this, hcs, mul_one]
      linarith
    · -- i=1, j=1
      have h1 : (p : ℝ) * s1 + (y1' : ℝ) * -c1 = (uy : ℝ) - hy := by
        change (((ux : ℝ) - hx) * c1 + ((uy : ℝ) - hy) * s1) * s1 +
          (((ux : ℝ) - hx) * s1 + ((uy : ℝ) - hy) * -c1) * -c1 = (uy : ℝ) - hy
        have : (((ux : ℝ) - hx) * c1 + ((uy : ℝ) - hy) * s1) * s1 +
            (((ux : ℝ) - hx) * s1 + ((uy : ℝ) - hy) * -c1) * -c1 =
            ((uy : ℝ) - hy) * ((c1 : ℝ) ^ 2 + (s1 : ℝ) ^ 2) := by ring
        rw [this, hcs, mul_one]
      linarith
    · -- i=2, j=0
      have h1 : (p : ℝ) * c1 + (y2' : ℝ) * s1 = (vx : ℝ) - hx := by
        rw [hp_V]
        change (((vx : ℝ) - hx) * c1 + ((vy : ℝ) - hy) * s1) * c1 +
          (((vx : ℝ) - hx) * s1 + ((vy : ℝ) - hy) * -c1) * s1 = (vx : ℝ) - hx
        have : (((vx : ℝ) - hx) * c1 + ((vy : ℝ) - hy) * s1) * c1 +
            (((vx : ℝ) - hx) * s1 + ((vy : ℝ) - hy) * -c1) * s1 =
            ((vx : ℝ) - hx) * ((c1 : ℝ) ^ 2 + (s1 : ℝ) ^ 2) := by ring
        rw [this, hcs, mul_one]
      linarith
    · -- i=2, j=1
      have h1 : (p : ℝ) * s1 + (y2' : ℝ) * -c1 = (vy : ℝ) - hy := by
        rw [hp_V]
        change (((vx : ℝ) - hx) * c1 + ((vy : ℝ) - hy) * s1) * s1 +
          (((vx : ℝ) - hx) * s1 + ((vy : ℝ) - hy) * -c1) * -c1 = (vy : ℝ) - hy
        have : (((vx : ℝ) - hx) * c1 + ((vy : ℝ) - hy) * s1) * s1 +
            (((vx : ℝ) - hx) * s1 + ((vy : ℝ) - hy) * -c1) * -c1 =
            ((vy : ℝ) - hy) * ((c1 : ℝ) ^ 2 + (s1 : ℝ) ^ 2) := by ring
        rw [this, hcs, mul_one]
      linarith
  rwa [heq] at hpush

/-! ### Level 3: General Triangle in z = 0 with Arbitrary Apex (x, y, z) -/

include hcls_iso hcls_perm hcls_cut in
/-- Helper: if foot H = (x, y, 0) lies on line AB (H = (1 - t) A + t B), then ![A, B, C, D] is decompable. -/
lemma decompable_foot_on_edge (ax ay bx by_ cx cy x y z t : AlgReal) (hz : 0 < (z : ℝ))
    (hx : (x : ℝ) = (1 - (t : ℝ)) * ax + (t : ℝ) * bx)
    (hy : (y : ℝ) = (1 - (t : ℝ)) * ay + (t : ℝ) * by_)
    (hdet : tetDet ![![(ax : ℝ), (ay : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), 0],
      ![(cx : ℝ), (cy : ℝ), 0], ![(x : ℝ), (y : ℝ), (z : ℝ)]] ≠ 0) :
    Decompable cls ![![(ax : ℝ), (ay : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), 0],
      ![(cx : ℝ), (cy : ℝ), 0], ![(x : ℝ), (y : ℝ), (z : ℝ)]] := by
  by_cases ht0 : (t : ℝ) = 0
  · have hxa : (x : ℝ) = ax := by rw [hx, ht0]; ring
    have hya : (y : ℝ) = ay := by rw [hy, ht0]; ring
    rw [hxa, hya] at hdet ⊢
    exact decompable_level2 cls hcls_iso hcls_perm hcls_cut ax ay bx by_ cx cy z hz hdet
  · by_cases ht1 : (t : ℝ) = 1
    · have hxb : (x : ℝ) = bx := by rw [hx, ht1]; ring
      have hyb : (y : ℝ) = by_ := by rw [hy, ht1]; ring
      rw [hxb, hyb] at hdet ⊢
      have hdet' : tetDet ![![(bx : ℝ), (by_ : ℝ), 0], ![(ax : ℝ), (ay : ℝ), 0],
          ![(cx : ℝ), (cy : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), (z : ℝ)]] ≠ 0 := by
        have h := abs_tetDet_perm ![![(ax : ℝ), (ay : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), 0],
          ![(cx : ℝ), (cy : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), (z : ℝ)]] (Equiv.swap 0 1)
        have heq : (![![(ax : ℝ), (ay : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), 0],
            ![(cx : ℝ), (cy : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), (z : ℝ)]] : RTet) ∘ Equiv.swap 0 1 =
            ![![(bx : ℝ), (by_ : ℝ), 0], ![(ax : ℝ), (ay : ℝ), 0],
              ![(cx : ℝ), (cy : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), (z : ℝ)]] := by
          funext i; fin_cases i <;> rfl
        rw [heq] at h; intro hz0; rw [hz0, abs_zero] at h; exact hdet (abs_eq_zero.mp h.symm)
      have h1 := decompable_level2 cls hcls_iso hcls_perm hcls_cut bx by_ ax ay cx cy z hz hdet'
      have halg' : ∀ i j, (![![(bx : ℝ), (by_ : ℝ), 0], ![(ax : ℝ), (ay : ℝ), 0],
          ![(cx : ℝ), (cy : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), (z : ℝ)]] : RTet) i j ∈ AlgReal := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [AlgReal.zero_mem, ax.2, ay.2, bx.2, by_.2, cx.2, cy.2, z.2]
      have h2 := decompable_perm cls hcls_perm (Equiv.swap 0 1) halg' hdet' h1
      have heq : (![![(bx : ℝ), (by_ : ℝ), 0], ![(ax : ℝ), (ay : ℝ), 0],
          ![(cx : ℝ), (cy : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), (z : ℝ)]] : RTet) ∘ Equiv.swap 0 1 =
          ![![(ax : ℝ), (ay : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), 0],
            ![(cx : ℝ), (cy : ℝ), 0], ![(bx : ℝ), (by_ : ℝ), (z : ℝ)]] := by
        funext i; fin_cases i <;> rfl
      rwa [heq] at h2
    · -- Permute so A, B are in slots 1, 2 (C in slot 0), cut AB at H!
      let A : R3 := ![(ax : ℝ), (ay : ℝ), 0]
      let B : R3 := ![(bx : ℝ), (by_ : ℝ), 0]
      let C : R3 := ![(cx : ℝ), (cy : ℝ), 0]
      let D : R3 := ![(x : ℝ), (y : ℝ), (z : ℝ)]
      let H : R3 := ![(x : ℝ), (y : ℝ), 0]
      have hMeq : (fun k => (1 - (t : ℝ)) * A k + (t : ℝ) * B k) = H := by
        ext k; fin_cases k <;> simp [A, B, H, hx, hy]
      have hdetC : tetDet ![C, A, B, D] ≠ 0 := by
        have h := abs_tetDet_perm ![A, B, C, D] (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 2)
        have heq : (![A, B, C, D] : RTet) ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 2) = ![C, A, B, D] := by
          apply fin4_ext <;> simp [Equiv.swap_apply_def]
        rw [heq] at h; intro hz0; rw [hz0, abs_zero] at h; exact hdet (abs_eq_zero.mp h.symm)
      have halgC : ∀ i j, (![C, A, B, D] : RTet) i j ∈ AlgReal := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, D, AlgReal.zero_mem, ax.2, ay.2, bx.2, by_.2, cx.2, cy.2, x.2, y.2, z.2]
      have hCAB : Decompable cls ![C, A, B, D] := by
        apply decompable_collinear_cut cls hcls_perm hcls_cut hdetC halgC t ht0 ht1
        · rw [hMeq]
          have hdet1 : tetDet ![H, A, C, D] ≠ 0 := by
            have heq : tetDet ![H, A, C, D] = -(t : ℝ) * tetDet ![C, A, B, D] := by
              rw [← signedVol_tetDet, ← signedVol_tetDet]
              unfold signedVol; simp only [dot3_expand, cross3, sub3, A, B, C, D, H, hx, hy,
                vec4_0, vec4_1, vec4_2, vec4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
            rw [heq]; exact mul_ne_zero (neg_ne_zero.mpr ht0) hdetC
          have h1 := decompable_level2 cls hcls_iso hcls_perm hcls_cut x y ax ay cx cy z hz hdet1
          have halg1 : ∀ i j, (![H, A, C, D] : RTet) i j ∈ AlgReal := by
            intro i j; fin_cases i <;> fin_cases j <;> simp [A, C, D, H, AlgReal.zero_mem, ax.2, ay.2, cx.2, cy.2, x.2, y.2, z.2]
          have h2 := decompable_perm cls hcls_perm (Equiv.swap 0 2) halg1 hdet1 h1
          have heq : (![H, A, C, D] : RTet) ∘ Equiv.swap 0 2 = ![C, A, H, D] := by
            apply fin4_ext <;> simp [Equiv.swap_apply_def]
          rwa [heq] at h2
        · rw [hMeq]
          have hdet2 : tetDet ![H, B, C, D] ≠ 0 := by
            have heq : tetDet ![H, B, C, D] = (1 - (t : ℝ)) * tetDet ![C, A, B, D] := by
              rw [← signedVol_tetDet, ← signedVol_tetDet]
              unfold signedVol; simp only [dot3_expand, cross3, sub3, A, B, C, D, H, hx, hy,
                vec4_0, vec4_1, vec4_2, vec4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
            rw [heq]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht1)) hdetC
          have h1 := decompable_level2 cls hcls_iso hcls_perm hcls_cut x y bx by_ cx cy z hz hdet2
          have halg2 : ∀ i j, (![H, B, C, D] : RTet) i j ∈ AlgReal := by
            intro i j; fin_cases i <;> fin_cases j <;> simp [B, C, D, H, AlgReal.zero_mem, bx.2, by_.2, cx.2, cy.2, x.2, y.2, z.2]
          have h2 := decompable_perm cls hcls_perm (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 2) halg2 hdet2 h1
          have heq : (![H, B, C, D] : RTet) ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 2) = ![C, H, B, D] := by
            apply fin4_ext <;> simp [Equiv.swap_apply_def]
          rwa [heq] at h2
      have hres := decompable_perm cls hcls_perm (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 2) halgC hdetC hCAB
      have heq : (![C, A, B, D] : RTet) ∘ (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 2) = ![A, B, C, D] := by
        apply fin4_ext <;> simp [Equiv.swap_apply_def]
      rwa [heq] at hres

include hcls_iso hcls_perm hcls_cut in
/-- Level 3: canonical base triangle `![0,0,0], ![a,0,0], ![b,c,0]` with apex `![x,y,z]`. -/
lemma decompable_level3 (a b c x y z : AlgReal)
    (ha : 0 < (a : ℝ)) (hc : 0 < (c : ℝ)) (hz : 0 < (z : ℝ)) :
    Decompable cls ![![0, 0, 0], ![(a : ℝ), 0, 0], ![(b : ℝ), (c : ℝ), 0], ![(x : ℝ), (y : ℝ), (z : ℝ)]] := by
  let A : R3 := ![0, 0, 0]
  let B : R3 := ![(a : ℝ), 0, 0]
  let C : R3 := ![(b : ℝ), (c : ℝ), 0]
  let D : R3 := ![(x : ℝ), (y : ℝ), (z : ℝ)]
  have hdet : tetDet ![A, B, C, D] ≠ 0 := by
    have heq : tetDet ![A, B, C, D] = (a : ℝ) * c * z := by
      unfold tetDet; rw [Matrix.det_fin_three]
      simp only [A, B, C, D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    rw [heq]; positivity
  have halg : ∀ i j, (![A, B, C, D] : RTet) i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, D, AlgReal.zero_mem, a.2, b.2, c.2, x.2, y.2, z.2]
  -- Barycentric coords of H = (x, y, 0) in Δ(A, B, C):
  -- γ = y / c, β = (x - b * γ) / a, α = 1 - β - γ
  let γ : AlgReal := y / c
  let β : AlgReal := (x - b * γ) / a
  -- Case 1: β + γ ≠ 0 -> intersect line AH with line BC at W = (β/(β+γ)) B + (γ/(β+γ)) C
  by_cases hbg : (β : ℝ) + γ ≠ 0
  · by_cases hγ0 : (γ : ℝ) = 0
    · -- H lies on line AB: y = 0, x = β * a
      have hy0 : (y : ℝ) = 0 := by
        change (y : ℝ) / c = 0 at hγ0; exact (div_eq_zero_iff.mp hγ0).resolve_right hc.ne'
      have hx0 : (x : ℝ) = (1 - (β : ℝ)) * 0 + (β : ℝ) * a := by
        change (x : ℝ) = (1 - ((x : ℝ) - b * ((y : ℝ) / c)) / a) * 0 +
          (((x : ℝ) - b * ((y : ℝ) / c)) / a) * a
        rw [hy0]; field_simp [ha.ne']; ring
      exact decompable_foot_on_edge cls hcls_iso hcls_perm hcls_cut 0 0 a 0 b c x y z β hz
        (by simpa using hx0) (by simp [hy0]) hdet
    · by_cases hβ0 : (β : ℝ) = 0
      · -- H lies on line AC: x = γ * b, y = γ * c
        have hx0 : (x : ℝ) = (1 - (γ : ℝ)) * 0 + (γ : ℝ) * b := by
          change ((x : ℝ) - b * γ) / a = 0 at hβ0
          have := (div_eq_zero_iff.mp hβ0).resolve_right ha.ne'
          linarith
        have hy0 : (y : ℝ) = (1 - (γ : ℝ)) * 0 + (γ : ℝ) * c := by
          change (y : ℝ) = (1 - (y : ℝ) / c) * 0 + ((y : ℝ) / c) * c
          field_simp [hc.ne']; ring
        have hdet' : tetDet ![A, C, B, D] ≠ 0 := by
          have h := abs_tetDet_perm ![A, B, C, D] (Equiv.swap 1 2)
          have heq : (![A, B, C, D] : RTet) ∘ Equiv.swap 1 2 = ![A, C, B, D] := by
            funext i; fin_cases i <;> rfl
          rw [heq] at h; intro hz0; rw [hz0, abs_zero] at h; exact hdet (abs_eq_zero.mp h.symm)
        have halg' : ∀ i j, (![A, C, B, D] : RTet) i j ∈ AlgReal := by
          intro i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, D, AlgReal.zero_mem, a.2, b.2, c.2, x.2, y.2, z.2]
        have h1 := decompable_foot_on_edge cls hcls_iso hcls_perm hcls_cut 0 0 b c a 0 x y z γ hz
          (by simpa using hx0) (by simpa using hy0) hdet'
        have h2 := decompable_perm cls hcls_perm (Equiv.swap 1 2) halg' hdet' h1
        have heq : (![A, C, B, D] : RTet) ∘ Equiv.swap 1 2 = ![A, B, C, D] := by
          funext i; fin_cases i <;> rfl
        rwa [heq] at h2
      · -- General cut of BC at W = (1 - u) B + u C where u = γ / (β + γ)
        let u : AlgReal := γ / (β + γ)
        have hu0 : (u : ℝ) ≠ 0 := div_ne_zero hγ0 hbg
        have hu1 : (u : ℝ) ≠ 1 := by
          intro h1
          have h2 : (γ : ℝ) / ((β : ℝ) + γ) = 1 := h1
          rw [div_eq_one_iff_eq hbg] at h2
          exact hβ0 (by linarith)
        let wx : AlgReal := (1 - u) * a + u * b
        let wy : AlgReal := u * c
        have hWeq : (fun k => (1 - (u : ℝ)) * B k + (u : ℝ) * C k) = ![(wx : ℝ), (wy : ℝ), 0] := by
          ext k; fin_cases k <;> simp [B, C, wx, wy]
        -- Note H = (β + γ) * W = (1 - (β + γ)) * A + (β + γ) * W!
        let s : AlgReal := β + γ
        have hxW : (x : ℝ) = (1 - (s : ℝ)) * 0 + (s : ℝ) * wx := by
          have h1 : (x : ℝ) = (β : ℝ) * a + (γ : ℝ) * b := by
            change (x : ℝ) = (((x : ℝ) - b * γ) / a) * a + (γ : ℝ) * b
            field_simp [ha.ne']; ring
          change (x : ℝ) = (1 - ((β : ℝ) + γ)) * 0 + ((β : ℝ) + γ) *
            ((1 - (γ : ℝ) / ((β : ℝ) + γ)) * a + ((γ : ℝ) / ((β : ℝ) + γ)) * b)
          field_simp [hbg]; linarith
        have hyW : (y : ℝ) = (1 - (s : ℝ)) * 0 + (s : ℝ) * wy := by
          have h1 : (y : ℝ) = (γ : ℝ) * c := by
            change (y : ℝ) = ((y : ℝ) / c) * c; field_simp [hc.ne']
          change (y : ℝ) = (1 - ((β : ℝ) + γ)) * 0 + ((β : ℝ) + γ) * (((γ : ℝ) / ((β : ℝ) + γ)) * c)
          field_simp [hbg]; linarith
        apply decompable_collinear_cut cls hcls_perm hcls_cut hdet halg u hu0 hu1
        · rw [hWeq]
          -- ![A, B, W, D] -> swap 1 2 -> ![A, W, B, D], foot H on AW!
          have hdet1 : tetDet ![A, ![(wx : ℝ), (wy : ℝ), 0], B, D] ≠ 0 := by
            have heq : tetDet ![A, ![(wx : ℝ), (wy : ℝ), 0], B, D] = -(u : ℝ) * tetDet ![A, B, C, D] := by
              rw [← signedVol_tetDet, ← signedVol_tetDet]
              unfold signedVol; simp only [dot3_expand, cross3, sub3, A, B, C, D, wx, wy,
                vec4_0, vec4_1, vec4_2, vec4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
            rw [heq]; exact mul_ne_zero (neg_ne_zero.mpr hu0) hdet
          have halg1 : ∀ i j, (![A, ![(wx : ℝ), (wy : ℝ), 0], B, D] : RTet) i j ∈ AlgReal := by
            intro i j; fin_cases i <;> fin_cases j <;>
              simp [A, B, D, AlgReal.zero_mem, a.2, wx.2, wy.2, x.2, y.2, z.2]
          have h1 := decompable_foot_on_edge cls hcls_iso hcls_perm hcls_cut 0 0 wx wy a 0 x y z s hz
            (by simpa using hxW) (by simpa using hyW) hdet1
          have h2 := decompable_perm cls hcls_perm (Equiv.swap 1 2) halg1 hdet1 h1
          have heq : (![A, ![(wx : ℝ), (wy : ℝ), 0], B, D] : RTet) ∘ Equiv.swap 1 2 =
              ![A, B, ![(wx : ℝ), (wy : ℝ), 0], D] := by
            funext i; fin_cases i <;> rfl
          rwa [heq] at h2
        · rw [hWeq]
          -- ![A, W, C, D]: foot H already on AW!
          have hdet2 : tetDet ![A, ![(wx : ℝ), (wy : ℝ), 0], C, D] ≠ 0 := by
            have heq : tetDet ![A, ![(wx : ℝ), (wy : ℝ), 0], C, D] = (1 - (u : ℝ)) * tetDet ![A, B, C, D] := by
              rw [← signedVol_tetDet, ← signedVol_tetDet]
              unfold signedVol; simp only [dot3_expand, cross3, sub3, A, B, C, D, wx, wy,
                vec4_0, vec4_1, vec4_2, vec4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
            rw [heq]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu1)) hdet
          exact decompable_foot_on_edge cls hcls_iso hcls_perm hcls_cut 0 0 wx wy b c x y z s hz
            (by simpa using hxW) (by simpa using hyW) hdet2
  · -- Case 2: β + γ = 0! Then α = 1 - β - γ = 1, so α + γ = 1 + γ.
    -- If γ = 0, then β = 0 too, so H = A = (0, 0, 0) -> already Level 2!
    push_neg at hbg
    by_cases hγ0 : (γ : ℝ) = 0
    · have hβ0 : (β : ℝ) = 0 := by linarith
      have hy0 : y = 0 := Subtype.ext (by
        change (y : ℝ) / c = 0 at hγ0; exact (div_eq_zero_iff.mp hγ0).resolve_right hc.ne')
      have hx0 : x = 0 := Subtype.ext (by
        change ((x : ℝ) - b * γ) / a = 0 at hβ0
        have := (div_eq_zero_iff.mp hβ0).resolve_right ha.ne'
        change (x : ℝ) = 0
        rw [hγ0] at this; linarith)
      subst hx0; subst hy0
      exact decompable_level2 cls hcls_iso hcls_perm hcls_cut 0 0 a 0 b c z hz hdet
    · -- γ ≠ 0 and β = -γ! So H = A + γ (C - B), meaning H lies on line through B and C? No,
      -- BH intersects AC at W = (1 / (1 + γ)) A + (γ / (1 + γ)) C! Wait: what if 1 + γ = 0 (γ = -1)?
      -- Then α + β = 1 - (-1) = 2 ≠ 0, so CH intersects AB at W = (1/2) A + (1/2) B!
      -- Even simpler: pick u = 1/2 to cut BC at midpoint M = (B + C)/2, or cut AB at midpoint?
      -- Wait: if β + γ = 0 and γ ≠ 0, then B, C are distinct, and look at midpoint M = (1/2) B + (1/2) C:
      -- No, just intersect BH with AC when 1 + γ ≠ 0, and intersect CH with AB when 1 + γ = 0!
      by_cases h1g : (1 : ℝ) + γ ≠ 0
      · -- Intersect BH with AC: W = (1 - u) A + u C with u = γ / (1 + γ).
        -- Note H = (-γ) B + (1 + γ) W!
        let u : AlgReal := γ / (1 + γ)
        have hu0 : (u : ℝ) ≠ 0 := div_ne_zero hγ0 h1g
        have hu1 : (u : ℝ) ≠ 1 := by
          intro h1; have h2 : (γ : ℝ) / (1 + γ) = 1 := h1
          rw [div_eq_one_iff_eq h1g] at h2; linarith
        let wx : AlgReal := u * b
        let wy : AlgReal := u * c
        have hWeq : (fun k => (1 - (u : ℝ)) * A k + (u : ℝ) * C k) = ![(wx : ℝ), (wy : ℝ), 0] := by
          ext k; fin_cases k <;> simp [A, C, wx, wy]
        let s : AlgReal := 1 + γ
        have hxW : (x : ℝ) = (1 - (s : ℝ)) * a + (s : ℝ) * wx := by
          have h1 : (x : ℝ) = (β : ℝ) * a + (γ : ℝ) * b := by
            change (x : ℝ) = (((x : ℝ) - b * γ) / a) * a + (γ : ℝ) * b
            field_simp [ha.ne']; ring
          have hbg' : (β : ℝ) = -(γ : ℝ) := by linarith
          change (x : ℝ) = (1 - (1 + (γ : ℝ))) * a + (1 + (γ : ℝ)) * (((γ : ℝ) / (1 + (γ : ℝ))) * b)
          rw [hbg'] at h1
          field_simp [h1g]; linarith
        have hyW : (y : ℝ) = (1 - (s : ℝ)) * 0 + (s : ℝ) * wy := by
          have h1 : (y : ℝ) = (γ : ℝ) * c := by
            change (y : ℝ) = ((y : ℝ) / c) * c; field_simp [hc.ne']
          change (y : ℝ) = (1 - (1 + (γ : ℝ))) * 0 + (1 + (γ : ℝ)) * (((γ : ℝ) / (1 + (γ : ℝ))) * c)
          field_simp [h1g]; linarith
        -- Permute ![A, B, C, D] to ![B, A, C, D] (swap 0 1), cut AC at W
        have hdetB : tetDet ![B, A, C, D] ≠ 0 := by
          have h := abs_tetDet_perm ![A, B, C, D] (Equiv.swap 0 1)
          have heq : (![A, B, C, D] : RTet) ∘ Equiv.swap 0 1 = ![B, A, C, D] := by
            funext i; fin_cases i <;> rfl
          rw [heq] at h; intro hz0; rw [hz0, abs_zero] at h; exact hdet (abs_eq_zero.mp h.symm)
        have halgB : ∀ i j, (![B, A, C, D] : RTet) i j ∈ AlgReal := by
          intro i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, D, AlgReal.zero_mem, a.2, b.2, c.2, x.2, y.2, z.2]
        have hBAC : Decompable cls ![B, A, C, D] := by
          apply decompable_collinear_cut cls hcls_perm hcls_cut hdetB halgB u hu0 hu1
          · rw [hWeq]
            have hdet1 : tetDet ![B, ![(wx : ℝ), (wy : ℝ), 0], A, D] ≠ 0 := by
              have heq : tetDet ![B, ![(wx : ℝ), (wy : ℝ), 0], A, D] = -(u : ℝ) * tetDet ![B, A, C, D] := by
                rw [← signedVol_tetDet, ← signedVol_tetDet]
                unfold signedVol; simp only [dot3_expand, cross3, sub3, A, B, C, D, wx, wy,
                  vec4_0, vec4_1, vec4_2, vec4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
              rw [heq]; exact mul_ne_zero (neg_ne_zero.mpr hu0) hdetB
            have halg1 : ∀ i j, (![B, ![(wx : ℝ), (wy : ℝ), 0], A, D] : RTet) i j ∈ AlgReal := by
              intro i j; fin_cases i <;> fin_cases j <;>
                simp [A, B, D, AlgReal.zero_mem, a.2, wx.2, wy.2, x.2, y.2, z.2]
            have h1 := decompable_foot_on_edge cls hcls_iso hcls_perm hcls_cut a 0 wx wy 0 0 x y z s hz
              (by simpa using hxW) (by simpa using hyW) hdet1
            have h2 := decompable_perm cls hcls_perm (Equiv.swap 1 2) halg1 hdet1 h1
            have heq : (![B, ![(wx : ℝ), (wy : ℝ), 0], A, D] : RTet) ∘ Equiv.swap 1 2 =
                ![B, A, ![(wx : ℝ), (wy : ℝ), 0], D] := by funext i; fin_cases i <;> rfl
            rwa [heq] at h2
          · rw [hWeq]
            have hdet2 : tetDet ![B, ![(wx : ℝ), (wy : ℝ), 0], C, D] ≠ 0 := by
              have heq : tetDet ![B, ![(wx : ℝ), (wy : ℝ), 0], C, D] = (1 - (u : ℝ)) * tetDet ![B, A, C, D] := by
                rw [← signedVol_tetDet, ← signedVol_tetDet]
                unfold signedVol; simp only [dot3_expand, cross3, sub3, A, B, C, D, wx, wy,
                  vec4_0, vec4_1, vec4_2, vec4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
              rw [heq]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu1)) hdetB
            exact decompable_foot_on_edge cls hcls_iso hcls_perm hcls_cut a 0 wx wy b c x y z s hz
              (by simpa using hxW) (by simpa using hyW) hdet2
        have hres := decompable_perm cls hcls_perm (Equiv.swap 0 1) halgB hdetB hBAC
        have heq : (![B, A, C, D] : RTet) ∘ Equiv.swap 0 1 = ![A, B, C, D] := by funext i; fin_cases i <;> rfl
        rwa [heq] at hres
      · -- 1 + γ = 0, so γ = -1, β = 1! Intersect CH with AB at midpoint W = (1/2) A + (1/2) B!
        -- Then H = (-1) C + 2 W!
        push_neg at h1g
        have hγm1 : (γ : ℝ) = -1 := by linarith
        have hβ1 : (β : ℝ) = 1 := by linarith
        let u : AlgReal := (1 : AlgReal) / 2
        have hu0 : (u : ℝ) ≠ 0 := by change (1 : ℝ) / 2 ≠ 0; norm_num
        have hu1 : (u : ℝ) ≠ 1 := by change (1 : ℝ) / 2 ≠ 1; norm_num
        let wx : AlgReal := a / 2
        have hWeq : (fun k => (1 - (u : ℝ)) * A k + (u : ℝ) * B k) = ![(wx : ℝ), 0, 0] := by
          ext k; fin_cases k
          · change (1 - (1 : ℝ) / 2) * 0 + ((1 : ℝ) / 2) * a = a / 2; ring
          · simp [A, B]
          · simp [A, B]
        let s : AlgReal := 2
        have hxW : (x : ℝ) = (1 - (s : ℝ)) * b + (s : ℝ) * wx := by
          have h1 : (x : ℝ) = (β : ℝ) * a + (γ : ℝ) * b := by
            change (x : ℝ) = (((x : ℝ) - b * γ) / a) * a + (γ : ℝ) * b
            field_simp [ha.ne']; ring
          change (x : ℝ) = (1 - (2 : ℝ)) * b + (2 : ℝ) * ((a : ℝ) / 2)
          rw [hβ1, hγm1] at h1; linarith
        have hyW : (y : ℝ) = (1 - (s : ℝ)) * c + (s : ℝ) * 0 := by
          have h1 : (y : ℝ) = (γ : ℝ) * c := by
            change (y : ℝ) = ((y : ℝ) / c) * c; field_simp [hc.ne']
          change (y : ℝ) = (1 - (2 : ℝ)) * c + (2 : ℝ) * 0
          rw [hγm1] at h1; linarith
        -- Permute ![A, B, C, D] to ![C, A, B, D], cut AB at W
        have hdetC : tetDet ![C, A, B, D] ≠ 0 := by
          have h := abs_tetDet_perm ![A, B, C, D] (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 2)
          have heq : (![A, B, C, D] : RTet) ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 2) = ![C, A, B, D] := by
            apply fin4_ext <;> simp [Equiv.swap_apply_def]
          rw [heq] at h; intro hz0; rw [hz0, abs_zero] at h; exact hdet (abs_eq_zero.mp h.symm)
        have halgC : ∀ i j, (![C, A, B, D] : RTet) i j ∈ AlgReal := by
          intro i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, D, AlgReal.zero_mem, a.2, b.2, c.2, x.2, y.2, z.2]
        have hCAB : Decompable cls ![C, A, B, D] := by
          apply decompable_collinear_cut cls hcls_perm hcls_cut hdetC halgC u hu0 hu1
          · rw [hWeq]
            have hdet1 : tetDet ![C, ![(wx : ℝ), 0, 0], A, D] ≠ 0 := by
              have heq : tetDet ![C, ![(wx : ℝ), 0, 0], A, D] = -(u : ℝ) * tetDet ![C, A, B, D] := by
                rw [← signedVol_tetDet, ← signedVol_tetDet]
                unfold signedVol; simp only [dot3_expand, cross3, sub3, A, B, C, D, wx, u,
                  vec4_0, vec4_1, vec4_2, vec4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
              rw [heq]; exact mul_ne_zero (neg_ne_zero.mpr hu0) hdetC
            have halg1 : ∀ i j, (![C, ![(wx : ℝ), 0, 0], A, D] : RTet) i j ∈ AlgReal := by
              intro i j; fin_cases i <;> fin_cases j <;>
                simp [A, C, D, AlgReal.zero_mem, b.2, c.2, wx.2, x.2, y.2, z.2]
            have h1 := decompable_foot_on_edge cls hcls_iso hcls_perm hcls_cut b c wx 0 0 0 x y z s hz
              (by simpa using hxW) (by simpa using hyW) hdet1
            have h2 := decompable_perm cls hcls_perm (Equiv.swap 1 2) halg1 hdet1 h1
            have heq : (![C, ![(wx : ℝ), 0, 0], A, D] : RTet) ∘ Equiv.swap 1 2 =
                ![C, A, ![(wx : ℝ), 0, 0], D] := by apply fin4_ext <;> simp [Equiv.swap_apply_def]
            rwa [heq] at h2
          · rw [hWeq]
            have hdet2 : tetDet ![C, ![(wx : ℝ), 0, 0], B, D] ≠ 0 := by
              have heq : tetDet ![C, ![(wx : ℝ), 0, 0], B, D] = (1 - (u : ℝ)) * tetDet ![C, A, B, D] := by
                rw [← signedVol_tetDet, ← signedVol_tetDet]
                unfold signedVol; simp only [dot3_expand, cross3, sub3, A, B, C, D, wx, u,
                  vec4_0, vec4_1, vec4_2, vec4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
              rw [heq]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu1)) hdetC
            exact decompable_foot_on_edge cls hcls_iso hcls_perm hcls_cut b c wx 0 a 0 x y z s hz
              (by simpa using hxW) (by simpa using hyW) hdet2
        have hres := decompable_perm cls hcls_perm (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 2) halgC hdetC hCAB
        have heq : (![C, A, B, D] : RTet) ∘ (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 2) = ![A, B, C, D] := by
          apply fin4_ext <;> simp [Equiv.swap_apply_def]
        rwa [heq] at hres

/-! ### Main Theorem: Gram-Schmidt K-Isometry + Level 3 -/

include hcls_iso hcls_perm hcls_cut in
lemma decomp_general (t : RTet) (halg : ∀ i j, t i j ∈ AlgReal) (hdet : tetDet t ≠ 0) :
    Decompable cls t := by
  let v1 : R3 := sub3 (t 1) (t 0)
  let v2 : R3 := sub3 (t 2) (t 0)
  let v3 : R3 := sub3 (t 3) (t 0)
  have hv1_alg : ∀ k, v1 k ∈ AlgReal := fun k => AlgReal.sub_mem (halg 1 k) (halg 0 k)
  have hv2_alg : ∀ k, v2 k ∈ AlgReal := fun k => AlgReal.sub_mem (halg 2 k) (halg 0 k)
  have hv3_alg : ∀ k, v3 k ∈ AlgReal := fun k => AlgReal.sub_mem (halg 3 k) (halg 0 k)
  have hv1_ne : v1 ≠ 0 := by
    intro hz; apply hdet; rw [← signedVol_tetDet]
    unfold signedVol; change dot3 (cross3 v1 v2) v3 = 0; rw [hz]; simp [cross3, dot3_expand]
  have hd1_pos : 0 < dot3 v1 v1 := dot3_self_pos hv1_ne
  have hd1_alg : dot3 v1 v1 ∈ AlgReal := AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hv1_alg k) (hv1_alg k)
  let a : AlgReal := algSqrt ⟨dot3 v1 v1, hd1_alg⟩ hd1_pos.le
  have ha : 0 < (a : ℝ) := Real.sqrt_pos.mpr hd1_pos
  have ha2 : (a : ℝ) ^ 2 = dot3 v1 v1 := Real.sq_sqrt hd1_pos.le
  let e1 : R3 := fun k => v1 k / a
  have he1_alg : ∀ k, e1 k ∈ AlgReal := fun k => AlgReal.div_mem (hv1_alg k) a.2
  have he1_unit : dot3 e1 e1 = 1 := by
    have h1 : dot3 e1 e1 = dot3 v1 v1 / (a : ℝ) ^ 2 := by simp only [e1, dot3_expand]; ring
    rw [h1, ← ha2, div_self (pow_ne_zero 2 ha.ne')]
  have hb_alg : dot3 v2 e1 ∈ AlgReal := AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hv2_alg k) (he1_alg k)
  let b : AlgReal := ⟨dot3 v2 e1, hb_alg⟩
  let w2 : R3 := fun k => v2 k - (b : ℝ) * e1 k
  have hw2_alg : ∀ k, w2 k ∈ AlgReal := fun k => AlgReal.sub_mem (hv2_alg k) (AlgReal.mul_mem b.2 (he1_alg k))
  have hw2_orth : dot3 w2 e1 = 0 := by
    have h1 : dot3 w2 e1 = dot3 v2 e1 - (b : ℝ) * dot3 e1 e1 := by simp only [w2, dot3_expand]; ring
    rw [h1, he1_unit, mul_one]; change dot3 v2 e1 - dot3 v2 e1 = 0; ring
  have hw2_ne : w2 ≠ 0 := by
    intro hz; apply hdet; rw [← signedVol_tetDet]
    unfold signedVol
    have hv2_eq : ∀ k, v2 k = ((b : ℝ) / a) * v1 k := by
      intro k; have hk := congr_fun hz k; simp only [w2, e1, Pi.zero_apply] at hk
      field_simp [ha.ne'] at hk ⊢; linarith
    change dot3 (cross3 v1 v2) v3 = 0
    simp only [dot3_expand, cross3, hv2_eq]; ring
  have hd2_pos : 0 < dot3 w2 w2 := dot3_self_pos hw2_ne
  have hd2_alg : dot3 w2 w2 ∈ AlgReal := AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hw2_alg k) (hw2_alg k)
  let c : AlgReal := algSqrt ⟨dot3 w2 w2, hd2_alg⟩ hd2_pos.le
  have hc : 0 < (c : ℝ) := Real.sqrt_pos.mpr hd2_pos
  have hc2 : (c : ℝ) ^ 2 = dot3 w2 w2 := Real.sq_sqrt hd2_pos.le
  let e2 : R3 := fun k => w2 k / c
  have he2_alg : ∀ k, e2 k ∈ AlgReal := fun k => AlgReal.div_mem (hw2_alg k) c.2
  have he2_unit : dot3 e2 e2 = 1 := by
    have h1 : dot3 e2 e2 = dot3 w2 w2 / (c : ℝ) ^ 2 := by simp only [e2, dot3_expand]; ring
    rw [h1, ← hc2, div_self (pow_ne_zero 2 hc.ne')]
  have he12 : dot3 e1 e2 = 0 := by
    have h1 : dot3 e1 e2 = dot3 w2 e1 / c := by simp only [e2, dot3_expand]; ring
    rw [h1, hw2_orth, zero_div]
  let e3raw : R3 := cross3 e1 e2
  have he3r_alg : ∀ k, e3raw k ∈ AlgReal := by
    intro k; fin_cases k <;>
      simp only [e3raw, cross3] <;>
      exact AlgReal.sub_mem (AlgReal.mul_mem (he1_alg _) (he2_alg _)) (AlgReal.mul_mem (he1_alg _) (he2_alg _))
  have he3r_unit : dot3 e3raw e3raw = 1 := by
    have hlag : dot3 e3raw e3raw = dot3 e1 e1 * dot3 e2 e2 - (dot3 e1 e2) ^ 2 := by
      simp only [e3raw, dot3_expand, cross3]; ring
    rw [hlag, he1_unit, he2_unit, he12]; ring
  have he13r : dot3 e1 e3raw = 0 := by simp only [e3raw, dot3_expand, cross3]; ring
  have he23r : dot3 e2 e3raw = 0 := by simp only [e3raw, dot3_expand, cross3]; ring
  -- Orient e3 so dot3 v3 e3 > 0
  have hzraw_ne : dot3 v3 e3raw ≠ 0 := by
    have hvol : dot3 (cross3 v1 v2) v3 = (a : ℝ) * c * dot3 v3 e3raw := by
      have hv1e : ∀ k, v1 k = (a : ℝ) * e1 k := fun k => by simp only [e1]; field_simp [ha.ne']
      have hv2e : ∀ k, v2 k = (b : ℝ) * e1 k + (c : ℝ) * e2 k := fun k => by
        simp only [e2, w2]; field_simp [hc.ne']; ring
      simp only [e3raw, dot3_expand, cross3, hv1e, hv2e]; ring
    intro h0; apply hdet; rw [← signedVol_tetDet]
    change dot3 (cross3 v1 v2) v3 = 0; rw [hvol, h0, mul_zero]
  let sgn : ℝ := if 0 < dot3 v3 e3raw then 1 else -1
  let e3 : R3 := fun k => sgn * e3raw k
  have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_alg : sgn ∈ AlgReal := by dsimp only [sgn]; split_ifs; exact AlgReal.one_mem; exact AlgReal.neg_mem AlgReal.one_mem
  have he3_alg : ∀ k, e3 k ∈ AlgReal := fun k => AlgReal.mul_mem hsgn_alg (he3r_alg k)
  have he3_unit : dot3 e3 e3 = 1 := by
    have h1 : dot3 e3 e3 = (sgn * sgn) * dot3 e3raw e3raw := by simp only [e3, dot3_expand]; ring
    rw [h1, hsgn2, he3r_unit, mul_one]
  have he13 : dot3 e1 e3 = 0 := by
    have h1 : dot3 e1 e3 = sgn * dot3 e1 e3raw := by simp only [e3, dot3_expand]; ring
    rw [h1, he13r, mul_zero]
  have he23 : dot3 e2 e3 = 0 := by
    have h1 : dot3 e2 e3 = sgn * dot3 e2 e3raw := by simp only [e3, dot3_expand]; ring
    rw [h1, he23r, mul_zero]
  have hz_pos : 0 < dot3 v3 e3 := by
    have h1 : dot3 v3 e3 = sgn * dot3 v3 e3raw := by simp only [e3, dot3_expand]; ring
    rw [h1]; dsimp only [sgn]; split_ifs with hpos
    · linarith
    · have : dot3 v3 e3raw < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hzraw_ne
      linarith
  let x : AlgReal := ⟨dot3 v3 e1, AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hv3_alg k) (he1_alg k)⟩
  let y : AlgReal := ⟨dot3 v3 e2, AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hv3_alg k) (he2_alg k)⟩
  let z : AlgReal := ⟨dot3 v3 e3, AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hv3_alg k) (he3_alg k)⟩
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![e1, e2, e3] j i
  have hiso : IsAlgIso R (t 0) := by
    refine ⟨isOrth_fin3 ?_ ?_ ?_ ?_ ?_ ?_, ?_, halg 0⟩
    · simpa [R, dot3_expand] using he1_unit
    · simpa [R, dot3_expand] using he12
    · simpa [R, dot3_expand] using he13
    · simpa [R, dot3_expand] using he2_unit
    · simpa [R, dot3_expand] using he23
    · simpa [R, dot3_expand] using he3_unit
    · intro i j; fin_cases j
      · exact he1_alg i
      · exact he2_alg i
      · exact he3_alg i
  have hL3 := decompable_level3 cls hcls_iso hcls_perm hcls_cut a b c x y z ha hc hz_pos
  have hL3_alg : ∀ i j, (![![0, 0, 0], ![(a : ℝ), 0, 0], ![(b : ℝ), (c : ℝ), 0],
      ![(x : ℝ), (y : ℝ), (z : ℝ)]] : RTet) i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [AlgReal.zero_mem, a.2, b.2, c.2, x.2, y.2, z.2]
  have hL3_det : tetDet ![![0, 0, 0], ![(a : ℝ), 0, 0], ![(b : ℝ), (c : ℝ), 0],
      ![(x : ℝ), (y : ℝ), (z : ℝ)]] ≠ 0 := by
    have heq : tetDet ![![0, 0, 0], ![(a : ℝ), 0, 0], ![(b : ℝ), (c : ℝ), 0],
        ![(x : ℝ), (y : ℝ), (z : ℝ)]] = (a : ℝ) * c * z := by
      unfold tetDet; rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    rw [heq]; exact mul_ne_zero (mul_ne_zero ha.ne' hc.ne') hz_pos.ne'
  have hpush := decompable_iso cls hcls_iso hiso hL3_alg hL3_det hL3
  -- Show applyIsoTet R (t 0) ![0, (a,0,0), (b,c,0), (x,y,z)] = t!
  have hRRt : R * R.transpose = 1 := orth_mul_transpose hiso.1
  have hrecon : ∀ w : R3, R.mulVec ![dot3 w e1, dot3 w e2, dot3 w e3] = w := by
    intro w
    have h1 : R.transpose.mulVec w = ![dot3 w e1, dot3 w e2, dot3 w e3] := by
      apply fin3_ext <;>
        (simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, R, Matrix.of_apply,
          dot3_expand, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
    rw [← h1, Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]
  have heq : applyIsoTet R (t 0) ![![0, 0, 0], ![(a : ℝ), 0, 0], ![(b : ℝ), (c : ℝ), 0],
      ![(x : ℝ), (y : ℝ), (z : ℝ)]] = t := by
    apply fin4_ext
    · ext j; simp [applyIsoTet, applyIso, Fin.sum_univ_three]
    · ext j
      have h1 : applyIso R (t 0) ![(a : ℝ), 0, 0] j = R.mulVec ![(a : ℝ), 0, 0] j + t 0 j := rfl
      change applyIso R (t 0) ![(a : ℝ), 0, 0] j = t 1 j
      rw [h1]
      have h2 : R.mulVec ![(a : ℝ), 0, 0] j = v1 j := by
        simp only [Matrix.mulVec, dotProduct, R, Matrix.of_apply, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Fin.isValue, mul_zero, add_zero]
        simp only [e1]; field_simp [ha.ne']
      rw [h2]; simp [v1, sub3]
    · ext j
      have h1 : applyIso R (t 0) ![(b : ℝ), (c : ℝ), 0] j = R.mulVec ![(b : ℝ), (c : ℝ), 0] j + t 0 j := rfl
      change applyIso R (t 0) ![(b : ℝ), (c : ℝ), 0] j = t 2 j
      rw [h1]
      have h2 : R.mulVec ![(b : ℝ), (c : ℝ), 0] j = v2 j := by
        simp only [Matrix.mulVec, dotProduct, R, Matrix.of_apply, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Fin.isValue, mul_zero, add_zero]
        simp only [e2, w2]; field_simp [hc.ne']; ring
      rw [h2]; simp [v2, sub3]
    · ext j
      have h1 : applyIso R (t 0) ![(x : ℝ), (y : ℝ), (z : ℝ)] j =
          R.mulVec ![(x : ℝ), (y : ℝ), (z : ℝ)] j + t 0 j := rfl
      change applyIso R (t 0) ![(x : ℝ), (y : ℝ), (z : ℝ)] j = t 3 j
      rw [h1]
      have h2 : R.mulVec ![(x : ℝ), (y : ℝ), (z : ℝ)] j = v3 j := congr_fun (hrecon v3) j
      rw [h2]; simp [v3, sub3]
  rwa [heq] at hpush

end Decomp


lemma evalQTet_mem_alg (q : QTet) : ∀ i j, evalQTet q i j ∈ AlgReal := by
  intro i j
  unfold evalQTet evalQ
  exact AlgReal.div_mem (AlgReal.intCast_mem (q i j).1)
    (AlgReal.add_mem (AlgReal.natCast_mem (q i j).2) AlgReal.one_mem)

lemma proof_H2 : OMA.R_mo_370516_R1_H2_R1_H3_R1.H2 := by
  intro X _ cls hiso hperm hcut q hq
  exact decomp_general cls
    (fun {R b} hR {t} halg hdet => hiso R b t hR.1 hR.2.1 hR.2.2 ⟨halg, hdet⟩)
    (fun {t} σ halg hdet => hperm t σ ⟨halg, hdet⟩ ⟨fun i j => halg (σ i) j, by
      have h := abs_tetDet_perm t σ
      intro hz; rw [hz, abs_zero] at h; exact hdet (abs_eq_zero.mp h.symm)⟩)
    (fun {P Q R S} hdet halg {u} hu0 hu1 => hcut P Q R S ⟨halg, hdet⟩ u ⟨hu0, hu1⟩)
    (evalQTet q) (evalQTet_mem_alg q) hq

end OMA.P_mo_370516_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_370516_R1_H2_R1_H3_R1.H2 :=
  OMA.P_mo_370516_R1_H2_R1_H3_R1_H2.proof_H2
