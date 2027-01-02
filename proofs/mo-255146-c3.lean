import OMAStatements.S_mo_255146_c3
import Mathlib

/-!
Full spectrum and two-sided eigenvalue bounds for leading Sylvester-Kac blocks.

Source: https://mathoverflow.net/questions/255146

The Krawtchouk generating-function and continuant-recurrence proof of the
characteristic polynomial identity (kraw_formula) follows mo-255146.
The asymptotic statement for the leading eigenvalue generalizes mo-255146-c2.

Here we symmetrize clement n r into a real unreduced Jacobi matrix jacobi n r,
establish reality, strict simplicity, and zero-symmetry of all r eigenvalues,
identify the full n x n spectrum {-(n-1) + 2k} from kraw_formula, prove
Courant-Fischer, Ostrowski congruence, and Cauchy interlacing bounds via the
exact cosine spectrum of the unit tridiagonal matrix, and deduce the sharp
asymptotic limit for every fixed rank s >= 1 from the top.
-/

namespace OMA.P_mo_255146_c3

open OMA.S_mo_255146_c3
open Filter Topology Matrix Polynomial Finset

section Krawtchouk

open PowerSeries

private theorem choose_step (a : ℂ) (k : ℕ) :
    Ring.choose a (k + 1) * ((k : ℂ) + 1) = (a - k) * Ring.choose a k := by
  have h := Ring.choose_smul_choose (r := a) (n := k + 1) (k := k) (by omega)
  simpa [Nat.choose_succ_self_right, Ring.choose_one_right, nsmul_eq_mul, mul_comm] using h

private noncomputable def factor (a c : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale c (PowerSeries.binomialSeries ℂ a)

private theorem factor_coeff (a c : ℂ) (k : ℕ) :
    PowerSeries.coeff k (factor a c) = c ^ k * Ring.choose a k := by
  simp [factor, PowerSeries.coeff_rescale, smul_eq_mul, mul_comm]

private theorem const_der (p : PowerSeries ℂ) :
    PowerSeries.constantCoeff (PowerSeries.derivative ℂ p) = PowerSeries.coeff 1 p := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
  simp

private theorem factor_diff (a c : ℂ) :
    (1 + PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative ℂ (factor a c) =
      PowerSeries.C (c * a) * factor a c := by
  ext k
  cases k with
  | zero => simp [add_mul, mul_assoc, const_der, factor_coeff]
  | succ k =>
    simp only [add_mul, one_mul, mul_assoc, PowerSeries.coeff_C_mul, map_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, factor_coeff,
      Nat.cast_succ, pow_succ]
    have h := choose_step a (k + 1)
    push_cast at h
    linear_combination (norm := ring) c ^ k * c * c * h

private noncomputable def gen (n : ℕ) (z : ℂ) : PowerSeries ℂ :=
  factor (((n : ℂ) - 1 - z) / 2) (-1) * factor (((n : ℂ) - 1 + z) / 2) 1

private theorem gcoeff (n : ℕ) (z : ℂ) (r : ℕ) :
    PowerSeries.coeff r (gen n z) = krawtchouk n z r := by
  simp [gen, factor, krawtchouk]

private theorem gen_diff (n : ℕ) (z : ℂ) :
    (1 - PowerSeries.X ^ 2) * PowerSeries.derivative ℂ (gen n z) =
      (PowerSeries.C z - PowerSeries.C ((n : ℂ) - 1) * PowerSeries.X) * gen n z := by
  let a : ℂ := ((n : ℂ) - 1 - z) / 2
  let b : ℂ := ((n : ℂ) - 1 + z) / 2
  have hA : (1 - PowerSeries.X) * PowerSeries.derivative ℂ (factor a (-1)) =
      -PowerSeries.C a * factor a (-1) := by
    simpa [sub_eq_add_neg] using factor_diff a (-1)
  have hB : (1 + PowerSeries.X) * PowerSeries.derivative ℂ (factor b 1) =
      PowerSeries.C b * factor b 1 := by
    simpa using factor_diff b 1
  have hsub : b - a = z := by dsimp [a, b]; ring
  have hadd : a + b = (n : ℂ) - 1 := by dsimp [a, b]; ring
  change (1 - PowerSeries.X ^ 2) * PowerSeries.derivative ℂ (factor a (-1) * factor b 1) =
    (PowerSeries.C z - PowerSeries.C ((n : ℂ) - 1) * PowerSeries.X) *
      (factor a (-1) * factor b 1)
  rw [← hsub, ← hadd, map_sub, map_add, Derivation.leibniz]
  simp only [smul_eq_mul]
  linear_combination (norm := ring)
    ((1 + PowerSeries.X) * factor b 1) * hA + ((1 - PowerSeries.X) * factor a (-1)) * hB

private theorem kraw_zero (n : ℕ) (z : ℂ) : krawtchouk n z 0 = 1 := by
  simp [krawtchouk]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
  simp

private theorem kraw_one (n : ℕ) (z : ℂ) : krawtchouk n z 1 = z := by
  have h := congrArg (PowerSeries.coeff 0 (R := ℂ)) (gen_diff n z)
  have hz0 : PowerSeries.constantCoeff (gen n z) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, gcoeff, kraw_zero]
  simpa [sub_mul, mul_assoc, const_der, gcoeff, hz0] using h

private theorem kraw_step (n : ℕ) (z : ℂ) (r : ℕ) :
    ((r : ℂ) + 2) * krawtchouk n z (r + 2) =
      z * krawtchouk n z (r + 1) - ((n : ℂ) - 1 - r) * krawtchouk n z r := by
  have h := congrArg (PowerSeries.coeff (r + 1) (R := ℂ)) (gen_diff n z)
  simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
    mul_assoc, PowerSeries.coeff_succ_X_mul, gcoeff, Nat.cast_succ] at h
  cases r with
  | zero =>
    norm_num [kraw_zero, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_derivative, gcoeff] at h ⊢
    linear_combination (norm := ring) h
  | succ r =>
    rw [show r + 1 + 1 = r + 2 by omega, PowerSeries.coeff_X_pow_mul] at h
    simp only [PowerSeries.coeff_derivative, gcoeff, Nat.cast_succ] at h
    push_cast
    linear_combination (norm := ring) h

private def pencil (n r : ℕ) (z : ℂ) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j =>
  if i = j then z
  else if j.val = i.val + 1 then -((n : ℂ) - 1 - i.val)
  else if i.val = j.val + 1 then -(i.val : ℂ) else 0

private theorem char_eval (n r : ℕ) (z : ℂ) :
    (clement n r).charpoly.eval z = (pencil n r z).det := by
  rw [eval_charpoly]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [clement, pencil]
  · simp [clement, pencil, h]
    split_ifs <;> simp

private theorem plus_sign (a : ℕ) : (-1 : ℂ) ^ (a + a) = 1 := by
  rw [pow_add, ← mul_pow]; norm_num

private theorem minus_sign (a : ℕ) : (-1 : ℂ) ^ (a + 1 + a) = -1 := by
  rw [show a + 1 + a = a + a + 1 by omega, pow_succ, plus_sign]; norm_num

private theorem det_step (n r : ℕ) (z : ℂ) : (pencil n (r + 2) z).det =
    z * (pencil n (r + 1) z).det - (r + 1 : ℂ) * (n - 1 - r) * (pencil n r z).det := by
  let A := pencil n (r + 2) z
  let u := Fin.last (r + 1)
  let t := Fin.last r
  let v : Fin (r + 2) := t.castSucc
  let B := A.submatrix Fin.castSucc v.succAbove
  have principal : A.submatrix Fin.castSucc Fin.castSucc = pencil n (r + 1) z := by
    ext i j
    simp [A, pencil]
  have minor : B.submatrix Fin.castSucc Fin.castSucc = pencil n r z := by
    ext i j
    simp only [B, Matrix.submatrix_apply, v, Fin.castSucc_succAbove_castSucc, t, Fin.succAbove_last]
    simp [A, pencil]
  have hole : v.succAbove t = u := by
    rw [Fin.succAbove_of_le_castSucc v t (by exact le_rfl)]
    rfl
  have bm : B.det = -((n : ℂ) - 1 - r) * (pencil n r z).det := by
    rw [det_succ_column B t, Finset.sum_eq_single t]
    · rw [show t.succAbove = Fin.castSucc by simp [t], minor]
      simp [B, Matrix.submatrix_apply, hole, A, u, t, pencil, Fin.ext_iff]
    · intro i _ hi
      have hi' : i.val < r := by by_contra! e; exact hi (Fin.ext (by dsimp [t]; omega))
      have e : B i t = 0 := by
        simp only [B, Matrix.submatrix_apply, hole, A, u, pencil, of_apply, Fin.ext_iff,
          Fin.val_castSucc, Fin.val_last]
        split_ifs <;> first | rfl | omega
      rw [e, mul_zero, zero_mul]
    · simp
  change A.det = _
  rw [det_succ_row A u, Fin.sum_univ_castSucc, Finset.sum_eq_single t]
  · rw [show u.succAbove = Fin.castSucc by simp [u]]
    change (-1 : ℂ) ^ (r + 1 + r) * A u v * B.det +
      (-1) ^ (r + 1 + (r + 1)) * A u u * (A.submatrix Fin.castSucc Fin.castSucc).det = _
    rw [minus_sign, plus_sign, principal, bm]
    have el : A u v = -((r : ℂ) + 1) := by
      simp only [A, u, v, t, pencil, of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
        Nat.cast_add, Nat.cast_one]
      split_ifs <;> first | rfl | omega
    have ed : A u u = z := by simp [A, pencil]
    rw [el, ed]
    ring
  · intro i _ hi
    have hi' : i.val < r := by by_contra! e; exact hi (Fin.ext (by dsimp [t]; omega))
    have e : A u i.castSucc = 0 := by
      simp only [A, u, pencil, of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> first | rfl | omega
    rw [e, mul_zero, zero_mul]
  · simp

theorem kraw_formula (n : ℕ) (z : ℂ) (r : ℕ) :
    (clement n r).charpoly.eval z = (r.factorial : ℂ) * krawtchouk n z r := by
  rw [char_eval]
  induction r using Nat.twoStepInduction with
  | zero => simp [kraw_zero]
  | one => simp [pencil, kraw_one]
  | more r h₀ h₁ =>
    rw [det_step, h₀, h₁]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination (norm := ring) -((r : ℂ) + 1) * (r.factorial : ℂ) * kraw_step n z r

theorem kraw_full_root (n k : ℕ) (hk : k < n) :
    (clement n n).charpoly.eval (-((n : ℂ) - 1) + 2 * (k : ℂ)) = 0 := by
  rw [kraw_formula]
  suffices h : krawtchouk n (-((n : ℂ) - 1) + 2 * (k : ℂ)) n = 0 by rw [h, mul_zero]
  rw [← gcoeff]
  have ha : (((n : ℂ) - 1 - (-((n : ℂ) - 1) + 2 * (k : ℂ))) / 2) = ((n - 1 - k : ℕ) : ℂ) := by
    have hk1 : k + 1 ≤ n := hk
    have h1 : ((n - 1 - k : ℕ) : ℂ) = (n : ℂ) - 1 - (k : ℂ) := by
      have : (n - 1 - k) + k + 1 = n := by omega
      have hcast : ((n - 1 - k : ℕ) : ℂ) + (k : ℂ) + 1 = (n : ℂ) := by exact_mod_cast this
      linear_combination hcast
    rw [h1]; ring
  have hb : (((n : ℂ) - 1 + (-((n : ℂ) - 1) + 2 * (k : ℂ))) / 2) = (k : ℂ) := by ring
  unfold gen
  rw [ha, hb, PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [factor_coeff, factor_coeff, Ring.choose_natCast, Ring.choose_natCast]
  by_cases h1 : n - 1 - k < p.1
  · rw [Nat.choose_eq_zero_of_lt h1]; simp
  · have h2 : k < p.2 := by omega
    rw [Nat.choose_eq_zero_of_lt h2]; simp

end Krawtchouk

section JacobiSymmetrization

noncomputable def jacobi (n r : ℕ) : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j =>
  if j.val = i.val + 1 then Real.sqrt (((i.val : ℝ) + 1) * ((n : ℝ) - 1 - i.val))
  else if i.val = j.val + 1 then Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - 1 - j.val))
  else 0

theorem jacobi_isHermitian (n r : ℕ) : (jacobi n r).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, jacobi, of_apply]
  split_ifs <;> first | rfl | omega

private noncomputable def scale (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => scale n i * Real.sqrt (((i : ℝ) + 1) / ((n : ℝ) - 1 - i))

private theorem scale_pos (n : ℕ) : ∀ i < n, 0 < scale n i
  | 0, _ => by simp [scale]
  | i + 1, hi => by
    simp only [scale]
    have hprev := scale_pos n i (by omega)
    have hnum : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hden : (0 : ℝ) < (n : ℝ) - 1 - (i : ℝ) := by
      have : (i : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hi
      linarith
    exact mul_pos hprev (Real.sqrt_pos.mpr (div_pos hnum hden))

theorem clement_charpoly_eq_jacobi (n r : ℕ) (hrn : r ≤ n) :
    (clement n r).charpoly = (jacobi n r).charpoly.map (algebraMap ℝ ℂ) := by
  rw [← Matrix.charpoly_map]
  let D : Matrix (Fin r) (Fin r) ℂ := diagonal fun i => (scale n i.val : ℂ)
  let E : Matrix (Fin r) (Fin r) ℂ := diagonal fun i => ((scale n i.val : ℂ))⁻¹
  have hne : ∀ i : Fin r, (scale n i.val : ℂ) ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.mpr (scale_pos n i.val (lt_of_lt_of_le i.isLt hrn)).ne'
  have hDE : D * E = 1 := by
    simp [D, E, diagonal_mul_diagonal, hne]
  have hsim : E * clement n r * D = (jacobi n r).map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [E, D, mul_diagonal, diagonal_mul, clement, jacobi, Matrix.map_apply, of_apply,
      Complex.coe_algebraMap]
    split_ifs with h1 h2
    · have hi : i.val + 1 < n := by have := j.isLt; omega
      have hsi : (scale n i.val : ℂ) ≠ 0 := hne i
      have hnum : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
      have hden : (0 : ℝ) < (n : ℝ) - 1 - (i.val : ℝ) := by
        have : (i.val : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hi
        linarith
      rw [h1, scale]
      push_cast
      have hreal : ((n : ℝ) - 1 - (i.val : ℝ)) *
          Real.sqrt (((i.val : ℝ) + 1) / ((n : ℝ) - 1 - (i.val : ℝ))) =
          Real.sqrt (((i.val : ℝ) + 1) * ((n : ℝ) - 1 - (i.val : ℝ))) := by
        rw [Real.sqrt_div hnum.le, Real.sqrt_mul hnum.le]
        have hsq : Real.sqrt ((n : ℝ) - 1 - (i.val : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr hden).ne'
        field_simp
        exact (Real.sq_sqrt hden.le).symm
      have hrealC : (((n : ℂ) - 1 - (i.val : ℂ)) *
          (Real.sqrt (((i.val : ℝ) + 1) / ((n : ℝ) - 1 - (i.val : ℝ))) : ℂ)) =
          (Real.sqrt (((i.val : ℝ) + 1) * ((n : ℝ) - 1 - (i.val : ℝ))) : ℂ) := by
        exact_mod_cast hreal
      calc
        (scale n i.val : ℂ)⁻¹ * ((n : ℂ) - 1 - (i.val : ℂ)) *
            ((scale n i.val : ℂ) *
              (Real.sqrt (((i.val : ℝ) + 1) / ((n : ℝ) - 1 - (i.val : ℝ))) : ℂ))
            = ((scale n i.val : ℂ)⁻¹ * (scale n i.val : ℂ)) *
              (((n : ℂ) - 1 - (i.val : ℂ)) *
                (Real.sqrt (((i.val : ℝ) + 1) / ((n : ℝ) - 1 - (i.val : ℝ))) : ℂ)) := by ring
        _ = (Real.sqrt (((i.val : ℝ) + 1) * ((n : ℝ) - 1 - (i.val : ℝ))) : ℂ) := by
              rw [inv_mul_cancel₀ hsi, one_mul, hrealC]
    · have hj : j.val + 1 < n := by have := i.isLt; omega
      have hsj : (scale n j.val : ℂ) ≠ 0 := hne j
      have hnum : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
      have hden : (0 : ℝ) < (n : ℝ) - 1 - (j.val : ℝ) := by
        have : (j.val : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hj
        linarith
      rw [h2, scale]
      push_cast
      have hreal : (Real.sqrt (((j.val : ℝ) + 1) / ((n : ℝ) - 1 - (j.val : ℝ))))⁻¹ *
          ((j.val : ℝ) + 1) =
          Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - 1 - (j.val : ℝ))) := by
        rw [Real.sqrt_div hnum.le, Real.sqrt_mul hnum.le]
        have hsq1 : Real.sqrt ((j.val : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hnum).ne'
        have hsq2 : Real.sqrt ((n : ℝ) - 1 - (j.val : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
        field_simp
        exact (Real.sq_sqrt hnum.le).symm
      have hrealC : ((Real.sqrt (((j.val : ℝ) + 1) / ((n : ℝ) - 1 - (j.val : ℝ))) : ℂ))⁻¹ *
          ((j.val : ℂ) + 1) =
          (Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - 1 - (j.val : ℝ))) : ℂ) := by
        exact_mod_cast hreal
      calc
        ((scale n j.val : ℂ) *
            (Real.sqrt (((j.val : ℝ) + 1) / ((n : ℝ) - 1 - (j.val : ℝ))) : ℂ))⁻¹ *
            ((j.val : ℂ) + 1) * (scale n j.val : ℂ)
            = ((scale n j.val : ℂ)⁻¹ * (scale n j.val : ℂ)) *
              (((Real.sqrt (((j.val : ℝ) + 1) / ((n : ℝ) - 1 - (j.val : ℝ))) : ℂ))⁻¹ *
                ((j.val : ℂ) + 1)) := by
              rw [mul_inv]; ring
        _ = (Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - 1 - (j.val : ℝ))) : ℂ) := by
              rw [inv_mul_cancel₀ hsj, one_mul, hrealC]
    · simp
  rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDE, one_mul]

end JacobiSymmetrization

section SpectralTools

noncomputable def sortedEig {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) :
    Fin r → ℝ :=
  hA.eigenvalues ∘ Tuple.sort hA.eigenvalues

theorem sortedEig_mono {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) :
    Monotone (sortedEig hA) :=
  Tuple.monotone_sort hA.eigenvalues

noncomputable def sortedBasis {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
  hA.eigenvectorBasis.reindex (Tuple.sort hA.eigenvalues).symm

theorem sortedBasis_apply {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian)
    (j : Fin r) :
    sortedBasis hA j = hA.eigenvectorBasis (Tuple.sort hA.eigenvalues j) := by
  simp [sortedBasis]

theorem mulVec_sortedBasis {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian)
    (j : Fin r) :
    A *ᵥ (sortedBasis hA j).ofLp = sortedEig hA j • (sortedBasis hA j).ofLp := by
  rw [sortedBasis_apply]
  exact hA.mulVec_eigenvectorBasis (Tuple.sort hA.eigenvalues j)

theorem charpoly_eq_prod_sortedEig {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) :
    A.charpoly = ∏ j : Fin r, (Polynomial.X - Polynomial.C (sortedEig hA j)) := by
  rw [hA.charpoly_eq]
  exact (Fintype.prod_equiv (Tuple.sort hA.eigenvalues) _ _ (fun _ => rfl)).symm

private theorem list_ofFn_sortedLE {r : ℕ} {f : Fin r → ℝ} (hf : Monotone f) :
    (List.ofFn f).SortedLE := by
  rw [List.SortedLE]
  intro i j hij
  simp only [List.get_ofFn]
  exact hf (Fin.mk_le_mk.mpr hij)

private theorem roots_prod_X_sub_C {r : ℕ} (f : Fin r → ℝ) :
    (∏ j : Fin r, (Polynomial.X - Polynomial.C (f j))).roots = (List.ofFn f : Multiset ℝ) := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have huniv : (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) := by
    have hfs : (⟨(List.finRange r : Multiset (Fin r)), List.nodup_finRange r⟩ : Finset (Fin r)) =
        Finset.univ := by
      ext i
      change i ∈ List.finRange r ↔ i ∈ Finset.univ
      simp
    exact (congrArg Finset.val hfs).symm
  rw [huniv, List.ofFn_eq_map, Multiset.map_coe]

theorem eq_of_monotone_prod_eq {r : ℕ} {f g : Fin r → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hprod : (∏ j : Fin r, (Polynomial.X - Polynomial.C (f j))) =
      ∏ j : Fin r, (Polynomial.X - Polynomial.C (g j))) : f = g := by
  have hroots := congrArg Polynomial.roots hprod
  rw [roots_prod_X_sub_C f, roots_prod_X_sub_C g] at hroots
  have hperm : List.Perm (List.ofFn f) (List.ofFn g) := Multiset.coe_eq_coe.mp hroots
  have hlist : List.ofFn f = List.ofFn g :=
    hperm.eq_of_sortedLE (list_ofFn_sortedLE hf) (list_ofFn_sortedLE hg)
  funext j
  have hj := congrArg (fun l : List ℝ => l[j.val]?) hlist
  simpa [j.isLt] using hj

theorem sortedEig_eq_of_strictMono_roots {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) {f : Fin r → ℝ} (hf : StrictMono f)
    (hroot : ∀ j : Fin r, A.charpoly.IsRoot (f j)) :
    sortedEig hA = f := by
  have hprod_dvd : (∏ j : Fin r, (Polynomial.X - Polynomial.C (f j))) ∣ A.charpoly := by
    refine Fintype.prod_dvd_of_coprime ?_ (fun j => Polynomial.dvd_iff_isRoot.mpr (hroot j))
    intro i j hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hf.injective.ne hij)))
  have hmonic1 : (∏ j : Fin r, (Polynomial.X - Polynomial.C (f j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hmonic2 : A.charpoly.Monic := A.charpoly_monic
  have hdeg1 : (∏ j : Fin r, (Polynomial.X - Polynomial.C (f j))).natDegree = r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp
  have hdeg2 : A.charpoly.natDegree = r := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have heq : A.charpoly = ∏ j : Fin r, (Polynomial.X - Polynomial.C (f j)) := by
    obtain ⟨q, hq⟩ := hprod_dvd
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact hmonic2.ne_zero hq
    have hdegq : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [hdeg2, Polynomial.natDegree_mul hmonic1.ne_zero hq_ne, hdeg1] at this
      omega
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdegq
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hmonic2.leadingCoeff, Polynomial.leadingCoeff_mul, hmonic1.leadingCoeff, one_mul] at hlc
    rw [hqC, Polynomial.leadingCoeff_C] at hlc
    rw [hq, hqC, ← hlc, map_one, mul_one]
  rw [charpoly_eq_prod_sortedEig hA] at heq
  exact eq_of_monotone_prod_eq (sortedEig_mono hA) hf.monotone heq

private theorem quadForm_eq_sum_sortedEig {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin r)) :
    dotProduct x.ofLp (A *ᵥ x.ofLp) =
      ∑ i : Fin r, sortedEig hA i * (inner ℝ (sortedBasis hA i) x) ^ 2 := by
  let b := sortedBasis hA
  have hrepr : x = ∑ i : Fin r, inner ℝ (b i) x • b i := (b.sum_repr' x).symm
  have hbmul : ∀ i : Fin r, A *ᵥ (b i).ofLp = sortedEig hA i • (b i).ofLp := mulVec_sortedBasis hA
  have hAx : A *ᵥ x.ofLp =
      ∑ i : Fin r, (inner ℝ (b i) x * sortedEig hA i) • (b i).ofLp := by
    conv_lhs => rw [hrepr]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
      hbmul, smul_smul]
  have hdot : dotProduct x.ofLp (A *ᵥ x.ofLp) =
      inner ℝ x (WithLp.toLp 2 (A *ᵥ x.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [hdot, hAx]
  have htoLp : WithLp.toLp 2 (∑ i : Fin r, (inner ℝ (b i) x * sortedEig hA i) • (b i).ofLp) =
      ∑ i : Fin r, (inner ℝ (b i) x * sortedEig hA i) • b i := by
    ext k; simp
  rw [htoLp, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, real_inner_comm x (b i)]
  ring

private theorem norm_sq_eq_sum_sortedBasis {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin r)) :
    dotProduct x.ofLp x.ofLp = ∑ i : Fin r, (inner ℝ (sortedBasis hA i) x) ^ 2 := by
  have h1 : dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [h1, (sortedBasis hA).sum_sq_inner_right x]

private theorem finrank_span_sortedBasis_subset {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (S : Finset (Fin r)) :
    Module.finrank ℝ (Submodule.span ℝ ((sortedBasis hA) '' (S : Set (Fin r)))) = S.card := by
  let b := sortedBasis hA
  have hli : LinearIndependent ℝ (fun i : S => b i.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have himg : Set.range (fun i : S => b i.1) = b '' (S : Set (Fin r)) := by
    ext y; simp
  rw [← himg, finrank_span_eq_card hli, Fintype.card_coe]

private theorem inner_eq_zero_of_mem_span_sortedBasis {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (S : Finset (Fin r)) {x : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ Submodule.span ℝ ((sortedBasis hA) '' (S : Set (Fin r))))
    {i : Fin r} (hi : i ∉ S) :
    inner ℝ (sortedBasis hA i) x = 0 := by
  let b := sortedBasis hA
  refine Submodule.span_induction (p := fun y _ => inner ℝ (b i) y = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    exact b.orthonormal.2 hne
  · simp
  · intro y z _ _ hy hz; rw [inner_add_right, hy, hz, add_zero]
  · intro c y _ hy; rw [inner_smul_right, hy, mul_zero]

private theorem finrank_map_of_inj {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
    (U : Submodule ℝ V) : Module.finrank ℝ (U.map f) = Module.finrank ℝ U := by
  have h : U.map f = LinearMap.range (f.comp U.subtype) := by
    ext y; simp [Submodule.mem_map, LinearMap.mem_range]
  have hinj : Function.Injective (f.comp U.subtype) := fun a b hab => Subtype.ext (hf hab)
  rw [h, LinearMap.finrank_range_of_inj hinj]

private theorem card_filter_le {r : ℕ} (j : Fin r) :
    (Finset.univ.filter (fun i : Fin r => i.val ≤ j.val)).card = j.val + 1 := by
  have hbij : Finset.univ.filter (fun i : Fin r => i.val ≤ j.val) =
      Finset.image (fun k : Fin (j.val + 1) => (⟨k.val, by omega⟩ : Fin r)) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, by omega⟩, rfl⟩
    · rintro ⟨k, rfl⟩; dsimp; omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab; ext; have := congrArg Fin.val hab; dsimp at this; exact this

private theorem card_filter_ge {r : ℕ} (j : Fin r) :
    (Finset.univ.filter (fun i : Fin r => j.val ≤ i.val)).card = r - j.val := by
  have hbij : Finset.univ.filter (fun i : Fin r => j.val ≤ i.val) =
      Finset.image (fun k : Fin (r - j.val) => (⟨j.val + k.val, by omega⟩ : Fin r)) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val - j.val, by omega⟩, by ext; simp; omega⟩
    · rintro ⟨k, rfl⟩; dsimp; omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab; ext; have := congrArg Fin.val hab; dsimp at this; omega

theorem courant_fischer_ge {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian)
    (j : Fin r) (α : ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (hdim : r - j.val ≤ Module.finrank ℝ W)
    (hW : ∀ x ∈ W, α * dotProduct x.ofLp x.ofLp ≤ dotProduct x.ofLp (A *ᵥ x.ofLp)) :
    α ≤ sortedEig hA j := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i => i.val ≤ j.val)
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
    Submodule.span ℝ ((sortedBasis hA) '' (S : Set (Fin r)))
  have hScard : S.card = j.val + 1 := card_filter_le j
  have hUdim : Module.finrank ℝ U = j.val + 1 := by
    rw [finrank_span_sortedBasis_subset, hScard]
  have hinf_pos : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hsup : Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) ≤ r := by
      calc Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.finrank_le _
        _ = r := by simp
    omega
  have hbot : (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hinf_pos
    omega
  obtain ⟨x, hxUW, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hxU : x ∈ U := hxUW.1
  have hxW : x ∈ W := hxUW.2
  have hnorm_pos : 0 < dotProduct x.ofLp x.ofLp := by
    rw [norm_sq_eq_sum_sortedBasis hA]
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
    rwa [← (sortedBasis hA).sum_sq_inner_right x] at hpos
  have hle : dotProduct x.ofLp (A *ᵥ x.ofLp) ≤ sortedEig hA j * dotProduct x.ofLp x.ofLp := by
    rw [quadForm_eq_sum_sortedEig hA, norm_sq_eq_sum_sortedBasis hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · have hij : i ≤ j := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      exact mul_le_mul_of_nonneg_right (sortedEig_mono hA hij) (sq_nonneg _)
    · have h0 := inner_eq_zero_of_mem_span_sortedBasis hA S hxU hi
      simp [h0]
  have hcomb : α * dotProduct x.ofLp x.ofLp ≤ sortedEig hA j * dotProduct x.ofLp x.ofLp :=
    (hW x hxW).trans hle
  exact le_of_mul_le_mul_right hcomb hnorm_pos

theorem courant_fischer_le {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian)
    (j : Fin r) (β : ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (hdim : j.val + 1 ≤ Module.finrank ℝ W)
    (hW : ∀ x ∈ W, dotProduct x.ofLp (A *ᵥ x.ofLp) ≤ β * dotProduct x.ofLp x.ofLp) :
    sortedEig hA j ≤ β := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i => j.val ≤ i.val)
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
    Submodule.span ℝ ((sortedBasis hA) '' (S : Set (Fin r)))
  have hScard : S.card = r - j.val := card_filter_ge j
  have hUdim : Module.finrank ℝ U = r - j.val := by
    rw [finrank_span_sortedBasis_subset, hScard]
  have hinf_pos : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hsup : Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) ≤ r := by
      calc Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.finrank_le _
        _ = r := by simp
    omega
  have hbot : (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hinf_pos
    omega
  obtain ⟨x, hxUW, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hxU : x ∈ U := hxUW.1
  have hxW : x ∈ W := hxUW.2
  have hnorm_pos : 0 < dotProduct x.ofLp x.ofLp := by
    rw [norm_sq_eq_sum_sortedBasis hA]
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
    rwa [← (sortedBasis hA).sum_sq_inner_right x] at hpos
  have hge : sortedEig hA j * dotProduct x.ofLp x.ofLp ≤ dotProduct x.ofLp (A *ᵥ x.ofLp) := by
    rw [quadForm_eq_sum_sortedEig hA, norm_sq_eq_sum_sortedBasis hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · have hij : j ≤ i := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      exact mul_le_mul_of_nonneg_right (sortedEig_mono hA hij) (sq_nonneg _)
    · have h0 := inner_eq_zero_of_mem_span_sortedBasis hA S hxU hi
      simp [h0]
  have hcomb : sortedEig hA j * dotProduct x.ofLp x.ofLp ≤ β * dotProduct x.ofLp x.ofLp :=
    hge.trans (hW x hxW)
  exact le_of_mul_le_mul_right hcomb hnorm_pos

theorem ostrowski_le {r : ℕ} {A H : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (hH : H.IsHermitian) (d : Fin r → ℝ) (C : ℝ)
    (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ C)
    (hcong : A = diagonal d * H * diagonal d)
    (j : Fin r) (hHj : 0 ≤ sortedEig hH j) :
    sortedEig hA j ≤ C ^ 2 * sortedEig hH j := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i => i.val ≤ j.val)
  let WH : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
    Submodule.span ℝ ((sortedBasis hH) '' (S : Set (Fin r)))
  let invD : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => (d i)⁻¹ * x.ofLp i)
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp; ring }
  have hinvD_inj : Function.Injective invD := by
    intro x y hxy
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin r) => z.ofLp i) hxy
    dsimp [invD] at hi
    exact mul_left_cancel₀ (inv_ne_zero (hd_pos i).ne') hi
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := WH.map invD
  have hScard : S.card = j.val + 1 := card_filter_le j
  have hWdim : j.val + 1 ≤ Module.finrank ℝ W := by
    rw [finrank_map_of_inj invD hinvD_inj, finrank_span_sortedBasis_subset, hScard]
  refine courant_fischer_le hA j (C ^ 2 * sortedEig hH j) W hWdim ?_
  rintro x ⟨y, hy, rfl⟩
  have hinvD_apply : ∀ i, (invD y).ofLp i = (d i)⁻¹ * y.ofLp i := fun _ => rfl
  have hDx : diagonal d *ᵥ (invD y).ofLp = y.ofLp := by
    ext i
    simp [hinvD_apply, mulVec_diagonal, mul_inv_cancel_left₀ (hd_pos i).ne']
  have hquad : dotProduct (invD y).ofLp (A *ᵥ (invD y).ofLp) = dotProduct y.ofLp (H *ᵥ y.ofLp) := by
    rw [hcong, ← Matrix.mulVec_mulVec, hDx, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
    congr 1
    ext i
    rw [vecMul_diagonal, hinvD_apply, mul_comm, mul_inv_cancel_left₀ (hd_pos i).ne']
  have hyH : dotProduct y.ofLp (H *ᵥ y.ofLp) ≤ sortedEig hH j * dotProduct y.ofLp y.ofLp := by
    rw [quadForm_eq_sum_sortedEig hH, norm_sq_eq_sum_sortedBasis hH, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · have hij : i ≤ j := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      exact mul_le_mul_of_nonneg_right (sortedEig_mono hH hij) (sq_nonneg _)
    · have h0 := inner_eq_zero_of_mem_span_sortedBasis hH S hy hi
      simp [h0]
  have hnorm : dotProduct y.ofLp y.ofLp ≤ C ^ 2 * dotProduct (invD y).ofLp (invD y).ofLp := by
    simp only [dotProduct, hinvD_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : 0 < d i := hd_pos i
    have hsq : d i ^ 2 ≤ C ^ 2 := by nlinarith [hd_le i]
    have hEq : (d i) ^ 2 * (((d i)⁻¹ * y.ofLp i) * ((d i)⁻¹ * y.ofLp i)) =
        y.ofLp i * y.ofLp i := by
      field_simp [hdi.ne']
    rw [← hEq]
    have hnn : 0 ≤ ((d i)⁻¹ * y.ofLp i) * ((d i)⁻¹ * y.ofLp i) := mul_self_nonneg _
    nlinarith
  rw [hquad]
  calc dotProduct y.ofLp (H *ᵥ y.ofLp)
      ≤ sortedEig hH j * dotProduct y.ofLp y.ofLp := hyH
    _ ≤ sortedEig hH j * (C ^ 2 * dotProduct (invD y).ofLp (invD y).ofLp) :=
        mul_le_mul_of_nonneg_left hnorm hHj
    _ = C ^ 2 * sortedEig hH j * dotProduct (invD y).ofLp (invD y).ofLp := by ring

theorem ostrowski_ge {r : ℕ} {A H : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (hH : H.IsHermitian) (d : Fin r → ℝ) (c : ℝ)
    (hc_pos : 0 < c) (hd_ge : ∀ i, c ≤ d i)
    (hcong : A = diagonal d * H * diagonal d)
    (j : Fin r) (hHj : 0 ≤ sortedEig hH j) :
    c ^ 2 * sortedEig hH j ≤ sortedEig hA j := by
  have hd_pos : ∀ i, 0 < d i := fun i => lt_of_lt_of_le hc_pos (hd_ge i)
  let S : Finset (Fin r) := Finset.univ.filter (fun i => j.val ≤ i.val)
  let WH : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
    Submodule.span ℝ ((sortedBasis hH) '' (S : Set (Fin r)))
  let invD : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => (d i)⁻¹ * x.ofLp i)
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c' x => by ext i; simp; ring }
  have hinvD_inj : Function.Injective invD := by
    intro x y hxy
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin r) => z.ofLp i) hxy
    dsimp [invD] at hi
    exact mul_left_cancel₀ (inv_ne_zero (hd_pos i).ne') hi
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := WH.map invD
  have hScard : S.card = r - j.val := card_filter_ge j
  have hWdim : r - j.val ≤ Module.finrank ℝ W := by
    rw [finrank_map_of_inj invD hinvD_inj, finrank_span_sortedBasis_subset, hScard]
  refine courant_fischer_ge hA j (c ^ 2 * sortedEig hH j) W hWdim ?_
  rintro x ⟨y, hy, rfl⟩
  have hinvD_apply : ∀ i, (invD y).ofLp i = (d i)⁻¹ * y.ofLp i := fun _ => rfl
  have hDx : diagonal d *ᵥ (invD y).ofLp = y.ofLp := by
    ext i
    simp [hinvD_apply, mulVec_diagonal, mul_inv_cancel_left₀ (hd_pos i).ne']
  have hquad : dotProduct (invD y).ofLp (A *ᵥ (invD y).ofLp) = dotProduct y.ofLp (H *ᵥ y.ofLp) := by
    rw [hcong, ← Matrix.mulVec_mulVec, hDx, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
    congr 1
    ext i
    rw [vecMul_diagonal, hinvD_apply, mul_comm, mul_inv_cancel_left₀ (hd_pos i).ne']
  have hyH : sortedEig hH j * dotProduct y.ofLp y.ofLp ≤ dotProduct y.ofLp (H *ᵥ y.ofLp) := by
    rw [quadForm_eq_sum_sortedEig hH, norm_sq_eq_sum_sortedBasis hH, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · have hij : j ≤ i := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      exact mul_le_mul_of_nonneg_right (sortedEig_mono hH hij) (sq_nonneg _)
    · have h0 := inner_eq_zero_of_mem_span_sortedBasis hH S hy hi
      simp [h0]
  have hnorm : c ^ 2 * dotProduct (invD y).ofLp (invD y).ofLp ≤ dotProduct y.ofLp y.ofLp := by
    simp only [dotProduct, hinvD_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : 0 < d i := hd_pos i
    have hsq : c ^ 2 ≤ d i ^ 2 := by nlinarith [hd_ge i]
    have hEq : (d i) ^ 2 * (((d i)⁻¹ * y.ofLp i) * ((d i)⁻¹ * y.ofLp i)) =
        y.ofLp i * y.ofLp i := by
      field_simp [hdi.ne']
    rw [← hEq]
    have hnn : 0 ≤ ((d i)⁻¹ * y.ofLp i) * ((d i)⁻¹ * y.ofLp i) := mul_self_nonneg _
    nlinarith
  rw [hquad]
  calc c ^ 2 * sortedEig hH j * dotProduct (invD y).ofLp (invD y).ofLp
      = sortedEig hH j * (c ^ 2 * dotProduct (invD y).ofLp (invD y).ofLp) := by ring
    _ ≤ sortedEig hH j * dotProduct y.ofLp y.ofLp :=
        mul_le_mul_of_nonneg_left hnorm hHj
    _ ≤ dotProduct y.ofLp (H *ᵥ y.ofLp) := hyH

private noncomputable def padEmb {m n : ℕ} (ι : Fin m ↪ Fin n) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun x => WithLp.toLp 2 (fun k =>
      if h : ∃ i : Fin m, ι i = k then x.ofLp (Classical.choose h) else 0)
    map_add' := fun x y => by
      ext k
      simp only [WithLp.ofLp_add, Pi.add_apply]
      split_ifs <;> simp
    map_smul' := fun c x => by
      ext k
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp }

private theorem padEmb_apply_eq {m n : ℕ} (ι : Fin m ↪ Fin n)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (padEmb ι x).ofLp (ι i) = x.ofLp i := by
  simp only [padEmb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  have hex : ∃ j : Fin m, ι j = ι i := ⟨i, rfl⟩
  rw [dif_pos hex]
  exact congrArg x.ofLp (ι.injective (Classical.choose_spec hex))

private theorem padEmb_injective {m n : ℕ} (ι : Fin m ↪ Fin n) :
    Function.Injective (padEmb ι) := by
  intro x y hxy
  ext i
  have := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp (ι i)) hxy
  rwa [padEmb_apply_eq, padEmb_apply_eq] at this

private theorem padEmb_dotProduct {m n : ℕ} (ι : Fin m ↪ Fin n)
    (x y : EuclideanSpace ℝ (Fin m)) :
    dotProduct (padEmb ι x).ofLp (padEmb ι y).ofLp = dotProduct x.ofLp y.ofLp := by
  simp only [dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [padEmb_apply_eq, padEmb_apply_eq]
  · intro k _ hk
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hk
    simp only [padEmb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, dif_neg hk, zero_mul]

private theorem padEmb_quadForm {m n : ℕ} (ι : Fin m ↪ Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    dotProduct (padEmb ι x).ofLp (A *ᵥ (padEmb ι x).ofLp) =
      dotProduct x.ofLp ((A.submatrix ι ι) *ᵥ x.ofLp) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [padEmb_apply_eq]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [padEmb_apply_eq]
      rfl
    · intro k _ hk
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hk
      simp only [padEmb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, dif_neg hk, mul_zero]
  · intro k _ hk
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hk
    simp only [padEmb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, dif_neg hk, zero_mul]

theorem cauchy_interlace_le {m n : ℕ} (hmn : m ≤ n) (ι : Fin m ↪ Fin n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : (A.submatrix ι ι).IsHermitian) (j : Fin m) :
    sortedEig hA ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ ≤ sortedEig hB j := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i => i.val ≤ j.val)
  let WB : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.span ℝ ((sortedBasis hB) '' (S : Set (Fin m)))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := WB.map (padEmb ι)
  have hScard : S.card = j.val + 1 := card_filter_le j
  have hWdim : j.val + 1 ≤ Module.finrank ℝ W := by
    rw [finrank_map_of_inj (padEmb ι) (padEmb_injective ι),
      finrank_span_sortedBasis_subset, hScard]
  refine courant_fischer_le hA ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ (sortedEig hB j) W hWdim ?_
  rintro x ⟨y, hy, rfl⟩
  rw [padEmb_quadForm, padEmb_dotProduct]
  rw [quadForm_eq_sum_sortedEig hB, norm_sq_eq_sum_sortedBasis hB, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · have hij : i ≤ j := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    exact mul_le_mul_of_nonneg_right (sortedEig_mono hB hij) (sq_nonneg _)
  · have h0 := inner_eq_zero_of_mem_span_sortedBasis hB S hy hi
    simp [h0]

theorem cauchy_interlace_ge {m n : ℕ} (hmn : m ≤ n) (ι : Fin m ↪ Fin n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : (A.submatrix ι ι).IsHermitian) (j : Fin m) :
    sortedEig hB j ≤ sortedEig hA ⟨j.val + (n - m), by omega⟩ := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i => j.val ≤ i.val)
  let WB : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.span ℝ ((sortedBasis hB) '' (S : Set (Fin m)))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := WB.map (padEmb ι)
  have hScard : S.card = m - j.val := card_filter_ge j
  have hWdim : n - (j.val + (n - m)) ≤ Module.finrank ℝ W := by
    rw [finrank_map_of_inj (padEmb ι) (padEmb_injective ι),
      finrank_span_sortedBasis_subset, hScard]
    omega
  refine courant_fischer_ge hA ⟨j.val + (n - m), by omega⟩ (sortedEig hB j) W hWdim ?_
  rintro x ⟨y, hy, rfl⟩
  rw [padEmb_quadForm, padEmb_dotProduct]
  rw [quadForm_eq_sum_sortedEig hB, norm_sq_eq_sum_sortedBasis hB, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · have hij : j ≤ i := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    exact mul_le_mul_of_nonneg_right (sortedEig_mono hB hij) (sq_nonneg _)
  · have h0 := inner_eq_zero_of_mem_span_sortedBasis hB S hy hi
    simp [h0]

end SpectralTools

section SimplicityAndSymmetry

private theorem jacobi_eigvec_eq_zero_of_first_zero (n r : ℕ) (hrn : r ≤ n) (hr : 0 < r)
    (μ : ℝ) (v : Fin r → ℝ) (hv : jacobi n r *ᵥ v = μ • v) (hv0 : v ⟨0, hr⟩ = 0) :
    ∀ k : ℕ, (hk : k < r) → v ⟨k, hk⟩ = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact hv0
    | succ m =>
      have hm : m < r := by omega
      have hrow := congrFun hv ⟨m, hm⟩
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
      have hvm : v ⟨m, hm⟩ = 0 := ih m (by omega) hm
      have hsum : ∑ j : Fin r, jacobi n r ⟨m, hm⟩ j * v j =
          Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - 1 - m)) * v ⟨m + 1, hk⟩ := by
        rw [Finset.sum_eq_single ⟨m + 1, hk⟩]
        · simp [jacobi]
        · intro j _ hj
          simp only [jacobi, of_apply]
          split_ifs with h1 h2
          · exfalso; exact hj (Fin.ext h1)
          · have hjlt : j.val < m + 1 := by omega
            have hvj : v j = 0 := ih j.val hjlt j.isLt
            rw [hvj, mul_zero]
          · simp
        · simp
      rw [hsum, hvm, mul_zero] at hrow
      have ha_pos : 0 < Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - 1 - m)) := by
        apply Real.sqrt_pos.mpr
        have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (n : ℝ) - 1 - (m : ℝ) := by
          have : (m : ℝ) + 1 < (n : ℝ) := by exact_mod_cast (show m + 1 < n by omega)
          linarith
        exact mul_pos h1 h2
      exact (mul_eq_zero.mp hrow).resolve_left ha_pos.ne'

theorem jacobi_sortedEig_strictMono (n r : ℕ) (hrn : r ≤ n) :
    StrictMono (sortedEig (jacobi_isHermitian n r)) := by
  have hmono := sortedEig_mono (jacobi_isHermitian n r)
  refine hmono.strictMono_of_injective ?_
  intro i j hij
  by_contra hne
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let hJ := jacobi_isHermitian n r
  let bi := sortedBasis hJ i
  let bj := sortedBasis hJ j
  let w : Fin r → ℝ := (bj.ofLp ⟨0, hr⟩) • bi.ofLp - (bi.ofLp ⟨0, hr⟩) • bj.ofLp
  have hbi : jacobi n r *ᵥ bi.ofLp = sortedEig hJ i • bi.ofLp := mulVec_sortedBasis hJ i
  have hbj : jacobi n r *ᵥ bj.ofLp = sortedEig hJ j • bj.ofLp := mulVec_sortedBasis hJ j
  have hw : jacobi n r *ᵥ w = sortedEig hJ i • w := by
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hbi, hbj, ← hij]
    ext k
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hw0 : w ⟨0, hr⟩ = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hw_zero : ∀ k : Fin r, w k = 0 := fun k =>
    jacobi_eigvec_eq_zero_of_first_zero n r hrn hr (sortedEig hJ i) w hw hw0 k.val k.isLt
  have hlin : (bj.ofLp ⟨0, hr⟩) • bi - (bi.ofLp ⟨0, hr⟩) • bj = 0 := by
    ext k; exact hw_zero k
  have horth : inner ℝ bi ((bj.ofLp ⟨0, hr⟩) • bi - (bi.ofLp ⟨0, hr⟩) • bj) = 0 := by
    rw [hlin, inner_zero_right]
  have hbi_inner : inner ℝ bi bi = 1 := by
    rw [real_inner_self_eq_norm_sq, (sortedBasis hJ).orthonormal.1 i, one_pow]
  have hbibj : inner ℝ bi bj = 0 := (sortedBasis hJ).orthonormal.2 hne
  rw [inner_sub_right, inner_smul_right, inner_smul_right, hbi_inner, hbibj] at horth
  have hbj0 : bj.ofLp ⟨0, hr⟩ = 0 := by linarith
  have hbj_zero : bj = 0 := by
    ext k
    exact jacobi_eigvec_eq_zero_of_first_zero n r hrn hr (sortedEig hJ j) bj.ofLp
      hbj hbj0 k.val k.isLt
  have hnorm : ‖bj‖ = 1 := (sortedBasis hJ).orthonormal.1 j
  rw [hbj_zero, norm_zero] at hnorm
  norm_num at hnorm

theorem jacobi_sortedEig_rev (n r : ℕ) (j : Fin r) :
    sortedEig (jacobi_isHermitian n r) (Fin.rev j) = -sortedEig (jacobi_isHermitian n r) j := by
  let hJ := jacobi_isHermitian n r
  let S : Matrix (Fin r) (Fin r) ℝ := diagonal fun i => (-1 : ℝ) ^ i.val
  have hSS : S * S = 1 := by
    have hmul : S * S = diagonal fun i : Fin r => (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val := by
      simp [S, diagonal_mul_diagonal]
    rw [hmul]
    ext i k
    by_cases hik : i = k <;> simp [hik, Matrix.one_apply, ← mul_pow]
  have hneg : S * jacobi n r * S = -(jacobi n r) := by
    ext i k
    simp only [S, mul_diagonal, diagonal_mul, jacobi, Matrix.neg_apply, of_apply]
    split_ifs with h1 h2
    · rw [h1, pow_succ]
      have : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by rw [← mul_pow]; norm_num
      linear_combination (norm := ring)
        -(Real.sqrt (((i.val : ℝ) + 1) * ((n : ℝ) - 1 - i.val))) * this
    · rw [h2, pow_succ]
      have : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val = 1 := by rw [← mul_pow]; norm_num
      linear_combination (norm := ring)
        -(Real.sqrt (((k.val : ℝ) + 1) * ((n : ℝ) - 1 - k.val))) * this
    · simp
  have hchar : (-(jacobi n r)).charpoly = (jacobi n r).charpoly := by
    rw [← hneg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hSS, one_mul]
  have hchar_neg : (-(jacobi n r)).charpoly =
      ∏ i : Fin r, (Polynomial.X - Polynomial.C (-sortedEig hJ (Fin.rev i))) := by
    have hcomp : (-(jacobi n r)).charpoly =
        (if Even r then (1 : ℝ[X]) else -1) * (jacobi n r).charpoly.comp (-Polynomial.X) := by
      conv_lhs => rw [Matrix.charpoly]; simp only [Matrix.charmatrix]
      have hmat : scalar (Fin r) Polynomial.X - Polynomial.C.mapMatrix (-(jacobi n r)) =
          (-1 : ℝ[X]) • (scalar (Fin r) (-Polynomial.X) - Polynomial.C.mapMatrix (jacobi n r)) := by
        ext a b
        by_cases hab : a = b <;> simp [hab] <;> ring
      rw [hmat, Matrix.det_smul, Fintype.card_fin]
      have hdet : (scalar (Fin r) (-Polynomial.X) - Polynomial.C.mapMatrix (jacobi n r)).det =
          (jacobi n r).charpoly.comp (-Polynomial.X) := by
        let φ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)
        have hφ : ∀ p : ℝ[X], φ p = p.comp (-Polynomial.X) := fun p => rfl
        rw [← hφ, Matrix.charpoly, RingHom.map_det]
        congr 1
        ext a b
        by_cases hab : a = b <;> simp [hab, Matrix.charmatrix, φ]
      rw [hdet]
      split_ifs with he
      · rw [he.neg_one_pow]
      · rw [Nat.not_even_iff_odd.mp he |>.neg_one_pow]
    rw [hcomp, charpoly_eq_prod_sortedEig hJ, Polynomial.prod_comp]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hprod_neg : ∏ i : Fin r, (-Polynomial.X - Polynomial.C (sortedEig hJ i)) =
        (-1 : ℝ[X]) ^ r * ∏ i : Fin r, (Polynomial.X - Polynomial.C (-sortedEig hJ i)) := by
      rw [show (-1 : ℝ[X]) ^ r = ∏ _ : Fin r, (-1 : ℝ[X]) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [map_neg]; ring
    rw [hprod_neg, ← mul_assoc]
    have hsign : (if Even r then (1 : ℝ[X]) else -1) * (-1 : ℝ[X]) ^ r = 1 := by
      split_ifs with he
      · rw [he.neg_one_pow, one_mul]
      · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
    rw [hsign, one_mul]
    exact (Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)).symm
  rw [charpoly_eq_prod_sortedEig hJ, hchar_neg] at hchar
  have hmono_rev : Monotone (fun i : Fin r => -sortedEig hJ (Fin.rev i)) := by
    intro a b hab
    exact neg_le_neg (sortedEig_mono hJ (Fin.rev_le_rev.mpr hab))
  have heq := eq_of_monotone_prod_eq hmono_rev (sortedEig_mono hJ) hchar
  have hj := congrFun heq (Fin.rev j)
  simpa using hj.symm

end SimplicityAndSymmetry

section FullSpectrumAndInterlacing

theorem jacobi_full_sortedEig (n : ℕ) (k : Fin n) :
    sortedEig (jacobi_isHermitian n n) k = -((n : ℝ) - 1) + 2 * (k.val : ℝ) := by
  let f : Fin n → ℝ := fun i => -((n : ℝ) - 1) + 2 * (i.val : ℝ)
  have hf : StrictMono f := by
    intro a b hab
    dsimp [f]
    have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
    linarith
  have hroot : ∀ i : Fin n, (jacobi n n).charpoly.IsRoot (f i) := by
    intro i
    rw [Polynomial.IsRoot.def]
    have hC := kraw_full_root n i.val i.isLt
    rw [clement_charpoly_eq_jacobi n n le_rfl] at hC
    have hfC : (-((n : ℂ) - 1) + 2 * (i.val : ℂ)) = algebraMap ℝ ℂ (f i) := by
      dsimp [f]; simp
    rw [hfC, Polynomial.eval_map_apply] at hC
    exact Complex.ofReal_eq_zero.mp (by simpa [Complex.coe_algebraMap] using hC)
  exact congrFun (sortedEig_eq_of_strictMono_roots (jacobi_isHermitian n n) hf hroot) k

private theorem sortedEig_congr {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin r) :
    sortedEig hA j = sortedEig hB j := by
  subst hAB; rfl

theorem jacobi_cauchy_full_bounds (n r : ℕ) (hrn : r ≤ n) (j : Fin r) :
    -((n : ℝ) - 1) + 2 * (j.val : ℝ) ≤ sortedEig (jacobi_isHermitian n r) j ∧
    sortedEig (jacobi_isHermitian n r) j ≤ (n : ℝ) - 2 * (r : ℝ) + 1 + 2 * (j.val : ℝ) := by
  let ι : Fin r ↪ Fin n := Fin.castLEEmb hrn
  have hsub : (jacobi n n).submatrix ι ι = jacobi n r := by
    ext i k; simp [jacobi, ι]
  have hsubH : ((jacobi n n).submatrix ι ι).IsHermitian := by
    rw [hsub]; exact jacobi_isHermitian n r
  have hlo := cauchy_interlace_le hrn ι (jacobi_isHermitian n n) hsubH j
  have hhi := cauchy_interlace_ge hrn ι (jacobi_isHermitian n n) hsubH j
  rw [jacobi_full_sortedEig] at hlo hhi
  have hrew := sortedEig_congr hsub hsubH (jacobi_isHermitian n r) j
  rw [hrew] at hlo hhi
  constructor
  · simpa using hlo
  · have hcast : ((j.val + (n - r) : ℕ) : ℝ) = (j.val : ℝ) + ((n : ℝ) - (r : ℝ)) := by
      have : (n - r : ℕ) + r = n := Nat.sub_add_cancel hrn
      have hc : ((n - r : ℕ) : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast this
      push_cast; linarith
    dsimp at hhi
    rw [hcast] at hhi
    linarith

end FullSpectrumAndInterlacing

section UnitTridiagonalAndOstrowski

def unitTridiag (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
  if j.val = i.val + 1 then 1 else if i.val = j.val + 1 then 1 else 0

theorem unitTridiag_isHermitian (m : ℕ) : (unitTridiag m).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, unitTridiag, of_apply]
  split_ifs <;> rfl

private theorem unitTridiag_eigenvector (m : ℕ) (k : Fin m) :
    let θ : ℝ := Real.pi * ((m : ℝ) - (k.val : ℝ)) / ((m : ℝ) + 1)
    let v : Fin m → ℝ := fun i => Real.sin (θ * ((i.val : ℝ) + 1))
    unitTridiag m *ᵥ v = (2 * Real.cos θ) • v ∧ v ≠ 0 := by
  intro θ v
  constructor
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have htrig : ∀ t : ℝ, Real.sin (θ * (t - 1)) + Real.sin (θ * (t + 1)) =
        2 * Real.cos θ * Real.sin (θ * t) := by
      intro t
      have h1 : θ * (t - 1) = θ * t - θ := by ring
      have h2 : θ * (t + 1) = θ * t + θ := by ring
      rw [h1, h2, Real.sin_sub, Real.sin_add]
      ring
    have hsum : ∑ j : Fin m, unitTridiag m i j * v j =
        (if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else 0) +
        (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
      have hsplit : ∀ j : Fin m, unitTridiag m i j * v j =
          (if j.val = i.val + 1 then v j else 0) +
          (if i.val = j.val + 1 then v j else 0) := by
        intro j
        simp only [unitTridiag, of_apply]
        split_ifs <;> first | omega | ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · by_cases h : i.val + 1 < m
        · rw [dif_pos h, Finset.sum_eq_single ⟨i.val + 1, h⟩]
          · simp
          · intro j _ hj; rw [if_neg]; intro heq; exact hj (Fin.ext heq)
          · simp
        · rw [dif_neg h]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg]; omega
      · by_cases h : 0 < i.val
        · rw [dif_pos h, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · simp; omega
          · intro j _ hj; rw [if_neg]; intro heq; exact hj (Fin.ext (by dsimp; omega))
          · simp
        · rw [dif_neg h]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg]; omega
    rw [hsum]
    have hright : (if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else 0) =
        Real.sin (θ * (((i.val : ℝ) + 1) + 1)) := by
      split_ifs with h
      · dsimp [v]; push_cast; rfl
      · have hi : i.val + 1 = m := by have := i.isLt; omega
        have harg : θ * (((i.val : ℝ) + 1) + 1) = ((m - k.val : ℕ) : ℝ) * Real.pi := by
          have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
          have hiR : (i.val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hi
          have hmk : ((m - k.val : ℕ) : ℝ) = (m : ℝ) - (k.val : ℝ) := by
            have := k.isLt
            have h1 : (m - k.val) + k.val = m := Nat.sub_add_cancel (le_of_lt this)
            have hc : ((m - k.val : ℕ) : ℝ) + (k.val : ℝ) = (m : ℝ) := by exact_mod_cast h1
            linarith
          dsimp [θ]
          rw [hiR, hmk]
          field_simp
        rw [harg, Real.sin_nat_mul_pi]
    have hleft : (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) =
        Real.sin (θ * (((i.val : ℝ) + 1) - 1)) := by
      split_ifs with h
      · dsimp [v]
        have : ((i.val - 1 : ℕ) : ℝ) + 1 = ((i.val : ℝ) + 1) - 1 := by
          have h1 : (i.val - 1) + 1 = i.val := Nat.sub_add_cancel h
          have hc : ((i.val - 1 : ℕ) : ℝ) + 1 = (i.val : ℝ) := by exact_mod_cast h1
          linarith
        rw [this]
      · have hi0 : i.val = 0 := by omega
        simp [hi0]
    rw [hright, hleft, add_comm, htrig ((i.val : ℝ) + 1)]
  · intro hv0
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have h0 := congrFun hv0 ⟨0, hm⟩
    simp only [v, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] at h0
    have hθ_pos : 0 < θ := by
      dsimp [θ]
      apply div_pos
      · apply mul_pos Real.pi_pos
        have : (k.val : ℝ) < (m : ℝ) := by exact_mod_cast k.isLt
        linarith
      · positivity
    have hθ_lt : θ < Real.pi := by
      dsimp [θ]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := by positivity
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne' h0

theorem unitTridiag_sortedEig (m : ℕ) (k : Fin m) :
    sortedEig (unitTridiag_isHermitian m) k =
      2 * Real.cos (Real.pi * ((m : ℝ) - (k.val : ℝ)) / ((m : ℝ) + 1)) := by
  let f : Fin m → ℝ := fun j =>
    2 * Real.cos (Real.pi * ((m : ℝ) - (j.val : ℝ)) / ((m : ℝ) + 1))
  have hf : StrictMono f := by
    intro a b hab
    dsimp [f]
    have hlt : Real.pi * ((m : ℝ) - (b.val : ℝ)) / ((m : ℝ) + 1) <
        Real.pi * ((m : ℝ) - (a.val : ℝ)) / ((m : ℝ) + 1) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      apply mul_lt_mul_of_pos_left _ Real.pi_pos
      have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
      linarith
    have hb_nn : 0 ≤ Real.pi * ((m : ℝ) - (b.val : ℝ)) / ((m : ℝ) + 1) := by
      apply div_nonneg (mul_nonneg Real.pi_pos.le _) (by positivity)
      have : (b.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast b.isLt.le
      linarith
    have ha_le : Real.pi * ((m : ℝ) - (a.val : ℝ)) / ((m : ℝ) + 1) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have : (0 : ℝ) ≤ (a.val : ℝ) := by positivity
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos ⟨hb_nn, hlt.le.trans ha_le⟩ ⟨hb_nn.trans hlt.le, ha_le⟩ hlt
    linarith
  have hroot : ∀ j : Fin m, (unitTridiag m).charpoly.IsRoot (f j) := by
    intro j
    obtain ⟨hv, hvne⟩ := unitTridiag_eigenvector m j
    have heig : Module.End.HasEigenvalue (unitTridiag m).toLin' (f j) := by
      rw [Module.End.hasEigenvalue_iff]
      intro hbot
      have hmem : (fun i : Fin m =>
          Real.sin (Real.pi * ((m : ℝ) - (j.val : ℝ)) / ((m : ℝ) + 1) * ((i.val : ℝ) + 1))) ∈
          Module.End.eigenspace (unitTridiag m).toLin' (f j) := by
        rw [Module.End.mem_eigenspace_iff]
        exact hv
      rw [hbot, Submodule.mem_bot] at hmem
      exact hvne hmem
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at heig
  exact congrFun (sortedEig_eq_of_strictMono_roots (unitTridiag_isHermitian m) hf hroot) k

private noncomputable def diagLo (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (a 0)
  | i + 1 => a i / diagLo a i

private theorem diagLo_ge (a : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hpos : ∀ i, i + 1 < m → 0 < a i) (hmono : ∀ i, i + 2 < m → a i ≤ a (i + 1)) :
    ∀ i < m, Real.sqrt (a 0) ≤ diagLo a i := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero =>
    intro _; simp [diagLo]
  | one =>
    intro _
    simp only [diagLo]
    have ha0 : 0 < a 0 := hpos 0 (by omega)
    have hsq : Real.sqrt (a 0) ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
    have heq : a 0 / Real.sqrt (a 0) = Real.sqrt (a 0) := by
      rw [div_eq_iff hsq, Real.mul_self_sqrt ha0.le]
    rw [heq]
  | more i ih0 _ =>
    intro hi
    have h0 := ih0 (by omega)
    have ha0 : 0 < Real.sqrt (a 0) := Real.sqrt_pos.mpr (hpos 0 (by omega))
    have hdi_pos : 0 < diagLo a i := lt_of_lt_of_le ha0 h0
    have hai : 0 < a i := hpos i (by omega)
    have hstep : diagLo a (i + 2) = (a (i + 1) / a i) * diagLo a i := by
      simp only [diagLo]
      field_simp [hdi_pos.ne', hai.ne']
    rw [hstep]
    have hrat : 1 ≤ a (i + 1) / a i := (one_le_div hai).mpr (hmono i (by omega))
    calc Real.sqrt (a 0)
        = 1 * Real.sqrt (a 0) := (one_mul _).symm
      _ ≤ (a (i + 1) / a i) * diagLo a i := mul_le_mul hrat h0 ha0.le (by positivity)

private theorem diagLo_mul (a : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hpos : ∀ i, i + 1 < m → 0 < a i) (hmono : ∀ i, i + 2 < m → a i ≤ a (i + 1))
    (i : ℕ) (hi : i + 1 < m) :
    diagLo a i * diagLo a (i + 1) = a i := by
  have hge := diagLo_ge a m hm hpos hmono i (by omega)
  have hdi : diagLo a i ≠ 0 := (lt_of_lt_of_le (Real.sqrt_pos.mpr (hpos 0 (by omega))) hge).ne'
  simp only [diagLo]
  exact mul_div_cancel₀ _ hdi

private noncomputable def diagRev (a : ℕ → ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => Real.sqrt (a (m - 2))
  | j + 1 => a (m - 2 - j) / diagRev a m j

private theorem diagRev_bounds (a : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hpos : ∀ i, i + 1 < m → 0 < a i) (hmono : ∀ i, i + 2 < m → a i ≤ a (i + 1)) :
    ∀ j < m, 0 < diagRev a m j ∧ diagRev a m j ≤ Real.sqrt (a (m - 2)) := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    intro _
    simp only [diagRev]
    exact ⟨Real.sqrt_pos.mpr (hpos (m - 2) (by omega)), le_rfl⟩
  | one =>
    intro _
    simp only [diagRev, Nat.sub_zero]
    have ha : 0 < a (m - 2) := hpos (m - 2) (by omega)
    have hsq : Real.sqrt (a (m - 2)) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have heq : a (m - 2) / Real.sqrt (a (m - 2)) = Real.sqrt (a (m - 2)) := by
      rw [div_eq_iff hsq, Real.mul_self_sqrt ha.le]
    rw [heq]
    exact ⟨Real.sqrt_pos.mpr ha, le_rfl⟩
  | more j ih0 _ =>
    intro hj
    obtain ⟨h0pos, h0le⟩ := ih0 (by omega)
    have hb1 : 0 < a (m - 2 - (j + 1)) := hpos (m - 2 - (j + 1)) (by omega)
    have hb0 : 0 < a (m - 2 - j) := hpos (m - 2 - j) (by omega)
    have hstep : diagRev a m (j + 2) = (a (m - 2 - (j + 1)) / a (m - 2 - j)) * diagRev a m j := by
      simp only [diagRev]
      field_simp [h0pos.ne', hb0.ne']
    rw [hstep]
    have hle_a : a (m - 2 - (j + 1)) ≤ a (m - 2 - j) := by
      have hidx : m - 2 - (j + 1) + 1 = m - 2 - j := by omega
      rw [← hidx]
      exact hmono (m - 2 - (j + 1)) (by omega)
    have hrat_le : a (m - 2 - (j + 1)) / a (m - 2 - j) ≤ 1 := (div_le_one hb0).mpr hle_a
    constructor
    · exact mul_pos (div_pos hb1 hb0) h0pos
    · calc (a (m - 2 - (j + 1)) / a (m - 2 - j)) * diagRev a m j
          ≤ 1 * Real.sqrt (a (m - 2)) := mul_le_mul hrat_le h0le h0pos.le zero_le_one
        _ = Real.sqrt (a (m - 2)) := one_mul _

private theorem diagRev_mul (a : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hpos : ∀ i, i + 1 < m → 0 < a i) (hmono : ∀ i, i + 2 < m → a i ≤ a (i + 1))
    (i : ℕ) (hi : i + 1 < m) :
    diagRev a m (m - 1 - i) * diagRev a m (m - 1 - (i + 1)) = a i := by
  have hstep : m - 1 - i = (m - 2 - i) + 1 := by omega
  have hidx : m - 1 - (i + 1) = m - 2 - i := by omega
  have hpos' := (diagRev_bounds a m hm hpos hmono (m - 2 - i) (by omega)).1
  rw [hstep, hidx, diagRev]
  have heq : m - 2 - (m - 2 - i) = i := by omega
  rw [heq]
  exact div_mul_cancel₀ _ hpos'.ne'

private theorem tridiag_congruence {m : ℕ} (a : ℕ → ℝ) (d : Fin m → ℝ)
    (hd : ∀ i : Fin m, ∀ h : i.val + 1 < m, d i * d ⟨i.val + 1, h⟩ = a i.val) :
    (Matrix.of fun i j : Fin m =>
      if j.val = i.val + 1 then a i.val
      else if i.val = j.val + 1 then a j.val else 0) =
    diagonal d * unitTridiag m * diagonal d := by
  ext i j
  simp only [of_apply, mul_diagonal, diagonal_mul, unitTridiag]
  split_ifs with h1 h2
  · have hi : i.val + 1 < m := by omega
    have hj : j = ⟨i.val + 1, hi⟩ := Fin.ext h1
    rw [hj, mul_one, hd i hi]
  · have hj : j.val + 1 < m := by omega
    have hi : i = ⟨j.val + 1, hj⟩ := Fin.ext h2
    rw [hi, mul_one, mul_comm (d ⟨j.val + 1, hj⟩), hd j hj]
  · simp

private theorem jacobi_coeff_pos (n r k i : ℕ) (h2r : 2 * r ≤ n) (hi : k + i + 1 < r) :
    0 < Real.sqrt (((k + i : ℕ) + 1 : ℝ) * ((n : ℝ) - 1 - ((k + i : ℕ) : ℝ))) := by
  apply Real.sqrt_pos.mpr
  have h1 : (0 : ℝ) < ((k + i : ℕ) : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) - 1 - ((k + i : ℕ) : ℝ) := by
    have : ((k + i : ℕ) : ℝ) + 1 < (n : ℝ) := by exact_mod_cast (show k + i + 1 < n by omega)
    linarith
  exact mul_pos h1 h2

private theorem jacobi_coeff_mono (n r k i : ℕ) (h2r : 2 * r ≤ n) (hi : k + i + 2 < r) :
    Real.sqrt (((k + i : ℕ) + 1 : ℝ) * ((n : ℝ) - 1 - ((k + i : ℕ) : ℝ))) ≤
    Real.sqrt (((k + (i + 1) : ℕ) + 1 : ℝ) * ((n : ℝ) - 1 - ((k + (i + 1) : ℕ) : ℝ))) := by
  apply Real.sqrt_le_sqrt
  have hlt : 2 * (((k + i : ℕ) : ℝ) + 1) + 1 ≤ (n : ℝ) := by
    exact_mod_cast (show 2 * (k + i + 1) + 1 ≤ n by omega)
  push_cast at hlt ⊢
  nlinarith

theorem jacobi_upper_bound (n r : ℕ) (hr : 1 < r) (h2r : 2 * r ≤ n)
    (j : Fin r) (hj : r ≤ 2 * j.val + 1) :
    sortedEig (jacobi_isHermitian n r) j ≤
      2 * Real.sqrt (((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) + 1)) *
        Real.cos (Real.pi * ((r : ℝ) - (j.val : ℝ)) / ((r : ℝ) + 1)) := by
  let a : ℕ → ℝ := fun i => Real.sqrt (((i : ℝ) + 1) * ((n : ℝ) - 1 - (i : ℝ)))
  have hpos : ∀ i, i + 1 < r → 0 < a i := fun i hi => by
    simpa [a] using jacobi_coeff_pos n r 0 i h2r (by omega)
  have hmono : ∀ i, i + 2 < r → a i ≤ a (i + 1) := fun i hi => by
    simpa [a] using jacobi_coeff_mono n r 0 i h2r (by omega)
  let d : Fin r → ℝ := fun i => diagRev a r (r - 1 - i.val)
  have hd_pos : ∀ i, 0 < d i := fun i =>
    (diagRev_bounds a r (by omega) hpos hmono (r - 1 - i.val) (by omega)).1
  have hd_le : ∀ i, d i ≤ Real.sqrt (a (r - 2)) := fun i =>
    (diagRev_bounds a r (by omega) hpos hmono (r - 1 - i.val) (by omega)).2
  have hcong : jacobi n r = diagonal d * unitTridiag r * diagonal d := by
    have htr := tridiag_congruence a d (fun i hi => diagRev_mul a r (by omega) hpos hmono i.val hi)
    rw [← htr]
    ext p q
    simp [jacobi, a]
  have hH_nn : 0 ≤ sortedEig (unitTridiag_isHermitian r) j := by
    rw [unitTridiag_sortedEig]
    apply mul_nonneg (by norm_num)
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have : (0 : ℝ) ≤ Real.pi * ((r : ℝ) - (j.val : ℝ)) / ((r : ℝ) + 1) := by
        apply div_nonneg (mul_nonneg Real.pi_pos.le _) (by positivity)
        have : (j.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast j.isLt.le
        linarith
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2j : (r : ℝ) ≤ 2 * (j.val : ℝ) + 1 := by exact_mod_cast hj
      nlinarith [Real.pi_pos]
  have host := ostrowski_le (jacobi_isHermitian n r) (unitTridiag_isHermitian r) d
    (Real.sqrt (a (r - 2))) hd_pos hd_le hcong j hH_nn
  rw [unitTridiag_sortedEig, Real.sq_sqrt (hpos (r - 2) (by omega)).le] at host
  have har : a (r - 2) = Real.sqrt (((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) + 1)) := by
    dsimp [a]
    have hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      have : (r - 2) + 2 = r := by omega
      have hc : ((r - 2 : ℕ) : ℝ) + 2 = (r : ℝ) := by exact_mod_cast this
      linarith
    rw [hr2]
    congr 1; ring
  rw [har] at host
  linarith

theorem jacobi_lower_bound (n r : ℕ) (_hr : 1 < r) (h2r : 2 * r ≤ n)
    (j : Fin r) (k : ℕ) (hk : k + r ≤ 2 * j.val) :
    2 * Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - 1 - (k : ℝ))) *
      Real.cos (Real.pi * ((r : ℝ) - (j.val : ℝ)) / ((r : ℝ) - (k : ℝ) + 1)) ≤
        sortedEig (jacobi_isHermitian n r) j := by
  have hkr : k + 2 ≤ r := by have := j.isLt; omega
  let m : ℕ := r - k
  have hm2 : 2 ≤ m := by omega
  have hmr : m ≤ r := Nat.sub_le r k
  let ι : Fin m ↪ Fin r :=
    ⟨fun i => ⟨k + i.val, by omega⟩, fun a b hab => Fin.ext (by
      have := congrArg Fin.val hab; dsimp at this; omega)⟩
  let B : Matrix (Fin m) (Fin m) ℝ := (jacobi n r).submatrix ι ι
  have hB : B.IsHermitian := by
    ext p q
    simp only [B, conjTranspose_apply, submatrix_apply, star_trivial]
    have := congrFun (congrFun (jacobi_isHermitian n r) (ι q)) (ι p)
    simpa [conjTranspose_apply, star_trivial] using this.symm
  let a : ℕ → ℝ := fun i =>
    Real.sqrt ((((k + i : ℕ) : ℝ) + 1) * ((n : ℝ) - 1 - ((k + i : ℕ) : ℝ)))
  have hpos : ∀ i, i + 1 < m → 0 < a i := fun i hi => jacobi_coeff_pos n r k i h2r (by omega)
  have hmono : ∀ i, i + 2 < m → a i ≤ a (i + 1) := fun i hi =>
    jacobi_coeff_mono n r k i h2r (by omega)
  let d : Fin m → ℝ := fun i => diagLo a i.val
  have hd_ge : ∀ i : Fin m, Real.sqrt (a 0) ≤ d i := fun i =>
    diagLo_ge a m hm2 hpos hmono i.val i.isLt
  have hcong : B = diagonal d * unitTridiag m * diagonal d := by
    have htr := tridiag_congruence a d (fun i hi => diagLo_mul a m hm2 hpos hmono i.val hi)
    rw [← htr]
    have hι : ∀ i : Fin m, (ι i).val = k + i.val := fun _ => rfl
    ext p q
    simp only [B, submatrix_apply, jacobi, of_apply, hι, a]
    split_ifs with h1 h2 h3 h4
    · push_cast; rfl
    · omega
    · omega
    · omega
    · push_cast; rfl
    · omega
    · omega
    · omega
    · rfl
  let j' : Fin m := ⟨j.val - k, by omega⟩
  have hH_nn : 0 ≤ sortedEig (unitTridiag_isHermitian m) j' := by
    rw [unitTridiag_sortedEig]
    apply mul_nonneg (by norm_num)
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have : (0 : ℝ) ≤ Real.pi * ((m : ℝ) - (j'.val : ℝ)) / ((m : ℝ) + 1) := by
        apply div_nonneg (mul_nonneg Real.pi_pos.le _) (by positivity)
        have : (j'.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast j'.isLt.le
        linarith
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2j' : (m : ℝ) ≤ 2 * (j'.val : ℝ) + 1 := by
        exact_mod_cast (show m ≤ 2 * j'.val + 1 by dsimp [m, j']; omega)
      nlinarith [Real.pi_pos]
  have host := ostrowski_ge hB (unitTridiag_isHermitian m) d (Real.sqrt (a 0))
    (Real.sqrt_pos.mpr (hpos 0 (by omega))) hd_ge hcong j' hH_nn
  rw [unitTridiag_sortedEig, Real.sq_sqrt (hpos 0 (by omega)).le] at host
  have hint := cauchy_interlace_ge hmr ι (jacobi_isHermitian n r) hB j'
  have hj_eq : (⟨j'.val + (r - m), by omega⟩ : Fin r) = j := by
    ext; dsimp [j', m]; omega
  rw [hj_eq] at hint
  have hcos_eq : Real.pi * ((m : ℝ) - (j'.val : ℝ)) / ((m : ℝ) + 1) =
      Real.pi * ((r : ℝ) - (j.val : ℝ)) / ((r : ℝ) - (k : ℝ) + 1) := by
    have hmR : (m : ℝ) = (r : ℝ) - (k : ℝ) := by
      have h1 : m + k = r := by dsimp [m]; omega
      have hc : (m : ℝ) + (k : ℝ) = (r : ℝ) := by exact_mod_cast h1
      linarith
    have hj'R : (j'.val : ℝ) = (j.val : ℝ) - (k : ℝ) := by
      have h1 : j'.val + k = j.val := by dsimp [j']; omega
      have hc : (j'.val : ℝ) + (k : ℝ) = (j.val : ℝ) := by exact_mod_cast h1
      linarith
    rw [hmR, hj'R]
    congr 1; ring
  have ha0 : a 0 = Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - 1 - (k : ℝ))) := by
    simp [a]
  rw [hcos_eq, ha0] at host
  linarith

end UnitTridiagonalAndOstrowski

section Asymptotics

theorem jacobi_top_asymptotic (s : ℕ) (hs : 1 ≤ s) (r : ℕ → ℕ) (γ : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hr : ∀ᶠ n in atTop, 2 * s ≤ r n ∧ 1 < r n ∧ 2 * r n ≤ n)
    (hlim : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto
      (fun n => if h : r n - s < r n then
        sortedEig (jacobi_isHermitian n (r n)) ⟨r n - s, h⟩ / n else 0)
      atTop (𝓝 (2 * Real.sqrt (γ * (1 - γ)))) := by
  let f : ℕ → ℝ := fun n =>
    if h : r n - s < r n then sortedEig (jacobi_isHermitian n (r n)) ⟨r n - s, h⟩ / n else 0
  let L : ℝ := 2 * Real.sqrt (γ * (1 - γ))
  have hupper : ∀ᶠ n in atTop,
      f n ≤ 2 * Real.sqrt (((r n : ℝ) / n) * (1 - (r n : ℝ) / n)) := by
    filter_upwards [hr, eventually_ge_atTop 1] with n ⟨h2s, h1r, h2r⟩ hn1
    have hlt : r n - s < r n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp [f]
    rw [dif_pos hlt]
    have hup := jacobi_upper_bound n (r n) h1r h2r ⟨r n - s, hlt⟩ (by dsimp; omega)
    have hcos_le : Real.cos (Real.pi * ((r n : ℝ) - ((r n - s : ℕ) : ℝ)) / ((r n : ℝ) + 1)) ≤ 1 :=
      Real.cos_le_one _
    have hprod_le : ((r n : ℝ) - 1) * ((n : ℝ) - (r n : ℝ) + 1) ≤ (r n : ℝ) * ((n : ℝ) - (r n : ℝ)) := by
      have h2rR : 2 * (r n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2r
      nlinarith
    have hsqrt_le : Real.sqrt (((r n : ℝ) - 1) * ((n : ℝ) - (r n : ℝ) + 1)) ≤
        Real.sqrt ((r n : ℝ) * ((n : ℝ) - (r n : ℝ))) := Real.sqrt_le_sqrt hprod_le
    have hsqrt_nn : 0 ≤ Real.sqrt (((r n : ℝ) - 1) * ((n : ℝ) - (r n : ℝ) + 1)) := Real.sqrt_nonneg _
    have hbound : sortedEig (jacobi_isHermitian n (r n)) ⟨r n - s, hlt⟩ ≤
        2 * Real.sqrt ((r n : ℝ) * ((n : ℝ) - (r n : ℝ))) := by
      nlinarith
    have hdiv : Real.sqrt ((r n : ℝ) * ((n : ℝ) - (r n : ℝ))) / (n : ℝ) =
        Real.sqrt (((r n : ℝ) / (n : ℝ)) * (1 - (r n : ℝ) / (n : ℝ))) := by
      have h1 : ((r n : ℝ) / (n : ℝ)) * (1 - (r n : ℝ) / (n : ℝ)) =
          ((r n : ℝ) * ((n : ℝ) - (r n : ℝ))) / ((n : ℝ) ^ 2) := by
        field_simp [hn_pos.ne']
      rw [h1, Real.sqrt_div (by
        have h2rR : 2 * (r n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2r
        have hrnn : (0 : ℝ) ≤ (r n : ℝ) := by positivity
        nlinarith), Real.sqrt_sq hn_pos.le]
    rw [div_le_iff₀ hn_pos]
    calc sortedEig (jacobi_isHermitian n (r n)) ⟨r n - s, hlt⟩
        ≤ 2 * Real.sqrt ((r n : ℝ) * ((n : ℝ) - (r n : ℝ))) := hbound
      _ = 2 * (Real.sqrt (((r n : ℝ) / (n : ℝ)) * (1 - (r n : ℝ) / (n : ℝ))) * (n : ℝ)) := by
            rw [← hdiv, div_mul_cancel₀ _ hn_pos.ne']
      _ = 2 * Real.sqrt (((r n : ℝ) / (n : ℝ)) * (1 - (r n : ℝ) / (n : ℝ))) * (n : ℝ) := by ring
  have hup_lim : Tendsto (fun n => 2 * Real.sqrt (((r n : ℝ) / n) * (1 - (r n : ℝ) / n)))
      atTop (𝓝 L) := by
    have hcont : Continuous (fun x : ℝ => 2 * Real.sqrt (x * (1 - x))) := by fun_prop
    exact (hcont.tendsto γ).comp hlim
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ f n := by
    filter_upwards [hr, eventually_ge_atTop 1] with n ⟨h2s, h1r, h2r⟩ hn1
    have hlt : r n - s < r n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp [f]
    rw [dif_pos hlt]
    apply div_nonneg _ hn_pos.le
    have hlo := jacobi_lower_bound n (r n) h1r h2r ⟨r n - s, hlt⟩ 0 (by dsimp; omega)
    simp only [Nat.cast_zero, zero_add, sub_zero] at hlo
    have hcos_nn : 0 ≤ Real.cos (Real.pi * ((r n : ℝ) - ((r n - s : ℕ) : ℝ)) / ((r n : ℝ) + 1)) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have hnn : 0 ≤ Real.pi * ((r n : ℝ) - ((r n - s : ℕ) : ℝ)) / ((r n : ℝ) + 1) := by
          apply div_nonneg (mul_nonneg Real.pi_pos.le _) (by positivity)
          have : ((r n - s : ℕ) : ℝ) ≤ (r n : ℝ) := by exact_mod_cast Nat.sub_le (r n) s
          linarith
        linarith [Real.pi_pos]
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsub : (r n : ℝ) - ((r n - s : ℕ) : ℝ) = (s : ℝ) := by
          have h1 : (r n - s) + s = r n := by omega
          have hc : ((r n - s : ℕ) : ℝ) + (s : ℝ) = (r n : ℝ) := by exact_mod_cast h1
          linarith
        rw [hsub]
        have h2sR : 2 * (s : ℝ) ≤ (r n : ℝ) := by exact_mod_cast h2s
        nlinarith [Real.pi_pos]
    have hsq_nn : 0 ≤ Real.sqrt (1 * ((n : ℝ) - 1)) := Real.sqrt_nonneg _
    nlinarith
  by_cases hγ0 : γ = 0
  · subst hγ0
    change Tendsto f atTop (𝓝 L)
    have hL0 : L = 0 := by simp [L]
    rw [hL0] at hup_lim ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim hnonneg hupper
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ.1 (Ne.symm hγ0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hL_pos : 0 < L := by
      dsimp [L]
      apply mul_pos (by norm_num) (Real.sqrt_pos.mpr _)
      nlinarith [hγ.2]
    have hcos_lim : Tendsto (fun m : ℕ => Real.cos (Real.pi * (s : ℝ) / ((m : ℝ) + 1)))
        atTop (𝓝 1) := by
      have harg : Tendsto (fun m : ℕ => Real.pi * (s : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp harg
    have hLcos_lim : Tendsto
        (fun m : ℕ => L * Real.cos (Real.pi * (s : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 L) := by
      simpa using tendsto_const_nhds.mul hcos_lim
    have hm_ev : ∀ᶠ m in atTop,
        2 * s ≤ m ∧ L - ε / 2 < L * Real.cos (Real.pi * (s : ℝ) / ((m : ℝ) + 1)) := by
      refine (eventually_ge_atTop (2 * s)).and ?_
      exact (tendsto_order.mp hLcos_lim).1 (L - ε / 2) (by linarith)
    obtain ⟨m, hm2s, hm_cos⟩ := hm_ev.exists
    have hr_atTop : Tendsto (fun n => (r n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n => ((r n : ℝ) / n) * (n : ℝ)) atTop atTop :=
        hlim.pos_mul_atTop hγ_pos tendsto_natCast_atTop_atTop
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      exact div_mul_cancel₀ _ hn0
    have hr_ge_m : ∀ᶠ n in atTop, m ≤ r n := by
      have h1 := (tendsto_atTop.mp hr_atTop) (m : ℝ)
      filter_upwards [h1] with n hn
      exact_mod_cast hn
    have hk_lim : Tendsto (fun n => (((r n - m : ℕ) : ℝ) + 1) / (n : ℝ)) atTop (𝓝 γ) := by
      have hshift : Tendsto (fun n => (r n : ℝ) / (n : ℝ) - ((m : ℝ) - 1) / (n : ℝ))
          atTop (𝓝 (γ - 0)) :=
        hlim.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hshift
      refine hshift.congr' ?_
      filter_upwards [hr_ge_m, eventually_ge_atTop 1] with n hrm hn1
      have hsub : ((r n - m : ℕ) : ℝ) = (r n : ℝ) - (m : ℝ) := by
        have h1 : (r n - m) + m = r n := Nat.sub_add_cancel hrm
        have hc : ((r n - m : ℕ) : ℝ) + (m : ℝ) = (r n : ℝ) := by exact_mod_cast h1
        linarith
      rw [hsub]
      ring
    have hlow_lim : Tendsto
        (fun n => 2 * Real.sqrt ((((r n - m : ℕ) : ℝ) + 1) / (n : ℝ) *
          (1 - (((r n - m : ℕ) : ℝ) + 1) / (n : ℝ))) *
          Real.cos (Real.pi * (s : ℝ) / ((m : ℝ) + 1)))
        atTop (𝓝 (L * Real.cos (Real.pi * (s : ℝ) / ((m : ℝ) + 1)))) := by
      have hcont : Continuous (fun x : ℝ => 2 * Real.sqrt (x * (1 - x))) := by fun_prop
      exact ((hcont.tendsto γ).comp hk_lim).mul tendsto_const_nhds
    have hlow_ev : ∀ᶠ n in atTop, L - ε < f n := by
      have h1 := (tendsto_order.mp hlow_lim).1 (L - ε) (by linarith)
      filter_upwards [hr, hr_ge_m, eventually_ge_atTop 1, h1] with n ⟨h2s, h1r, h2r⟩ hrm hn1 hlt_low
      have hlt : r n - s < r n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      dsimp [f]
      rw [dif_pos hlt]
      let k := r n - m
      have hkr : k + r n ≤ 2 * (r n - s) := by dsimp [k]; omega
      have hlo := jacobi_lower_bound n (r n) h1r h2r ⟨r n - s, hlt⟩ k hkr
      have hcos_eq : Real.pi * ((r n : ℝ) - ((r n - s : ℕ) : ℝ)) / ((r n : ℝ) - (k : ℝ) + 1) =
          Real.pi * (s : ℝ) / ((m : ℝ) + 1) := by
        have h1 : ((r n - s : ℕ) : ℝ) = (r n : ℝ) - (s : ℝ) := by
          have ha : (r n - s) + s = r n := by omega
          have hc : ((r n - s : ℕ) : ℝ) + (s : ℝ) = (r n : ℝ) := by exact_mod_cast ha
          linarith
        have h2 : (k : ℝ) = (r n : ℝ) - (m : ℝ) := by
          have ha : k + m = r n := Nat.sub_add_cancel hrm
          have hc : (k : ℝ) + (m : ℝ) = (r n : ℝ) := by exact_mod_cast ha
          linarith
        rw [h1, h2]
        congr 1 <;> ring
      rw [hcos_eq] at hlo
      have hkn_nn : 0 ≤ (((k : ℝ) + 1) * ((n : ℝ) - 1 - (k : ℝ))) := by
        have h1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) ≤ (n : ℝ) - 1 - (k : ℝ) := by
          have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by dsimp [k]; omega)
          linarith
        exact mul_nonneg h1 h2
      have hdiv : Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - 1 - (k : ℝ))) / (n : ℝ) =
          Real.sqrt ((((k : ℝ) + 1) / (n : ℝ)) * (1 - ((k : ℝ) + 1) / (n : ℝ))) := by
        have h1 : (((k : ℝ) + 1) / (n : ℝ)) * (1 - ((k : ℝ) + 1) / (n : ℝ)) =
            (((k : ℝ) + 1) * ((n : ℝ) - 1 - (k : ℝ))) / ((n : ℝ) ^ 2) := by
          field_simp [hn_pos.ne']
          ring
        rw [h1, Real.sqrt_div hkn_nn, Real.sqrt_sq hn_pos.le]
      have hlo_div : 2 * Real.sqrt ((((k : ℝ) + 1) / (n : ℝ)) * (1 - ((k : ℝ) + 1) / (n : ℝ))) *
          Real.cos (Real.pi * (s : ℝ) / ((m : ℝ) + 1)) ≤
          sortedEig (jacobi_isHermitian n (r n)) ⟨r n - s, hlt⟩ / (n : ℝ) := by
        rw [← hdiv]
        have hrew : 2 * (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - 1 - (k : ℝ))) / (n : ℝ)) *
            Real.cos (Real.pi * (s : ℝ) / ((m : ℝ) + 1)) =
            2 * Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - 1 - (k : ℝ))) *
            Real.cos (Real.pi * (s : ℝ) / ((m : ℝ) + 1)) / (n : ℝ) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hlo hn_pos.le
      exact lt_of_lt_of_le hlt_low hlo_div
    have hhi_ev : ∀ᶠ n in atTop, f n < L + ε := by
      have h1 := (tendsto_order.mp hup_lim).2 (L + ε) (by linarith)
      filter_upwards [hupper, h1] with n hle hlt
      exact lt_of_le_of_lt hle hlt
    have hboth := hlow_ev.and hhi_ev
    rw [Filter.eventually_atTop] at hboth
    obtain ⟨N, hN⟩ := hboth
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

end Asymptotics

end OMA.P_mo_255146_c3

theorem OMA.solution : type_of% @OMA.S_mo_255146_c3.main := by
  refine ⟨fun n r => OMA.P_mo_255146_c3.sortedEig (OMA.P_mo_255146_c3.jacobi_isHermitian n r), ?_, ?_⟩
  · intro n r hr h2r
    have hrn : r ≤ n := by omega
    refine ⟨OMA.P_mo_255146_c3.jacobi_sortedEig_strictMono n r hrn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [OMA.P_mo_255146_c3.clement_charpoly_eq_jacobi n r hrn,
        OMA.P_mo_255146_c3.charpoly_eq_prod_sortedEig (OMA.P_mo_255146_c3.jacobi_isHermitian n r)]
      simp [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    · intro z
      exact OMA.P_mo_255146_c3.kraw_formula n z r
    · intro j
      exact OMA.P_mo_255146_c3.jacobi_sortedEig_rev n r j
    · intro j
      exact OMA.P_mo_255146_c3.jacobi_cauchy_full_bounds n r hrn j
    · intro j hj
      exact OMA.P_mo_255146_c3.jacobi_upper_bound n r hr h2r j hj
    · intro j k hk
      exact OMA.P_mo_255146_c3.jacobi_lower_bound n r hr h2r j k hk
  · intro s hs r γ hγ hr hlim
    exact OMA.P_mo_255146_c3.jacobi_top_asymptotic s hs r γ hγ hr hlim
