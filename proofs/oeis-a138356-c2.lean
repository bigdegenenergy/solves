import OMAStatements.S_oeis_a138356_c2

open OMA.S_oeis_a138356_c2 hiding spectrum
open MeasureTheory Polynomial Real intervalIntegral
open scoped ComplexConjugate

noncomputable section

private theorem phase_mul (x : ℝ) : phase x * conj (phase x) = 1 := by
  apply Complex.ext
  · simpa [phase, Complex.mul_re, Complex.mul_im, pow_two, Complex.cos_ofReal_re, Complex.sin_ofReal_re] using Real.cos_sq_add_sin_sq x
  · simp [phase, Complex.mul_im]
    ring

private theorem torus_mem (x y : ℝ) :
    torus x y ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ ∧
    torus x y ∈ Matrix.symplecticGroup (Fin 2) ℂ := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    unfold torus
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal']
    convert Matrix.diagonal_one using 2
    funext i
    rcases i with i | i <;> fin_cases i <;>
      simp [Function.comp_def, phase_mul, show ∀ z : ℝ, conj (phase z) * phase z = 1
        from fun z => (mul_comm _ _).trans (phase_mul z)]
  · rw [SymplecticGroup.mem_iff]
    unfold torus
    rw [Matrix.diagonal_transpose]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.J, Matrix.fromBlocks,
        Matrix.one_apply, phase_mul, show ∀ z : ℝ, conj (phase z) * phase z = 1
          from fun z => (mul_comm _ _).trans (phase_mul z), ← mul_assoc, mul_right_comm]

private theorem middle (x y : ℝ) :
    OMA.S_oeis_a138356_c2.spectrum x y 2 = 2 + (2 * cos x) * (2 * cos y) := by
  unfold OMA.S_oeis_a138356_c2.spectrum torus
  rw [Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp only [Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Fin.val_two]
  have pair (z : ℝ) :
      (X - C (phase z)) * (X - C (conj (phase z))) =
        X ^ 2 - C (↑(2 * cos z) : ℂ) * X + 1 := by
    have hs : phase z + conj (phase z) = (↑(2 * cos z) : ℂ) := by
      apply Complex.ext <;> simp [phase] <;> ring
    rw [← hs, map_add]
    have hm := congrArg (C : ℂ → ℂ[X]) (phase_mul z)
    rw [map_mul, map_one] at hm
    linear_combination hm
  rw [show ∀ A B D E : ℂ[X], A * B * (D * E) = A * D * (B * E) by
    intros; ring, pair, pair]
  rw [show ∀ U V : ℂ[X], (X ^ 2 - U * X + 1) * (X ^ 2 - V * X + 1) =
      X ^ 4 - (U + V) * X ^ 3 + (X ^ 2 + X ^ 2 + U * (V * X ^ 2)) -
        (U + V) * X + 1 by intros; ring]
  simp only [add_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_one, coeff_X]
  norm_num [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re] <;> ring

private def moments (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..π, (2 * cos x) ^ n * w x

private theorem moments_cont (n : ℕ) : Continuous (fun x : ℝ => (2 * cos x) ^ n * w x) := by
  unfold w
  fun_prop

private def raw (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..π, cos x ^ n

private theorem raw_step (n : ℕ) : (n + 2 : ℝ) * raw (n + 2) = (n + 1 : ℝ) * raw n := by
  have h := integral_cos_pow_aux (a := (0 : ℝ)) (b := π) n
  simp only [sin_zero, sin_pi, mul_zero, sub_self, zero_add] at h
  unfold raw
  linarith

private theorem raw_even (k : ℕ) : (2 : ℝ) ^ (2 * k) * raw (2 * k) = π * k.centralBinom := by
  induction k with
  | zero => simp [raw]
  | succ k ih =>
    rw [Nat.mul_succ, pow_add]
    have h := raw_step (2 * k)
    have hc := congrArg (fun n : ℕ => (n : ℝ)) (Nat.succ_mul_centralBinom_succ k)
    push_cast at h hc
    apply (mul_right_inj' (show (k : ℝ) + 1 ≠ 0 by positivity)).mp
    push_cast
    linear_combination (2 : ℝ) ^ (2 * k) * 2 * h +
      2 * (2 * (k : ℝ) + 1) * ih - π * hc

private theorem raw_odd (k : ℕ) : raw (2 * k + 1) = 0 := by
  induction k with
  | zero => simp [raw]
  | succ k ih =>
    have h := raw_step (2 * k + 1)
    rw [ih, mul_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact ((by positivity : 0 < ((2 * k + 1 : ℕ) : ℝ) + 2).ne' h).elim
    · rwa [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega]

private theorem moments_raw (n : ℕ) :
    (n + 2 : ℝ) * moments n = (2 / π) * 2 ^ n * raw n := by
  have h := raw_step n
  have hform (x : ℝ) : (2 * cos x) ^ n * w x =
      (2 / π * 2 ^ n) * (cos x ^ n - cos x ^ (n + 2)) := by
    rw [w, mul_pow, pow_add, Real.sin_sq]
    ring
  unfold moments
  simp_rw [hform]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
  · change (n + 2 : ℝ) * (2 / π * 2 ^ n * (raw n - raw (n + 2))) = _
    linear_combination -(2 / π * 2 ^ n) * h
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

private theorem moments_value (n : ℕ) : moments n = (c n : ℝ) := by
  have h := moments_raw n
  apply (mul_right_inj' (show (n : ℝ) + 2 ≠ 0 by positivity)).mp
  rw [h, c]
  split_ifs with hn
  · have hk : n = 2 * (n / 2) := by omega
    conv_lhs => rw [mul_assoc, hk, raw_even]
    have hc := congrArg (fun k : ℕ => (k : ℝ)) (succ_mul_catalan_eq_centralBinom (n / 2))
    push_cast at hc ⊢
    rw [← hc]
    rw [show (n : ℝ) = 2 * (↑(n / 2) : ℝ) by exact_mod_cast hk]
    field_simp [Real.pi_ne_zero]
  · have hk : n = 2 * (n / 2) + 1 := by omega
    rw [show raw n = 0 from hk.symm ▸ raw_odd (n / 2)]
    simp

private def term (i : ℕ) (x : ℝ) : ℝ := (2 * cos x) ^ i * w x

private theorem term_cont (i : ℕ) : Continuous (term i) := moments_cont i

private def innerMoment (i : ℕ) (x : ℝ) : ℝ :=
    term (i + 2) x * moments i + term i x * moments (i + 2) -
      2 * (term (i + 1) x * moments (i + 1))

private theorem inner_cont (i : ℕ) : Continuous (innerMoment i) := by
  unfold innerMoment
  (unfold term w; fun_prop)

private theorem inner_eq (i : ℕ) (x : ℝ) :
    (∫ y in (0 : ℝ)..π,
      (2 * cos x) ^ i * (2 * cos y) ^ i *
        (2 * cos x - 2 * cos y) ^ 2 * w x * w y) = innerMoment i x := by
  have hp (y : ℝ) :
      (2 * cos x) ^ i * (2 * cos y) ^ i * (2 * cos x - 2 * cos y) ^ 2 * w x * w y =
      term (i + 2) x * term i y + term i x * term (i + 2) y -
        (2 * term (i + 1) x) * term (i + 1) y := by
    simp only [term, pow_add]
    ring
  simp_rw [hp]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, innerMoment, moments, term, mul_assoc]
  all_goals apply Continuous.intervalIntegrable <;> (unfold term w; fun_prop)

private theorem outer_eq (i : ℕ) :
    (∫ x in (0 : ℝ)..π, innerMoment i x) =
      2 * (moments i * moments (i + 2) - moments (i + 1) ^ 2) := by
  unfold innerMoment
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    change moments (i + 2) * moments i + moments i * moments (i + 2) -
      2 * (moments (i + 1) * moments (i + 1)) = _
    ring
  all_goals apply Continuous.intervalIntegrable <;> (unfold term w; fun_prop)

private theorem weyl_value (n : ℕ) :
    weyl (fun x y => OMA.S_oeis_a138356_c2.spectrum x y 2 ^ n) = (a n : ℝ) := by
  simp only [middle]
  unfold weyl a
  push_cast
  let b (i : ℕ) : ℝ := (n.choose i : ℝ) * 2 ^ (n - i)
  let P (i : ℕ) (x y : ℝ) : ℝ :=
    (2 * cos x) ^ i * (2 * cos y) ^ i * (2 * cos x - 2 * cos y) ^ 2 * w x * w y
  have hexp (x y : ℝ) :
      (2 + 2 * cos x * (2 * cos y)) ^ n * (2 * cos x - 2 * cos y) ^ 2 * w x * w y =
        ∑ i ∈ Finset.range (n + 1), b i * P i x y := by
    rw [add_comm (2 : ℝ) _, add_pow]
    simp only [Finset.sum_mul, mul_pow]
    apply Finset.sum_congr rfl
    intro i hi
    unfold b P
    ring
  have he (x : ℝ) : (∫ y in (0 : ℝ)..π, ∑ i ∈ Finset.range (n + 1), b i * P i x y) =
      ∑ i ∈ Finset.range (n + 1), b i * innerMoment i x := by
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul, P, inner_eq]
    · intro i hi
      apply Continuous.intervalIntegrable
      unfold P w
      fun_prop
  simp_rw [hexp, he]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, outer_eq, moments_value, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    unfold b
    ring
  · intro i hi
    exact ((inner_cont i).const_mul (b i)).intervalIntegrable _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a138356_c2.main := by
  refine ⟨torus_mem, weyl_value, ?_⟩
  rintro ⟨S, hS, hs⟩
  refine ⟨S, hS, fun f hf hgen n => ?_⟩
  have h := hs f hf hgen (fun v : Fin 5 → ℝ => v 2 ^ n)
    ((continuous_apply 2).pow n)
  simpa only [weyl_value] using h
