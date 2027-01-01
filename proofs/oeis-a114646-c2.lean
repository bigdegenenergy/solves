import OMAStatements.S_oeis_a114646_c2

open OMA.S_oeis_a114646_c2 Finset

private def mat (n : ℕ) (f : ℕ → ℕ → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => f i j

private def b (n i j : ℕ) : ℚ :=
  (if i = j then (if i+1 = n then 1 else 2) else 0) -
  (if i-1 = j then (if i = 0 then 0 else 1) else 0) -
  (if i+1 = j then 1 else 0)

private def diffRow (n : ℕ) (f : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  (if i+1 = n then 1 else 2) * f i j -
  (if i = 0 then 0 else 1) * f (i-1) j -
  (if i+1 < n then f (i+1) j else 0)

private theorem action (n : ℕ) (f : ℕ → ℕ → ℚ) :
    mat n (b n) * mat n f = mat n (diffRow n f) := by
  ext i j
  change (∑ k : Fin n, b n i k * f k j) = diffRow n f i j
  rw [Fin.sum_univ_eq_sum_range (fun k => b n i k * f k j)]
  simp only [b, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_range,
    if_pos i.isLt, if_pos (show i.val - 1 < n by omega), one_mul, diffRow]

private theorem inverse (n : ℕ) : (M n)⁻¹ = mat n (b n) := by
  apply Matrix.inv_eq_left_inv
  change mat n (b n) * mat n (fun i j => (min (i+1) (j+1) : ℕ)) = 1
  rw [action]
  ext i j
  simp only [mat, Matrix.of_apply, diffRow, Matrix.one_apply, ← Fin.val_inj]
  split_ifs <;> first | omega | (rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]; norm_cast; omega)

private def diag4 (n i : ℕ) : ℚ :=
  diffRow n (diffRow n (diffRow n (b n))) i i

private theorem tr (n : ℕ) : a n = ∑ i ∈ range n, diag4 n i := by
  unfold a
  rw [inverse, show 4 = (3:ℕ)+1 by rfl, pow_succ', pow_succ' _ 2, pow_succ' _ 1, pow_one,
    action, action, action, Matrix.trace]
  exact Fin.sum_univ_eq_sum_range (diag4 n) n

private theorem diagFormula (n i : ℕ) (hn : 2 ≤ n) (hi : i < n) :
    diag4 n i = 70 - (if 0 = i then 28 else 0) - (if 1 = i then 1 else 0) -
      (if n-2 = i then 8 else 0) - (if n-1 = i then 56 else 0) := by
  rcases lt_trichotomy i 1 with h | h | h <;>
    rcases lt_trichotomy (i+2) n with g | g | g <;>
    first | omega | (simp (disch := omega) only [diag4, diffRow, b, if_pos, if_neg, zero_mul,
        mul_zero, sub_zero, one_mul]; norm_num)

private theorem formula (n : ℕ) (hn : 2 ≤ n) : a n = 70*n - 93 := by
  rw [tr]
  have h := sum_congr (rfl : range n = range n) (fun i hi => diagFormula n i hn (mem_range.mp hi))
  rw [h]
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq,
    mem_range, if_pos (show 0 < n by omega), if_pos (show 1 < n by omega),
    if_pos (show n-2 < n by omega), if_pos (show n-1 < n by omega)]
  ring

private theorem recurrence (n : ℕ) (hn : 4 ≤ n) :
    a n = 2*a (n-1) - a (n-2) := by
  rw [formula n (by omega), formula (n-1) (by omega), formula (n-2) (by omega),
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  ring

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a114646_c2.main := by
  have h0 : a 0 = 0 := by simp [tr]
  have h1 : a 1 = 1 := by norm_num [tr, diag4, diffRow, b]
  have h2 : a 2 = 47 := by norm_num [formula 2 (by decide)]
  have h3 : a 3 = 117 := by norm_num [formula 3 (by decide)]
  refine ⟨?_, h1, h2, h3, recurrence⟩
  let A := PowerSeries.mk a
  have h : A - (A * X^1 + A * X^1) + A * X^2 =
      X^1 + (45:ℕ) • X^2 + (24:ℕ) • X^3 := by
    ext n
    simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, A, coeff_mk]
    by_cases hn : 4 ≤ n
    · rw [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
        if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega),
        if_neg (show n ≠ 3 by omega), recurrence n hn]
      ring
    · interval_cases n <;> norm_num [h0, h1, h2, h3]
  simp only [nsmul_eq_mul] at h
  change A * (1 - X)^2 = X * (1 + 45*X + 24*X^2)
  push_cast at h
  linear_combination h
