import OMAStatements.S_oeis_a253687_c2

open OMA.S_oeis_a253687_c2
open PowerSeries

private theorem secondDiff (m : ℕ) :
    (a (m + 2) : ℤ) - 2 * a (m + 1) + a m = d (m + 2) := by
  rw [show a (m + 2) = a (m + 1) + b (m + 2) from rfl,
    show b (m + 2) = b (m + 1) + d (m + 2) from rfl,
    show a (m + 1) = a m + b (m + 1) from rfl]
  push_cast
  ring

private theorem recurrenceTail (k : ℕ) :
    (a (k + 10) : ℤ) = 2 * a (k + 9) - a (k + 8) +
      a (k + 6) - 2 * a (k + 5) + a (k + 4) := by
  have periodic : d (k + 10) = d (k + 6) := by
    unfold d
    rw [show (k + 10) % 4 = (k + 6) % 4 by omega]
    simp only [show ¬ (k + 10 < 3) by omega, show ¬ (k + 10 < 4) by omega,
      show ¬ (k + 10 < 5) by omega, show ¬ (k + 10 < 6) by omega,
      show ¬ (k + 6 < 3) by omega, show ¬ (k + 6 < 4) by omega,
      show ¬ (k + 6 < 5) by omega, show ¬ (k + 6 < 6) by omega, if_false]
  have h := secondDiff (k + 8)
  have j := secondDiff (k + 4)
  change (a (k + 10) : ℤ) - 2 * a (k + 9) + a (k + 8) = d (k + 10) at h
  change (a (k + 6) : ℤ) - 2 * a (k + 5) + a (k + 4) = d (k + 6) at j
  rw [periodic] at h
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a253687_c2.main := by
  constructor
  · set f := mk (fun n => (a n : ℤ))
    have den : ((X : ℤ⟦X⟧) - 1) ^ 3 * (X + 1) * (X ^ 2 + 1) =
        X ^ 6 - (2 * X ^ 5) + X ^ 4 - X ^ 2 + 2 * X - 1 := by ring
    have num : (X : ℤ⟦X⟧) *
        (4 * X ^ 8 - 2 * X ^ 6 - 5 * X ^ 5 - 6 * X ^ 4 - 5 * X ^ 3 -
          3 * X ^ 2 - 2 * X - 1) =
        C (4 : ℤ) * X ^ 9 - C (2 : ℤ) * X ^ 7 - C (5 : ℤ) * X ^ 6 -
          C (6 : ℤ) * X ^ 5 - C (5 : ℤ) * X ^ 4 - C (3 : ℤ) * X ^ 3 -
          C (2 : ℤ) * X ^ 2 - X := by
      simp only [map_ofNat]
      ring
    rw [den, num]
    have mul : f * (X ^ 6 - 2 * X ^ 5 + X ^ 4 - X ^ 2 + 2 * X - 1) =
        X ^ 6 * f - X ^ 5 * (2 * f) + X ^ 4 * f - X ^ 2 * f +
          X ^ 1 * (2 * f) - f := by ring
    rw [mul]
    have hf (n : ℕ) : coeff n f = (a n : ℤ) := coeff_mk _ _
    have twice (n : ℕ) : coeff n (2 * f) = 2 * (a n : ℤ) := by
      rw [show (2 : ℤ⟦X⟧) = C (2 : ℤ) by norm_num, coeff_C_mul, hf]
    ext n
    simp only [map_sub, map_add, coeff_X_pow_mul', coeff_C_mul_X_pow, coeff_X, twice, hf]
    obtain hn | hn := Nat.lt_or_ge n 10
    · interval_cases n <;> norm_num [a, b, d]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      have hh := recurrenceTail k
      simp only [if_pos (show 6 ≤ k + 10 by omega), if_pos (show 5 ≤ k + 10 by omega),
        if_pos (show 4 ≤ k + 10 by omega), if_pos (show 2 ≤ k + 10 by omega),
        if_pos (show 1 ≤ k + 10 by omega),
        if_neg (show k + 10 ≠ 9 by omega), if_neg (show k + 10 ≠ 7 by omega),
        if_neg (show k + 10 ≠ 6 by omega), if_neg (show k + 10 ≠ 5 by omega),
        if_neg (show k + 10 ≠ 4 by omega), if_neg (show k + 10 ≠ 3 by omega),
        if_neg (show k + 10 ≠ 2 by omega), if_neg (show k + 10 ≠ 1 by omega)]
      rw [show k + 10 - 6 = k + 4 by omega, show k + 10 - 5 = k + 5 by omega,
        show k + 10 - 4 = k + 6 by omega, show k + 10 - 2 = k + 8 by omega,
        show k + 10 - 1 = k + 9 by omega]
      linarith
  · intro n hn
    rcases hn with rfl | hn
    · norm_num [a, b, d]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      rw [show k + 10 - 6 = k + 4 by omega, show k + 10 - 5 = k + 5 by omega,
        show k + 10 - 4 = k + 6 by omega, show k + 10 - 2 = k + 8 by omega,
        show k + 10 - 1 = k + 9 by omega]
      exact recurrenceTail k
