import OMAStatements.S_oeis_a230370_c2

open OMA.S_oeis_a230370_c2 PowerSeries Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a230370_c2.main) := by
  intro h
  rw [show ((1 - X) * (1 - X ^ 2) ^ 2 : PowerSeries ℤ) =
      1 - X - 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 - X ^ 5 by ring] at h
  have hc := congrArg (PowerSeries.coeff 7) h
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_one, map_add, map_sub,
    ← mul_assoc, ← pow_add] at hc
  have a0 : a 0 = 0 := by decide
  have a1 : a 1 = 0 := by decide
  have a2 : a 2 = 0 := by decide
  have a3 : a 3 = 3 := by decide
  have a4 : a 4 = 6 := by decide
  have a5 : a 5 = 13 := by decide
  have a6 : a 6 = 19 := by decide
  have a7 : a 7 = 30 := by decide
  simp only [← map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ)] at hc
  norm_num [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X,
    PowerSeries.coeff_C, Finset.Nat.antidiagonal_succ, a0, a1, a2, a3, a4, a5, a6, a7] at hc
  have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
  have h3 : (3 : PowerSeries ℤ) = C 3 := by simp
  have h9 : (9 : PowerSeries ℤ) = C 9 := by simp
  simp only [h2, h3, h9, coeff_C, constantCoeff_C] at hc
  norm_num at hc
