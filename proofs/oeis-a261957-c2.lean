import OMAStatements.S_oeis_a261957_c2

open OMA.S_oeis_a261957_c2 PowerSeries

private def gain (n : ℕ) : ℕ := if n % 2 = 0 then 24 else 54

private def base (n : ℕ) : ℕ :=
  if n % 8 = 0 then 12 else if n % 8 = 1 then 24 else
  if n % 8 = 2 then 18 else if n % 8 = 3 then 36 else
  if n % 8 = 4 then 33 else if n % 8 = 5 then 57 else
  if n % 8 = 6 then 45 else 81

private theorem closed (n : ℕ) : a (n + 5) = base n + n / 8 * gain n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 8
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
      change a (k + 7) = base (k + 2) + (k + 2) / 8 * gain (k + 2)
      rw [a, ih k (by omega)]
      have hk : k % 8 < 8 := Nat.mod_lt _ (by decide)
      have hr : (k + 2) % 8 = (k % 8 + 2) % 8 := by omega
      have hs : (k + 7) % 8 = (k % 8 + 7) % 8 := by omega
      have hp : k % 2 = k % 8 % 2 := by omega
      have hp' : (k + 2) % 2 = (k % 8 + 2) % 2 := by omega
      interval_cases h : k % 8 <;>
        norm_num [base, gain, hr, hs, hp, hp', h] <;> omega

private theorem shift (n : ℕ) : a (n + 8 + 5) = a (n + 5) + gain n := by
  rw [closed, closed]
  have hm : (n + 8) % 8 = n % 8 := by omega
  have hp : (n + 8) % 2 = n % 2 := by omega
  have hq : (n + 8) / 8 = n / 8 + 1 := by omega
  simp [base, gain, hm, hp, hq, Nat.add_mul, Nat.add_assoc]
  split <;> simp_all

private theorem recurrence (n : ℕ) (hn : 14 < n) :
    (a n : ℤ) = a (n - 2) + a (n - 8) - a (n - 10) := by
  have h₁ := shift (n - 13)
  have h₂ := shift (n - 15)
  rw [show n - 13 + 8 + 5 = n by omega, show n - 13 + 5 = n - 8 by omega] at h₁
  rw [show n - 15 + 8 + 5 = n - 2 by omega, show n - 15 + 5 = n - 10 by omega] at h₂
  have hg : gain (n - 13) = gain (n - 15) := by
    unfold gain
    rw [show (n - 13) % 2 = (n - 15) % 2 by omega]
  omega

private theorem coeff_shift (f : ℤ⟦X⟧) (n k : ℕ) :
    coeff n (f * X ^ k) = if k ≤ n then coeff (n - k) f else 0 := by
  by_cases h : k ≤ n
  · rw [if_pos h]
    conv_lhs => rw [show n = n - k + k by omega]
    simp [PowerSeries.coeff_mul_X_pow]
  · rw [if_neg h]
    simp [PowerSeries.coeff_mul_X_pow', h]

theorem OMA.solution : type_of% @OMA.S_oeis_a261957_c2.main := by
  refine ⟨recurrence, ?_⟩
  change mk (fun n => (a n : ℤ)) * _ = _
  rw [show (X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) =
    (1 - X ^ 2 - X ^ 8 + X ^ 10 : ℤ⟦X⟧) by ring]
  rw [show -(3 * X ^ 14 + 9 * X ^ 13 - 9 * X ^ 12 - 3 * X ^ 11 - 13 * X ^ 10 -
      12 * X ^ 9 - 11 * X ^ 8 - 6 * X ^ 7 - 15 * X ^ 4 - 9 * X ^ 3 -
      8 * X ^ 2 - 3 * X - 1 : ℤ⟦X⟧) =
    1 + 3 • X + 8 • X ^ 2 + 9 • X ^ 3 + 15 • X ^ 4 + 6 • X ^ 7 +
      11 • X ^ 8 + 12 • X ^ 9 + 13 • X ^ 10 + 3 • X ^ 11 + 9 • X ^ 12 -
      9 • X ^ 13 - 3 • X ^ 14 by push_cast; simp only [nsmul_eq_mul]; ring]
  apply PowerSeries.ext
  intro n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, map_nsmul, coeff_shift, coeff_mk,
    coeff_X_pow, coeff_X, coeff_one]
  by_cases hn : 14 < n
  · simp (disch := omega) only [if_pos, if_neg, nsmul_zero, add_zero, sub_zero]
    linarith [recurrence n hn]
  · interval_cases n <;> norm_num [a]
