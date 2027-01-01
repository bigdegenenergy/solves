import OMAStatements.S_oeis_a100682_c2

-- Credit: @mjkang-estrella (counterexample), @bigdegenenergy (previous proof)
-- Source: https://oeis.org/A100682
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/426292

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a100682_c2.main) := by
  intro h
  let n : ℕ := 634027531
  have equal := h n (by decide)
  have fourth (a : ℝ) (ha : 0 ≤ a) : (a ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  -- The same integer lies strictly above the first floor and below or at the second.
  have low : ⌊(n.choose 4 : ℝ) ^ ((1 : ℝ) / 4)⌋ < 286454273 := by
    apply Int.floor_lt.mpr
    apply (pow_lt_pow_iff_left₀ (n := 4) (by positivity) (by positivity) (by decide)).mp
    rw [fourth _ (by positivity)]
    norm_num [n, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  have high : (286454273 : ℤ) ≤ ⌊((n : ℝ) - 3 / 2) / (24 : ℝ) ^ ((1 : ℝ) / 4)⌋ := by
    apply Int.le_floor.mpr
    apply (le_div_iff₀ (by positivity)).mpr
    apply (pow_le_pow_iff_left₀ (n := 4) (by positivity) (by norm_num [n]) (by decide)).mp
    rw [mul_pow, fourth _ (by positivity)]
    norm_num [n]
  exact (not_lt_of_ge (equal ▸ high)) low
