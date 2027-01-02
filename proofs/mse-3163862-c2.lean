import OMAStatements.S_mse_3163862_c2

open OMA.S_mse_3163862_c2

theorem OMA.solution : type_of% @OMA.S_mse_3163862_c2.main := by
  intro B
  let n : ℤ := 7 * (B : ℤ) + 5
  have hB : (0 : ℤ) ≤ (B : ℤ) := by positivity
  have hn : (4 * n + 3 - 3) / 4 = n := by omega
  refine ⟨4 * n + 3, ?_, ?_, ?_, ?_⟩
  · dsimp [n]
    omega
  · omega
  · rw [hn]
    dsimp [n]
    omega
  · rintro ⟨k, hk⟩
    simp only [satisfies, hn] at hk
    obtain ⟨_, _, _, he, _⟩ := hk
    let q := m (4 * n + 3) k
    let x := 2 * (n - k) + (n - 3 * (k + 1) + q + 1) - 3
    let y := 2 * (n - 3 * (k + 1) + q + 1) - 1
    change (n - 3 * (k + 1) + q + 1) ^ 2 =
      2 * (4 * n + 3 + 1) - 4 * k -
        (16 * k ^ 2 + (40 - 4 * q) * k - q * (4 * n + 3 + 5) + 24) at he
    have hx : x ^ 2 = y * (4 * n + 1) + 10 := by
      dsimp [x, y]
      linear_combination he
    have hmod : x ^ 2 % 7 = 3 := by
      have heq : x ^ 2 = 7 * (y * (4 * (B : ℤ) + 3) + 1) + 3 := by
        rw [hx]
        dsimp [n]
        ring
      omega
    rw [pow_two, Int.mul_emod x x] at hmod
    have hlo : 0 ≤ x % 7 := Int.emod_nonneg _ (by decide)
    have hhi : x % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
    interval_cases (x % 7) <;> norm_num at hmod
