import OMAStatements.S_oeis_a072251_c2

open OMA.S_oeis_a072251_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a072251_c2.main := by
  let P (n : ℕ) : Prop :=
    3 * a n + 1 = (23 - 6 * (n : ℤ)) * 2 ^ (2 * n + 1)
  have triple (n : ℕ) : P n ∧ P (n + 1) ∧ P (n + 2) := by
    induction n with
    | zero => norm_num [P, a]
    | succ n ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      refine ⟨h1, h2, ?_⟩
      change P (n + 3)
      dsimp only [P] at h0 h1 h2 ⊢
      have power (k : ℕ) :
          (2 : ℤ) ^ (2 * (n + k) + 1) =
            2 ^ (2 * n + 1) * 2 ^ (2 * k) := by
        rw [show 2 * (n + k) + 1 = (2 * n + 1) + 2 * k by omega, pow_add]
      rw [power 1] at h1
      rw [power 2] at h2
      rw [power 3, a]
      push_cast at h1 h2 ⊢
      linear_combination 9 * h2 - 24 * h1 + 16 * h0
  exact fun n => (triple n).1
