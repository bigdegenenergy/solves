import OMAStatements.S_oeis_a142240_c2

open OMA.S_oeis_a142240_c2

private def level (m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => level m n 0
  | n + 1, k + 1 =>
      (m * (n - k) + 1) * level m n k +
      (m * (k + 1) + 1) * level m n (k + 1)

theorem OMA.solution : type_of% @OMA.S_oeis_a142240_c2.main := by
  have outside (m n k : ℕ) (h : n < k) : level m n k = 0 := by
    induction n generalizing k with
    | zero =>
      have hk : k ≠ 0 := by omega
      simp [level, hk]
    | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
        have h₁ : n < k := by omega
        have h₂ : n < k + 1 := by omega
        simp [level, ih k h₁, ih (k + 1) h₂]
  have edges (m n : ℕ) : level m n 0 = 1 ∧ level m n n = 1 := by
    induction n with
    | zero => simp [level]
    | succ n ih =>
      exact ⟨by simpa only [level] using ih.1, by
        simp [level, ih.2, outside m n (n + 1) (by omega)]⟩
  have diag (m n : ℕ) : diagonal m n = 2 + m * n := by
    by_cases hm : m = 0
    · subst m
      simp [diagonal, entry]
    · have hn : m + n ≠ 0 := by omega
      have hs : m + n - m = n := by omega
      simp [diagonal, entry, hm, hn, hs]
  have base (m : ℕ) : rowSum (level m) 0 = 1 := by
    simp [rowSum, level]
  have grow (m n : ℕ) :
      rowSum (level m) (n + 1) = (2 + m * n) * rowSum (level m) n := by
    let a : ℕ → ℕ
      | 0 => 0
      | k + 1 => (m * (n - k) + 1) * level m n k
    let b (k : ℕ) := (m * k + 1) * level m n k
    have split (k : ℕ) : level m (n + 1) k = a k + b k := by
      cases k <;> simp [level, a, b]
    have sum_a :
        (∑ k ∈ Finset.range (n + 2), a k) =
          ∑ k ∈ Finset.range (n + 1), (m * (n - k) + 1) * level m n k := by
      rw [Finset.sum_range_succ']
      simp [a]
    have sum_b :
        (∑ k ∈ Finset.range (n + 2), b k) =
          ∑ k ∈ Finset.range (n + 1), b k := by
      rw [Finset.sum_range_succ]
      simp [b, outside m n (n + 1) (by omega)]
    unfold rowSum
    simp_rw [split]
    rw [Finset.sum_add_distrib, sum_a, sum_b, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    have hsub : n - k + k = n := Nat.sub_add_cancel hkn
    dsimp [b]
    rw [← Nat.add_mul]
    congr 1
    have hm := congrArg (fun t => m * t) hsub
    rw [Nat.mul_add] at hm
    omega
  have row_two (m : ℕ) : rowSum (level m) 2 = 4 + 2 * m := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, grow, show (1 : ℕ) = 0 + 1 by rfl, grow, base]
    simp
    <;> ring
  refine ⟨level, ?_, ?_⟩
  · intro m p h
    have hh := congrFun h 2
    change rowSum (level m) 2 = rowSum (level p) 2 at hh
    rw [row_two, row_two] at hh
    omega
  · intro m
    refine ⟨⟨edges m, outside m, ?_⟩, base m, ?_⟩
    · intro n k _
      rfl
    · have pos (n : ℕ) : 0 < rowSum (level m) n := by
        induction n with
        | zero => rw [base]; decide
        | succ n ih =>
          rw [grow]
          exact Nat.mul_pos (by omega) ih
      intro n
      refine ⟨pos n, by rw [diag, grow], ?_⟩
      rw [diag, diag, Nat.mul_add]
      simp
      <;> omega
