import OMAStatements.S_mo_430644_c2

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_430644_c2.main := by
  constructor
  · intro R _ t m a b c
    let A : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
      Matrix.of fun i k => Fin.lastCases 0 (fun j => a j i) k
    let B : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
      Matrix.of fun k j => Fin.lastCases 0 (fun l => b l (c j)) k
    have hmul : Matrix.of (fun i j => ∑ k, a k i * b k (c j)) = A * B := by
      ext i j
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hA : A.det = 0 := by
      rw [Matrix.det_apply]
      apply Finset.sum_eq_zero
      intro p _
      have hp : (∏ i, A (p i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (Fin.last t)) (by simp [A])
      simp [hp]
    rw [hmul, Matrix.det_mul, hA, zero_mul]
  · intro t
    let I : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ := 1
    refine ⟨fun k i => I i k, fun k j => I k j, ?_⟩
    change (I * I).det = 1
    simp [I]
