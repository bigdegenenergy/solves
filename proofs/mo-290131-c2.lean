import OMAStatements.S_mo_290131_c2

open OMA.S_mo_290131_c2

theorem OMA.solution : type_of% @OMA.S_mo_290131_c2.main := by
  intro G _ V _ _ _ ρ
  constructor
  · intro h
    have ht : (Module.finrank ℂ V : ℂ) =
        (Module.finrank ℂ V : ℂ) * (Module.finrank ℂ V : ℂ) := by
      simpa [LinearMap.trace_one] using h 1 1
    have hz : (Module.finrank ℂ V : ℂ) * ((Module.finrank ℂ V : ℂ) - 1) = 0 := by
      rw [mul_sub, mul_one, ← ht, sub_self]
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact (Nat.cast_eq_zero.mp h0).le.trans (Nat.zero_le 1)
    · exact (Nat.cast_eq_one.mp (sub_eq_zero.mp h1)).le
  · intro h a b
    let e := Module.finBasis ℂ V
    haveI : Subsingleton (Fin (Module.finrank ℂ V)) := by
      constructor
      intro i j
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    rw [map_mul]
    simp only [LinearMap.trace_eq_matrix_trace ℂ e, LinearMap.toMatrix_mul, Matrix.trace]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Subsingleton.elim j i]
