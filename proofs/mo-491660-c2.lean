import OMAStatements.S_mo_491660_c2
import Mathlib.FieldTheory.RatFunc.Degree

open FirstOrder OMA.S_mo_491660_c2

theorem OMA.solution : type_of% @OMA.S_mo_491660_c2.main := by
  intro K _
  letI := Ring.compatibleRingOfRing K
  letI := Ring.compatibleRingOfRing (RatFunc K)
  have hn : ¬ (RatFunc K ⊨ Field.genericMonicPolyHasRoot 2) := by
    intro h
    rw [Field.realize_genericMonicPolyHasRoot] at h
    obtain ⟨x, hx⟩ := h
      ⟨Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc K),
        Polynomial.monic_X_pow_sub_C _ (by norm_num), Polynomial.natDegree_X_pow_sub_C⟩
    have he : x * x = RatFunc.X := by
      apply sub_eq_zero.mp
      simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul, pow_two] using hx
    have hx0 : x ≠ 0 := by
      intro hh
      exact RatFunc.X_ne_zero (by simpa [hh] using he.symm)
    have hd := congrArg RatFunc.intDegree he
    rw [RatFunc.intDegree_mul hx0 hx0, RatFunc.intDegree_X] at hd
    omega
  have hy : IsAlgClosed K → K ⊨ Field.genericMonicPolyHasRoot 2 := by
    intro h
    letI := h
    rw [Field.realize_genericMonicPolyHasRoot]
    rintro ⟨p, _, hd⟩
    exact IsAlgClosed.exists_root p (ne_of_gt
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)))
  exact ⟨hn, hy, fun h he => hn ((he.realize_sentence _).mp (hy h))⟩
