import OMAStatements.S_mo_67270_c2

open OMA.S_mo_67270_c2 Matrix

private theorem blockCriterion {k : Type} [Field k] {n : ℕ}
    (R : Matrix (Fin n) (Tail n) k) (S : Matrix (Tail n) (Fin n) k)
    (T : Matrix (Tail n) (Tail n) k) :
    (fromBlocks (0 : Block k n) R S T).det = 0 ↔ test R S T := by
  classical
  let U := fromBlocks (0 : Block k n) R S T
  have split (x : Fin n → k) (y : Tail n → k) :
      U.mulVec (Sum.elim x y) = Sum.elim (R.mulVec y) (S.mulVec x + T.mulVec y) := by
    ext i
    cases i <;> simp [U, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have kernel : U.det = 0 ↔ ∃ z, z ≠ 0 ∧ U.mulVec z = 0 := by
    exact Matrix.exists_mulVec_eq_zero_iff.symm
  rw [kernel]
  constructor
  · rintro ⟨z, hn, hz⟩
    let x : Fin n → k := z ∘ Sum.inl
    let y : Tail n → k := z ∘ Sum.inr
    have hxy : Sum.elim x y = z := by
      funext i
      cases i <;> rfl
    have hz' := (split x y).symm.trans ((congrArg U.mulVec hxy).trans hz)
    have hyR : R.mulVec y = 0 := by
      funext i
      exact congrFun hz' (Sum.inl i)
    have hST : S.mulVec x + T.mulVec y = 0 := by
      funext i
      exact congrFun hz' (Sum.inr i)
    by_cases hy : y = 0
    · left
      refine ⟨x, ?_, by simpa [hy] using hST⟩
      intro hx
      apply hn
      rw [← hxy, hx, hy]
      funext i
      cases i <;> rfl
    · right
      refine ⟨y, hy, hyR, -x, ?_⟩
      rw [mulVec_neg]
      exact (eq_neg_of_add_eq_zero_right hST).symm
  · intro ht
    rcases ht with ⟨x, hx, hS⟩ | ⟨y, hy, hR, x, hS⟩
    · refine ⟨Sum.elim x 0, ?_, ?_⟩
      · intro h
        apply hx
        funext i
        exact congrFun h (Sum.inl i)
      · rw [split, hS]
        simp
    · refine ⟨Sum.elim (-x) y, ?_, ?_⟩
      · intro h
        apply hy
        funext i
        exact congrFun h (Sum.inr i)
      · rw [split, hR, mulVec_neg, hS, neg_add_cancel]
        funext i
        cases i <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_67270_c2.main := by
  intro k _ n _ A B C E F J _ _ _ _ _ _
  constructor
  · intro D G H K L M _ _ _ _ _ _
    exact blockCriterion _ _ _
  · exact blockCriterion _ _ _
