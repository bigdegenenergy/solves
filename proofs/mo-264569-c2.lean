import OMAStatements.S_mo_264569_c2

open OMA.S_mo_264569_c2
open scoped Matrix BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_264569_c2.main := by
  classical
  intro L R _ _ _ _ E
  let B := biadjacency E
  let A := common E
  have hgram : A = B * Bᴴ := by
    ext i k
    simp only [A, B, common, biadjacency, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial]
    calc
      _ = ∑ j ∈ Finset.univ.filter (fun j => E i j ∧ E k j), (1 : ℝ) := by simp
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hi : E i j <;> by_cases hk : E k j <;> simp [hi, hk]
  have hH : A.IsHermitian := by
    rw [hgram]
    exact Matrix.isHermitian_mul_conjTranspose_self B
  have hr : A.rank = B.rank := by
    rw [hgram]
    exact Matrix.rank_self_mul_conjTranspose B
  have hn : B.rank ≤ Fintype.card L := Matrix.rank_le_card_height B
  let s := Finset.univ.filter (fun i => hH.eigenvalues i ≠ 0)
  have hs : s.card = B.rank := by
    rw [← hr, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have ht : (∑ i, A i i) = ∑ i, hH.eigenvalues i := hH.trace_eq_sum_eigenvalues
  have hw : (∑ i, ∑ k, (A i k) ^ 2) = ∑ i, (hH.eigenvalues i) ^ 2 := by
    calc
      _ = (A * A).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        have h := hH.apply i k
        rw [star_trivial] at h
        rw [h]
      _ = _ := by
        conv_lhs => rw [hH.spectral_theorem, ← map_mul]
        rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
          one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        simp [RCLike.ofReal_real_eq_id, pow_two]
  have hb : (∑ i, A i i) ^ 2 ≤ (B.rank : ℝ) * (∑ i, ∑ k, (A i k) ^ 2) := by
    have he : (∑ i ∈ s, (hH.eigenvalues i) ^ 2) =
        ∑ i, (hH.eigenvalues i) ^ 2 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun i _ => by by_cases h : hH.eigenvalues i = 0 <;> simp [h])
    have hf : (∑ i ∈ s, hH.eigenvalues i) = ∑ i, hH.eigenvalues i :=
      Finset.sum_filter_ne_zero Finset.univ
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) hH.eigenvalues
    simpa [hf, he, hs, ht, hw] using hcs
  refine ⟨?_, hb, ?_⟩
  · change B.rank = Fintype.card L ↔ (0 : ℝ) ∉ spectrum ℝ A
    rw [← hs, hH.spectrum_real_eq_range_eigenvalues]
    change (Finset.univ.filter (fun i => hH.eigenvalues i ≠ 0)).card =
      Finset.univ.card ↔ (0 : ℝ) ∉ Set.range hH.eigenvalues
    rw [Finset.card_filter_eq_iff]
    simp
  · intro h
    by_contra hne
    have hlt : B.rank < Fintype.card L := lt_of_le_of_ne hn hne
    have hc : (B.rank : ℝ) + 1 ≤ (Fintype.card L : ℝ) := by
      exact_mod_cast hlt
    have hnonneg : 0 ≤ ∑ i, ∑ k, (A i k) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
    exact (not_lt_of_ge (hb.trans (mul_le_mul_of_nonneg_right (by linarith) hnonneg))) h
