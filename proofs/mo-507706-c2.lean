import OMAStatements.S_mo_507706_c2

open OMA.S_mo_507706_c2 MvPolynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_507706_c2.main := by
  classical
  intro V _ G
  let Q := MvPolynomial V (ZMod 3) ⧸ colIdeal G
  let q : MvPolynomial V (ZMod 3) →+* Q := Ideal.Quotient.mk _
  let c : ZMod 3 →+* Q := q.comp C
  let t : V → Q := fun v => q (X v)
  have ht (v : V) : t v ^ 3 = t v := by
    apply sub_eq_zero.mp
    change q (X v) ^ 3 - q (X v) = 0
    rw [← map_pow, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨v, rfl⟩))
  have hc : (3 : Q) = 0 := by
    calc
      (3 : Q) = c (3 : ZMod 3) := by rw [map_ofNat]
      _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, map_zero]
  have hcube (a : ZMod 3) : a ^ 3 = a := by
    revert a
    decide
  let d (v : V) (a : ZMod 3) : Q := 1 - (t v - c a) ^ 2
  have hd (v : V) (a : ZMod 3) : t v * d v a = c a * d v a := by
    have ha : (c a) ^ 3 = c a := by rw [← map_pow, hcube]
    have h : (t v - c a)^3 = t v - c a := by
      calc
        _ = t v ^ 3 - (c a)^3 - 3 * t v ^ 2 * c a + 3 * t v * (c a)^2 := by ring
        _ = _ := by rw [hc, ht, ha]; ring
    calc
      _ = c a * d v a + ((t v - c a) - (t v - c a)^3) := by dsimp [d]; ring
      _ = _ := by rw [h, sub_self, add_zero]
  have hs (v : V) : ∑ a : ZMod 3, d v a = 1 := by
    change ∑ a : Fin 3, d v a = 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (1 - (t v - c 0)^2) + ((1 - (t v - c 1)^2) + ((1 - (t v - c 2)^2) + 0)) = 1
    rw [map_zero, map_one, map_ofNat]
    calc
      _ = 1 + 3 * (-1 + 2 * t v - (t v)^2) := by ring
      _ = _ := by rw [hc, zero_mul, add_zero]
  let e (x : V → ZMod 3) : Q := ∏ v, d v (x v)
  have he (x : V → ZMod 3) (v : V) : t v * e x = c (x v) * e x := by
    classical
    have hv : v ∈ (Finset.univ : Finset V) := Finset.mem_univ _
    dsimp [e]
    rw [← Finset.mul_prod_erase _ _ hv, ← mul_assoc, hd, mul_assoc]
  have hsum : ∑ x : V → ZMod 3, e x = 1 := by
    classical
    rw [← Fintype.prod_sum]
    simp [hs, e]
  have hm (x : V → ZMod 3) (p : MvPolynomial V (ZMod 3)) :
      q p * e x = c (eval x p) * e x := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [c]
    | add p r hp hr => rw [map_add, map_add, map_add, add_mul, add_mul, hp, hr]
    | mul_X p v hp =>
      rw [map_mul, map_mul, map_mul, mul_assoc, mul_assoc]
      change q p * (t v * e x) = c (eval x p) * (c (eval x (X v)) * e x)
      rw [eval_X, he, ← mul_left_comm, hp, mul_left_comm]
  have hedge (x : V → ZMod 3) (u v : V) :
      eval x (edgePoly u v) = 0 ↔ x u ≠ x v := by
    simp only [edgePoly, map_mul, map_sub, eval_X, map_one, map_ofNat]
    exact (show ∀ a b : ZMod 3, (a - b - 1) * (a - b - 2) = 0 ↔ a ≠ b by decide) _ _
  have hzero (x : V → ZMod 3) : (∀ p ∈ colIdeal G, eval x p = 0) ↔ IsProper G x := by
    constructor
    · intro h u v huv
      exact (hedge x u v).mp (h _ (Ideal.subset_span (Or.inl ⟨u, v, huv, rfl⟩)))
    · intro h p hp
      have hle : colIdeal G ≤ RingHom.ker (eval x) := by
        apply Ideal.span_le.mpr
        rintro _ (⟨u, v, huv, rfl⟩ | ⟨v, rfl⟩)
        · exact (hedge x u v).mpr (h u v huv)
        · change eval x (X v ^ 3 - X v) = 0
          rw [map_sub, map_pow, eval_X, hcube, sub_self]
      exact hle hp
  have hvan (p : MvPolynomial V (ZMod 3)) :
      p ∈ colIdeal G ↔ ∀ x, IsProper G x → eval x p = 0 := by
    refine ⟨fun hp x hx => (hzero x).mpr hx p hp, fun h => ?_⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← mul_one (q p), ← hsum, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro x _
    rw [hm]
    by_cases hx : IsProper G x
    · rw [h x hx, map_zero, zero_mul]
    · have hn : ∃ u v, G.Adj u v ∧ x u = x v := by
        by_contra hh
        apply hx
        intro u v huv heq
        exact hh ⟨u, v, huv, heq⟩
      obtain ⟨u, v, huv, heq⟩ := hn
      have hq : q (edgePoly u v) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨u, v, huv, rfl⟩))
      have hz := hm x (edgePoly u v)
      rw [hq, zero_mul] at hz
      have hnz : eval x (edgePoly u v) ≠ 0 := by
        intro hh
        exact (hedge x u v).mp hh heq
      have hinv := congrArg (fun z => c ((eval x (edgePoly u v))⁻¹) * z) hz.symm
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hnz, map_one, one_mul, mul_zero] at hinv
      rw [hinv, mul_zero]
  refine ⟨hvan, hzero, ?_, ?_⟩
  · intro p n hp
    apply (hvan p).mpr
    intro x hx
    have h := (hvan _).mp hp x hx
    rw [map_pow] at h
    exact eq_zero_of_pow_eq_zero h
  · rw [hvan]
    have hcol : G.Colorable 3 ↔ ∃ x, IsProper G x := by
      constructor
      · rintro ⟨f⟩
        exact ⟨f, fun u v huv => f.map_rel huv⟩
      · rintro ⟨x, hx⟩
        exact ⟨⟨x, fun huv => hx _ _ huv⟩⟩
    rw [hcol, not_exists]
    simp
