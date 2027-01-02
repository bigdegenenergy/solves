import OMAStatements.S_mo_437201_c2

open scoped BigOperators
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_437201_c2.main := by
  classical
  intro K _ _ d m hm g S
  let p : Fin m := ⟨0, hm⟩
  let D (s t : Fin m → K) : Polynomial K :=
    ∑ i : Fin m, Polynomial.C (s i - t i) * Polynomial.X ^ i.val
  have hD (s t : Fin m → K) (hst : s ≠ t) : D s t ≠ 0 := by
    intro hz
    apply hst
    funext i
    have hc := congrArg (fun q : Polynomial K => q.coeff i.val) hz
    have hi : (D s t).coeff i.val = s i - t i := by
      simp only [D, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [hval, Ne.symm hval]
      · simp
    rw [hi, Polynomial.coeff_zero] at hc
    exact sub_eq_zero.mp hc
  let B := (S.product S).biUnion fun (s,t) =>
    if s = t then ∅ else (D s t).roots.toFinset
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset B
  let L (z : Fin m → K) : K := ∑ i : Fin m, a ^ i.val * z i
  have hsep (s : Fin m → K) (hs : s ∈ S) (t : Fin m → K) (ht : t ∈ S) (h : L s = L t) : s = t := by
    by_contra hne
    apply ha
    apply Finset.mem_biUnion.mpr
    refine ⟨(s,t), Finset.mem_product.mpr ⟨hs,ht⟩, ?_⟩
    simp only [if_neg hne, Multiset.mem_toFinset, Polynomial.mem_roots (hD s t hne), Polynomial.IsRoot]
    simp only [D, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hz : L s - L t = 0 := sub_eq_zero.mpr h
    simp only [L, ← Finset.sum_sub_distrib, ← mul_sub] at hz
    simpa only [mul_comm] using hz
  let Z (i : Fin m) : MvPolynomial (Fin d ⊕ Fin m) K :=
    X (Sum.inr i) - rename Sum.inl (g i)
  let T : MvPolynomial (Fin d ⊕ Fin m) K := ∑ i : Fin m, C (a ^ i.val) * Z i
  refine ⟨fun i => if i = p then ∏ s ∈ S, (T - C (L s))
    else ∑ s ∈ S, (∏ t ∈ S.erase s, (T - C (L t))) * (Z i - C (s i)), ?_⟩
  intro x y
  let z : Fin m → K := fun i => y i - eval x (g i)
  have hZ (i : Fin m) : eval (Sum.elim x y) (Z i) = z i := by
    simp [Z, z, eval_rename, Function.comp_def]
  have hT : eval (Sum.elim x y) T = L z := by
    simp [T, L, hZ]
  have hp : (∏ s ∈ S, (L z - L s)) = 0 ↔ ∃ s ∈ S, L z = L s := by
    simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  have hsum (s : Fin m → K) (hs : s ∈ S) (he : L z = L s) (i : Fin m) :
      (∑ u ∈ S, (∏ t ∈ S.erase u, (L z - L t)) * (z i - u i)) = 0 ↔
        z i = s i := by
    rw [Finset.sum_eq_single s]
    · rw [mul_eq_zero]
      have hprod : (∏ t ∈ S.erase s, (L z - L t)) ≠ 0 := by
        intro hz
        obtain ⟨t, ht, ht0⟩ := Finset.prod_eq_zero_iff.mp hz
        obtain ⟨hne, htS⟩ := Finset.mem_erase.mp ht
        exact hne (hsep t htS s hs ((sub_eq_zero.mp ht0).symm.trans he))
      simp [hprod, sub_eq_zero]
    · intro u _ hne
      have hz : (∏ t ∈ S.erase u, (L z - L t)) = 0 :=
        Finset.prod_eq_zero_iff.mpr ⟨s, Finset.mem_erase.mpr ⟨Ne.symm hne, hs⟩, sub_eq_zero.mpr he⟩
      rw [hz, zero_mul]
    · exact fun h => (h hs).elim
  constructor
  · intro h
    have hz := h p
    simp only [if_pos rfl, if_true, map_prod, map_sub, eval_C, hT] at hz
    obtain ⟨s, hs, he⟩ := hp.mp hz
    have hcoord (i : Fin m) (hi : i ≠ p) : z i = s i := by
      have h0 := h i
      simp only [if_neg hi, map_sum, map_mul, map_prod, map_sub, eval_C, hZ, hT] at h0
      exact (hsum s hs he i).mp h0
    have hsz : L z - L s = a ^ p.val * (z p - s p) := by
      simp only [L, ← Finset.sum_sub_distrib, ← mul_sub]
      apply Finset.sum_eq_single p
      · intro i _ hi
        simp [hcoord i hi]
      · simp
    rw [he, sub_self] at hsz
    have hp0 : p.val = 0 := rfl
    rw [hp0, pow_zero, one_mul] at hsz
    have heq : z = s := by
      funext i
      by_cases hi : i = p
      · subst i
        exact sub_eq_zero.mp hsz.symm
      · exact hcoord i hi
    change z ∈ S
    exact heq.symm ▸ hs
  · intro hs i
    by_cases hi : i = p
    · simp only [if_pos hi, map_prod, map_sub, eval_C, hT]
      exact hp.mpr ⟨z, hs, rfl⟩
    · simp only [if_neg hi, map_sum, map_mul, map_prod, map_sub, eval_C, hZ, hT]
      exact (hsum z hs rfl i).mpr rfl
