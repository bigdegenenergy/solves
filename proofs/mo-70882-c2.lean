import OMAStatements.S_mo_70882_c2

open OMA.S_mo_70882_c2

theorem OMA.solution : type_of% @OMA.S_mo_70882_c2.main := by
  intro ι _ _ R _ _
  let e (i : ι) : ∀ j, R j := Pi.single i 1
  have mem (i : ι) (x : ∀ j, R j) : x ∈ proj ι R i ↔ x i = 0 := Iff.rfl
  have ep (i : ι) : e i ∉ proj ι R i := by
    simpa [mem, e] using (one_ne_zero : (1 : R i) ≠ 0)
  have ann (i : ι) (x : ∀ j, R j) : x * e i = 0 ↔ x ∈ proj ι R i := by
    rw [mem]
    constructor
    · intro h
      have hi := congrFun h i
      simpa [e, Pi.mul_apply] using hi
    · intro hi
      funext j
      by_cases h : j = i
      · subst j
        simp [e, Pi.mul_apply, hi]
      · simp [e, Pi.mul_apply, Pi.single_eq_of_ne h]
  have prime (i : ι) : (proj ι R i).IsPrime :=
    RingHom.ker_isPrime _
  have below (Q : Ideal (∀ j, R j)) (hQ : Q.IsPrime) (i : ι) (hi : e i ∉ Q) :
      proj ι R i ≤ Q := by
    intro x hx
    exact (hQ.mem_or_mem (show x * e i ∈ Q from (ann i x).2 hx ▸ Q.zero_mem)).resolve_right hi
  refine ⟨fun i => ⟨prime i, ann i, ?_⟩, ?_, ?_⟩
  · intro Q hQ hle
    exact le_antisymm hle (below Q hQ i (fun he => ep i (hle he)))
  · intro i j hij
    by_contra h
    apply ep i
    rw [hij, mem]
    simp [e, Pi.single_eq_of_ne (Ne.symm h)]
  · intro Q hQ hmin
    have he : (∑ i, e i) = 1 := by
      funext j
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro b _ hb
        simp [e, Pi.single_eq_of_ne (Ne.symm hb)]
      · simp
    have hex : ∃ i, e i ∉ Q := by
      by_contra! h
      have hs : (∑ i, e i) ∈ Q := Q.sum_mem (fun i _ => h i)
      rw [he] at hs
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hs isUnit_one)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, (hmin _ (prime i) (below Q hQ i hi)).symm⟩
