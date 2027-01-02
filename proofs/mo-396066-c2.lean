import OMAStatements.S_mo_396066_c2

open OMA.S_mo_396066_c2

theorem OMA.solution : type_of% @OMA.S_mo_396066_c2.main := by
  intro n
  let q : F n →* Q n 1 := QuotientGroup.mk' _
  have hc (a b : Q n 1) : a * b = b * a := by
    have h : N n 1 = commutator (F n) := by
      simp [Subgroup.lowerCentralSeries, commutator]
    let e : Q n 1 ≃* Abelianization (F n) := QuotientGroup.quotientMulEquivOfEq h
    exact e.injective (by simp [mul_comm])
  have step (p : Adj n) (t : Fin n) :
      artin n 1 (FreeGroup.of p) (q (FreeGroup.of t)) =
        q (FreeGroup.of (perm n (FreeGroup.of p) t)) := by
    rcases p with ⟨⟨i,j⟩,h⟩
    have hij : i ≠ j := by intro e; subst j; simp at h
    simp only [artin, perm, FreeGroup.lift_apply_of]
    change q (twist i j (FreeGroup.of t)) =
      q (FreeGroup.of (Equiv.swap i j t))
    by_cases a : t = i
    · subst t
      simp only [twist, FreeGroup.lift_apply_of, if_pos rfl, if_true, Equiv.swap_apply_left,
        map_mul, map_inv]
      rw [hc (q (FreeGroup.of i)) (q (FreeGroup.of j))]
      simp [mul_assoc]
    · by_cases b : t = j
      · subst t
        simp [twist, Ne.symm hij]
      · simp [twist, a, b, Equiv.swap_apply_of_ne_of_ne a b]
  have act (w : W n) (t : Fin n) :
      artin n 1 w (q (FreeGroup.of t)) =
        q (FreeGroup.of (perm n w t)) := by
    induction w using FreeGroup.induction_on generalizing t with
    | C1 => simp
    | of p => exact step p t
    | inv_of p ih =>
      rw [map_inv, map_inv]
      let e := perm n (FreeGroup.of p)
      let a := artin n 1 (FreeGroup.of p)
      change a.symm (q (FreeGroup.of t)) = q (FreeGroup.of (e.symm t))
      apply a.symm_apply_eq.mpr
      have ht := ih (e.symm t)
      change a (q (FreeGroup.of (e.symm t))) = q (FreeGroup.of (e (e.symm t))) at ht
      rw [e.apply_symm_apply] at ht
      exact ht.symm
    | mul u v hu hv =>
      rw [map_mul, map_mul]
      change artin n 1 u (artin n 1 v (q (FreeGroup.of t))) =
        q (FreeGroup.of (perm n u (perm n v t)))
      rw [hv, hu]
  refine ⟨act, ?_⟩
  intro w hw
  have hp : perm n w = 1 := hw
  have he : (artin n 1 w : Q n 1 →* Q n 1).comp q = q := by
    apply FreeGroup.ext_hom
    intro t
    change artin n 1 w (q (FreeGroup.of t)) = q (FreeGroup.of t)
    simpa [hp] using act w t
  ext x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (N n 1) x
  exact DFunLike.congr_fun he y
