import OMAStatements.S_mo_267581_c2

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_267581_c2.main := by
  classical
  intro n hn l x
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hstep : n - 1 + 1 = n := Nat.sub_add_cancel hn1
  have hp (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, x j) * x i = ∏ j, x j :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hscale (c : ℂ) (z : Fin n → ℂ) :
      (∏ i, c * z i) = c ^ n * ∏ i, z i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp
  constructor
  · rintro ⟨hx, _, hd⟩
    have hpivot : ∃ k, x k ≠ 0 := by
      by_contra h
      push_neg at h
      apply hx
      funext i
      exact h i
    obtain ⟨k, hk⟩ := hpivot
    have he (i : Fin n) : x i ^ n = l * ∏ j, x j := by
      have hh := congrArg (fun a : ℂ => a * x i) (hd i)
      change (n : ℂ) * x i ^ (n - 1) * x i =
        (n : ℂ) * l * (∏ j ∈ Finset.univ.erase i, x j) * x i at hh
      rw [mul_assoc (n : ℂ), ← pow_succ, hstep,
        mul_assoc ((n : ℂ) * l), hp, mul_assoc (n : ℂ) l] at hh
      exact mul_left_cancel₀ hn0 hh
    let z : Fin n → ℂ := fun i => x i / x k
    have hz (i : Fin n) : z i ^ n = 1 := by
      change (x i / x k) ^ n = 1
      rw [div_pow, he i, ← he k, div_self (pow_ne_zero _ hk)]
    have hxz (i : Fin n) : x i = x k * z i := by
      change x i = x k * (x i / x k)
      rw [mul_comm, div_mul_cancel₀ _ hk]
    have hprod : (∏ i, x i) = x k ^ n * ∏ i, z i := by
      calc
        (∏ i, x i) = ∏ i, x k * z i := Finset.prod_congr rfl (fun i _ => hxz i)
        _ = _ := hscale (x k) z
    refine ⟨x k, hk, z, hz, ?_, ?_⟩
    · have hh := he k
      rw [hprod, mul_left_comm l] at hh
      exact (mul_left_cancel₀ (pow_ne_zero _ hk) (by simpa only [mul_one] using hh)).symm
    · funext i
      exact hxz i
  · rintro ⟨c, hc, z, hz, hl, hxz⟩
    have hxi (i : Fin n) : x i = c * z i := congrFun hxz i
    have hne (i : Fin n) : x i ≠ 0 := by
      rw [hxi]
      refine mul_ne_zero hc ?_
      intro h
      have hh := hz i
      rw [h, zero_pow (show n ≠ 0 by omega)] at hh
      exact zero_ne_one hh
    have hprod : (∏ i, x i) = c ^ n * ∏ i, z i := by
      calc
        (∏ i, x i) = ∏ i, c * z i := Finset.prod_congr rfl (fun i _ => hxi i)
        _ = _ := hscale c z
    have hcommon (i : Fin n) : x i ^ n = c ^ n := by
      rw [hxi, mul_pow, hz, mul_one]
    have hlprod : l * (∏ i, x i) = c ^ n := by
      rw [hprod, mul_left_comm l, hl, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact hne ⟨0, by omega⟩ (congrFun h ⟨0, by omega⟩)
    · simp_rw [hcommon]
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, hlprod]
      simp
    · intro i
      apply mul_right_cancel₀ (hne i)
      rw [mul_assoc (n : ℂ), ← pow_succ, hstep, hcommon,
        mul_assoc ((n : ℂ) * l), hp, mul_assoc (n : ℂ) l, hlprod]
