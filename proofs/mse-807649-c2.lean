import OMAStatements.S_mse_807649_c2

open Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mse_807649_c2.main := by
  classical
  intro u hu
  have hn : u ≠ 0 := by omega
  letI : NeZero u := ⟨hn⟩
  let p : ℚ[X] := X ^ u - C (2 : ℚ)
  have hp : Irreducible p := by
    let q : ℤ[X] := X ^ u - C (2 : ℤ)
    let I : Ideal ℤ := Ideal.span {2}
    have hI : I.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).2
      (by norm_num)
    have hm : q.Monic := monic_X_pow_sub_C _ hn
    have hd : q.natDegree = u := natDegree_X_pow_sub_C
    have he : q.IsEisensteinAt I := by
      apply hm.isEisensteinAt_of_mem_of_notMem hI.ne_top
      · intro j hj
        rw [hd] at hj
        change (X ^ u - C (2 : ℤ)).coeff j ∈ I
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [coeff_X_pow, hn.symm, I, Ideal.mem_span_singleton]
        · simp only [coeff_sub, coeff_X_pow, if_neg hj.ne, coeff_C, if_neg hj0, sub_zero, Ideal.zero_mem]
      · change (X ^ u - C (2 : ℤ)).coeff 0 ∉ (Ideal.span {(2 : ℤ)}) ^ 2
        rw [Ideal.span_singleton_pow]
        norm_num [coeff_X_pow, hn.symm, Ideal.mem_span_singleton]
    have hq := he.irreducible hI hm.isPrimitive (hd.symm ▸ Nat.pos_of_ne_zero hn)
    have hmap := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hq
    simpa [q, p, Polynomial.map_sub, Polynomial.map_pow, C_ofNat] using hmap
  refine ⟨?_, ?_, ?_, hp, ?_⟩
  · intro x y v k hx hy hv
    let f : ℚ[X] := X ^ u - C (k : ℚ)
    have hs : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
    change _ ↔ ((f.aroots ℂ).map (fun z => (x : ℂ) - z)).prod = _
    rw [← hs.aeval_eq_prod_aroots_of_monic (monic_X_pow_sub_C _ hn)]
    have heval : aeval (x : ℂ) f = (x : ℂ) ^ u - (k : ℂ) := by simp [f]
    rw [heval, sub_eq_iff_eq_add]
    exact_mod_cast Iff.rfl
  · exact (prod_cyclotomic_eq_X_pow_sub_one (Nat.pos_of_ne_zero hn) ℚ).symm
  · let q : ℚ[X] := X ^ u - 1
    let L := CyclotomicField u ℚ
    letI : NeZero (u : ℚ) := ⟨by exact_mod_cast hn⟩
    letI : IsCyclotomicExtension {u} ℚ L :=
      CyclotomicField.isCyclotomicExtension u ℚ
    letI : IsSplittingField ℚ L q :=
      IsCyclotomicExtension.isSplittingField_X_pow_sub_one u ℚ L
    let e : L ≃ₐ[ℚ] q.SplittingField := IsSplittingField.algEquiv L q
    have hc := IsCyclotomicExtension.isMulCommutative {u} ℚ L
    change IsMulCommutative (q.SplittingField ≃ₐ[ℚ] q.SplittingField)
    apply IsMulCommutative.of_comm
    intro a b
    apply e.autCongr.symm.injective
    rw [map_mul, map_mul]
    exact (isMulCommutative_iff.mp hc) _ _
  · change IsMulCommutative p.Gal ↔ u = 2
    letI : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    constructor
    · intro hc
      by_contra h
      have hgt : 2 < u := by omega
      let a : ℝ := (2 : ℝ) ^ (1 / (u : ℝ))
      have hap : 0 < a := by dsimp [a]; positivity
      have ha : a ^ u = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hn
        rw [one_div_mul_cancel huR, Real.rpow_one]
      let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / u)
      have hz : IsPrimitiveRoot z u := Complex.isPrimitiveRoot_exp u hn
      have hcast : (a : ℂ) ^ u = 2 := by exact_mod_cast ha
      have hroot (w : ℂ) (hw : w ^ u = 2) : w ∈ p.rootSet ℂ := by
        apply mem_rootSet.mpr
        exact ⟨hp.ne_zero, by simp [p, hw]⟩
      let x : p.rootSet ℂ := ⟨a, hroot a hcast⟩
      let y : p.rootSet ℂ := ⟨(a : ℂ) * z, hroot _ (by rw [mul_pow, hcast, hz.pow_eq_one, mul_one])⟩
      let c := Polynomial.Gal.restrict p ℂ (Complex.conjAe.restrictScalars ℚ)
      have hfix : c • x = x := by
        apply Subtype.ext
        rw [Polynomial.Gal.restrict_smul]
        change (starRingEnd ℂ) (a : ℂ) = (a : ℂ)
        simp
      obtain ⟨g, hg⟩ := (Polynomial.Gal.galAction_isPretransitive p ℂ hp).exists_smul_eq x y
      have hyfix : c • y = y := calc
        c • y = c • (g • x) := by rw [hg]
        _ = (c * g) • x := (mul_smul _ _ _).symm
        _ = (g * c) • x := by rw [(isMulCommutative_iff.mp hc) c g]
        _ = y := by rw [mul_smul, hfix, hg]
      have hyc := congrArg Subtype.val hyfix
      rw [Polynomial.Gal.restrict_smul] at hyc
      change (starRingEnd ℂ) ((a : ℂ) * z) = (a : ℂ) * z at hyc
      rw [map_mul, Complex.conj_ofReal] at hyc
      have hanz : (a : ℂ) ≠ 0 := by exact_mod_cast hap.ne'
      have hzc : (starRingEnd ℂ) z = z := mul_left_cancel₀ hanz hyc
      have hzinv : z⁻¹ = z := (Complex.inv_eq_conj (hz.norm'_eq_one hn)).trans hzc
      have hz2 : z ^ 2 = 1 := calc
        z ^ 2 = z * z := pow_two z
        _ = z * z⁻¹ := congrArg (z * ·) hzinv.symm
        _ = 1 := mul_inv_cancel₀ (hz.ne_zero hn)
      exact (not_le_of_gt hgt) (Nat.le_of_dvd (by decide) (hz.dvd_of_pow_eq_one 2 hz2))
    · intro h
      have hcard : Nat.card (p.rootSet ℂ) = 2 := by
        rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hp.separable (IsAlgClosed.splits _)]
        exact natDegree_X_pow_sub_C.trans h
      have hc : IsMulCommutative (Equiv.Perm (p.rootSet ℂ)) :=
        Equiv.Perm.isMulCommutative_iff_card_le_two.mpr (by rw [hcard])
      apply IsMulCommutative.of_comm
      intro a b
      apply Polynomial.Gal.galActionHom_injective p ℂ
      rw [map_mul, map_mul]
      exact (isMulCommutative_iff.mp hc) _ _
