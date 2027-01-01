import OMAStatements.S_mo_286423_c2


open OMA.S_mo_286423_c2 NumberField

private theorem values_of_root {k : Type*} [Field k] (a b c d x y : k)
    (h : a*x^3+b*x^2*y+c*x*y^2+d*y^3 = 0) (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ r s : k, r*s = -(a*d) ∧ r*r = -(a*c) + b*r - a*s ∧
      s*s = -(b*d) + d*r - c*s := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hn.resolve_right (fun hne => hne hy)
    have ha : a = 0 := (mul_eq_zero.mp (by simpa [hy] using h : a*x^3 = 0)).resolve_right
      (pow_ne_zero _ hx)
    exact ⟨b, 0, by simp [ha], by simp [ha], by simp [ha, mul_comm]⟩
  · let t := x/y
    have ht : a*t^3+b*t^2+c*t+d = 0 := by
      dsimp [t]
      field_simp
      linear_combination h
    refine ⟨-a*t, -(a*t^2+b*t+c), ?_, ?_, ?_⟩
    · linear_combination a * ht
    · ring
    · linear_combination (a*t+b) * ht

set_option maxHeartbeats 1000000 in
private theorem norm_of_root {K : Type} [Field K] [NumberField K]
    {a b c d : ℤ} {B : Module.Basis (Fin 3) ℤ (𝓞 K)}
    (hB : IsDeloneFaddeevBasis a b c d B) {p : ℕ} [Fact p.Prime]
    (h : ¬ AnisotropicMod a b c d p) : ∃ I : Ideal (𝓞 K), I.absNorm = p := by
  classical
  unfold AnisotropicMod at h
  push_neg at h
  obtain ⟨x, y, hxy, hn⟩ := h
  obtain ⟨r, s, hrs, hrr, hss⟩ :=
    values_of_root (a : ZMod p) b c d x y hxy (by by_cases hx : x = 0; exact Or.inr (hn hx); exact Or.inl hx)
  obtain ⟨h0, h12, h11, h22⟩ := hB
  let v : Fin 3 → ZMod p := ![1, r, s]
  let f := B.constr ℤ v
  have hf (i : Fin 3) : f (B i) = v i := B.constr_basis ℤ v i
  have hf1 : f 1 = 1 := h0 ▸ hf 0
  have hfz (n : ℤ) : f (n : 𝓞 K) = (n : ZMod p) := by
    rw [← zsmul_one, map_zsmul, hf1, zsmul_one]
  have hleft (j : Fin 3) : f (B 0 * B j) = f (B 0) * f (B j) := by
    simp [h0, hf1]
  have hright (i : Fin 3) : f (B i * B 0) = f (B i) * f (B 0) := by
    simp [h0, hf1]
  have hcross : f (B 1 * B 2) = f (B 1) * f (B 2) := by
    rw [h12, hfz, hf, hf]
    simpa [v] using hrs.symm
  have hone : f (B 1 * B 1) = f (B 1) * f (B 1) := by
    rw [h11, map_sub, map_add, map_zsmul, map_zsmul, hfz, hf, hf]
    simpa [v, zsmul_eq_mul] using hrr.symm
  have htwo : f (B 2 * B 2) = f (B 2) * f (B 2) := by
    rw [h22, map_sub, map_add, map_zsmul, map_zsmul, hfz, hf, hf]
    simpa [v, zsmul_eq_mul] using hss.symm
  have hrev : f (B 2 * B 1) = f (B 2) * f (B 1) := by
    rw [mul_comm (B 2), hcross, mul_comm]
  have hfB (i j : Fin 3) : f (B i * B j) = f (B i) * f (B j) := by
    fin_cases i <;> fin_cases j
    · exact hleft 0
    · exact hleft 1
    · exact hleft 2
    · exact hright 1
    · exact hone
    · exact hcross
    · exact hright 2
    · exact hrev
    · exact htwo
  have hm : (LinearMap.mul ℤ (𝓞 K)).compr₂ f =
      (LinearMap.mul ℤ (ZMod p)).compl₁₂ f f :=
    LinearMap.ext_basis B B hfB
  let g : 𝓞 K →+* ZMod p :=
    { f.toAddMonoidHom with
      map_one' := hf1
      map_mul' := fun x y => DFunLike.congr_fun (DFunLike.congr_fun hm x) y }
  let e := g.quotientKerEquivOfSurjective (ZMod.ringHom_surjective g)
  exact ⟨RingHom.ker g, (Nat.card_congr e.toEquiv).trans (Nat.card_zmod p)⟩

open Polynomial in
private theorem inert_norm {K : Type} [Field K] [NumberField K]
    {a b c d : ℤ} {B : Module.Basis (Fin 3) ℤ (𝓞 K)}
    (hB : IsDeloneFaddeevBasis a b c d B) {p n : ℕ} [Fact p.Prime]
    (h : AnisotropicMod a b c d p) (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hpP : (p : 𝓞 K) ∈ P) (hP : P.absNorm = p ^ n) : n = 3 := by
  let k := ZMod p
  let T := (𝓞 K) ⧸ P
  let : Field T := Ideal.Quotient.field P
  have hp : p.Prime := Fact.out
  have hz : (p : T) = 0 := by
    simpa using (Ideal.Quotient.eq_zero_iff_mem (I := P)).2 hpP
  let : CharP T p := (CharP.charP_iff_prime_eq_zero hp).2 hz
  let f := ZMod.castHom (dvd_refl p) T
  let q : k[X] := X^3 - C (b : k)*X^2 + C ((a : k)*c)*X - C ((a : k)^2*d)
  have hdeg : q.natDegree = 3 := by
    dsimp [q]
    compute_degree <;> norm_num
  have ha : (a : k) ≠ 0 := by
    intro ha
    exact one_ne_zero (h 1 0 (by simp [binaryCubic, ha])).1
  let : Fact (Irreducible q) := ⟨by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg])
    intro r hr
    have hr' : r^3 - (b : k)*r^2 + (a : k)*c*r - (a : k)^2*d = 0 := by
      simpa [IsRoot, q] using hr
    apply ha
    apply (h (-r) (a : k) _).2
    unfold binaryCubic
    linear_combination -(a : k) * hr'⟩
  let j := Ideal.Quotient.mk P
  have h12 := congrArg j hB.2.1
  have h11 := congrArg j hB.2.2.1
  simp only [map_mul, map_add, map_sub, map_neg, map_intCast, Int.cast_neg, Int.cast_mul,
    zsmul_eq_mul] at h12 h11
  have he : q.eval₂ f (j (B 1)) = 0 := by
    simp only [q, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      map_mul, map_pow, map_intCast]
    linear_combination (j (B 1)) * h11 - (a : T) * h12
  let g := AdjoinRoot.lift f (j (B 1)) he
  have hn : Nat.card T = p^n := hP
  have hfin : Finite T := Nat.finite_of_card_ne_zero (hn ▸ pow_ne_zero n hp.ne_zero)
  have hq0 : q ≠ 0 := by intro e; simp [e] at hdeg
  let : Module.Finite k (AdjoinRoot q) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hq0).basis
  have hl := Nat.card_le_card_of_injective g g.injective
  rw [Module.natCard_eq_pow_finrank (K := k), Nat.card_zmod, hn] at hl
  change p ^ Module.finrank k (k[X] ⧸ Ideal.span {q}) ≤ p^n at hl
  rw [finrank_quotient_span_eq_natDegree, hdeg] at hl
  have hu : p^n ∣ p^3 := by
    rw [← hP, ← show Module.finrank ℤ (𝓞 K) = 3 by simpa using Module.finrank_eq_card_basis B,
      ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hpP)
  exact le_antisymm
    ((Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (pow_pos hp.pos _) hu))
    ((Nat.pow_le_pow_iff_right hp.one_lt).mp hl)

theorem OMA.solution : type_of% @OMA.S_mo_286423_c2.main := by
  intro K _ _ _ a b c d B hB m
  classical
  constructor
  · rintro ⟨I, rfl⟩ p hp ha
    let : Fact p.Prime := ⟨hp⟩
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp [Ideal.absNorm_bot]
    | h₂ I hI =>
      obtain rfl : I = ⊤ := by simpa using hI
      simp
    | h₃ I P hI hPr IH =>
      let : P.IsMaximal := (Ideal.isPrime_of_prime hPr).isMaximal hPr.ne_zero
      obtain ⟨q, n, _, hqP, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
      rw [map_mul, Nat.factorization_mul (by rw [hnorm]; exact pow_ne_zero _ hq.ne_zero)
        (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hI)), Finsupp.add_apply, hnorm, hq.factorization_pow]
      apply dvd_add _ IH
      by_cases e : q = p
      · subst q
        simp [inert_norm hB ha P hqP hnorm]
      · simp [Ne.symm e]
  · intro h
    by_cases hm : m = 0
    · exact ⟨⊥, hm.symm ▸ Ideal.absNorm_bot⟩
    have hpow (p : ℕ) (hp : p ∈ m.factorization.support) :
        ∃ I : Ideal (𝓞 K), I.absNorm = p ^ m.factorization p := by
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
      let : Fact p.Prime := ⟨hprime⟩
      by_cases ha : AnisotropicMod a b c d p
      · obtain ⟨k, hk⟩ := h p hprime ha
        refine ⟨(Ideal.span {(p : 𝓞 K)}) ^ k, ?_⟩
        rw [map_pow, Ideal.absNorm_span_natCast, hk, pow_mul]
        simp [Module.finrank_eq_card_basis B]
      · obtain ⟨I, hI⟩ := norm_of_root hB ha
        exact ⟨I ^ m.factorization p, by rw [map_pow, hI]⟩
    choose I hI using hpow
    refine ⟨∏ p ∈ m.factorization.support.attach, I p.1 p.2, ?_⟩
    rw [map_prod, Finset.prod_congr rfl (fun p _ => hI p.1 p.2), Finset.prod_attach m.factorization.support (fun p => p ^ m.factorization p)]
    exact Nat.prod_factorization_pow_eq_self hm
