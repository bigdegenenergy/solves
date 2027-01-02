import OMAStatements.S_mo_315990_c3

namespace OMA.P_mo_315990_c3

open OMA.S_mo_315990_c3 Polynomial
open scoped nonZeroDivisors

/-! Section 1: General localization-to-PID / class-group principle -/

lemma awayPrimes_map_le_nonZeroDivisors (T : Set ℕ) (R : Type*) [CommRing R] [IsDomain R]
    [CharZero R] :
    (awayPrimes T).map (algebraMap ℤ R) ≤ nonZeroDivisors R := by
  rw [awayPrimes, Submonoid.map_le_iff_le_comap, Submonoid.closure_le]
  rintro _ ⟨p, hp, -, rfl⟩
  simp only [Submonoid.coe_comap, Set.mem_preimage, SetLike.mem_coe,
    mem_nonZeroDivisors_iff_ne_zero, map_natCast, Nat.cast_ne_zero]
  exact hp.ne_zero

lemma isDedekindDomain_awayLocalization (T : Set ℕ) (K : Type) [Field K] [NumberField K] :
    IsDedekindDomain (AwayLocalization T (NumberField.RingOfIntegers K)) :=
  IsLocalization.isDedekindDomain (NumberField.RingOfIntegers K)
    (awayPrimes_map_le_nonZeroDivisors T (NumberField.RingOfIntegers K))
    (AwayLocalization T (NumberField.RingOfIntegers K))

lemma nontrivial_classGroup_of_not_isPrincipalIdealRing {A : Type*} [CommRing A]
    [IsDedekindDomain A] (h : ¬ IsPrincipalIdealRing A) :
    Nontrivial (ClassGroup A) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  apply h
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  · have hmem : I ∈ (Ideal A)⁰ := mem_nonZeroDivisors_of_ne_zero hI
    have heq : ClassGroup.mk0 ⟨I, hmem⟩ = 1 := Subsingleton.elim _ _
    exact (ClassGroup.mk0_eq_one_iff hmem).mp heq

lemma finite_primeSpectrum_awayLocalization (K : Type) [Field K] [NumberField K] (T : Set ℕ)
    (hT : (T ∩ { p : ℕ | p.Prime }).Finite) :
    Finite (PrimeSpectrum (AwayLocalization T (NumberField.RingOfIntegers K))) := by
  let R := NumberField.RingOfIntegers K
  let M := (awayPrimes T).map (algebraMap ℤ R)
  let e := IsLocalization.primeSpectrumOrderIso M (AwayLocalization T R)
  have hfin : { P : Ideal R | P.IsPrime ∧ Disjoint (M : Set R) P }.Finite := by
    let U : Set (Ideal R) :=
      {⊥} ∪ ⋃ p ∈ (T ∩ { p : ℕ | p.Prime }), (Ideal.span {(p : ℤ)}).primesOver R
    have hU : U.Finite := by
      refine (Set.finite_singleton ⊥).union (hT.biUnion fun p hp => ?_)
      have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible
          (Nat.prime_iff_prime_int.mp hp.2).irreducible
      exact IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) R
    refine hU.subset fun P ⟨hP, hdisj⟩ => ?_
    by_cases hbot : P = ⊥
    · exact Or.inl hbot
    · right
      let q : Ideal ℤ := P.comap (algebraMap ℤ R)
      have hq_prime : q.IsPrime := Ideal.IsPrime.comap (algebraMap ℤ R)
      have hq_ne_bot : q ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (R := ℤ) hbot
      obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal q
      have hz' : q = Ideal.span {z} := hz
      have hz_prime : Prime z :=
        (Ideal.span_singleton_prime (by
          intro h0; rw [h0, Ideal.span_singleton_zero] at hz'; exact hq_ne_bot hz')).mp
          (hz' ▸ hq_prime)
      let p : ℕ := z.natAbs
      have hp_prime : p.Prime := Int.prime_iff_natAbs_prime.mp hz_prime
      have hq_eq : q = Ideal.span {(p : ℤ)} := by
        rw [hz]
        exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs z)
      have hpT : p ∈ T := by
        by_contra hp_not
        have hm : (p : ℤ) ∈ awayPrimes T :=
          Submonoid.subset_closure ⟨p, hp_prime, hp_not, rfl⟩
        have h1 : algebraMap ℤ R (p : ℤ) ∈ (M : Set R) := ⟨(p : ℤ), hm, rfl⟩
        have h2 : algebraMap ℤ R (p : ℤ) ∈ P := by
          change (p : ℤ) ∈ q
          rw [hq_eq]
          exact Ideal.subset_span rfl
        exact Set.disjoint_left.mp hdisj h1 h2
      refine Set.mem_biUnion ⟨hpT, hp_prime⟩ ?_
      exact ⟨hP, ⟨hq_eq.symm⟩⟩
  have hsub : { P : PrimeSpectrum R // Disjoint (M : Set R) P.asIdeal } ↪
      { P : Ideal R // P.IsPrime ∧ Disjoint (M : Set R) P } :=
    ⟨fun P => ⟨P.1.asIdeal, P.1.isPrime, P.2⟩,
      fun P Q h => Subtype.ext (PrimeSpectrum.ext (congrArg Subtype.val h))⟩
  have : Finite { P : Ideal R // P.IsPrime ∧ Disjoint (M : Set R) P } := hfin.to_subtype
  have : Finite { P : PrimeSpectrum R // Disjoint (M : Set R) P.asIdeal } :=
    Finite.of_injective hsub hsub.injective
  exact Finite.of_equiv _ e.toEquiv.symm

lemma general_localization_principle (K : Type) [Field K] [NumberField K] (T : Set ℕ)
    (hT : (T ∩ { p : ℕ | p.Prime }).Finite) :
    Finite (PrimeSpectrum (AwayLocalization T (NumberField.RingOfIntegers K))) ∧
    IsPrincipalIdealRing (AwayLocalization T (NumberField.RingOfIntegers K)) ∧
    Subsingleton (ClassGroup (AwayLocalization T (NumberField.RingOfIntegers K))) := by
  have : IsDedekindDomain (AwayLocalization T (NumberField.RingOfIntegers K)) :=
    isDedekindDomain_awayLocalization T K
  have hfin_spec := finite_primeSpectrum_awayLocalization K T hT
  have hfin_primes :
      { I : Ideal (AwayLocalization T (NumberField.RingOfIntegers K)) | I.IsPrime }.Finite := by
    have : Finite (PrimeSpectrum (AwayLocalization T (NumberField.RingOfIntegers K))) := hfin_spec
    have hbij :
        Set.range (PrimeSpectrum.asIdeal
          (R := AwayLocalization T (NumberField.RingOfIntegers K))) =
        { I : Ideal (AwayLocalization T (NumberField.RingOfIntegers K)) | I.IsPrime } := by
      ext I
      exact ⟨fun ⟨P, hP⟩ => hP ▸ P.isPrime, fun hI => ⟨⟨I, hI⟩, rfl⟩⟩
    rw [← hbij]
    exact Set.finite_range _
  have : IsPrincipalIdealRing (AwayLocalization T (NumberField.RingOfIntegers K)) :=
    IsPrincipalIdealRing.of_finite_primes hfin_primes
  exact ⟨hfin_spec, inferInstance, IsGCDMonoid.subsingleton_classGroup⟩

lemma not_dvd_of_mem_awayPrimes {T : Set ℕ} {q : ℕ} (hq : q.Prime) (hqT : q ∈ T)
    {m : ℤ} (hm : m ∈ awayPrimes T) : ¬ ((q : ℤ) ∣ m) := by
  refine Submonoid.closure_induction (motive := fun m _ => ¬ ((q : ℤ) ∣ m)) ?_ ?_ ?_ hm
  · rintro _ ⟨p, hp, hpT, rfl⟩ hdvd
    have hq_dvd_p : q ∣ p := Int.ofNat_dvd.mp hdvd
    rcases hp.eq_one_or_self_of_dvd q hq_dvd_p with h1 | hqp
    · exact hq.ne_one h1
    · exact hpT (hqp ▸ hqT)
  · intro h1
    exact hq.ne_one (Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp h1))
  · intro x y _ _ hx hy hxy
    have hqp : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr hq
    rcases hqp.dvd_or_dvd hxy with hx' | hy'
    · exact hx hx'
    · exact hy hy'

lemma prime_dvd_mem_awayPrimes {T : Set ℕ} {m : ℤ} (hm : m ∈ awayPrimes T)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ m.natAbs) : p ∉ T := by
  intro hpT
  have h1 : (p : ℤ) ∣ m := Int.ofNat_dvd_left.mpr hdvd
  exact not_dvd_of_mem_awayPrimes hp hpT hm h1

lemma norm_bounds_of_isPrincipal_localization {K : Type} [Field K] [NumberField K]
    {T : Set ℕ} {P : Ideal (NumberField.RingOfIntegers K)} {q : ℕ}
    (hq : q.Prime) (hqT : q ∈ T) (hP_prime : P.IsPrime) (hP_norm : Ideal.absNorm P = q)
    (hprinc : (P.map (algebraMap (NumberField.RingOfIntegers K)
      (AwayLocalization T (NumberField.RingOfIntegers K)))).IsPrincipal) :
    ∃ (α : NumberField.RingOfIntegers K) (m : ℤ),
      α ≠ 0 ∧ m ∈ awayPrimes T ∧
      q ∣ (Algebra.norm ℤ α).natAbs ∧
      (Algebra.norm ℤ α).natAbs ∣ m.natAbs ^ Module.finrank ℚ K * q := by
  let R := NumberField.RingOfIntegers K
  let M := (awayPrimes T).map (algebraMap ℤ R)
  let A := AwayLocalization T R
  have hinj : Function.Injective (algebraMap R A) :=
    IsLocalization.injective A (awayPrimes_map_le_nonZeroDivisors T R)
  obtain ⟨x, hx⟩ := hprinc
  obtain ⟨⟨α, s₀⟩, hx_eq⟩ := IsLocalization.surj M x
  have hspan_eq : Ideal.span {x} = (Ideal.span {α}).map (algebraMap R A) := by
    rw [Ideal.map_span, Set.image_singleton]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      obtain ⟨u, hu⟩ := IsLocalization.map_units A s₀
      have hx' : x = algebraMap R A α * (↑u⁻¹ : A) := by
        calc x = x * (↑u : A) * (↑u⁻¹ : A) := by simp [mul_assoc]
          _ = x * algebraMap R A s₀ * (↑u⁻¹ : A) := by rw [hu]
          _ = algebraMap R A α * (↑u⁻¹ : A) := by rw [hx_eq]
      rw [hx']
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_singleton_le_iff_mem, ← hx_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hmap_eq : P.map (algebraMap R A) = (Ideal.span {α}).map (algebraMap R A) :=
    hx.trans hspan_eq
  have hα_mem : α ∈ P := by
    have h1 : algebraMap R A α ∈ P.map (algebraMap R A) := by
      rw [hmap_eq]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
    obtain ⟨⟨⟨r₁, hr₁⟩, ⟨s₁, hs₁⟩⟩, hmul⟩ := (IsLocalization.mem_map_algebraMap_iff M A).mp h1
    have hmul' : s₁ * α = r₁ := hinj (by simpa [map_mul, mul_comm] using hmul)
    obtain ⟨m₁, hm₁, rfl⟩ := hs₁
    have hnot : algebraMap ℤ R m₁ ∉ P := by
      intro hmem
      have hcomap : m₁ ∈ P.comap (algebraMap ℤ R) := hmem
      have hcomap_eq : Ideal.span {(q : ℤ)} = P.comap (algebraMap ℤ R) := by
        rw [← hP_norm]
        exact Ideal.span_singleton_absNorm (hP_norm ▸ hq)
      rw [← hcomap_eq, Ideal.mem_span_singleton] at hcomap
      exact not_dvd_of_mem_awayPrimes hq hqT hm₁ hcomap
    exact (hP_prime.mem_or_mem (hmul'.symm ▸ hr₁)).resolve_left hnot
  have hle1 : Ideal.span {α} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hα_mem
  have hfg : P.FG := IsNoetherian.noetherian P
  obtain ⟨S, hS⟩ := hfg
  have hclear : ∀ y ∈ S, ∃ s ∈ M, s * y ∈ Ideal.span {α} := by
    intro y hy
    have hyP : y ∈ P := hS ▸ Ideal.subset_span hy
    have h1 : algebraMap R A y ∈ (Ideal.span {α}).map (algebraMap R A) := by
      rw [← hmap_eq]
      exact Ideal.mem_map_of_mem _ hyP
    obtain ⟨⟨⟨z, hz⟩, ⟨s, hs⟩⟩, hzs⟩ := (IsLocalization.mem_map_algebraMap_iff M A).mp h1
    have hzs' : s * y = z := hinj (by simpa [map_mul, mul_comm] using hzs)
    exact ⟨s, hs, hzs'.symm ▸ hz⟩
  classical
  choose f hfM hfmem using fun y : S => hclear y.1 y.2
  let s₂ : R := ∏ y ∈ S.attach, f y
  have hs₂M : s₂ ∈ M := M.prod_mem fun y _ => hfM y
  obtain ⟨m₂, hm₂, hm₂_eq⟩ := hs₂M
  have hle2 : Ideal.span {s₂} * P ≤ Ideal.span {α} := by
    rw [← hS, Ideal.span_mul_span]
    rw [Ideal.span_le]
    rintro _ ⟨a, ha, y, hy, rfl⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    have hmem_attach : ⟨y, hy⟩ ∈ S.attach := Finset.mem_attach S ⟨y, hy⟩
    have hdvd_s₂ : f ⟨y, hy⟩ ∣ s₂ := Finset.dvd_prod_of_mem f hmem_attach
    obtain ⟨c, hc⟩ := hdvd_s₂
    show s₂ * y ∈ Ideal.span {α}
    rw [hc, mul_comm (f ⟨y, hy⟩) c, mul_assoc]
    exact Ideal.mul_mem_left _ c (hfmem ⟨y, hy⟩)
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hP_norm
    exact hq.ne_zero hP_norm.symm
  have hs₂_ne_zero : s₂ ≠ 0 :=
    nonZeroDivisors.ne_zero (awayPrimes_map_le_nonZeroDivisors T R ⟨m₂, hm₂, hm₂_eq⟩)
  have hα_ne_zero : α ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero, le_bot_iff, Ideal.mul_eq_bot] at hle2
    rcases hle2 with h1 | h2
    · exact hs₂_ne_zero (Ideal.span_singleton_eq_bot.mp h1)
    · exact hP_ne_bot h2
  have hdvd1 : q ∣ (Algebra.norm ℤ α).natAbs := by
    have hd : P ∣ Ideal.span {α} := Ideal.dvd_iff_le.mpr hle1
    have := map_dvd Ideal.absNorm hd
    rwa [hP_norm, Ideal.absNorm_span_singleton] at this
  have hdvd2 : (Algebra.norm ℤ α).natAbs ∣ m₂.natAbs ^ Module.finrank ℚ K * q := by
    have hd : Ideal.span {α} ∣ Ideal.span {s₂} * P := Ideal.dvd_iff_le.mpr hle2
    have hnorm := map_dvd Ideal.absNorm hd
    rw [map_mul, Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton, hP_norm] at hnorm
    have hs₂_norm : (Algebra.norm ℤ s₂).natAbs = m₂.natAbs ^ Module.finrank ℚ K := by
      rw [← hm₂_eq, Algebra.norm_algebraMap]
      have hrank : Module.finrank ℤ R = Module.finrank ℚ K :=
        NumberField.RingOfIntegers.rank K
      rw [hrank, Int.natAbs_pow]
    rwa [hs₂_norm] at hnorm
  exact ⟨α, m₂, hα_ne_zero, hm₂, hdvd1, hdvd2⟩

/-! Section 2: Helper lemmas on quadratic rings and integrality -/

lemma rat_den_eq_one_of_sqfree_mul_sq {d : ℕ} (hd : Squarefree d) {q : ℚ} {k : ℤ}
    (h : (d : ℚ) * q ^ 2 = k) : ∃ z : ℤ, (z : ℚ) = q := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (d : ℤ) * q.num ^ 2 = k * (q.den : ℤ) ^ 2 := by
    have h1 : ((d : ℤ) * q.num ^ 2 : ℚ) = (k * (q.den : ℤ) ^ 2 : ℚ) := by
      have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [hq] at h
      field_simp [hden] at h
      push_cast
      linarith
    exact_mod_cast h1
  have hdvd_int : ((q.den ^ 2 : ℕ) : ℤ) ∣ (d : ℤ) * q.num ^ 2 := by
    refine ⟨k, ?_⟩
    push_cast
    linarith
  have hdvd_nat : q.den ^ 2 ∣ d * q.num.natAbs ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd_int
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) :=
    (q.reduced.symm).pow 2 2
  have hden_sq_dvd : q.den ^ 2 ∣ d := hcop.dvd_of_dvd_mul_right hdvd_nat
  have hunit : IsUnit q.den := hd q.den (by simpa [pow_two] using hden_sq_dvd)
  have hden1 : q.den = 1 := Nat.isUnit_iff.mp hunit
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hden1]
  simp

lemma int_of_isIntegral_rat {q : ℚ} (hq : IsIntegral ℤ q) : ∃ z : ℤ, (z : ℚ) = q :=
  IsIntegrallyClosed.isIntegral_iff.mp hq

lemma int_of_isIntegral_algebraMap {K : Type*} [Field K] [CharZero K] {q : ℚ}
    (hq : IsIntegral ℤ (algebraMap ℚ K q)) : ∃ z : ℤ, (z : ℚ) = q :=
  int_of_isIntegral_rat ((isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hq)

/-! Section 3: Extension to 4n + 3 via Q(sqrt(-17)) -/

noncomputable def poly3 : ℚ[X] := X ^ 2 + C 17

lemma poly3_monic : poly3.Monic :=
  Polynomial.monic_X_pow_add_C 17 (by decide)

lemma poly3_natDegree : poly3.natDegree = 2 := by
  unfold poly3
  compute_degree!

lemma poly3_irreducible : Irreducible poly3 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [poly3_natDegree]; decide
  · intro x hx
    simp only [Polynomial.IsRoot, poly3, eval_add, eval_pow, eval_X, eval_C] at hx
    nlinarith [sq_nonneg x]

abbrev K3 : Type := AdjoinRoot poly3

instance instFactIrredPoly3 : Fact (Irreducible poly3) := ⟨poly3_irreducible⟩

noncomputable instance instFieldK3 : Field K3 := AdjoinRoot.instField

noncomputable def pbK3 : PowerBasis ℚ K3 := AdjoinRoot.powerBasis poly3_monic.ne_zero

lemma pbK3_dim : pbK3.dim = 2 := by
  simpa [pbK3] using poly3_natDegree

noncomputable instance instNumberFieldK3 : NumberField K3 where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K3).injective
  to_finiteDimensional := pbK3.finite

lemma finrank_K3 : Module.finrank ℚ K3 = 2 := by
  rw [pbK3.finrank, pbK3_dim]

noncomputable def rt3 : K3 := AdjoinRoot.root poly3

lemma pbK3_gen : pbK3.gen = rt3 := AdjoinRoot.powerBasis_gen poly3_monic.ne_zero

lemma rt3_sq : rt3 ^ 2 = -17 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of poly3) rt3 poly3 = 0 := AdjoinRoot.eval₂_root poly3
  conv_lhs at h => arg 3; unfold poly3
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_ofNat] at h
  linear_combination h

lemma K3_basis_repr (x : K3) :
    ∃ a b : ℚ, x = algebraMap ℚ K3 a + algebraMap ℚ K3 b * rt3 := by
  have hx := (pbK3.basis.sum_repr x).symm
  refine ⟨pbK3.basis.repr x ⟨0, by rw [pbK3_dim]; omega⟩,
    pbK3.basis.repr x ⟨1, by rw [pbK3_dim]; omega⟩, ?_⟩
  conv_lhs => rw [hx]
  have hfin : (Finset.univ : Finset (Fin pbK3.dim)) =
      {⟨0, by rw [pbK3_dim]; omega⟩, ⟨1, by rw [pbK3_dim]; omega⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
    rw [pbK3_dim] at hi; omega
  rw [hfin, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  rw [PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow]
  simp only [pow_zero, pow_one, Algebra.smul_def, mul_one, pbK3_gen]

lemma K3_basis_unique {a₁ b₁ a₂ b₂ : ℚ}
    (h : algebraMap ℚ K3 a₁ + algebraMap ℚ K3 b₁ * rt3 =
         algebraMap ℚ K3 a₂ + algebraMap ℚ K3 b₂ * rt3) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hli := pbK3.basis.linearIndependent
  have h0 : (a₁ - a₂) • pbK3.basis ⟨0, by rw [pbK3_dim]; omega⟩ +
      (b₁ - b₂) • pbK3.basis ⟨1, by rw [pbK3_dim]; omega⟩ = 0 := by
    rw [PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow]
    simp only [pow_zero, pow_one, Algebra.smul_def, mul_one, map_sub, pbK3_gen]
    linear_combination h
  have hlin := Fintype.linearIndependent_iff.mp hli
    (fun i : Fin pbK3.dim => if i.1 = 0 then a₁ - a₂ else b₁ - b₂)
  have hsum : ∑ i : Fin pbK3.dim, (if i.1 = 0 then a₁ - a₂ else b₁ - b₂) • pbK3.basis i = 0 := by
    have hfin : (Finset.univ : Finset (Fin pbK3.dim)) =
        {⟨0, by rw [pbK3_dim]; omega⟩, ⟨1, by rw [pbK3_dim]; omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
      rw [pbK3_dim] at hi; omega
    rw [hfin, Finset.sum_pair (by intro h'; have := congrArg Fin.val h'; simp at this)]
    simpa using h0
  have ha := hlin hsum ⟨0, by rw [pbK3_dim]; omega⟩
  have hb := hlin hsum ⟨1, by rw [pbK3_dim]; omega⟩
  simp at ha hb
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

noncomputable def conj3Hom : K3 →ₐ[ℚ] K3 :=
  AdjoinRoot.liftAlgHom poly3 (Algebra.ofId ℚ K3) (-rt3) (by
    change aeval (-rt3) poly3 = 0
    simp only [poly3, map_add, map_pow, aeval_X, map_ofNat, even_two.neg_pow, rt3_sq]
    ring)

lemma conj3Hom_apply (a b : ℚ) :
    conj3Hom (algebraMap ℚ K3 a + algebraMap ℚ K3 b * rt3) =
    algebraMap ℚ K3 a - algebraMap ℚ K3 b * rt3 := by
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
  have hrt : conj3Hom rt3 = -rt3 := AdjoinRoot.liftAlgHom_root _ _ _ _
  rw [hrt]
  ring

lemma norm_K3_apply (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K3 a + algebraMap ℚ K3 b * rt3) = a ^ 2 + 17 * b ^ 2 := by
  let e : Fin 2 ≃ Fin pbK3.dim := finCongr pbK3_dim.symm
  let b2 : Module.Basis (Fin 2) ℚ K3 := pbK3.basis.reindex e.symm
  rw [Algebra.norm_eq_matrix_det b2]
  have hb0 : b2 0 = 1 := by
    simp only [b2, Module.Basis.reindex_apply, Equiv.symm_symm, PowerBasis.basis_eq_pow]
    change pbK3.gen ^ 0 = 1
    exact pow_zero _
  have hb1 : b2 1 = rt3 := by
    simp only [b2, Module.Basis.reindex_apply, Equiv.symm_symm, PowerBasis.basis_eq_pow]
    change pbK3.gen ^ 1 = rt3
    rw [pow_one, pbK3_gen]
  have hcol0 : ∀ i, b2.repr ((algebraMap ℚ K3 a + algebraMap ℚ K3 b * rt3) * b2 0) i =
      if i = 0 then a else b := by
    intro i
    rw [hb0, mul_one]
    have hmul : algebraMap ℚ K3 a + algebraMap ℚ K3 b * rt3 = a • b2 0 + b • b2 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [hmul, map_add, map_smul, map_smul, b2.repr_self, b2.repr_self]
    fin_cases i <;> simp
  have hcol1 : ∀ i, b2.repr ((algebraMap ℚ K3 a + algebraMap ℚ K3 b * rt3) * b2 1) i =
      if i = 0 then -17 * b else a := by
    intro i
    rw [hb1]
    have hmul : (algebraMap ℚ K3 a + algebraMap ℚ K3 b * rt3) * rt3 =
        (-17 * b) • b2 0 + a • b2 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul, map_neg, map_ofNat]
      linear_combination (algebraMap ℚ K3 b) * rt3_sq
    rw [hmul, map_add, map_smul, map_smul, b2.repr_self, b2.repr_self]
    fin_cases i <;> simp
  rw [Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hcol0, hcol1]
  norm_num
  ring

lemma ringOfIntegers_K3_coords (α : NumberField.RingOfIntegers K3) :
    ∃ p : ℤ × ℤ, (α : K3) = algebraMap ℚ K3 p.1 + algebraMap ℚ K3 p.2 * rt3 := by
  obtain ⟨a, b, hab⟩ := K3_basis_repr (α : K3)
  have hα : IsIntegral ℤ (α : K3) := α.2
  have hα' : IsIntegral ℤ (conj3Hom (α : K3)) := hα.map conj3Hom
  have hsum : IsIntegral ℤ (algebraMap ℚ K3 (2 * a)) := by
    have heq : algebraMap ℚ K3 (2 * a) = (α : K3) + conj3Hom (α : K3) := by
      rw [hab, conj3Hom_apply, map_mul, map_ofNat]
      ring
    rw [heq]
    exact hα.add hα'
  have hprod : IsIntegral ℤ (algebraMap ℚ K3 (a ^ 2 + 17 * b ^ 2)) := by
    have heq : algebraMap ℚ K3 (a ^ 2 + 17 * b ^ 2) = (α : K3) * conj3Hom (α : K3) := by
      rw [hab, conj3Hom_apply, map_add, map_pow, map_mul, map_ofNat, map_pow]
      linear_combination (algebraMap ℚ K3 b) ^ 2 * rt3_sq
    rw [heq]
    exact hα.mul hα'
  obtain ⟨u, hu⟩ := int_of_isIntegral_algebraMap hsum
  obtain ⟨n, hn⟩ := int_of_isIntegral_algebraMap hprod
  have h17 : ((17 : ℕ) : ℚ) * (2 * b) ^ 2 = (4 * n - u ^ 2 : ℤ) := by
    push_cast
    rw [hu, hn]
    ring
  have hsq17 : Squarefree (17 : ℕ) := (by decide : Nat.Prime 17).squarefree
  obtain ⟨v, hv⟩ := rat_den_eq_one_of_sqfree_mul_sq hsq17 h17
  have huv : u ^ 2 + 17 * v ^ 2 = 4 * n := by
    have hq : ((u ^ 2 + 17 * v ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast
      rw [hu, hv, hn]
      ring
    exact_mod_cast hq
  have hu2 : 2 ∣ u := by
    by_contra h
    have hv_mod : v % 2 = 0 ∨ v % 2 = 1 := by omega
    have hmod : (u ^ 2 + 17 * v ^ 2) % 4 = 0 := by omega
    rcases hv_mod with hv0 | hv1
    · have : (u ^ 2 + 17 * v ^ 2) % 4 = 1 := by
        have h1 : u = 2 * (u / 2) + 1 := by omega
        have h2 : v = 2 * (v / 2) := by omega
        rw [h1, h2]; ring_nf; omega
      omega
    · have : (u ^ 2 + 17 * v ^ 2) % 4 = 2 := by
        have h1 : u = 2 * (u / 2) + 1 := by omega
        have h2 : v = 2 * (v / 2) + 1 := by omega
        rw [h1, h2]; ring_nf; omega
      omega
  have hv2 : 2 ∣ v := by
    obtain ⟨u', rfl⟩ := hu2
    by_contra h
    have h2 : v = 2 * (v / 2) + 1 := by omega
    have hmod : ((2 * u') ^ 2 + 17 * v ^ 2) % 4 = 0 := by omega
    rw [h2] at hmod
    ring_nf at hmod
    omega
  obtain ⟨a', ha'⟩ := hu2
  obtain ⟨b', hb'⟩ := hv2
  refine ⟨⟨a', b'⟩, ?_⟩
  have ha_eq : (a' : ℚ) = a := by
    have : (2 * (a' : ℚ)) = 2 * a := by exact_mod_cast (ha'.symm ▸ hu)
    linarith
  have hb_eq : (b' : ℚ) = b := by
    have : (2 * (b' : ℚ)) = 2 * b := by exact_mod_cast (hb'.symm ▸ hv)
    linarith
  dsimp only
  rw [ha_eq, hb_eq, hab]

lemma norm_ringOfIntegers_K3 (α : NumberField.RingOfIntegers K3) :
    ∃ a b : ℤ, Algebra.norm ℤ α = a ^ 2 + 17 * b ^ 2 := by
  obtain ⟨⟨a, b⟩, hab⟩ := ringOfIntegers_K3_coords α
  refine ⟨a, b, ?_⟩
  have h1 : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K3) := Algebra.coe_norm_int α
  rw [hab, norm_K3_apply] at h1
  exact_mod_cast h1

lemma odd_part_mod_four_of_sq_add_17_sq :
    ∀ n : ℕ, ∀ a b : ℤ, ∀ k m : ℕ,
      (a ^ 2 + 17 * b ^ 2).natAbs = n → n = 2 ^ k * m → Odd m → m % 4 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b k m hn hkm hm
    have hm_pos : 0 < m := by obtain ⟨r, rfl⟩ := hm; omega
    have hn_pos : 0 < n := by rw [hkm]; positivity
    have hpos : 0 < a ^ 2 + 17 * b ^ 2 := by
      have hnn : 0 ≤ a ^ 2 + 17 * b ^ 2 := by positivity
      omega
    have hn_eq : (n : ℤ) = a ^ 2 + 17 * b ^ 2 := by
      rw [← hn, Int.natAbs_of_nonneg (le_of_lt hpos)]
    by_cases ha : 2 ∣ a
    · by_cases hb : 2 ∣ b
      · obtain ⟨a', rfl⟩ := ha
        obtain ⟨b', rfl⟩ := hb
        have h4 : (4 : ℤ) * (a' ^ 2 + 17 * b' ^ 2) = (n : ℤ) := by linarith
        have h4n : 4 ∣ n := by
          refine ⟨(a' ^ 2 + 17 * b' ^ 2).natAbs, ?_⟩
          have hnn : 0 ≤ a' ^ 2 + 17 * b' ^ 2 := by positivity
          have : ((4 * (a' ^ 2 + 17 * b' ^ 2).natAbs : ℕ) : ℤ) = (n : ℤ) := by
            push_cast; rw [abs_of_nonneg hnn]; linarith
          exact_mod_cast this.symm
        have hk2 : 2 ≤ k := by
          by_contra hk
          have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl
          · simp at hkm; obtain ⟨r, rfl⟩ := hm; omega
          · simp at hkm; obtain ⟨r, rfl⟩ := hm; omega
        have hn' : (a' ^ 2 + 17 * b' ^ 2).natAbs = n / 4 := by
          have hnn : 0 ≤ a' ^ 2 + 17 * b' ^ 2 := by positivity
          have : ((a' ^ 2 + 17 * b' ^ 2).natAbs : ℤ) = a' ^ 2 + 17 * b' ^ 2 :=
            Int.natAbs_of_nonneg hnn
          omega
        have hlt : n / 4 < n := by omega
        have hkm' : n / 4 = 2 ^ (k - 2) * m := by
          have hk_eq : 2 ^ k = 4 * 2 ^ (k - 2) := by
            have : k = (k - 2) + 2 := by omega
            conv_lhs => rw [this, pow_add]
            ring
          rw [hkm, hk_eq, mul_assoc]
          exact Nat.mul_div_cancel_left _ (by decide)
        exact ih (n / 4) hlt a' b' (k - 2) m hn' hkm' hm
      · have hmod : (n : ℤ) % 4 = 1 := by
          obtain ⟨a', rfl⟩ := ha
          have hb1 : b = 2 * (b / 2) + 1 := by omega
          rw [hb1] at hn_eq
          ring_nf at hn_eq
          omega
        have hk0 : k = 0 := by
          by_contra hk
          have h2 : 2 ∣ n := by
            rw [hkm]
            exact dvd_mul_of_dvd_left (dvd_pow_self 2 hk) m
          omega
        rw [hk0, pow_zero, one_mul] at hkm
        omega
    · by_cases hb : 2 ∣ b
      · have hmod : (n : ℤ) % 4 = 1 := by
          obtain ⟨b', rfl⟩ := hb
          have ha1 : a = 2 * (a / 2) + 1 := by omega
          rw [ha1] at hn_eq
          ring_nf at hn_eq
          omega
        have hk0 : k = 0 := by
          by_contra hk
          have h2 : 2 ∣ n := by
            rw [hkm]
            exact dvd_mul_of_dvd_left (dvd_pow_self 2 hk) m
          omega
        rw [hk0, pow_zero, one_mul] at hkm
        omega
      · have hmod8 : (n : ℤ) % 8 = 2 := by
          have ha1 : a = 2 * (a / 2) + 1 := by omega
          have hb1 : b = 2 * (b / 2) + 1 := by omega
          have ha_sq : a ^ 2 % 8 = 1 := by
            have hq : a / 2 = 2 * ((a / 2) / 2) ∨ a / 2 = 2 * ((a / 2) / 2) + 1 := by omega
            rcases hq with hq | hq <;> { rw [ha1, hq]; ring_nf; omega }
          have hb_sq : b ^ 2 % 8 = 1 := by
            have hq : b / 2 = 2 * ((b / 2) / 2) ∨ b / 2 = 2 * ((b / 2) / 2) + 1 := by omega
            rcases hq with hq | hq <;> { rw [hb1, hq]; ring_nf; omega }
          omega
        have hk1 : k = 1 := by
          by_contra hk
          have hk0_or_ge2 : k = 0 ∨ 2 ≤ k := by omega
          rcases hk0_or_ge2 with rfl | hk2
          · simp at hkm; obtain ⟨r, rfl⟩ := hm; omega
          · have h4 : 4 ∣ n := by
              rw [hkm]
              have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk2
              exact dvd_mul_of_dvd_left this m
            omega
        rw [hk1, pow_one] at hkm
        omega

noncomputable def hom3 : NumberField.RingOfIntegers K3 →+* ZMod 3 := by
  classical
  let f : NumberField.RingOfIntegers K3 → ZMod 3 := fun α =>
    let p := Classical.choose (ringOfIntegers_K3_coords α)
    ((p.1 + p.2 : ℤ) : ZMod 3)
  have hf_spec : ∀ (α : NumberField.RingOfIntegers K3) (a b : ℤ),
      (α : K3) = algebraMap ℚ K3 a + algebraMap ℚ K3 b * rt3 →
      f α = ((a + b : ℤ) : ZMod 3) := by
    intro α a b hab
    have h0 := Classical.choose_spec (ringOfIntegers_K3_coords α)
    have ⟨ha, hb⟩ := K3_basis_unique (h0.symm.trans hab)
    have ha' : (Classical.choose (ringOfIntegers_K3_coords α)).1 = a := by exact_mod_cast ha
    have hb' : (Classical.choose (ringOfIntegers_K3_coords α)).2 = b := by exact_mod_cast hb
    dsimp only [f]
    rw [ha', hb']
  refine
    { toFun := f
      map_one' := by
        rw [hf_spec 1 1 0 (by simp)]
        simp
      map_zero' := by
        rw [hf_spec 0 0 0 (by simp)]
        simp
      map_add' := fun x y => by
        obtain ⟨⟨a₁, b₁⟩, h₁⟩ := ringOfIntegers_K3_coords x
        obtain ⟨⟨a₂, b₂⟩, h₂⟩ := ringOfIntegers_K3_coords y
        have hxy : ((x + y : NumberField.RingOfIntegers K3) : K3) =
            algebraMap ℚ K3 (a₁ + a₂ : ℤ) + algebraMap ℚ K3 (b₁ + b₂ : ℤ) * rt3 := by
          have hcoe : ((x + y : NumberField.RingOfIntegers K3) : K3) = (x : K3) + (y : K3) := rfl
          rw [hcoe, h₁, h₂]
          simp only [Int.cast_add, map_add]
          ring
        rw [hf_spec _ _ _ h₁, hf_spec _ _ _ h₂, hf_spec _ _ _ hxy]
        push_cast; ring
      map_mul' := fun x y => by
        obtain ⟨⟨a₁, b₁⟩, h₁⟩ := ringOfIntegers_K3_coords x
        obtain ⟨⟨a₂, b₂⟩, h₂⟩ := ringOfIntegers_K3_coords y
        have hxy : ((x * y : NumberField.RingOfIntegers K3) : K3) =
            algebraMap ℚ K3 (a₁ * a₂ - 17 * b₁ * b₂ : ℤ) +
            algebraMap ℚ K3 (a₁ * b₂ + b₁ * a₂ : ℤ) * rt3 := by
          have hcoe : ((x * y : NumberField.RingOfIntegers K3) : K3) = (x : K3) * (y : K3) := rfl
          rw [hcoe, h₁, h₂]
          simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
            map_add, map_sub, map_mul, map_ofNat]
          linear_combination (algebraMap ℚ K3 b₁ * algebraMap ℚ K3 b₂) * rt3_sq
        rw [hf_spec _ _ _ h₁, hf_spec _ _ _ h₂, hf_spec _ _ _ hxy]
        have h17 : (17 : ZMod 3) = -1 := by decide
        push_cast
        rw [h17]
        ring }

lemma hom3_surjective : Function.Surjective hom3 := by
  intro z
  refine ⟨(z.val : NumberField.RingOfIntegers K3), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma mod_four_eq_one_of_dvd_awayPrimes3 {m : ℤ}
    (hm : m ∈ awayPrimes { p : ℕ | p.Prime ∧ p % 4 = 3 })
    {d : ℕ} (hd_odd : Odd d) (hd_dvd : d ∣ m.natAbs ^ 2) : d % 4 = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · rw [hd1]
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hp_dvd_m : p ∣ m.natAbs := hp.dvd_of_dvd_pow (hpd.trans hd_dvd)
      have hp_not : p ∉ { p : ℕ | p.Prime ∧ p % 4 = 3 } :=
        prime_dvd_mem_awayPrimes hm hp hp_dvd_m
      have hp_ne_2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpd
        obtain ⟨r, rfl⟩ := hd_odd
        omega
      have hp_mod4 : p % 4 = 1 := by
        have hodd := hp.eq_two_or_odd.resolve_left hp_ne_2
        have hne3 : p % 4 ≠ 3 := fun h3 => hp_not ⟨hp, h3⟩
        omega
      obtain ⟨d', rfl⟩ := hpd
      have hd'_odd : Odd d' := by
        rcases Nat.even_or_odd d' with ⟨r, rfl⟩ | h
        · exfalso
          obtain ⟨s, hs⟩ := hd_odd
          have h2 : 2 ∣ p * (r + r) := ⟨p * r, by ring⟩
          omega
        · exact h
      have hd'_lt : d' < p * d' := by
        have hp2 : 2 ≤ p := hp.two_le
        have hd'_pos : 0 < d' := by obtain ⟨r, rfl⟩ := hd'_odd; omega
        nlinarith
      have hd'_mod : d' % 4 = 1 :=
        ih d' hd'_lt hd'_odd ((dvd_mul_left d' p).trans hd_dvd)
      rw [Nat.mul_mod, hp_mod4, hd'_mod]

lemma not_isPrincipalIdealRing_K3 :
    ¬ IsPrincipalIdealRing
      (AwayLocalization { p : ℕ | p.Prime ∧ p % 4 = 3 } (NumberField.RingOfIntegers K3)) := by
  intro hpid
  let T₃ := { p : ℕ | p.Prime ∧ p % 4 = 3 }
  let P₃ : Ideal (NumberField.RingOfIntegers K3) := RingHom.ker hom3
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hP₃_max : P₃.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective hom3 hom3_surjective
  have hP₃_prime : P₃.IsPrime := hP₃_max.isPrime
  have hP₃_norm : Ideal.absNorm P₃ = 3 := by
    rw [Ideal.absNorm_apply]
    let e := Ideal.quotientKerAlgEquivOfSurjective (f := hom3.toIntAlgHom) hom3_surjective
    change Nat.card (NumberField.RingOfIntegers K3 ⧸ RingHom.ker hom3.toIntAlgHom) = 3
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hprinc : (P₃.map (algebraMap (NumberField.RingOfIntegers K3)
      (AwayLocalization T₃ (NumberField.RingOfIntegers K3)))).IsPrincipal :=
    IsPrincipalIdealRing.principal _
  obtain ⟨α, m, hα_ne, hm, h3_dvd, hnorm_dvd⟩ :=
    norm_bounds_of_isPrincipal_localization (T := T₃) (by decide : Nat.Prime 3)
      ⟨by decide, by decide⟩ hP₃_prime hP₃_norm hprinc
  rw [finrank_K3] at hnorm_dvd
  obtain ⟨a, b, hab⟩ := norm_ringOfIntegers_K3 α
  have hN_pos : 0 < (Algebra.norm ℤ α).natAbs := by
    rw [Int.natAbs_pos]
    intro h0
    have hq0 : Algebra.norm ℚ (α : K3) = 0 := by
      rw [← Algebra.coe_norm_int, h0, Int.cast_zero]
    have hα0 : (α : K3) = 0 := Algebra.norm_eq_zero_iff.mp hq0
    exact hα_ne (Subtype.ext hα0)
  let N := (Algebra.norm ℤ α).natAbs
  let k := padicValNat 2 N
  let M := N / 2 ^ k
  have h2k_dvd : 2 ^ k ∣ N := pow_padicValNat_dvd
  have hN_eq : N = 2 ^ k * M := (Nat.mul_div_cancel' h2k_dvd).symm
  have hM_odd : Odd M := by
    rw [Nat.odd_iff]
    by_contra h
    have h2M : 2 ∣ M := by omega
    have h2k1 : 2 ^ (k + 1) ∣ N := by
      rw [hN_eq, pow_succ]
      exact Nat.mul_dvd_mul_left (2 ^ k) h2M
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hle := (padicValNat_dvd_iff_le hN_pos.ne').mp h2k1
    change k + 1 ≤ k at hle
    omega
  have hM_mod1 : M % 4 = 1 :=
    odd_part_mod_four_of_sq_add_17_sq N a b k M (hab ▸ rfl) hN_eq hM_odd
  have h3_dvd_M : 3 ∣ M := by
    have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
    exact hcop.dvd_of_dvd_mul_left (hN_eq ▸ h3_dvd)
  obtain ⟨d, hd_eq⟩ := h3_dvd_M
  have hd_odd : Odd d := by
    rcases Nat.even_or_odd d with ⟨r, rfl⟩ | h
    · exfalso; obtain ⟨s, hs⟩ := hM_odd; rw [hd_eq] at hs; omega
    · exact h
  have hd_dvd : d ∣ m.natAbs ^ 2 := by
    have h3d : 3 * d ∣ m.natAbs ^ 2 * 3 := by
      calc 3 * d = M := hd_eq.symm
        _ ∣ N := ⟨2 ^ k, by rw [hN_eq, mul_comm]⟩
        _ ∣ m.natAbs ^ 2 * 3 := hnorm_dvd
    rw [mul_comm (m.natAbs ^ 2) 3] at h3d
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h3d
  have hd_mod1 : d % 4 = 1 := mod_four_eq_one_of_dvd_awayPrimes3 hm hd_odd hd_dvd
  have hM_mod3 : M % 4 = 3 := by rw [hd_eq, Nat.mul_mod, hd_mod1]
  omega

/-! Section 4: Extension to 4n + 1 via Q(i, sqrt(34)) -/

noncomputable def polyL1 : ℚ[X] := X ^ 2 - C 34

lemma polyL1_monic : polyL1.Monic :=
  Polynomial.monic_X_pow_sub_C 34 (by decide)

lemma polyL1_natDegree : polyL1.natDegree = 2 := by
  unfold polyL1
  compute_degree!

lemma sqfree34 : Squarefree (34 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp h
  have hle : p ≤ 6 := by
    have : p * p ≤ 34 := Nat.le_of_dvd (by decide) h
    nlinarith
  have hge : 2 ≤ p := hp.two_le
  interval_cases p <;> omega

lemma polyL1_irreducible : Irreducible polyL1 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [polyL1_natDegree]; decide
  · intro x hx
    simp only [Polynomial.IsRoot, polyL1, eval_sub, eval_pow, eval_X, eval_C] at hx
    have h34 : x ^ 2 = 34 := sub_eq_zero.mp hx
    have h1 : ((1 : ℕ) : ℚ) * x ^ 2 = (34 : ℤ) := by push_cast; linarith
    obtain ⟨z, hz⟩ := rat_den_eq_one_of_sqfree_mul_sq (by simp : Squarefree (1 : ℕ)) h1
    have hz2 : z ^ 2 = 34 := by
      have : ((z ^ 2 : ℤ) : ℚ) = (34 : ℚ) := by push_cast; rw [hz]; exact h34
      exact_mod_cast this
    have hnat : z.natAbs ^ 2 = 34 := by
      have : ((z.natAbs ^ 2 : ℕ) : ℤ) = 34 := by rw [Nat.cast_pow, Int.natAbs_sq]; exact hz2
      exact_mod_cast this
    have hz_bound : z.natAbs ≤ 6 := by nlinarith
    interval_cases h : z.natAbs <;> omega

abbrev L1 : Type := AdjoinRoot polyL1

instance instFactIrredPolyL1 : Fact (Irreducible polyL1) := ⟨polyL1_irreducible⟩

noncomputable instance instFieldL1 : Field L1 := AdjoinRoot.instField

noncomputable def pbL1 : PowerBasis ℚ L1 := AdjoinRoot.powerBasis polyL1_monic.ne_zero

lemma pbL1_dim : pbL1.dim = 2 := by
  simpa [pbL1] using polyL1_natDegree

noncomputable instance instFiniteDimL1 : FiniteDimensional ℚ L1 := pbL1.finite

lemma finrank_L1 : Module.finrank ℚ L1 = 2 := by
  rw [pbL1.finrank, pbL1_dim]

noncomputable def rt34 : L1 := AdjoinRoot.root polyL1

lemma pbL1_gen : pbL1.gen = rt34 := AdjoinRoot.powerBasis_gen polyL1_monic.ne_zero

lemma rt34_sq : rt34 ^ 2 = 34 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of polyL1) rt34 polyL1 = 0 := AdjoinRoot.eval₂_root polyL1
  conv_lhs at h => arg 3; unfold polyL1
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat] at h
  linear_combination h

lemma L1_basis_repr (x : L1) :
    ∃ a b : ℚ, x = algebraMap ℚ L1 a + algebraMap ℚ L1 b * rt34 := by
  have hx := (pbL1.basis.sum_repr x).symm
  refine ⟨pbL1.basis.repr x ⟨0, by rw [pbL1_dim]; omega⟩,
    pbL1.basis.repr x ⟨1, by rw [pbL1_dim]; omega⟩, ?_⟩
  conv_lhs => rw [hx]
  have hfin : (Finset.univ : Finset (Fin pbL1.dim)) =
      {⟨0, by rw [pbL1_dim]; omega⟩, ⟨1, by rw [pbL1_dim]; omega⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
    rw [pbL1_dim] at hi; omega
  rw [hfin, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  rw [PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow]
  simp only [pow_zero, pow_one, Algebra.smul_def, mul_one, pbL1_gen]

lemma L1_basis_unique {a₁ b₁ a₂ b₂ : ℚ}
    (h : algebraMap ℚ L1 a₁ + algebraMap ℚ L1 b₁ * rt34 =
         algebraMap ℚ L1 a₂ + algebraMap ℚ L1 b₂ * rt34) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hli := pbL1.basis.linearIndependent
  have h0 : (a₁ - a₂) • pbL1.basis ⟨0, by rw [pbL1_dim]; omega⟩ +
      (b₁ - b₂) • pbL1.basis ⟨1, by rw [pbL1_dim]; omega⟩ = 0 := by
    rw [PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow]
    simp only [pow_zero, pow_one, Algebra.smul_def, mul_one, map_sub, pbL1_gen]
    linear_combination h
  have hlin := Fintype.linearIndependent_iff.mp hli
    (fun i : Fin pbL1.dim => if i.1 = 0 then a₁ - a₂ else b₁ - b₂)
  have hsum : ∑ i : Fin pbL1.dim, (if i.1 = 0 then a₁ - a₂ else b₁ - b₂) • pbL1.basis i = 0 := by
    have hfin : (Finset.univ : Finset (Fin pbL1.dim)) =
        {⟨0, by rw [pbL1_dim]; omega⟩, ⟨1, by rw [pbL1_dim]; omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
      rw [pbL1_dim] at hi; omega
    rw [hfin, Finset.sum_pair (by intro h'; have := congrArg Fin.val h'; simp at this)]
    simpa using h0
  have ha := hlin hsum ⟨0, by rw [pbL1_dim]; omega⟩
  have hb := hlin hsum ⟨1, by rw [pbL1_dim]; omega⟩
  simp at ha hb
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

noncomputable def conjL1Hom : L1 →ₐ[ℚ] L1 :=
  AdjoinRoot.liftAlgHom polyL1 (Algebra.ofId ℚ L1) (-rt34) (by
    change aeval (-rt34) polyL1 = 0
    simp only [polyL1, map_sub, map_pow, aeval_X, map_ofNat, even_two.neg_pow, rt34_sq]
    ring)

lemma conjL1Hom_apply (a b : ℚ) :
    conjL1Hom (algebraMap ℚ L1 a + algebraMap ℚ L1 b * rt34) =
    algebraMap ℚ L1 a - algebraMap ℚ L1 b * rt34 := by
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
  have hrt : conjL1Hom rt34 = -rt34 := AdjoinRoot.liftAlgHom_root _ _ _ _
  rw [hrt]
  ring

lemma norm_L1_apply (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ L1 a + algebraMap ℚ L1 b * rt34) = a ^ 2 - 34 * b ^ 2 := by
  let e : Fin 2 ≃ Fin pbL1.dim := finCongr pbL1_dim.symm
  let b2 : Module.Basis (Fin 2) ℚ L1 := pbL1.basis.reindex e.symm
  rw [Algebra.norm_eq_matrix_det b2]
  have hb0 : b2 0 = 1 := by
    simp only [b2, Module.Basis.reindex_apply, Equiv.symm_symm, PowerBasis.basis_eq_pow]
    change pbL1.gen ^ 0 = 1
    exact pow_zero _
  have hb1 : b2 1 = rt34 := by
    simp only [b2, Module.Basis.reindex_apply, Equiv.symm_symm, PowerBasis.basis_eq_pow]
    change pbL1.gen ^ 1 = rt34
    rw [pow_one, pbL1_gen]
  have hcol0 : ∀ i, b2.repr ((algebraMap ℚ L1 a + algebraMap ℚ L1 b * rt34) * b2 0) i =
      if i = 0 then a else b := by
    intro i; rw [hb0, mul_one]
    have hmul : algebraMap ℚ L1 a + algebraMap ℚ L1 b * rt34 = a • b2 0 + b • b2 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [hmul, map_add, map_smul, map_smul, b2.repr_self, b2.repr_self]
    fin_cases i <;> simp
  have hcol1 : ∀ i, b2.repr ((algebraMap ℚ L1 a + algebraMap ℚ L1 b * rt34) * b2 1) i =
      if i = 0 then 34 * b else a := by
    intro i; rw [hb1]
    have hmul : (algebraMap ℚ L1 a + algebraMap ℚ L1 b * rt34) * rt34 =
        (34 * b) • b2 0 + a • b2 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul, map_ofNat]
      linear_combination (algebraMap ℚ L1 b) * rt34_sq
    rw [hmul, map_add, map_smul, map_smul, b2.repr_self, b2.repr_self]
    fin_cases i <;> simp
  rw [Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hcol0, hcol1]
  norm_num
  ring

lemma isIntegral_L1_two_mul {y : L1} (hy : IsIntegral ℤ y) :
    ∃ u v : ℤ, 2 * y = algebraMap ℚ L1 u + algebraMap ℚ L1 v * rt34 := by
  obtain ⟨a, b, hab⟩ := L1_basis_repr y
  have hy' : IsIntegral ℤ (conjL1Hom y) := hy.map conjL1Hom
  have hsum : IsIntegral ℤ (algebraMap ℚ L1 (2 * a)) := by
    have heq : algebraMap ℚ L1 (2 * a) = y + conjL1Hom y := by
      rw [hab, conjL1Hom_apply, map_mul, map_ofNat]; ring
    rw [heq]; exact hy.add hy'
  have hprod : IsIntegral ℤ (algebraMap ℚ L1 (a ^ 2 - 34 * b ^ 2)) := by
    have heq : algebraMap ℚ L1 (a ^ 2 - 34 * b ^ 2) = y * conjL1Hom y := by
      rw [hab, conjL1Hom_apply, map_sub, map_pow, map_mul, map_ofNat, map_pow]
      linear_combination (algebraMap ℚ L1 b) ^ 2 * rt34_sq
    rw [heq]; exact hy.mul hy'
  have : CharZero L1 := charZero_of_injective_algebraMap (algebraMap ℚ L1).injective
  obtain ⟨u, hu⟩ := int_of_isIntegral_algebraMap hsum
  obtain ⟨n, hn⟩ := int_of_isIntegral_algebraMap hprod
  have h34 : ((34 : ℕ) : ℚ) * (2 * b) ^ 2 = (u ^ 2 - 4 * n : ℤ) := by
    push_cast; rw [hu, hn]; ring
  obtain ⟨v, hv⟩ := rat_den_eq_one_of_sqfree_mul_sq sqfree34 h34
  refine ⟨u, v, ?_⟩
  rw [hab, hu, hv]
  simp only [map_mul, map_ofNat]
  ring

noncomputable def polyK1 : L1[X] := X ^ 2 + C 1

lemma polyK1_monic : polyK1.Monic :=
  Polynomial.monic_X_pow_add_C 1 (by decide)

lemma polyK1_natDegree : polyK1.natDegree = 2 := by
  unfold polyK1
  compute_degree!

lemma polyK1_irreducible : Irreducible polyK1 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [polyK1_natDegree]; decide
  · intro x hx
    simp only [Polynomial.IsRoot, polyK1, eval_add, eval_pow, eval_X, eval_C] at hx
    obtain ⟨a, b, rfl⟩ := L1_basis_repr x
    have hsq : (algebraMap ℚ L1 a + algebraMap ℚ L1 b * rt34) ^ 2 + 1 =
        algebraMap ℚ L1 (a ^ 2 + 34 * b ^ 2 + 1) + algebraMap ℚ L1 (2 * a * b) * rt34 := by
      simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
      linear_combination (algebraMap ℚ L1 b) ^ 2 * rt34_sq
    rw [hsq] at hx
    have h0 : algebraMap ℚ L1 (a ^ 2 + 34 * b ^ 2 + 1) + algebraMap ℚ L1 (2 * a * b) * rt34 =
        algebraMap ℚ L1 0 + algebraMap ℚ L1 0 * rt34 := by simpa using hx
    have ⟨hre, _⟩ := L1_basis_unique h0
    nlinarith [sq_nonneg a, sq_nonneg b]

abbrev K1 : Type := AdjoinRoot polyK1

instance instFactIrredPolyK1 : Fact (Irreducible polyK1) := ⟨polyK1_irreducible⟩

noncomputable instance instFieldK1 : Field K1 := AdjoinRoot.instField

noncomputable def pbK1 : PowerBasis L1 K1 := AdjoinRoot.powerBasis polyK1_monic.ne_zero

lemma pbK1_dim : pbK1.dim = 2 := by
  simpa [pbK1] using polyK1_natDegree

noncomputable instance instCharZeroL1 : CharZero L1 :=
  charZero_of_injective_algebraMap (algebraMap ℚ L1).injective

noncomputable instance instCharZeroK1 : CharZero K1 :=
  charZero_of_injective_algebraMap (R := ℚ)
    ((algebraMap L1 K1).injective.comp (algebraMap ℚ L1).injective)

instance instIsScalarTowerK1 : IsScalarTower ℚ L1 K1 :=
  IsScalarTower.of_algebraMap_eq fun q => (map_ratCast (algebraMap L1 K1) q).symm

noncomputable instance instFiniteDimL1K1 : FiniteDimensional L1 K1 := pbK1.finite

noncomputable instance instNumberFieldK1 : NumberField K1 where
  to_charZero := instCharZeroK1
  to_finiteDimensional := Module.Finite.trans L1 K1

lemma finrank_K1 : Module.finrank ℚ K1 = 4 := by
  rw [← Module.finrank_mul_finrank ℚ L1 K1, finrank_L1, pbK1.finrank, pbK1_dim]

noncomputable def imK1 : K1 := AdjoinRoot.root polyK1

lemma pbK1_gen : pbK1.gen = imK1 := AdjoinRoot.powerBasis_gen polyK1_monic.ne_zero

lemma imK1_sq : imK1 ^ 2 = -1 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of polyK1) imK1 polyK1 = 0 := AdjoinRoot.eval₂_root polyK1
  conv_lhs at h => arg 3; unfold polyK1
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_one] at h
  linear_combination h

lemma K1_basis_repr (x : K1) :
    ∃ c d : L1, x = algebraMap L1 K1 c + algebraMap L1 K1 d * imK1 := by
  have hx := (pbK1.basis.sum_repr x).symm
  refine ⟨pbK1.basis.repr x ⟨0, by rw [pbK1_dim]; omega⟩,
    pbK1.basis.repr x ⟨1, by rw [pbK1_dim]; omega⟩, ?_⟩
  conv_lhs => rw [hx]
  have hfin : (Finset.univ : Finset (Fin pbK1.dim)) =
      {⟨0, by rw [pbK1_dim]; omega⟩, ⟨1, by rw [pbK1_dim]; omega⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
    rw [pbK1_dim] at hi; omega
  rw [hfin, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  rw [PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow]
  simp only [pow_zero, pow_one, Algebra.smul_def, mul_one, pbK1_gen]

lemma K1_basis_unique {c₁ d₁ c₂ d₂ : L1}
    (h : algebraMap L1 K1 c₁ + algebraMap L1 K1 d₁ * imK1 =
         algebraMap L1 K1 c₂ + algebraMap L1 K1 d₂ * imK1) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hli := pbK1.basis.linearIndependent
  have h0 : (c₁ - c₂) • pbK1.basis ⟨0, by rw [pbK1_dim]; omega⟩ +
      (d₁ - d₂) • pbK1.basis ⟨1, by rw [pbK1_dim]; omega⟩ = 0 := by
    rw [PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow]
    simp only [pow_zero, pow_one, Algebra.smul_def, mul_one, map_sub, pbK1_gen]
    linear_combination h
  have hlin := Fintype.linearIndependent_iff.mp hli
    (fun i : Fin pbK1.dim => if i.1 = 0 then c₁ - c₂ else d₁ - d₂)
  have hsum : ∑ i : Fin pbK1.dim, (if i.1 = 0 then c₁ - c₂ else d₁ - d₂) • pbK1.basis i = 0 := by
    have hfin : (Finset.univ : Finset (Fin pbK1.dim)) =
        {⟨0, by rw [pbK1_dim]; omega⟩, ⟨1, by rw [pbK1_dim]; omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
      rw [pbK1_dim] at hi; omega
    rw [hfin, Finset.sum_pair (by intro h'; have := congrArg Fin.val h'; simp at this)]
    simpa using h0
  have hc := hlin hsum ⟨0, by rw [pbK1_dim]; omega⟩
  have hd := hlin hsum ⟨1, by rw [pbK1_dim]; omega⟩
  simp at hc hd
  exact ⟨sub_eq_zero.mp hc, sub_eq_zero.mp hd⟩

noncomputable def conjImK1 : K1 →ₐ[L1] K1 :=
  AdjoinRoot.liftAlgHom polyK1 (Algebra.ofId L1 K1) (-imK1) (by
    change aeval (-imK1) polyK1 = 0
    simp only [polyK1, map_add, map_pow, aeval_X, map_one, even_two.neg_pow, imK1_sq]
    ring)

lemma conjImK1_apply (c d : L1) :
    conjImK1 (algebraMap L1 K1 c + algebraMap L1 K1 d * imK1) =
    algebraMap L1 K1 c - algebraMap L1 K1 d * imK1 := by
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
  have him : conjImK1 imK1 = -imK1 := AdjoinRoot.liftAlgHom_root _ _ _ _
  rw [him]
  ring

noncomputable def conjRtK1 : K1 →ₐ[ℚ] K1 :=
  AdjoinRoot.liftAlgHom polyK1 ((IsScalarTower.toAlgHom ℚ L1 K1).comp conjL1Hom) imK1 (by
    change Polynomial.eval₂ ((algebraMap L1 K1).comp conjL1Hom.toRingHom) imK1 polyK1 = 0
    conv_lhs => arg 3; unfold polyK1
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_one]
    linear_combination imK1_sq)

lemma conjRtK1_apply (c d : L1) :
    conjRtK1 (algebraMap L1 K1 c + algebraMap L1 K1 d * imK1) =
    algebraMap L1 K1 (conjL1Hom c) + algebraMap L1 K1 (conjL1Hom d) * imK1 := by
  rw [map_add, map_mul]
  have him : conjRtK1 imK1 = imK1 := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hof : ∀ x : L1, conjRtK1 (algebraMap L1 K1 x) = algebraMap L1 K1 (conjL1Hom x) :=
    fun x => AdjoinRoot.liftAlgHom_of _ _ _ _ x
  rw [him, hof c, hof d]

lemma norm_L1_K1_apply (c d : L1) :
    Algebra.norm L1 (algebraMap L1 K1 c + algebraMap L1 K1 d * imK1) = c ^ 2 + d ^ 2 := by
  let e : Fin 2 ≃ Fin pbK1.dim := finCongr pbK1_dim.symm
  let b2 : Module.Basis (Fin 2) L1 K1 := pbK1.basis.reindex e.symm
  rw [Algebra.norm_eq_matrix_det b2]
  have hb0 : b2 0 = 1 := by
    simp only [b2, Module.Basis.reindex_apply, Equiv.symm_symm, PowerBasis.basis_eq_pow]
    change pbK1.gen ^ 0 = 1
    exact pow_zero _
  have hb1 : b2 1 = imK1 := by
    simp only [b2, Module.Basis.reindex_apply, Equiv.symm_symm, PowerBasis.basis_eq_pow]
    change pbK1.gen ^ 1 = imK1
    rw [pow_one, pbK1_gen]
  have hcol0 : ∀ i, b2.repr ((algebraMap L1 K1 c + algebraMap L1 K1 d * imK1) * b2 0) i =
      if i = 0 then c else d := by
    intro i; rw [hb0, mul_one]
    have hmul : algebraMap L1 K1 c + algebraMap L1 K1 d * imK1 = c • b2 0 + d • b2 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [hmul, map_add, map_smul, map_smul, b2.repr_self, b2.repr_self]
    fin_cases i <;> simp
  have hcol1 : ∀ i, b2.repr ((algebraMap L1 K1 c + algebraMap L1 K1 d * imK1) * b2 1) i =
      if i = 0 then -d else c := by
    intro i; rw [hb1]
    have hmul : (algebraMap L1 K1 c + algebraMap L1 K1 d * imK1) * imK1 =
        (-d) • b2 0 + c • b2 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one, map_neg]
      linear_combination (algebraMap L1 K1 d) * imK1_sq
    rw [hmul, map_add, map_smul, map_smul, b2.repr_self, b2.repr_self]
    fin_cases i <;> simp
  rw [Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hcol0, hcol1]
  norm_num
  ring

lemma isIntegral_imK1 : IsIntegral ℤ imK1 := by
  refine ⟨X ^ 2 + C 1, Polynomial.monic_X_pow_add_C 1 (by decide), ?_⟩
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_one]
  linear_combination imK1_sq

lemma ringOfIntegers_K1_four_mul (α : NumberField.RingOfIntegers K1) :
    ∃ p : ℤ × ℤ × ℤ × ℤ,
      4 * (α : K1) =
        algebraMap L1 K1 (algebraMap ℚ L1 p.1 + algebraMap ℚ L1 p.2.1 * rt34) +
        algebraMap L1 K1 (algebraMap ℚ L1 p.2.2.1 + algebraMap ℚ L1 p.2.2.2 * rt34) * imK1 := by
  obtain ⟨c, d, hcd⟩ := K1_basis_repr (α : K1)
  have hα : IsIntegral ℤ (α : K1) := α.2
  have hα' : IsIntegral ℤ (conjImK1 (α : K1)) := hα.map conjImK1
  have h2c_K1 : IsIntegral ℤ (algebraMap L1 K1 (2 * c)) := by
    have heq : algebraMap L1 K1 (2 * c) = (α : K1) + conjImK1 (α : K1) := by
      rw [hcd, conjImK1_apply, map_mul, map_ofNat]; ring
    rw [heq]; exact hα.add hα'
  have h2d_K1 : IsIntegral ℤ (algebraMap L1 K1 (2 * d)) := by
    have heq : algebraMap L1 K1 (2 * d) = (-imK1) * ((α : K1) - conjImK1 (α : K1)) := by
      rw [hcd, conjImK1_apply, map_mul, map_ofNat]
      linear_combination (2 * algebraMap L1 K1 d) * imK1_sq
    rw [heq]
    exact isIntegral_imK1.neg.mul (hα.sub hα')
  have h2c : IsIntegral ℤ (2 * c) :=
    (isIntegral_algebraMap_iff (algebraMap L1 K1).injective).mp h2c_K1
  have h2d : IsIntegral ℤ (2 * d) :=
    (isIntegral_algebraMap_iff (algebraMap L1 K1).injective).mp h2d_K1
  obtain ⟨u₀, u₁, hu01⟩ := isIntegral_L1_two_mul h2c
  obtain ⟨u₂, u₃, hu23⟩ := isIntegral_L1_two_mul h2d
  refine ⟨⟨u₀, u₁, u₂, u₃⟩, ?_⟩
  have hc4 : 4 * c = algebraMap ℚ L1 u₀ + algebraMap ℚ L1 u₁ * rt34 := by
    linear_combination hu01
  have hd4 : 4 * d = algebraMap ℚ L1 u₂ + algebraMap ℚ L1 u₃ * rt34 := by
    linear_combination hu23
  dsimp only
  rw [← hc4, ← hd4, hcd]
  simp only [map_mul, map_ofNat]
  ring

lemma K1_coords_unique {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℚ}
    (h : algebraMap L1 K1 (algebraMap ℚ L1 a₀ + algebraMap ℚ L1 a₁ * rt34) +
         algebraMap L1 K1 (algebraMap ℚ L1 a₂ + algebraMap ℚ L1 a₃ * rt34) * imK1 =
         algebraMap L1 K1 (algebraMap ℚ L1 b₀ + algebraMap ℚ L1 b₁ * rt34) +
         algebraMap L1 K1 (algebraMap ℚ L1 b₂ + algebraMap ℚ L1 b₃ * rt34) * imK1) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  obtain ⟨hc, hd⟩ := K1_basis_unique h
  obtain ⟨h0, h1⟩ := L1_basis_unique hc
  obtain ⟨h2, h3⟩ := L1_basis_unique hd
  exact ⟨h0, h1, h2, h3⟩

lemma norm_K1_mod17_sq (α : NumberField.RingOfIntegers K1) :
    ∃ u v : ℤ, 4 * Algebra.norm ℤ α = u ^ 2 - 34 * v ^ 2 := by
  obtain ⟨c, d, hcd⟩ := K1_basis_repr (α : K1)
  have hα : IsIntegral ℤ (α : K1) := α.2
  have hα' : IsIntegral ℤ (conjImK1 (α : K1)) := hα.map conjImK1
  have hcd_int : IsIntegral ℤ (c ^ 2 + d ^ 2) := by
    have h1 : IsIntegral ℤ (algebraMap L1 K1 (c ^ 2 + d ^ 2)) := by
      have heq : algebraMap L1 K1 (c ^ 2 + d ^ 2) = (α : K1) * conjImK1 (α : K1) := by
        rw [hcd, conjImK1_apply, map_add, map_pow, map_pow]
        linear_combination (algebraMap L1 K1 d) ^ 2 * imK1_sq
      rw [heq]; exact hα.mul hα'
    exact (isIntegral_algebraMap_iff (algebraMap L1 K1).injective).mp h1
  obtain ⟨u, v, huv⟩ := isIntegral_L1_two_mul hcd_int
  refine ⟨u, v, ?_⟩
  have hnorm_eq : Algebra.norm ℚ (α : K1) = Algebra.norm ℚ (c ^ 2 + d ^ 2) := by
    rw [← Algebra.norm_norm (S := L1), hcd, norm_L1_K1_apply]
  have h4norm : (4 : ℚ) * Algebra.norm ℚ (c ^ 2 + d ^ 2) =
      Algebra.norm ℚ (2 * (c ^ 2 + d ^ 2)) := by
    have h2 : (2 : L1) = algebraMap ℚ L1 2 := by simp
    conv_rhs => rw [h2, map_mul, Algebra.norm_algebraMap, finrank_L1]
    norm_num
  have hq : ((4 * Algebra.norm ℤ α : ℤ) : ℚ) = ((u ^ 2 - 34 * v ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [Algebra.coe_norm_int, hnorm_eq, h4norm, huv, norm_L1_apply]
  exact_mod_cast hq

lemma norm_K1_sum_two_sq (α : NumberField.RingOfIntegers K1) :
    ∃ x y : ℤ, Algebra.norm ℤ α = x ^ 2 + y ^ 2 := by
  obtain ⟨c, d, hcd⟩ := K1_basis_repr (α : K1)
  obtain ⟨a₀, a₁, hc⟩ := L1_basis_repr c
  obtain ⟨a₂, a₃, hd⟩ := L1_basis_repr d
  let X : ℚ := a₀ ^ 2 - a₂ ^ 2 - 34 * a₁ ^ 2 + 34 * a₃ ^ 2
  let Y : ℚ := 2 * a₀ * a₂ - 68 * a₁ * a₃
  have hα : IsIntegral ℤ (α : K1) := α.2
  have hα_rt : IsIntegral ℤ (conjRtK1 (α : K1)) := hα.map conjRtK1
  have hβ_eq : (α : K1) * conjRtK1 (α : K1) =
      algebraMap ℚ K1 X + algebraMap ℚ K1 Y * imK1 := by
    rw [hcd, conjRtK1_apply, hc, hd, conjL1Hom_apply, conjL1Hom_apply]
    simp only [X, Y, IsScalarTower.algebraMap_apply ℚ L1 K1]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    have hrt : (algebraMap L1 K1 rt34) ^ 2 = 34 := by
      rw [← map_pow, rt34_sq, map_ofNat]
    linear_combination
      (-(algebraMap L1 K1 (algebraMap ℚ L1 a₁)) ^ 2 -
        (algebraMap L1 K1 (algebraMap ℚ L1 a₃)) ^ 2 * imK1 ^ 2 -
        2 * algebraMap L1 K1 (algebraMap ℚ L1 a₁) *
          algebraMap L1 K1 (algebraMap ℚ L1 a₃) * imK1) * hrt +
      ((algebraMap L1 K1 (algebraMap ℚ L1 a₂)) ^ 2 -
        34 * (algebraMap L1 K1 (algebraMap ℚ L1 a₃)) ^ 2) * imK1_sq
  have hβ : IsIntegral ℤ (algebraMap ℚ K1 X + algebraMap ℚ K1 Y * imK1) := by
    rw [← hβ_eq]; exact hα.mul hα_rt
  have hβ' : IsIntegral ℤ (algebraMap ℚ K1 X - algebraMap ℚ K1 Y * imK1) := by
    have h1 := hβ.map conjImK1
    have h2 : conjImK1 (algebraMap ℚ K1 X + algebraMap ℚ K1 Y * imK1) =
        algebraMap ℚ K1 X - algebraMap ℚ K1 Y * imK1 := by
      simp only [IsScalarTower.algebraMap_apply ℚ L1 K1]
      exact conjImK1_apply _ _
    rwa [h2] at h1
  have h2X : IsIntegral ℤ (algebraMap ℚ K1 (2 * X)) := by
    have heq : algebraMap ℚ K1 (2 * X) =
        (algebraMap ℚ K1 X + algebraMap ℚ K1 Y * imK1) +
        (algebraMap ℚ K1 X - algebraMap ℚ K1 Y * imK1) := by
      rw [map_mul, map_ofNat]; ring
    rw [heq]; exact hβ.add hβ'
  have hXY : IsIntegral ℤ (algebraMap ℚ K1 (X ^ 2 + Y ^ 2)) := by
    have heq : algebraMap ℚ K1 (X ^ 2 + Y ^ 2) =
        (algebraMap ℚ K1 X + algebraMap ℚ K1 Y * imK1) *
        (algebraMap ℚ K1 X - algebraMap ℚ K1 Y * imK1) := by
      simp only [map_add, map_pow]
      linear_combination (algebraMap ℚ K1 Y) ^ 2 * imK1_sq
    rw [heq]; exact hβ.mul hβ'
  obtain ⟨u, hu⟩ := int_of_isIntegral_algebraMap h2X
  obtain ⟨n, hn⟩ := int_of_isIntegral_algebraMap hXY
  have h1Y : ((1 : ℕ) : ℚ) * (2 * Y) ^ 2 = (4 * n - u ^ 2 : ℤ) := by
    push_cast; rw [hu, hn]; ring
  obtain ⟨v, hv⟩ := rat_den_eq_one_of_sqfree_mul_sq (by simp : Squarefree (1 : ℕ)) h1Y
  have huv : u ^ 2 + v ^ 2 = 4 * n := by
    have hq : ((u ^ 2 + v ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast; rw [hu, hv, hn]; ring
    exact_mod_cast hq
  have hu2 : 2 ∣ u := by
    by_contra h
    have h1 : u = 2 * (u / 2) + 1 := by omega
    have hv_mod : v = 2 * (v / 2) ∨ v = 2 * (v / 2) + 1 := by omega
    rcases hv_mod with h2 | h2
    · have : (u ^ 2 + v ^ 2) % 4 = 1 := by rw [h1, h2]; ring_nf; omega
      omega
    · have : (u ^ 2 + v ^ 2) % 4 = 2 := by rw [h1, h2]; ring_nf; omega
      omega
  have hv2 : 2 ∣ v := by
    obtain ⟨u', rfl⟩ := hu2
    by_contra h
    have h2 : v = 2 * (v / 2) + 1 := by omega
    have hmod : ((2 * u') ^ 2 + v ^ 2) % 4 = 0 := by omega
    rw [h2] at hmod; ring_nf at hmod; omega
  obtain ⟨x, hx⟩ := hu2
  obtain ⟨y, hy⟩ := hv2
  refine ⟨x, y, ?_⟩
  have hx_eq : (x : ℚ) = X := by
    have : (2 * (x : ℚ)) = 2 * X := by exact_mod_cast (hx.symm ▸ hu)
    linarith
  have hy_eq : (y : ℚ) = Y := by
    have : (2 * (y : ℚ)) = 2 * Y := by exact_mod_cast (hy.symm ▸ hv)
    linarith
  have hnorm_eq : Algebra.norm ℚ (α : K1) = X ^ 2 + Y ^ 2 := by
    rw [← Algebra.norm_norm (S := L1), hcd, norm_L1_K1_apply, hc, hd]
    have hcd_sq : (algebraMap ℚ L1 a₀ + algebraMap ℚ L1 a₁ * rt34) ^ 2 +
        (algebraMap ℚ L1 a₂ + algebraMap ℚ L1 a₃ * rt34) ^ 2 =
        algebraMap ℚ L1 (a₀ ^ 2 + 34 * a₁ ^ 2 + a₂ ^ 2 + 34 * a₃ ^ 2) +
        algebraMap ℚ L1 (2 * a₀ * a₁ + 2 * a₂ * a₃) * rt34 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      linear_combination ((algebraMap ℚ L1 a₁) ^ 2 + (algebraMap ℚ L1 a₃) ^ 2) * rt34_sq
    rw [hcd_sq, norm_L1_apply]
    simp only [X, Y]
    ring
  have hq : (Algebra.norm ℤ α : ℚ) = ((x ^ 2 + y ^ 2 : ℤ) : ℚ) := by
    push_cast; rw [Algebra.coe_norm_int, hnorm_eq, hx_eq, hy_eq]
  exact_mod_cast hq

noncomputable def hom5 : NumberField.RingOfIntegers K1 →+* ZMod 5 := by
  classical
  let f : NumberField.RingOfIntegers K1 → ZMod 5 := fun α =>
    let p := Classical.choose (ringOfIntegers_K1_four_mul α)
    4 * ((p.1 + 2 * p.2.1 + 2 * p.2.2.1 + 4 * p.2.2.2 : ℤ) : ZMod 5)
  have hf_spec : ∀ (α : NumberField.RingOfIntegers K1) (u₀ u₁ u₂ u₃ : ℤ),
      4 * (α : K1) =
        algebraMap L1 K1 (algebraMap ℚ L1 u₀ + algebraMap ℚ L1 u₁ * rt34) +
        algebraMap L1 K1 (algebraMap ℚ L1 u₂ + algebraMap ℚ L1 u₃ * rt34) * imK1 →
      f α = 4 * ((u₀ + 2 * u₁ + 2 * u₂ + 4 * u₃ : ℤ) : ZMod 5) := by
    intro α u₀ u₁ u₂ u₃ heq
    have h0 := Classical.choose_spec (ringOfIntegers_K1_four_mul α)
    obtain ⟨e0, e1, e2, e3⟩ := K1_coords_unique (h0.symm.trans heq)
    have e0' : (Classical.choose (ringOfIntegers_K1_four_mul α)).1 = u₀ := by exact_mod_cast e0
    have e1' : (Classical.choose (ringOfIntegers_K1_four_mul α)).2.1 = u₁ := by exact_mod_cast e1
    have e2' : (Classical.choose (ringOfIntegers_K1_four_mul α)).2.2.1 = u₂ := by exact_mod_cast e2
    have e3' : (Classical.choose (ringOfIntegers_K1_four_mul α)).2.2.2 = u₃ := by exact_mod_cast e3
    dsimp only [f]
    rw [e0', e1', e2', e3']
  refine
    { toFun := f
      map_one' := by
        rw [hf_spec 1 4 0 0 0 (by simp [map_ofNat])]
        decide
      map_zero' := by
        rw [hf_spec 0 0 0 0 0 (by simp)]
        decide
      map_add' := fun x y => by
        obtain ⟨⟨u₀, u₁, u₂, u₃⟩, hx⟩ := ringOfIntegers_K1_four_mul x
        obtain ⟨⟨v₀, v₁, v₂, v₃⟩, hy⟩ := ringOfIntegers_K1_four_mul y
        have hxy : 4 * ((x + y : NumberField.RingOfIntegers K1) : K1) =
            algebraMap L1 K1 (algebraMap ℚ L1 (u₀ + v₀ : ℤ) +
              algebraMap ℚ L1 (u₁ + v₁ : ℤ) * rt34) +
            algebraMap L1 K1 (algebraMap ℚ L1 (u₂ + v₂ : ℤ) +
              algebraMap ℚ L1 (u₃ + v₃ : ℤ) * rt34) * imK1 := by
          have hcoe : ((x + y : NumberField.RingOfIntegers K1) : K1) = (x : K1) + (y : K1) := rfl
          have : 4 * ((x + y : NumberField.RingOfIntegers K1) : K1) = 4 * (x : K1) + 4 * (y : K1) := by
            rw [hcoe]; ring
          rw [this, hx, hy]
          simp only [Int.cast_add, map_add, map_mul]
          ring
        rw [hf_spec x _ _ _ _ hx, hf_spec y _ _ _ _ hy, hf_spec (x + y) _ _ _ _ hxy]
        push_cast; ring
      map_mul' := fun x y => by
        obtain ⟨⟨u₀, u₁, u₂, u₃⟩, hx⟩ := ringOfIntegers_K1_four_mul x
        obtain ⟨⟨v₀, v₁, v₂, v₃⟩, hy⟩ := ringOfIntegers_K1_four_mul y
        obtain ⟨⟨w₀, w₁, w₂, w₃⟩, hxy⟩ := ringOfIntegers_K1_four_mul (x * y)
        have hprod : 4 * (4 * ((x * y : NumberField.RingOfIntegers K1) : K1)) =
            (4 * (x : K1)) * (4 * (y : K1)) := by
          have hcoe : ((x * y : NumberField.RingOfIntegers K1) : K1) = (x : K1) * (y : K1) := rfl
          rw [hcoe]; ring
        rw [hxy, hx, hy] at hprod
        have hrt : (algebraMap L1 K1 rt34) ^ 2 = 34 := by
          rw [← map_pow, rt34_sq, map_ofNat]
        have hprod' :
            algebraMap L1 K1 (algebraMap ℚ L1 (4 * w₀ : ℤ) +
              algebraMap ℚ L1 (4 * w₁ : ℤ) * rt34) +
            algebraMap L1 K1 (algebraMap ℚ L1 (4 * w₂ : ℤ) +
              algebraMap ℚ L1 (4 * w₃ : ℤ) * rt34) * imK1 =
            algebraMap L1 K1
              (algebraMap ℚ L1 (u₀ * v₀ + 34 * u₁ * v₁ - u₂ * v₂ - 34 * u₃ * v₃ : ℤ) +
               algebraMap ℚ L1 (u₀ * v₁ + u₁ * v₀ - u₂ * v₃ - u₃ * v₂ : ℤ) * rt34) +
            algebraMap L1 K1
              (algebraMap ℚ L1 (u₀ * v₂ + 34 * u₁ * v₃ + u₂ * v₀ + 34 * u₃ * v₁ : ℤ) +
               algebraMap ℚ L1 (u₀ * v₃ + u₁ * v₂ + u₂ * v₁ + u₃ * v₀ : ℤ) * rt34) * imK1 := by
          have hL : algebraMap L1 K1 (algebraMap ℚ L1 (4 * w₀ : ℤ) +
                algebraMap ℚ L1 (4 * w₁ : ℤ) * rt34) +
              algebraMap L1 K1 (algebraMap ℚ L1 (4 * w₂ : ℤ) +
                algebraMap ℚ L1 (4 * w₃ : ℤ) * rt34) * imK1 =
              4 * (algebraMap L1 K1 (algebraMap ℚ L1 w₀ + algebraMap ℚ L1 w₁ * rt34) +
                algebraMap L1 K1 (algebraMap ℚ L1 w₂ + algebraMap ℚ L1 w₃ * rt34) * imK1) := by
            simp only [Int.cast_mul, Int.cast_ofNat, map_add, map_mul, map_ofNat]; ring
          rw [hL, hprod]
          simp only [map_add, map_sub, map_mul, map_ofNat, Int.cast_add, Int.cast_sub,
            Int.cast_mul, Int.cast_ofNat]
          linear_combination
            (algebraMap L1 K1 (algebraMap ℚ L1 u₁) * algebraMap L1 K1 (algebraMap ℚ L1 v₁) +
             algebraMap L1 K1 (algebraMap ℚ L1 u₃) * algebraMap L1 K1 (algebraMap ℚ L1 v₃) * imK1 ^ 2 +
             (algebraMap L1 K1 (algebraMap ℚ L1 u₁) * algebraMap L1 K1 (algebraMap ℚ L1 v₃) +
              algebraMap L1 K1 (algebraMap ℚ L1 u₃) * algebraMap L1 K1 (algebraMap ℚ L1 v₁)) * imK1) * hrt +
            (algebraMap L1 K1 (algebraMap ℚ L1 u₂) * algebraMap L1 K1 (algebraMap ℚ L1 v₂) +
             34 * algebraMap L1 K1 (algebraMap ℚ L1 u₃) * algebraMap L1 K1 (algebraMap ℚ L1 v₃) +
             (algebraMap L1 K1 (algebraMap ℚ L1 u₂) * algebraMap L1 K1 (algebraMap ℚ L1 v₃) +
              algebraMap L1 K1 (algebraMap ℚ L1 u₃) * algebraMap L1 K1 (algebraMap ℚ L1 v₂)) *
                algebraMap L1 K1 rt34) * imK1_sq
        obtain ⟨e0, e1, e2, e3⟩ := K1_coords_unique hprod'
        have ew0 : 4 * w₀ = u₀ * v₀ + 34 * u₁ * v₁ - u₂ * v₂ - 34 * u₃ * v₃ := by exact_mod_cast e0
        have ew1 : 4 * w₁ = u₀ * v₁ + u₁ * v₀ - u₂ * v₃ - u₃ * v₂ := by exact_mod_cast e1
        have ew2 : 4 * w₂ = u₀ * v₂ + 34 * u₁ * v₃ + u₂ * v₀ + 34 * u₃ * v₁ := by exact_mod_cast e2
        have ew3 : 4 * w₃ = u₀ * v₃ + u₁ * v₂ + u₂ * v₁ + u₃ * v₀ := by exact_mod_cast e3
        rw [hf_spec x _ _ _ _ hx, hf_spec y _ _ _ _ hy, hf_spec (x * y) _ _ _ _ hxy]
        have hsum :
            ((4 * w₀ + 2 * (4 * w₁) + 2 * (4 * w₂) + 4 * (4 * w₃) : ℤ) : ZMod 5) =
            ((u₀ + 2 * u₁ + 2 * u₂ + 4 * u₃ : ℤ) : ZMod 5) *
            ((v₀ + 2 * v₁ + 2 * v₂ + 4 * v₃ : ℤ) : ZMod 5) := by
          rw [ew0, ew1, ew2, ew3]
          push_cast
          have h34_5 : (34 : ZMod 5) = 4 := by decide
          rw [h34_5]
          linear_combination
            (u₂ : ZMod 5) * (v₂ : ZMod 5) * (by decide : (-1 : ZMod 5) - 4 = 0) +
            (u₃ : ZMod 5) * (v₃ : ZMod 5) * (by decide : (-4 : ZMod 5) - 16 = 0) +
            ((u₂ : ZMod 5) * (v₃ : ZMod 5) + (u₃ : ZMod 5) * (v₂ : ZMod 5)) *
              (by decide : (-2 : ZMod 5) - 8 = 0) +
            ((u₁ : ZMod 5) * (v₃ : ZMod 5) + (u₃ : ZMod 5) * (v₁ : ZMod 5)) *
              (by decide : (8 : ZMod 5) - 8 = 0)
        have hmul4 :
            4 * ((w₀ + 2 * w₁ + 2 * w₂ + 4 * w₃ : ℤ) : ZMod 5) =
            ((4 * w₀ + 2 * (4 * w₁) + 2 * (4 * w₂) + 4 * (4 * w₃) : ℤ) : ZMod 5) := by
          push_cast; ring
        rw [hmul4, hsum]
        have h44 : (4 : ZMod 5) * 4 = 1 := by decide
        calc ((u₀ + 2 * u₁ + 2 * u₂ + 4 * u₃ : ℤ) : ZMod 5) *
              ((v₀ + 2 * v₁ + 2 * v₂ + 4 * v₃ : ℤ) : ZMod 5)
            = (4 * 4) * (((u₀ + 2 * u₁ + 2 * u₂ + 4 * u₃ : ℤ) : ZMod 5) *
              ((v₀ + 2 * v₁ + 2 * v₂ + 4 * v₃ : ℤ) : ZMod 5)) := by rw [h44, one_mul]
          _ = (4 * ((u₀ + 2 * u₁ + 2 * u₂ + 4 * u₃ : ℤ) : ZMod 5)) *
              (4 * ((v₀ + 2 * v₁ + 2 * v₂ + 4 * v₃ : ℤ) : ZMod 5)) := by ring }

lemma hom5_surjective : Function.Surjective hom5 := by
  intro z
  refine ⟨(z.val : NumberField.RingOfIntegers K1), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma prime_mod4_eq3_dvd_sq_add_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    {x y : ℤ} (h : (p : ℤ) ∣ x ^ 2 + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + y ^ 2) p).mpr h
    simpa using h1
  by_cases hy : (y : ZMod p) = 0
  · rw [hy, zero_pow (by decide : 2 ≠ 0), add_zero] at hz
    have hx : (x : ZMod p) = 0 := eq_zero_of_pow_eq_zero hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx,
           (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩
  · exfalso
    have hsq : ((x : ZMod p) * (y : ZMod p)⁻¹) ^ 2 = -1 := by
      have h1 : (x : ZMod p) ^ 2 = -((y : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hz
      rw [mul_pow, h1, neg_mul, ← mul_pow, mul_inv_cancel₀ hy, one_pow]
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq hp3

lemma decomp_of_five_mul_eq_sum_two_sq {m : ℤ}
    (hm : m ∈ awayPrimes { p : ℕ | p.Prime ∧ p % 4 = 1 }) :
    ∀ d : ℕ, 0 < d → d ∣ m.natAbs ^ 4 →
      (∃ x y : ℤ, (5 * d : ℤ) = x ^ 2 + y ^ 2) →
      ∃ k s : ℕ, d = 2 ^ k * s ^ 2 ∧ ¬ 17 ∣ s := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd_pos hd_dvd ⟨x, y, hxy⟩
    by_cases hd1 : d = 1
    · exact ⟨0, 1, by simp [hd1], by decide⟩
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hp_dvd_m : p ∣ m.natAbs := hp.dvd_of_dvd_pow (hpd.trans hd_dvd)
      have hp_not : p ∉ { p : ℕ | p.Prime ∧ p % 4 = 1 } :=
        prime_dvd_mem_awayPrimes hm hp hp_dvd_m
      rcases hp.eq_two_or_odd with rfl | hp_odd
      · obtain ⟨d', rfl⟩ := hpd
        have hd'_pos : 0 < d' := by omega
        have hpar : (x ^ 2 + y ^ 2) % 2 = 0 := by omega
        have hxy_par : 2 ∣ x + y ∧ 2 ∣ x - y := by
          have hx_mod : x % 2 = 0 ∨ x % 2 = 1 := by omega
          have hy_mod : y % 2 = 0 ∨ y % 2 = 1 := by omega
          rcases hx_mod with hx0 | hx1 <;> rcases hy_mod with hy0 | hy1
          · exact ⟨by omega, by omega⟩
          · exfalso; have : (x ^ 2 + y ^ 2) % 2 = 1 := by
              have h1 : x = 2 * (x / 2) := by omega
              have h2 : y = 2 * (y / 2) + 1 := by omega
              rw [h1, h2]; ring_nf; omega
            omega
          · exfalso; have : (x ^ 2 + y ^ 2) % 2 = 1 := by
              have h1 : x = 2 * (x / 2) + 1 := by omega
              have h2 : y = 2 * (y / 2) := by omega
              rw [h1, h2]; ring_nf; omega
            omega
          · exact ⟨by omega, by omega⟩
        obtain ⟨x', hx'⟩ := hxy_par.1
        obtain ⟨y', hy'⟩ := hxy_par.2
        have hxy' : (5 * (d' : ℤ)) = x' ^ 2 + y' ^ 2 := by
          have h1 : 2 * (x' ^ 2 + y' ^ 2) = x ^ 2 + y ^ 2 := by
            have : (2 * x') ^ 2 + (2 * y') ^ 2 = 2 * (x ^ 2 + y ^ 2) := by
              rw [← hx', ← hy']; ring
            linarith
          have h2 : (5 * (2 * d' : ℕ) : ℤ) = 2 * (5 * (d' : ℤ)) := by push_cast; ring
          linarith
        obtain ⟨k, s, hks, h17s⟩ :=
          ih d' (by omega) hd'_pos ((dvd_mul_left d' 2).trans hd_dvd) ⟨x', y', hxy'⟩
        exact ⟨k + 1, s, by rw [hks, pow_succ']; ring, h17s⟩
      · have hp3 : p % 4 = 3 := by
          have hne1 : p % 4 ≠ 1 := fun h1 => hp_not ⟨hp, h1⟩
          omega
        have hp_dvd_xy : (p : ℤ) ∣ x ^ 2 + y ^ 2 := by
          rw [← hxy]
          exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpd) 5
        obtain ⟨hpx, hpy⟩ := prime_mod4_eq3_dvd_sq_add_sq hp hp3 hp_dvd_xy
        obtain ⟨x', rfl⟩ := hpx
        obtain ⟨y', rfl⟩ := hpy
        have hp2_dvd_5d : p ^ 2 ∣ 5 * d := by
          have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (5 * d : ℤ) := by
            refine ⟨x' ^ 2 + y' ^ 2, ?_⟩
            rw [hxy]; push_cast; ring
          exact Int.ofNat_dvd.mp (by simpa using h1)
        have hcop5 : Nat.Coprime (p ^ 2) 5 := by
          refine ((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr ?_).pow_left 2
          intro h5; rw [h5] at hp3; omega
        have hp2_dvd_d : p ^ 2 ∣ d := hcop5.dvd_of_dvd_mul_left hp2_dvd_5d
        obtain ⟨d', rfl⟩ := hp2_dvd_d
        have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        have hd'_pos : 0 < d' := by
          by_contra h0; have : d' = 0 := by omega
          rw [this, mul_zero] at hd_pos; omega
        have hd'_lt : d' < p ^ 2 * d' := by
          have : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
          nlinarith
        have hxy' : (5 * (d' : ℤ)) = x' ^ 2 + y' ^ 2 := by
          have h1 : ((p : ℤ) ^ 2) * (5 * (d' : ℤ)) = ((p : ℤ) ^ 2) * (x' ^ 2 + y' ^ 2) := by
            have h2 : (5 * (p ^ 2 * d' : ℕ) : ℤ) = (p : ℤ) ^ 2 * (5 * (d' : ℤ)) := by
              push_cast; ring
            rw [← h2, hxy]; ring
          exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)) h1
        obtain ⟨k, s, hks, h17s⟩ :=
          ih d' hd'_lt hd'_pos ((dvd_mul_left d' (p ^ 2)).trans hd_dvd) ⟨x', y', hxy'⟩
        refine ⟨k, p * s, ?_, ?_⟩
        · rw [hks]; ring
        · intro h17ps
          rcases (by decide : Nat.Prime 17).dvd_mul.mp h17ps with h17p | h17s'
          · have hpeq : p = 17 :=
              ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hp).mp h17p).symm
            rw [hpeq] at hp3; omega
          · exact h17s h17s'

lemma zmod17_six_ne_zero : (6 : ZMod 17) ≠ 0 := by decide

lemma zmod17_five_not_sq : ¬ ∃ w : ZMod 17, w ^ 2 = 5 := by decide

lemma not_isPrincipalIdealRing_K1 :
    ¬ IsPrincipalIdealRing
      (AwayLocalization { p : ℕ | p.Prime ∧ p % 4 = 1 } (NumberField.RingOfIntegers K1)) := by
  intro hpid
  let T₁ := { p : ℕ | p.Prime ∧ p % 4 = 1 }
  let P₅ : Ideal (NumberField.RingOfIntegers K1) := RingHom.ker hom5
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hP₅_max : P₅.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective hom5 hom5_surjective
  have hP₅_prime : P₅.IsPrime := hP₅_max.isPrime
  have hP₅_norm : Ideal.absNorm P₅ = 5 := by
    rw [Ideal.absNorm_apply]
    let e := Ideal.quotientKerAlgEquivOfSurjective (f := hom5.toIntAlgHom) hom5_surjective
    change Nat.card (NumberField.RingOfIntegers K1 ⧸ RingHom.ker hom5.toIntAlgHom) = 5
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hprinc : (P₅.map (algebraMap (NumberField.RingOfIntegers K1)
      (AwayLocalization T₁ (NumberField.RingOfIntegers K1)))).IsPrincipal :=
    IsPrincipalIdealRing.principal _
  obtain ⟨α, m, hα_ne, hm, h5_dvd, hnorm_dvd⟩ :=
    norm_bounds_of_isPrincipal_localization (T := T₁) (by decide : Nat.Prime 5)
      ⟨by decide, by decide⟩ hP₅_prime hP₅_norm hprinc
  rw [finrank_K1] at hnorm_dvd
  obtain ⟨x, y, hxy⟩ := norm_K1_sum_two_sq α
  obtain ⟨u, v, huv⟩ := norm_K1_mod17_sq α
  have hnorm_nonneg : 0 ≤ Algebra.norm ℤ α := by rw [hxy]; positivity
  have hnorm_pos : 0 < (Algebra.norm ℤ α).natAbs := by
    rw [Int.natAbs_pos]
    intro h0
    have hq0 : Algebra.norm ℚ (α : K1) = 0 := by
      rw [← Algebra.coe_norm_int, h0, Int.cast_zero]
    exact hα_ne (Subtype.ext (Algebra.norm_eq_zero_iff.mp hq0))
  obtain ⟨d, hd_eq⟩ := h5_dvd
  have hd_pos : 0 < d := by
    by_contra h0; have : d = 0 := by omega
    rw [this, mul_zero] at hd_eq; omega
  have hd_dvd : d ∣ m.natAbs ^ 4 := by
    rw [hd_eq, mul_comm (m.natAbs ^ 4) 5] at hnorm_dvd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp hnorm_dvd
  have h5d_xy : (5 * d : ℤ) = x ^ 2 + y ^ 2 := by
    have h1 : ((Algebra.norm ℤ α).natAbs : ℤ) = Algebra.norm ℤ α :=
      Int.natAbs_of_nonneg hnorm_nonneg
    rw [hd_eq] at h1
    push_cast at h1
    linarith
  obtain ⟨k, s, hks, h17s⟩ := decomp_of_five_mul_eq_sum_two_sq hm d hd_pos hd_dvd ⟨x, y, h5d_xy⟩
  have hN_zmod : ((Algebra.norm ℤ α : ℤ) : ZMod 17) =
      (5 : ZMod 17) * ((6 : ZMod 17) ^ k * (s : ZMod 17)) ^ 2 := by
    have h1 : Algebra.norm ℤ α = (5 * (2 ^ k * s ^ 2 : ℕ) : ℤ) := by
      rw [← Int.natAbs_of_nonneg hnorm_nonneg, hd_eq, hks]; push_cast; ring
    rw [h1]
    push_cast
    have h2_17 : (2 : ZMod 17) = 6 ^ 2 := by decide
    rw [h2_17, ← pow_mul, mul_comm 2 k, pow_mul, mul_pow]
  have hN_sq : ((Algebra.norm ℤ α : ℤ) : ZMod 17) = (9 * (u : ZMod 17)) ^ 2 := by
    have h1 : ((4 * Algebra.norm ℤ α : ℤ) : ZMod 17) = ((u ^ 2 - 34 * v ^ 2 : ℤ) : ZMod 17) := by
      rw [huv]
    push_cast at h1
    have h34_17 : (34 : ZMod 17) = 0 := by decide
    rw [h34_17, zero_mul, sub_zero] at h1
    have h9_17 : (9 : ZMod 17) ^ 2 * 4 = 1 := by decide
    calc ((Algebra.norm ℤ α : ℤ) : ZMod 17)
        = (9 ^ 2 * 4) * ((Algebra.norm ℤ α : ℤ) : ZMod 17) := by rw [h9_17, one_mul]
      _ = 9 ^ 2 * (4 * ((Algebra.norm ℤ α : ℤ) : ZMod 17)) := by ring
      _ = 9 ^ 2 * (u : ZMod 17) ^ 2 := by rw [h1]
      _ = (9 * (u : ZMod 17)) ^ 2 := by ring
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hdenom_ne : (6 : ZMod 17) ^ k * (s : ZMod 17) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero k zmod17_six_ne_zero
    · intro hs0
      exact h17s ((ZMod.natCast_eq_zero_iff s 17).mp hs0)
  have hw : ((9 * (u : ZMod 17)) * ((6 : ZMod 17) ^ k * (s : ZMod 17))⁻¹) ^ 2 = 5 := by
    rw [mul_pow, ← hN_sq, hN_zmod, mul_assoc, ← mul_pow, mul_inv_cancel₀ hdenom_ne, one_pow,
      mul_one]
  exact zmod17_five_not_sq ⟨_, hw⟩

/-! Section 5: Assemble main theorem -/

lemma infinite_of_not_isPrincipalIdealRing {T : Set ℕ} (hT_sub : T ⊆ { p : ℕ | p.Prime })
    {K : Type} [Field K] [NumberField K]
    (h : ¬ IsPrincipalIdealRing (AwayLocalization T (NumberField.RingOfIntegers K))) :
    T.Infinite := by
  intro hfin
  have hfin' : (T ∩ { p : ℕ | p.Prime }).Finite := by
    rwa [Set.inter_eq_left.mpr hT_sub]
  exact h (general_localization_principle K T hfin').2.1

end OMA.P_mo_315990_c3

theorem OMA.solution : type_of% @OMA.S_mo_315990_c3.main := by
  refine ⟨OMA.P_mo_315990_c3.general_localization_principle, ?_, ?_⟩
  · have : IsDedekindDomain
        (OMA.S_mo_315990_c3.AwayLocalization { p : ℕ | p.Prime ∧ p % 4 = 3 }
          (NumberField.RingOfIntegers OMA.P_mo_315990_c3.K3)) :=
      OMA.P_mo_315990_c3.isDedekindDomain_awayLocalization _ _
    exact ⟨⟨OMA.P_mo_315990_c3.K3, inferInstance, inferInstance,
      OMA.P_mo_315990_c3.not_isPrincipalIdealRing_K3,
      OMA.P_mo_315990_c3.nontrivial_classGroup_of_not_isPrincipalIdealRing
        OMA.P_mo_315990_c3.not_isPrincipalIdealRing_K3⟩,
      OMA.P_mo_315990_c3.infinite_of_not_isPrincipalIdealRing (fun _ h => h.1)
        OMA.P_mo_315990_c3.not_isPrincipalIdealRing_K3⟩
  · have : IsDedekindDomain
        (OMA.S_mo_315990_c3.AwayLocalization { p : ℕ | p.Prime ∧ p % 4 = 1 }
          (NumberField.RingOfIntegers OMA.P_mo_315990_c3.K1)) :=
      OMA.P_mo_315990_c3.isDedekindDomain_awayLocalization _ _
    exact ⟨⟨OMA.P_mo_315990_c3.K1, inferInstance, inferInstance,
      OMA.P_mo_315990_c3.not_isPrincipalIdealRing_K1,
      OMA.P_mo_315990_c3.nontrivial_classGroup_of_not_isPrincipalIdealRing
        OMA.P_mo_315990_c3.not_isPrincipalIdealRing_K1⟩,
      OMA.P_mo_315990_c3.infinite_of_not_isPrincipalIdealRing (fun _ h => h.1)
        OMA.P_mo_315990_c3.not_isPrincipalIdealRing_K1⟩
