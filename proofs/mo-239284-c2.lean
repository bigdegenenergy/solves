import OMAStatements.S_mo_239284_c2

open Polynomial NumberField Ideal
open OMA.S_mo_239284_c2

private noncomputable def form (n q : ℕ) (u v : ℤ) : ℤ[X] :=
  X ^ n + C ((q : ℤ) * u) * X + C ((q : ℤ) * v)

private theorem form_degree {n q : ℕ} (hn : 3 ≤ n) (u v : ℤ) :
    (form n q u v).natDegree = n := by
  rw [form, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact lt_of_le_of_lt (by simpa only [pow_one] using natDegree_C_mul_X_pow_le ((q : ℤ) * u) 1) (by omega)

private theorem form_monic {n q : ℕ} (hn : 3 ≤ n) (u v : ℤ) :
    (form n q u v).Monic := by
  rw [Monic, Polynomial.leadingCoeff, form_degree hn]
  simp only [form, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_X_pow, if_pos rfl,
    if_neg (show n ≠ 0 by omega), if_neg (show 1 ≠ n by omega), mul_zero, add_zero, if_true]

private theorem form_irred {n q : ℕ} (hn : 3 ≤ n) (hq : q.Prime) (u v : ℤ)
    (hv : ¬ (q : ℤ) ∣ v) : Irreducible (form n q u v) := by
  have hM := form_monic (q := q) hn u v
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hP : (span {(q : ℤ)}).IsPrime :=
    (span_singleton_prime hq0).mpr (Nat.prime_iff_prime_int.mp hq)
  have hd : (form n q u v).degree = n := by rw [degree_eq_natDegree hM.ne_zero, form_degree hn]
  apply irreducible_of_eisenstein_criterion hP _ _ _ _ hM.isPrimitive
  · simpa [hM.leadingCoeff, mem_span_singleton] using (Nat.prime_iff_prime_int.mp hq).not_dvd_one
  · intro i hi
    have hin : i ≠ n := by rw [hd] at hi; exact ne_of_lt (WithBot.coe_lt_coe.mp hi)
    simp only [form, coeff_add, coeff_X_pow, if_neg hin, zero_add, coeff_C_mul, coeff_X,
      coeff_C, mem_span_singleton]
    split <;> split <;> simp [dvd_add]
  · rw [hd]; exact_mod_cast (show 0 < n by omega)
  · rw [span_singleton_pow, mem_span_singleton]
    simpa [form, coeff_X_pow, show n ≠ 0 by omega, Ne.symm (show n ≠ 0 by omega),
      pow_two, mul_dvd_mul_iff_left hq0] using hv

set_option maxHeartbeats 1600000 in
private theorem scaled {m n : ℕ} (hm : 0 < m)
    (p : ℕ) (test : (ZMod m)[X] → Prop)
    (ht : ∀ (F : ℤ[X]), F.Monic → Irreducible F → F.natDegree = n →
      ∀ (K : Type) [Field K] [NumberField K] (c : K),
        aeval c F = 0 → Algebra.adjoin ℚ ({c} : Set K) = ⊤ →
        (test (F.map (Int.castRingHom (ZMod m))) ↔ Powerful p K))
    (F : ℤ[X]) (hF : F.Monic) (hFi : Irreducible F) (hFn : F.natDegree = n)
    (K : Type) [Field K] [NumberField K] (c : K) (hc : aeval c F = 0)
    (hc' : Algebra.adjoin ℚ ({c} : Set K) = ⊤) :
    test ((X : (ZMod m)[X]) ^ n) ↔ Powerful p K := by
  let s : ℤ := m
  have hs : s ≠ 0 := by dsimp [s]; exact_mod_cast (Nat.ne_of_gt hm)
  have hcInt : IsIntegral ℤ c := ⟨F, hF, hc⟩
  have hmin : F = minpoly ℤ c :=
    eq_of_monic_of_associated hF (minpoly.monic hcInt)
      ((hFi.dvd_iff.mp (minpoly.isIntegrallyClosed_dvd hcInt hc)).resolve_left (minpoly.not_isUnit ℤ c))
  have hsmin : minpoly ℤ (algebraMap ℤ K s * c) = F.scaleRoots s := by
    rw [← Algebra.smul_def, IsIntegrallyClosed.minpoly_smul hs hcInt, ← hmin]
  have hgen : Algebra.adjoin ℚ ({algebraMap ℤ K s * c} : Set K) = ⊤ := by
    rw [eq_top_iff, ← hc', Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    let B := Algebra.adjoin ℚ ({algebraMap ℤ K s * c} : Set K)
    have hmem : algebraMap ℤ K s * c ∈ B := Algebra.subset_adjoin (Set.mem_singleton _)
    have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast hs
    have H := B.mul_mem (B.algebraMap_mem ((s : ℚ)⁻¹)) hmem
    have hsK : (s : K) ≠ 0 := by exact_mod_cast hs
    change c ∈ B
    simpa only [map_inv₀, map_intCast, algebraMap_int_eq, Int.coe_castRingHom, ← mul_assoc,
      inv_mul_cancel₀ hsK, one_mul] using H
  have hmap : (F.scaleRoots s).map (Int.castRingHom (ZMod m)) = X ^ n := by
    ext i
    simp only [coeff_map, coeff_scaleRoots, coeff_X_pow, map_mul, map_pow, Int.coe_castRingHom]
    rw [hFn, show (s : ZMod m) = 0 by simpa [s] using ZMod.natCast_self m]
    rcases lt_trichotomy i n with h | rfl | h
    · simp [h.ne, Nat.sub_ne_zero_of_lt h]
    · simp [← hFn, hF.coeff_natDegree]
    · simp [h.ne', coeff_eq_zero_of_natDegree_lt (hFn.symm ▸ h)]
  rw [← hmap]
  exact ht _ ((monic_scaleRoots_iff _).2 hF)
    (by rw [← hsmin, ← Algebra.smul_def]; exact minpoly.irreducible (hcInt.smul s))
    (by rw [natDegree_scaleRoots, hFn]) K _ (scaleRoots_aeval_eq_zero hc) hgen

private theorem idx_iff {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})] (k : ℕ) :
    k ≤ P.ramificationIdx ℤ ↔ (p : 𝓞 K) ∈ P ^ k := by
  classical
  let J : Ideal ℤ := span {(p : ℤ)}
  have hj : J ≠ ⊥ := by simpa [J] using hp.ne_zero
  have hJ : J.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := map_ne_bot_of_ne_bot hj
  have hP : P ≠ ⊥ := ne_bot_of_le_ne_bot hJ (map_le_of_le_comap (P.over_def J).le)
  open UniqueFactorizationMonoid in
  have hf : normalizedFactors (P ^ k) = Multiset.replicate k P := by
    rw [normalizedFactors_pow, normalizedFactors_irreducible (prime_of_isPrime hP inferInstance).irreducible,
      normalize_eq, Multiset.nsmul_singleton]
  rw [IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count J P hJ,
    Multiset.le_count_iff_replicate_le, ← hf,
    ← UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hP) hJ,
    dvd_iff_le]
  change (span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≤ P ^ k ↔ _
  simp only [map_span, Set.image_singleton, span_singleton_le_iff_mem, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast]

private theorem ramified {K : Type} [Field K] [NumberField K] {p n : ℕ} (hp : p.Prime)
    (hn : 3 ≤ n) (a : 𝓞 K) (ha : a ^ n = (p : 𝓞 K)) : Powerful p K := by
  intro P hP hOver
  apply le_trans (show 2 ≤ n by omega)
  apply (idx_iff hp P n).2
  have hpP : (p : 𝓞 K) ∈ P := by
    simpa using (P.mem_of_liesOver (span {(p : ℤ)}) (p : ℤ)).1 (subset_span (Set.mem_singleton _))
  rw [← ha]
  exact Ideal.pow_mem_pow (hP.mem_of_pow_mem n (ha.symm ▸ hpP)) n

private theorem has_unramified {K : Type} [Field K] [NumberField K] {p q n : ℕ}
    (hp : p.Prime) (hn : 3 ≤ n) (hpq : ¬ p ∣ q) (b : 𝓞 K)
    (hb : b ^ n + (q : 𝓞 K) * b + (q : 𝓞 K) * p = 0)
    (hN : (span {b}).absNorm = q * p) : ¬ Powerful p K := by
  intro hall
  obtain ⟨P, hPm, hOver, hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp (span {b})
    (by rw [hN]; exact dvd_mul_left _ _)
  letI : P.IsPrime := hPm.isPrime
  letI : P.LiesOver (span {(p : ℤ)}) := ⟨hOver.symm⟩
  have hbP : b ∈ P := (span_singleton_le_iff_mem P).1 (dvd_iff_le.mp hdiv)
  have hqP : (q : 𝓞 K) ∉ P := by
    intro h
    have h' := (P.mem_of_liesOver (span {(p : ℤ)}) (q : ℤ)).2 (by simpa using h)
    rw [mem_span_singleton] at h'
    exact hpq (by exact_mod_cast h')
  have hp2 := (idx_iff hp P 2).1 (hall P inferInstance inferInstance)
  have hn2 : b ^ n ∈ P ^ 2 :=
    (P ^ 2).pow_mem_of_pow_mem (Ideal.pow_mem_pow hbP 2) (by omega)
  have hqb : (q : 𝓞 K) * b ∈ P ^ 2 := by
    have he : (q : 𝓞 K) * b = -(b ^ n + (q : 𝓞 K) * p) := by linear_combination hb
    rw [he]
    exact (P ^ 2).neg_mem ((P ^ 2).add_mem hn2 ((P ^ 2).mul_mem_left _ hp2))
  have hbad := Ideal.absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem _).2
    ((Ideal.IsPrime.mul_mem_pow P hqb).resolve_left hqP))
  rw [map_pow, hN] at hbad
  have hpd : p ∣ P.absNorm := by
    rw [← Ideal.pow_inertiaDeg p P]
    exact dvd_pow_self _ (Ideal.inertiaDeg_pos P ℤ).ne'
  apply hpq
  have hpd2 : p ^ 2 ∣ q * p := dvd_trans (pow_dvd_pow_of_dvd hpd 2) hbad
  rwa [pow_two, mul_comm q p, mul_dvd_mul_iff_left hp.ne_zero] at hpd2

theorem OMA.solution : type_of% @OMA.S_mo_239284_c2.main := by
  intro p n hp hn
  rintro ⟨m, hm, test, ht⟩
  obtain ⟨q, hqgt, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hpq : ¬ p ∣ q := fun h => (Nat.ne_of_lt (by omega))
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hqp : ¬ (q : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast (fun h : q ∣ p => (Nat.ne_of_gt (by omega)) ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  let F := form n p 0 (-1)
  let G := form n q 1 p
  have hF : F.Monic := form_monic hn _ _
  have hG : G.Monic := form_monic hn _ _
  have hFi : Irreducible F := form_irred hn hp _ _ (by simpa using (Nat.prime_iff_prime_int.mp hp).not_dvd_one)
  have hGi : Irreducible G := form_irred hn hq _ _ hqp
  let FQ := F.map (algebraMap ℤ ℚ)
  let GQ := G.map (algebraMap ℤ ℚ)
  letI : Fact (Irreducible FQ) := ⟨(hF.irreducible_iff_irreducible_map_fraction_map).1 hFi⟩
  letI : Fact (Irreducible GQ) := ⟨(hG.irreducible_iff_irreducible_map_fraction_map).1 hGi⟩
  let K := AdjoinRoot FQ
  let L := AdjoinRoot GQ
  let a : K := AdjoinRoot.root FQ
  let b : L := AdjoinRoot.root GQ
  have ha : aeval a F = 0 := by rw [AdjoinRoot.aeval_eq_of_algebra]; exact AdjoinRoot.mk_self
  have hb : aeval b G = 0 := by rw [AdjoinRoot.aeval_eq_of_algebra]; exact AdjoinRoot.mk_self
  let A : 𝓞 K := ⟨a, ⟨F, hF, ha⟩⟩
  let B : 𝓞 L := ⟨b, ⟨G, hG, hb⟩⟩
  have heA : A ^ n = (p : 𝓞 K) := by
    apply RingOfIntegers.coe_injective (K := K)
    rw [map_pow, map_natCast]
    change a ^ n = (p : K)
    exact eq_of_sub_eq_zero (by simpa [F, form, sub_eq_add_neg] using ha)
  have heB : B ^ n + (q : 𝓞 L) * B + (q : 𝓞 L) * p = 0 := by
    apply RingOfIntegers.coe_injective (K := L)
    simp only [map_add, map_mul, map_pow, map_natCast, map_zero]
    change b ^ n + (q : L) * b + (q : L) * p = 0
    simpa [G, form] using hb
  have normB : (span {B}).absNorm = q * p := by
    have hh : GQ.Monic := hG.map _
    have e : Algebra.norm ℤ B = (-1 : ℤ) ^ GQ.natDegree * ((q : ℤ) * p) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [Algebra.coe_norm_int]
      change Algebra.norm ℚ (AdjoinRoot.powerBasis hh.ne_zero).gen = _
      let pb := AdjoinRoot.powerBasis hh.ne_zero
      calc
        Algebra.norm ℚ pb.gen = (-1) ^ pb.dim * (minpoly ℚ pb.gen).coeff 0 :=
          Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
        _ = _ := by
          change (-1 : ℚ) ^ GQ.natDegree * (minpoly ℚ (AdjoinRoot.powerBasis hh.ne_zero).gen).coeff 0 = _
          have hpb : minpoly ℚ (AdjoinRoot.powerBasis hh.ne_zero).gen = GQ :=
            AdjoinRoot.minpoly_powerBasis_gen_of_monic hh
          rw [hpb]
          simp [GQ, G, form, coeff_map, coeff_X_pow, show n ≠ 0 by omega, Ne.symm (show n ≠ 0 by omega)]
    rw [Ideal.absNorm_span_singleton, e]
    simp [Int.natAbs_mul, Int.natAbs_pow]
  have t := (scaled hm p test ht F hF hFi (form_degree hn _ _) K a ha
    AdjoinRoot.adjoinRoot_eq_top).2 (ramified hp hn A heA)
  exact has_unramified hp hn hpq B heB normB
    ((scaled hm p test ht G hG hGi (form_degree hn _ _) L b hb AdjoinRoot.adjoinRoot_eq_top).1 t)
