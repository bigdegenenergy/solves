import OMAStatements.S_mo_127212_c3

/-!
The residue-field construction uses the polynomial steps of mo-127212-c2.
The generators are obtained by clearing one denominator and projecting the
relations at a stable colon. The maximal ideals come from two univariate
factorizations, with the second restricted by the gcd of the reduced equations.
-/

namespace OMA.P_mo_127212_c3

open Polynomial OMA.S_mo_127212_c3
open scoped BigOperators

private theorem mem_colon {B : Type} [CommRing B] (J : Ideal B) (b : B)
    (n : ℕ) (x : B) : x ∈ powerColon J b n ↔ b ^ n * x ∈ J := by
  rw [powerColon, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

private theorem colon_mono {B : Type} [CommRing B] (J : Ideal B) (b : B) :
    Monotone (powerColon J b) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [mem_colon] at hx ⊢
  simpa [pow_succ', mul_assoc] using J.mul_mem_left b hx

private theorem colon_stable {B : Type} [CommRing B] {J : Ideal B} {b : B}
    {n : ℕ} (hn : powerColon J b n = powerColon J b (n+1)) (k : ℕ) :
    powerColon J b k ≤ powerColon J b n := by
  have step : ∀ m, powerColon J b (m+1) = powerColon (powerColon J b m) b 1 := by
    intro m
    ext x
    simp only [mem_colon, pow_succ, pow_zero, one_mul, mul_assoc]
  have all : ∀ i, powerColon J b (n+i) = powerColon J b n := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.add_succ, step, ih, ← step, ← hn]
  calc
    powerColon J b k ≤ powerColon J b (n+k) := colon_mono J b (by omega)
    _ = powerColon J b n := all k

private theorem projection {B : Type} [CommRing B] (T : Finset B) (b : B) (n : ℕ) :
    Submodule.map (LinearMap.fst B B (↥T → B)) (relationMap T (b^n)).ker =
      powerColon (Ideal.span (↑T : Set B)) b n := by
  ext x
  rw [Submodule.mem_map, mem_colon]
  constructor
  · rintro ⟨⟨y, v⟩, hv, rfl⟩
    change b^n * y ∈ Ideal.span (↑T : Set B)
    change b^n * y - ∑ t : ↥T, v t * (t : B) = 0 at hv
    exact Submodule.mem_span_finset'.2 ⟨v, (sub_eq_zero.mp hv).symm⟩
  · intro hx
    obtain ⟨v, hv⟩ := Submodule.mem_span_finset'.mp hx
    exact ⟨(x, v), sub_eq_zero.mpr hv.symm, rfl⟩

private theorem projected_eq {B : Type} [CommRing B] {T U : Finset B} {b : B}
    (h : ProjectedGenerators T b U) (x : B) :
    x ∈ Ideal.span (↑U : Set B) ↔
      ∃ n : ℕ, b ^ n * x ∈ Ideal.span (↑T : Set B) := by
  obtain ⟨n, hn, V, hV, hU⟩ := h
  change x ∈ Submodule.span B (↑U : Set B) ↔ _
  rw [hU, ← show ⇑(LinearMap.fst B B (↥T → B)) = Prod.fst from rfl,
    ← Submodule.map_span, hV, projection]
  exact ⟨fun hx => ⟨n, (mem_colon _ _ _ _).mp hx⟩,
    fun ⟨k, hk⟩ => colon_stable hn k ((mem_colon _ _ _ _).mpr hk)⟩

private theorem projected_exists {B : Type} [CommRing B] [IsNoetherianRing B]
    (T : Finset B) (b : B) : ∃ U, ProjectedGenerators T b U := by
  classical
  let J := Ideal.span (↑T : Set B)
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian B B) ⟨powerColon J b, colon_mono J b⟩
  obtain ⟨V, hV⟩ := IsNoetherian.noetherian (relationMap T (b ^ n)).ker
  exact ⟨V.image Prod.fst, n, hn (n+1) (by omega), V, hV, Finset.coe_image⟩

private theorem intJac : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hp => ?_
  by_cases h : P = ⊥
  · subst P
    apply le_bot_iff.mp
    intro x hx
    have hu := Int.isUnit_iff_abs_eq.mp (Ideal.mem_jacobson_bot.mp hx 3)
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hu
    change x = 0
    omega
  · have : P.IsMaximal := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem pid_choice {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (P : Ideal A) (hp : P.IsPrime) :
    ∃ a : A, (a = 0 ∨ Irreducible a) ∧ P = Ideal.span {a} := by
  let := hp
  by_cases h : P = ⊥
  · exact ⟨0, Or.inl rfl, by simpa using h⟩
  · exact ⟨Submodule.IsPrincipal.generator P,
      Or.inr (Submodule.IsPrincipal.prime_generator_of_isPrime P h).irreducible,
      (Ideal.span_singleton_generator P).symm⟩

private theorem monic_gen {K : Type} [Field K] (J : Ideal K[X]) (hj : J.IsPrime) :
    ∃ g : K[X], Choice g ∧ J = Ideal.span {g} := by
  obtain ⟨g, hg, he⟩ := pid_choice J hj
  rcases hg with rfl | hi
  · exact ⟨0, Or.inl rfl, he⟩
  · have hu : IsUnit (C g.leadingCoeff⁻¹) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)))
    refine ⟨g * C g.leadingCoeff⁻¹,
      Or.inr ⟨monic_mul_leadingCoeff_inv hi.ne_zero, ?_⟩, ?_⟩
    · exact (associated_mul_unit_right _ _ hu).irreducible_iff.mp hi
    · rw [he]
      exact Ideal.span_singleton_eq_span_singleton.mpr (associated_mul_unit_right _ _ hu)

private theorem fiber {A : Type} [CommRing A] (Q : Ideal A[X]) [Q.IsPrime] :
    let P := Q.comap (C : A →+* A[X])
    ∃ (_ : P.IsPrime) (g : P.ResidueField[X]), Choice g ∧
      (∀ f : A[X], f ∈ Q ↔ g ∣ f.map (algebraMap A P.ResidueField)) := by
  let P := Q.comap (C : A →+* A[X])
  have hp : P.IsPrime := Ideal.comap_isPrime C Q
  refine ⟨hp, ?_⟩
  let u := algebraMap A P.ResidueField
  let v := algebraMap A[X] Q.ResidueField
  let m := mapRingHom u
  let e := eval₂RingHom (Ideal.ResidueField.map P Q C rfl) (v X)
  have he : e.comp m = v := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, m, coe_mapRingHom, map_C, e,
        coe_eval₂RingHom, eval₂_C]
      exact Ideal.ResidueField.map_algebraMap P Q C rfl a
    · simp [e, m]
  let J := RingHom.ker e
  have hj : J.IsPrime := RingHom.ker_isPrime e
  have eq : Q = J.comap m := by
    apply Ideal.ext
    intro f
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, he]
    exact Ideal.algebraMap_residueField_eq_zero.symm
  obtain ⟨g, hg, eg⟩ := monic_gen J hj
  refine ⟨g, hg, fun f => ?_⟩
  calc
    f ∈ Q ↔ f ∈ J.comap m := Iff.of_eq (congrArg (fun I : Ideal A[X] => f ∈ I) eq)
    _ ↔ _ := by rw [eg, Ideal.mem_comap, Ideal.mem_span_singleton]; rfl

private theorem fiber_prime {A : Type} [CommRing A] {P : Ideal A} [P.IsPrime]
    {g : P.ResidueField[X]} (hg : Choice g) :
    ((Ideal.span {g}).comap (mapRingHom (algebraMap A P.ResidueField))).IsPrime := by
  have h : (Ideal.span {g}).IsPrime := by
    rcases hg with rfl | ⟨_, hg⟩
    · rw [Ideal.span_singleton_eq_bot.mpr rfl]
      infer_instance
    · exact (PrincipalIdealRing.isMaximal_of_irreducible hg).isPrime
  exact Ideal.comap_isPrime _ _

private theorem lift_scalar {A : Type} [CommRing A] (P : Ideal A) [P.IsPrime]
    (g : P.ResidueField[X]) :
    ∃ a : A, ∃ f : A[X], a ∉ P ∧
      f.map (algebraMap A P.ResidueField) = C (algebraMap A P.ResidueField a) * g := by
  let B := A ⧸ P
  let K := P.ResidueField
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) g
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := P) b
  obtain ⟨f, hf⟩ := map_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    (IsLocalization.integerNormalization (nonZeroDivisors B) g)
  refine ⟨a, f, fun hx => nonZeroDivisors.ne_zero hb ?_, ?_⟩
  · rw [← ha]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · rw [IsScalarTower.algebraMap_eq A B K, ← Polynomial.map_map]
    change (f.map (Ideal.Quotient.mk P)).map _ = C (algebraMap B K (Ideal.Quotient.mk P a)) * g
    rw [hf, ha, h]
    change (algebraMap B K b) • g = _
    exact Polynomial.smul_eq_C_mul _

private theorem pseudo {A K : Type} [CommRing A] [Field K]
    (u : A →+* K) (a : A) (f : A[X]) (ha : u a ≠ 0)
    (hf : (f.map u).leadingCoeff = u a) (J : Ideal A[X])
    (hJ : RingHom.ker (mapRingHom u) ≤ J) (hmem : f ∈ J)
    (t : K[X]) (v : A[X]) (hv : v.map u = f.map u * t) :
    ∃ n : ℕ, C a ^ n * v ∈ J := by
  induction t using (degree_lt_wf (R := K)).induction generalizing v with
  | h t ih =>
    by_cases ht : t = 0
    · refine ⟨0, ?_⟩
      apply hJ
      simp [RingHom.mem_ker, hv, ht]
    let k := t.natDegree
    let j := (f.map u).natDegree + k
    let c := v.coeff j
    have hf0 : f.map u ≠ 0 := by
      intro h
      exact ha (by simpa [h] using hf.symm)
    have hc : u c = u a * t.leadingCoeff := by
      rw [← coeff_map, hv]
      change (f.map u * t).coeff ((f.map u).natDegree + t.natDegree) = _
      rw [← natDegree_mul hf0 ht, coeff_natDegree, leadingCoeff_mul, hf]
    let v' := C a * v - monomial k c * f
    let t' := C (u a) * t.eraseLead
    have ht' : t'.degree < t.degree := by
      dsimp [t']
      rw [degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha)]
      exact degree_erase_lt ht
    have hv' : v'.map u = f.map u * t' := by
      dsimp [v', t']
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        map_C, hv, map_monomial, hc]
      have hm : monomial k (u a * t.leadingCoeff) = C (u a) * monomial k t.leadingCoeff := by
        rw [C_mul_monomial]
      rw [hm]
      change C (u a) * (f.map u * t) - C (u a) * monomial k t.leadingCoeff * f.map u =
        f.map u * (C (u a) * t.eraseLead)
      rw [← self_sub_monomial_natDegree_leadingCoeff]
      dsimp [k]
      ring
    obtain ⟨n, hn⟩ := ih t' ht' v' hv'
    refine ⟨n+1, ?_⟩
    have hh := J.mul_mem_left (C a ^ n * monomial k c) hmem
    have he : C a ^ (n+1) * v = C a ^ n * v' + (C a ^ n * monomial k c) * f := by
      dsimp [v']
      rw [pow_succ]
      ring
    rw [he]
    exact J.add_mem hn hh


private theorem ker_base {A : Type} [CommRing A] (P : Ideal A) [P.IsPrime]
    (S : Set A) (hP : P = Ideal.span S) :
    RingHom.ker (mapRingHom (algebraMap A P.ResidueField)) = Ideal.span (C '' S) := by
  calc
    _ = P.map C := by
      rw [Polynomial.ker_mapRingHom, Ideal.ker_algebraMap_residueField]
    _ = _ := by rw [hP, Ideal.map_span]

private theorem seed_in_fiber {A : Type} [CommRing A] {P : Ideal A} [P.IsPrime]
    {S : Set A} (hP : P = Ideal.span S)
    {f : A[X]} {g : P.ResidueField[X]}
    (hf : g ∣ f.map (algebraMap A P.ResidueField)) :
    Ideal.span (C '' S ∪ {f}) ≤
      (Ideal.span {g}).comap (mapRingHom (algebraMap A P.ResidueField)) := by
  rw [Ideal.span_union, sup_le_iff, ← ker_base P S hP]
  constructor
  · intro x hx
    change x.map (algebraMap A P.ResidueField) = 0 at hx
    change x.map (algebraMap A P.ResidueField) ∈ Ideal.span {g}
    rw [hx]
    exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro x (rfl : x = f)
    exact Ideal.mem_span_singleton.mpr hf

private theorem saturation {A : Type} [CommRing A] {P : Ideal A} [P.IsPrime]
    {S : Set A} (hP : P = Ideal.span S) (g : P.ResidueField[X])
    (a : A) (f v : A[X]) (hg : Choice g) (ha : a ∉ P)
    (hf : f.map (algebraMap A P.ResidueField) = C (algebraMap A P.ResidueField a) * g) :
    (∃ n : ℕ, C a ^ n * v ∈ Ideal.span (C '' S ∪ {f})) ↔
      g ∣ v.map (algebraMap A P.ResidueField) := by
  let u := algebraMap A P.ResidueField
  let L := (Ideal.span {g}).comap (mapRingHom u)
  let J := Ideal.span (C '' S ∪ {f})
  have ha0 : u a ≠ 0 := fun h => ha (Ideal.algebraMap_residueField_eq_zero.mp h)
  have hseed : J ≤ L := seed_in_fiber hP (by rw [hf, mul_comm]; exact dvd_mul_right _ _)
  have hk : RingHom.ker (mapRingHom u) ≤ J := by
    rw [ker_base P S hP]
    exact Ideal.span_mono Set.subset_union_left
  rw [← Ideal.mem_span_singleton]
  change _ ↔ v ∈ L
  constructor
  · rintro ⟨n, hn⟩
    have hp : L.IsPrime := fiber_prime hg
    have hna : C a ∉ L := by
      intro h
      have hu : IsUnit (C (u a)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0)
      apply hp.ne_top
      rw [Ideal.comap_eq_top_iff]
      apply Ideal.eq_top_of_isUnit_mem _ _ hu
      change (C a).map u ∈ Ideal.span {g} at h
      simpa only [map_C] using h
    exact (hp.mem_or_mem (hseed hn)).resolve_left (fun h => hna (hp.mem_of_pow_mem n h))
  · intro hv
    have hv : g ∣ v.map u := Ideal.mem_span_singleton.mp hv
    rcases hg with rfl | ⟨hg, _⟩
    · refine ⟨0, ?_⟩
      simp only [pow_zero, one_mul]
      exact hk (zero_dvd_iff.mp hv)
    · have hleading : (f.map u).leadingCoeff = u a := by
        rw [hf]
        exact hg.leadingCoeff_C_mul _
      obtain ⟨t, ht⟩ := hv
      refine pseudo u a f ha0 hleading J hk (Ideal.subset_span (Or.inr rfl))
        (C (u a)⁻¹ * t) v ?_
      rw [ht, hf, mul_assoc, mul_left_comm (C (u a)) g, ← mul_assoc (C (u a))]
      simp [← C_mul, ha0]

private theorem generated_fiber {A : Type} [CommRing A] {P : Ideal A} [P.IsPrime]
    {S : Finset A} (hP : P = Ideal.span (↑S : Set A)) {U : Finset A[X]}
    (h : GenerateStep P S U) :
    ∃ g : P.ResidueField[X], Choice g ∧
      ∀ v : A[X], v ∈ Ideal.span (↑U : Set A[X]) ↔
        g ∣ v.map (algebraMap A P.ResidueField) := by
  obtain ⟨g, a, f, hg, ha, _, hf, T, hT, hproj⟩ := h
  refine ⟨g, hg, fun v => (projected_eq hproj v).trans ?_⟩
  rw [hT]
  exact saturation hP g a f v hg ha hf

private theorem generate {A : Type} [CommRing A] [IsNoetherianRing A]
    {P : Ideal A} [P.IsPrime] (S : Finset A) (hP : P = Ideal.span (↑S : Set A))
    (Q : Ideal A[X]) (g : P.ResidueField[X]) (hg : Choice g)
    (hQ : ∀ v : A[X], v ∈ Q ↔ g ∣ v.map (algebraMap A P.ResidueField)) :
    ∃ U, GenerateStep P S U ∧ Q = Ideal.span (↑U : Set A[X]) := by
  classical
  have hl : ∃ (a : A) (f : A[X]), a ∉ P ∧ (g = 0 → a = 1 ∧ f = 0) ∧
    f.map (algebraMap A P.ResidueField) = C (algebraMap A P.ResidueField a) * g := by
    by_cases h : g = 0
    · exact ⟨1, 0, fun hh => ‹P.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ hh isUnit_one), fun _ => ⟨rfl, rfl⟩, by simp [h]⟩
    · obtain ⟨a, f, ha, hf⟩ := lift_scalar P g
      exact ⟨a, f, ha, fun e => (h e).elim, hf⟩
  obtain ⟨a, f, ha, hz, hf⟩ := hl
  let T := S.image (C : A →+* A[X]) ∪ {f}
  have hT : (↑T : Set A[X]) = C '' (↑S : Set A) ∪ {f} := by simp [T]
  obtain ⟨U, hU⟩ := projected_exists T (C a)
  refine ⟨U, ⟨g, a, f, hg, ha, hz, hf, T, hT, hU⟩, ?_⟩
  ext v
  rw [hQ, projected_eq hU, hT, saturation hP g a f v hg ha hf]

private theorem fiber_over {A : Type} [CommRing A] (Q : Ideal A[X]) [Q.IsPrime]
    (P : Ideal A) [P.IsPrime] (hP : P = Q.comap C) :
    ∃ g : P.ResidueField[X], Choice g ∧
      ∀ v : A[X], v ∈ Q ↔ g ∣ v.map (algebraMap A P.ResidueField) := by
  subst P
  obtain ⟨_, g, hg, h⟩ := fiber Q
  exact ⟨g, hg, h⟩

private theorem prime_class (Q : Ideal ZXY) :
    Q.IsPrime ↔ ∃ U : Finset ZXY, PrimeGenerators U ∧ Q = Ideal.span (↑U : Set ZXY) := by
  constructor
  · intro hq
    let P₁ := Q.comap (C : ℤ[X] →+* ZXY)
    have hp₁ : P₁.IsPrime := Ideal.comap_isPrime C Q
    let P₀ := P₁.comap (C : ℤ →+* ℤ[X])
    have hp₀ : P₀.IsPrime := Ideal.comap_isPrime C P₁
    obtain ⟨p, hp, ep⟩ := pid_choice P₀ hp₀
    have hp' : (Ideal.span ({p} : Set ℤ)).IsPrime := ep ▸ hp₀
    obtain ⟨f, hf, h₁⟩ := fiber_over P₁ (Ideal.span {p}) ep.symm
    obtain ⟨S, hS, eS⟩ := generate {p} (by simp) P₁ f hf h₁
    have hS' : (Ideal.span (↑S : Set ℤ[X])).IsPrime := eS ▸ hp₁
    obtain ⟨g, hg, h₂⟩ := fiber_over Q (Ideal.span (↑S : Set ℤ[X])) eS.symm
    obtain ⟨U, hU, eU⟩ := generate S rfl Q g hg h₂
    exact ⟨U, ⟨p, hp, hp', S, hS, hS', hU⟩, eU⟩
  · rintro ⟨U, ⟨p, hp, hp', S, hS, hS', hU⟩, rfl⟩
    obtain ⟨g, hg, he⟩ := generated_fiber rfl hU
    have eq : Ideal.span (↑U : Set ZXY) =
        (Ideal.span {g}).comap (mapRingHom (algebraMap ℤ[X] (Ideal.span (↑S : Set ℤ[X])).ResidueField)) :=
      Ideal.ext (fun v => (he v).trans Ideal.mem_span_singleton.symm)
    rw [eq]
    exact fiber_prime hg


private theorem closed_span {A : Type} [CommRing A] {P : Ideal A}
    [P.IsMaximal] {S : Set A} (hP : P = Ideal.span S) (f : A[X]) :
    Ideal.span (C '' S ∪ {f}) =
      (Ideal.span {f.map (algebraMap A P.ResidueField)}).comap
        (mapRingHom (algebraMap A P.ResidueField)) := by
  let u := algebraMap A P.ResidueField
  let J := Ideal.span (C '' S ∪ {f})
  apply le_antisymm (seed_in_fiber hP dvd_rfl)
  intro v hv
  have hd : f.map u ∣ v.map u := Ideal.mem_span_singleton.mp hv
  obtain ⟨t, ht⟩ := hd
  obtain ⟨w, hw⟩ := map_surjective u P.algebraMap_residueField_surjective t
  have hk : RingHom.ker (mapRingHom u) ≤ J := by
    rw [ker_base P S hP]
    exact Ideal.span_mono Set.subset_union_left
  have hs : v - f * w ∈ J := hk (by
    change (v - f * w).map u = 0
    rw [Polynomial.map_sub, Polynomial.map_mul, hw, ht, sub_self])
  have hf : f ∈ J := Ideal.subset_span (Or.inr rfl)
  change v ∈ J
  simpa using J.add_mem hs (J.mul_mem_right w hf)

private theorem closed_max {A : Type} [CommRing A] {P : Ideal A}
    [P.IsMaximal] {S : Set A} (hP : P = Ideal.span S) (f : A[X])
    (hf : Irreducible (f.map (algebraMap A P.ResidueField))) :
    (Ideal.span (C '' S ∪ {f})).IsMaximal := by
  rw [closed_span hP f]
  have := PrincipalIdealRing.isMaximal_of_irreducible hf
  exact Ideal.comap_isMaximal_of_surjective _ (map_surjective _ P.algebraMap_residueField_surjective)

private theorem pair_image (p : ℤ) (f : ℤ[X]) :
    (C : ℤ →+* ℤ[X]) '' ({p} : Set ℤ) ∪ {f} = {C p, f} := by
  simp [Set.pair_comm]

private theorem triple_image (p : ℤ) (f : ℤ[X]) (g : ZXY) :
    (C : ℤ[X] →+* ZXY) '' ({C p, f} : Set ℤ[X]) ∪ {g} = {C (C p), C f, g} := by
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  aesop

private theorem gcd_factors {K : Type} [Field K] (g G : K[X]) (fs : List K[X]) :
    g ∣ factorGcd G fs ↔ g ∣ G ∧ ∀ f ∈ fs, g ∣ f := by
  classical
  induction fs generalizing G with
  | nil => simp [factorGcd]
  | cons f fs ih =>
    change (g ∣ factorGcd (EuclideanDomain.gcd G f) fs) ↔ _
    rw [ih]
    constructor
    · rintro ⟨hd, hs⟩
      exact ⟨hd.trans (EuclideanDomain.gcd_dvd_left G f),
        fun a ha => (List.mem_cons.mp ha).elim
          (fun e => e.symm ▸ hd.trans (EuclideanDomain.gcd_dvd_right G f)) (hs a)⟩
    · rintro ⟨hd, hs⟩
      exact ⟨EuclideanDomain.dvd_gcd hd (hs f (by simp)),
        fun a ha => hs a (List.mem_cons_of_mem _ ha)⟩

private theorem lift_choice {A : Type} [CommRing A] {P : Ideal A} [P.IsMaximal]
    (Q : Ideal A[X]) [Q.IsPrime] (hc : P = Q.comap C) (F : A[X]) (hF : F.Monic)
    (hmem : F ∈ Q) :
    ∃ f : A[X], let g := f.map (algebraMap A P.ResidueField)
      g.Monic ∧ Irreducible g ∧ g ∣ F.map (algebraMap A P.ResidueField) ∧
      ∀ v : A[X], v ∈ Q ↔ g ∣ v.map (algebraMap A P.ResidueField) := by
  obtain ⟨g, hg, he⟩ := fiber_over Q P hc
  have hd := (he F).mp hmem
  have hg' : g.Monic ∧ Irreducible g := hg.resolve_left fun hz =>
    (hF.map (algebraMap A P.ResidueField)).ne_zero (zero_dvd_iff.mp (hz ▸ hd))
  obtain ⟨f, hf⟩ := map_surjective _ P.algebraMap_residueField_surjective g
  exact ⟨f, hf.symm ▸ ⟨hg'.1, hg'.2, hd, he⟩⟩

private theorem closed_identify {A : Type} [CommRing A] {P : Ideal A} [P.IsMaximal]
    {S : Set A} (hP : P = Ideal.span S) (f : A[X]) (Q : Ideal A[X])
    (he : ∀ v : A[X], v ∈ Q ↔
      f.map (algebraMap A P.ResidueField) ∣ v.map (algebraMap A P.ResidueField)) :
    Q = Ideal.span (C '' S ∪ {f}) := by
  rw [closed_span hP f]
  exact Ideal.ext (fun v => (he v).trans Ideal.mem_span_singleton.symm)

private theorem annihilators (I : Ideal ZXY) (h : Module.Finite ℤ (ZXY ⧸ I)) :
    ∃ F : ℤ[X], ∃ G : ZXY, F.Monic ∧ G.Monic ∧ C F ∈ I ∧ G ∈ I := by
  let u := Ideal.Quotient.mk I
  have e₁ : eval₂RingHom (algebraMap ℤ (ZXY ⧸ I)) (u (C X)) =
      u.comp (C : ℤ[X] →+* ZXY) := by
    apply Polynomial.ringHom_ext
    · intro n
      simp
    · simp
  have e₂ : eval₂RingHom (u.comp (C : ℤ[X] →+* ZXY)) (u X) = u := by
    apply Polynomial.ringHom_ext
    · intro v
      simp
    · simp
  obtain ⟨F, hF, hF0⟩ := isIntegral_of_noetherian (R := ℤ) inferInstance (u (C X))
  obtain ⟨G, hG, hG0⟩ := isIntegral_of_noetherian (R := ℤ) inferInstance (u X)
  refine ⟨F, G.map C, hF, hG.map _, Ideal.Quotient.eq_zero_iff_mem.mp ?_,
    Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  · change eval₂RingHom (algebraMap ℤ (ZXY ⧸ I)) (u (C X)) F = 0 at hF0
    exact congrFun (congrArg DFunLike.coe e₁) F ▸ hF0
  · change eval₂RingHom (algebraMap ℤ (ZXY ⧸ I)) (u X) G = 0 at hG0
    have e₃ : (u.comp (C : ℤ[X] →+* ZXY)).comp (C : ℤ →+* ℤ[X]) =
        algebraMap ℤ (ZXY ⧸ I) := Subsingleton.elim _ _
    calc
      u (G.map C) = eval₂RingHom (u.comp (C : ℤ[X] →+* ZXY)) (u X) (G.map C) :=
        congrFun (congrArg DFunLike.coe e₂.symm) _
      _ = 0 := by
        change eval₂ (u.comp (C : ℤ[X] →+* ZXY)) (u X) (G.map C) = 0
        rw [eval₂_map, e₃]
        exact hG0

private theorem maximal_class (fs : List ZXY) (F : ℤ[X]) (G : ZXY)
    (hF : F.Monic) (hG : G.Monic)
    (hFI : C F ∈ Ideal.span {f | f ∈ fs}) (hGI : G ∈ Ideal.span {f | f ∈ fs})
    (M : Ideal ZXY) :
    (Ideal.span {f | f ∈ fs} ≤ M ∧ M.IsMaximal) ↔ ListedMaximal fs F G M := by
  have := intJac
  constructor
  · rintro ⟨hI, hm⟩
    let P₁ := M.comap (C : ℤ[X] →+* ZXY)
    have hm₁ : P₁.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing M
    let P₀ := P₁.comap (C : ℤ →+* ℤ[X])
    have hm₀ : P₀.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P₁
    obtain ⟨p, hp, ep⟩ := pid_choice P₀ hm₀.isPrime
    have him : (Ideal.span ({p} : Set ℤ)).IsMaximal := ep ▸ hm₀
    have hp0 : p ≠ 0 := fun h =>
      Ring.ne_bot_of_isMaximal_of_not_isField him Int.not_isField
        (Ideal.span_singleton_eq_bot.mpr h)
    have hi : Irreducible p := (Ideal.irreducible_iff_isMaximal_span_singleton hp0).mpr him
    obtain ⟨f, hfm, hfi, hfd, he₁⟩ := lift_choice P₁ (P := Ideal.span {p}) ep.symm F hF (hI hFI)
    have ep₁ : P₁ = Ideal.span ({C p, f} : Set ℤ[X]) := by
      simpa only [pair_image] using closed_identify (S := {p}) rfl f P₁ he₁
    have hP₁ : (Ideal.span ({C p, f} : Set ℤ[X])).IsMaximal := ep₁ ▸ hm₁
    obtain ⟨g, hgm, hgi, hgd, he₂⟩ := lift_choice M (P := Ideal.span {C p, f}) ep₁.symm G hG (hI hGI)
    refine ⟨p, hi, him, f, hfm, hfi, hfd, hP₁, g, hgm, hgi, ?_, ?_⟩
    · apply (gcd_factors _ _ _).mpr
      refine ⟨hgd, ?_⟩
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact (he₂ w).mp (hI (Ideal.subset_span hw))
    · simpa only [triple_image] using closed_identify (S := {C p, f}) rfl g M he₂
  · rintro ⟨p, hi, him, f, hfm, hfi, hfd, hP₁, g, hgm, hgi, hgd, rfl⟩
    constructor
    · apply Ideal.span_le.mpr
      intro v hv
      rw [← triple_image p f g, closed_span (P := Ideal.span {C p, f}) rfl g]
      apply Ideal.mem_span_singleton.mpr
      exact (gcd_factors _ _ _).mp hgd |>.2 _ (List.mem_map_of_mem hv)
    · rw [← triple_image p f g]
      exact closed_max (P := Ideal.span {C p, f}) rfl g hgi

end OMA.P_mo_127212_c3

open OMA.P_mo_127212_c3

theorem OMA.solution : type_of% @OMA.S_mo_127212_c3.main := by
  refine ⟨prime_class, ?_⟩
  intro fs I h
  exact ⟨annihilators I h, fun F G hF hG hFI hGI M => maximal_class fs F G hF hG hFI hGI M⟩
