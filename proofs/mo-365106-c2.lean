import OMAStatements.S_mo_365106_c2

open OMA.S_mo_365106_c2 MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

private noncomputable abbrev qm (I : Ideal (Poly K n)) (a : Multi n) :=
  Ideal.Quotient.mk I (monomial a (1 : K))

private theorem qm_add (I : Ideal (Poly K n)) (a b : Multi n) :
    qm I (a + b) = qm I a * qm I b := by
  rw [← map_mul, monomial_mul, mul_one]

private theorem qm_nil (I : Ideal (Poly K n)) {N : ℕ}
    (h : ∀ a : Multi n, N ≤ a.degree → monomial a (1 : K) ∈ I)
    {a : Multi n} (ha : a ≠ 0) : IsNilpotent (qm I a) := by
  refine ⟨N, ?_⟩
  rw [← map_pow, monomial_pow, one_pow, Ideal.Quotient.eq_zero_iff_mem]
  apply h
  rw [map_nsmul]
  have : 1 ≤ a.degree := Nat.one_le_iff_ne_zero.mpr ((Finsupp.degree_eq_zero_iff a).not.mpr ha)
  simpa using Nat.mul_le_mul_left N this

private theorem pr_le (I : Ideal (Poly K n)) {a b : Multi n} (h : a ≤ b) :
    principal I b ≤ principal I a := by
  obtain ⟨c, rfl⟩ := le_iff_exists_add.mp h
  exact Ideal.span_singleton_le_span_singleton.mpr ⟨qm I c, qm_add I a c⟩

private theorem pr_nz (I : Ideal (Poly K n)) (a : Multi n) :
    principal I a ≠ ⊥ ↔ qm I a ≠ 0 := by
  simp [principal, Ideal.span_singleton_eq_bot]

private theorem bounded_finite (N : ℕ) : Finite {a : Multi n // a.degree < N} := by
  apply Finite.of_injective (fun a i ↦ (⟨a.val i, (Finsupp.le_degree i a.val).trans_lt a.property⟩ : Fin N))
  intro a b h
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun h i)

private theorem span_mapped (I : Ideal (Poly K n))
    (L : (Poly K n ⧸ I) →ₗ[K] (Multi n → K)) (f : Multi n → K)
    (h : ∀ a, L (qm I a) = row f a) (a : Multi n) :
    ((principal I a).restrictScalars K).map L = blockSpace f a := by
  apply le_antisymm
  · rintro z ⟨w, hw, rfl⟩
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    clear hw
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_mul, map_add]
      exact Submodule.add_mem _ hp hq
    | monomial b r =>
      have e : Ideal.Quotient.mk I (monomial b r) = r • qm I b := by
        change Ideal.Quotient.mkₐ K I (monomial b r) = r • Ideal.Quotient.mkₐ K I (monomial b 1)
        rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
      rw [e, smul_mul_assoc, map_smul, mul_comm, ← qm_add, h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro z ⟨b, rfl⟩
    refine ⟨qm I (a + b), ?_, h _⟩
    exact pr_le I (le_self_add) (Ideal.mem_span_singleton_self _)

private theorem present_rows {P : Type} [PartialOrder P] (I : Ideal (Poly K n))
    (L : (Poly K n ⧸ I) →ₗ[K] (Multi n → K)) (f : Multi n → K)
    (hi : Function.Injective L) (h : ∀ a, L (qm I a) = row f a) :
    Presents P (principal I) ↔ Presents P (blockSpace f) := by
  classical
  let g : Ideal (Poly K n ⧸ I) → Submodule K (Multi n → K) :=
    fun J ↦ (J.restrictScalars K).map L
  have go (J J' : Ideal (Poly K n ⧸ I)) : g J ≤ g J' ↔ J ≤ J' :=
    Submodule.map_le_map_iff_of_injective hi _ _
  have gb : g ⊥ = ⊥ := Submodule.map_bot _
  have gn (J : Ideal (Poly K n ⧸ I)) : g J ≠ ⊥ ↔ J ≠ ⊥ := by
    rw [← gb, ne_eq, ne_eq, le_antisymm_iff, go, go, ← le_antisymm_iff]
  have ga (a : Multi n) : g (principal I a) = blockSpace f a := span_mapped I L f h a
  let u : {J // J ∈ Set.range (principal I) ∧ J ≠ ⊥} →
      {S // S ∈ Set.range (blockSpace f) ∧ S ≠ ⊥} :=
    fun J ↦ ⟨g J, by obtain ⟨a, ha⟩ := J.property.1; exact ⟨a, (ga a).symm.trans (congrArg g ha)⟩,
      (gn _).mpr J.property.2⟩
  have hu : Function.Bijective u := by
    constructor
    · intro x y e
      apply Subtype.ext
      have e' : g x.val = g y.val := congrArg Subtype.val e
      exact le_antisymm ((go _ _).mp e'.le) ((go _ _).mp e'.ge)
    · intro S
      obtain ⟨a, ha⟩ := S.property.1
      exact ⟨⟨principal I a, ⟨a, rfl⟩, (gn _).mp (ga a ▸ ha.symm ▸ S.property.2)⟩,
        Subtype.ext ((ga a).trans ha)⟩
  let e : {J // J ∈ Set.range (principal I) ∧ J ≠ ⊥} ≃o
      {S // S ∈ Set.range (blockSpace f) ∧ S ≠ ⊥} :=
    ⟨Equiv.ofBijective u hu, fun {a b} ↦ go a.val b.val⟩
  exact ⟨fun ⟨v⟩ ↦ ⟨v.trans e⟩, fun ⟨v⟩ ↦ ⟨v.trans e.symm⟩⟩

private noncomputable def pairRows (f : Multi n → K) : Poly K n →ₗ[K] (Multi n → K) :=
  (Finsupp.linearCombination K (row f)).comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

private theorem pairRows_mono (f : Multi n → K) (a : Multi n) (r : K) :
    pairRows f (monomial a r) = r • row f a := by
  change Finsupp.linearCombination K (row f) (Finsupp.single a r) = _
  simp

private theorem pairRows_mul (f : Multi n → K) (p : Poly K n) (b : Multi n) :
    pairRows f p b = pairRows f (p * monomial b 1) 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | monomial a r => simp [monomial_mul, pairRows_mono, row]

private theorem qm_smul (I : Ideal (Poly K n)) (a : Multi n) (r : K) :
    Ideal.Quotient.mk I (monomial a r) = r • qm I a := by
  change Ideal.Quotient.mkₐ K I (monomial a r) = r • Ideal.Quotient.mkₐ K I (monomial a 1)
  rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]

private theorem qm_strict (I : Ideal (Poly K n)) {N : ℕ}
    (h : ∀ a : Multi n, N ≤ a.degree → monomial a (1 : K) ∈ I)
    (a b : Multi n) (hb : b ≠ 0) (ha : principal I a ≠ ⊥) :
    principal I (a + b) < principal I a := by
  refine lt_of_le_not_ge (pr_le I le_self_add) fun hh ↦ (pr_nz I a).mp ha ?_
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp (hh (Ideal.mem_span_singleton_self (qm I a)))
  change v * qm I (a + b) = qm I a at hv
  rw [qm_add] at hv
  have hn : IsNilpotent (v * qm I b) := (qm_nil I h hb).smul v
  apply hn.isUnit_one_sub.mul_right_eq_zero.mp
  rw [sub_mul, one_mul, show v * qm I b * qm I a = v * (qm I a * qm I b) by ring, hv, sub_self]

private theorem degree_bound {P : Type} [PartialOrder P] [Finite P]
    (I : Ideal (Poly K n)) {N : ℕ}
    (h : ∀ a : Multi n, N ≤ a.degree → monomial a (1 : K) ∈ I)
    (e : P ≃o {J // J ∈ Set.range (principal I) ∧ J ≠ ⊥})
    (a : Multi n) (ha : principal I a ≠ ⊥) : a.degree < Nat.card P := by
  classical
  let S (b : Multi n) : Set P := {x | principal I b ≤ (e x).val}
  suffices ∀ m (b : Multi n), b.degree = m → principal I b ≠ ⊥ → m < (S b).ncard from
    (this _ a rfl ha).trans_le (Set.ncard_le_card _)
  intro m
  induction m with
  | zero =>
    intro b _ hb
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨e.symm ⟨principal I b, ⟨b, rfl⟩, hb⟩, by simp [S]⟩
  | succ m ih =>
    intro b hd hb
    obtain ⟨c, hc, hdeg⟩ := Finsupp.exists_le_degree_eq b m (by omega)
    obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hc
    have hd' : d ≠ 0 := by rintro rfl; simp_all
    have hn : principal I c ≠ ⊥ := by
      intro h0
      exact hb (le_bot_iff.mp (h0 ▸ pr_le I (a := c) (b := c + d) le_self_add))
    have hlt := qm_strict I h c d hd' hn
    have hsub : S c ⊂ S (c + d) := by
      apply Set.ssubset_iff_exists.mpr
      constructor
      · exact fun x hx ↦ hlt.le.trans hx
      · exact ⟨e.symm ⟨principal I (c + d), ⟨c + d, rfl⟩, hb⟩, by simp [S, hlt.not_ge]⟩
    have := Set.ncard_lt_ncard hsub
    have := ih c hdeg hn
    omega

private theorem dimension_bound {P : Type} [PartialOrder P] [Finite P]
    (I : Ideal (Poly K n)) (h : Admissible I)
    (e : P ≃o {J // J ∈ Set.range (principal I) ∧ J ≠ ⊥}) :
    n ≤ Nat.card P := by
  classical
  have hn (i : Fin n) : principal I (Finsupp.single i 1) ≠ ⊥ := by
    rw [pr_nz, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    intro hi
    simpa [coeff_monomial] using h.2 _ hi (Finsupp.single i 1) (by simp)
  let u (i : Fin n) : P :=
    e.symm ⟨principal I (Finsupp.single i 1), ⟨_, rfl⟩, hn i⟩
  have hu : Function.Injective u := by
    intro i j hij
    by_contra hne
    have he : principal I (Finsupp.single i 1) = principal I (Finsupp.single j 1) :=
      congrArg Subtype.val (e.symm.injective hij)
    have hem : qm I (Finsupp.single i 1) ∈ principal I (Finsupp.single j 1) := by
      rw [← he]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hem
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    have hm : monomial (Finsupp.single i 1) 1 - p * monomial (Finsupp.single j 1) 1 ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, sub_eq_zero, map_mul]; exact hv.symm)
    have hle : ¬ (Finsupp.single j 1 : Multi n) ≤ Finsupp.single i 1 := by
      simp [Finsupp.single_le_iff, Finsupp.single_apply, Ne.symm hne]
    simpa [coeff_sub, coeff_monomial, coeff_mul_monomial', hle] using
      h.2 _ hm (Finsupp.single i 1) (by simp)
  simpa using Nat.card_le_card_of_injective u hu

private theorem quotient_finite (I : Ideal (Poly K n)) {N : ℕ}
    (h : ∀ a : Multi n, N ≤ a.degree → monomial a (1 : K) ∈ I) :
    FiniteDimensional K (Poly K n ⧸ I) := by
  classical
  letI := bounded_finite (n := n) N
  let s : Set (Poly K n ⧸ I) := Set.range fun a : {a : Multi n // a.degree < N} ↦ qm I a
  have ht : Submodule.span K s = ⊤ := by
    apply eq_top_iff.mpr
    intro x hx
    clear hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | monomial a r =>
      rw [qm_smul]
      apply Submodule.smul_mem
      by_cases ha : a.degree < N
      · exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
      · have hz : qm I a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h a (by omega))
        rw [hz]
        exact Submodule.zero_mem _
  refine ⟨?_⟩
  rw [← ht]
  exact Submodule.fg_span (Set.finite_range _)

private theorem quotient_local (I : Ideal (Poly K n)) (h : Admissible I) :
    IsLocalRing (Poly K n ⧸ I) := by
  classical
  obtain ⟨N, hN⟩ := h.1
  let q := Ideal.Quotient.mk I
  let c : (Poly K n ⧸ I) →+* K :=
    Ideal.Quotient.lift I constantCoeff fun p hp ↦ h.2 p hp 0 (by simp)
  have key (p : Poly K n) : IsNilpotent (q (p - C (constantCoeff p))) := by
    induction p using MvPolynomial.induction_on' with
    | add p r hp hr =>
      rw [map_add, map_add, add_sub_add_comm, map_add]
      exact (Commute.all _ _).isNilpotent_add hp hr
    | monomial a r =>
      by_cases ha : a = 0
      · subst a
        rw [constantCoeff_monomial, if_pos rfl, C_apply, sub_self, map_zero]
        exact IsNilpotent.zero
      · rw [constantCoeff_monomial, if_neg ha, map_zero, sub_zero, qm_smul]
        exact (qm_nil I hN ha).smul r
  have unit (x : Poly K n ⧸ I) (hx : c x ≠ 0) : IsUnit x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change constantCoeff p ≠ 0 at hx
    have hc : IsUnit (q (C (constantCoeff p))) :=
      (isUnit_iff_ne_zero.mpr hx).map (q.comp C)
    have hu := (key p).isUnit_add_left_of_commute hc (Commute.all _ _)
    simpa [map_sub, sub_add_cancel] using hu
  letI := c.domain_nontrivial
  constructor
  intro a b hab
  by_cases ha : c a = 0
  · right
    apply unit
    have hc := congrArg c hab
    have hb : c b = 1 := by simpa [map_add, ha] using hc
    exact hb.trans_ne one_ne_zero
  · exact Or.inl (unit a ha)

private noncomputable def rowMap (I : Ideal (Poly K n))
    (t : (Poly K n ⧸ I) →ₗ[K] K) : (Poly K n ⧸ I) →ₗ[K] (Multi n → K) :=
  LinearMap.pi fun b ↦ t.comp (LinearMap.mulRight K (qm I b))

private theorem rowMap_apply (I : Ideal (Poly K n)) (t : (Poly K n ⧸ I) →ₗ[K] K)
    (x : Poly K n ⧸ I) (b : Multi n) : rowMap I t x b = t (x * qm I b) := rfl

private theorem rowMap_inj (I : Ideal (Poly K n)) (t : (Poly K n ⧸ I) →ₗ[K] K)
    (ht : ∀ x, (∀ y, t (x * y) = 0) → x = 0) : Function.Injective (rowMap I t) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  apply ht x
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial a r =>
    rw [qm_smul, mul_smul_comm, map_smul]
    have he : t (x * qm I a) = 0 := congrFun hx a
    rw [he, smul_zero]

private noncomputable def annIdeal (f : Multi n → K) : Ideal (Poly K n) where
  carrier := {p | pairRows f p = 0}
  zero_mem' := map_zero _
  add_mem' {p q} hp hq := by
    change pairRows f p = 0 at hp
    change pairRows f q = 0 at hq
    change pairRows f (p + q) = 0
    rw [map_add, hp, hq, add_zero]
  smul_mem' p {q} hq := by
    change pairRows f q = 0 at hq
    change pairRows f (p * q) = 0
    induction p using MvPolynomial.induction_on' with
    | add p r hp hr => simp [add_mul, hp, hr]
    | monomial a r =>
      have he : monomial a r = r • (monomial a 1 : Poly K n) := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [he, smul_mul_assoc, map_smul]
      suffices pairRows f (monomial a 1 * q) = 0 by rw [this, smul_zero]
      funext b
      rw [pairRows_mul, mul_comm (monomial a 1) q, mul_assoc, monomial_mul, one_mul, ← pairRows_mul, hq]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_365106_c2.main := by
  intro K _ n P _
  classical
  constructor
  · rintro ⟨I, hI, _, ⟨_, t, ht⟩, ⟨e⟩⟩
    obtain ⟨N, hN⟩ := hI.1
    letI := bounded_finite (n := n) N
    let T := {a : Multi n // principal I a ≠ ⊥}
    haveI : Finite T := Finite.of_injective
      (fun a : T ↦ (⟨a.val, by
        by_contra! hh
        exact (pr_nz I a.val).mp a.property (Ideal.Quotient.eq_zero_iff_mem.mpr (hN _ hh))⟩ :
        {b : Multi n // b.degree < N}))
      (fun a b h ↦ Subtype.ext (congrArg (fun z : {b : Multi n // b.degree < N} ↦ z.val) h))
    let v (a : T) : P := e.symm ⟨principal I a.val, ⟨_, rfl⟩, a.property⟩
    haveI : Finite P := Finite.of_surjective v (fun p ↦ by
      obtain ⟨a, ha⟩ := (e p).property.1
      exact ⟨⟨a, ha.symm ▸ (e p).property.2⟩, e.symm_apply_eq.mpr (Subtype.ext ha)⟩)
    let f (a : Multi n) := t (qm I a)
    have hm (a : Multi n) : rowMap I t (qm I a) = row f a := by
      funext b
      rw [rowMap_apply, ← qm_add]
      rfl
    have he (p : Poly K n) : pairRows f p = rowMap I t (Ideal.Quotient.mk I p) := by
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial a r => rw [pairRows_mono, qm_smul, map_smul, hm]
    refine ⟨dimension_bound I hI e, f, ?_, ?_, (present_rows I _ f (rowMap_inj I t ht) hm).mp ⟨e⟩⟩
    · intro a ha
      have hn : principal I a = ⊥ := by
        by_contra hz
        exact (not_lt_of_ge ha) (degree_bound I hN e a hz)
      have hz : qm I a = 0 := by simpa [principal, Ideal.span_singleton_eq_bot] using hn
      simp [f, hz]
    · intro c hc a ha
      let p : Poly K n := AddMonoidAlgebra.ofCoeff c
      have hcp : pairRows f p = 0 := hc
      rw [he, ← map_zero (rowMap I t)] at hcp
      exact hI.2 p (Ideal.Quotient.eq_zero_iff_mem.mp (rowMap_inj I t ht hcp)) a ha
  · rintro ⟨_, f, hf, hs, hp⟩
    let I := annIdeal f
    have had : Admissible I := by
      refine ⟨⟨Nat.card P, ?_⟩, ?_⟩
      · intro a ha
        change pairRows f (monomial a 1) = 0
        rw [pairRows_mono, one_smul]
        funext b
        exact hf (a + b) (ha.trans (Finsupp.degree_mono le_self_add))
      · intro p hp a ha
        exact hs (AddMonoidAlgebra.coeff p) hp a ha
    let t : (Poly K n ⧸ I) →ₗ[K] K :=
      (I.restrictScalars K).liftQ ((LinearMap.proj 0).comp (pairRows f))
        (fun p hp ↦ show pairRows f p 0 = 0 from congrFun hp 0)
    have he (p : Poly K n) (b : Multi n) :
        rowMap I t (Ideal.Quotient.mk I p) b = pairRows f p b := by
      rw [rowMap_apply, ← map_mul, pairRows_mul f p b]
      rfl
    have ht (x : Poly K n ⧸ I) (hx : ∀ y, t (x * y) = 0) : x = 0 := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change pairRows f p = 0
      funext b
      rw [← he, rowMap_apply]
      exact hx _
    refine ⟨I, had, quotient_local I had, ⟨quotient_finite I had.1.choose_spec, t, ht⟩, ?_⟩
    apply (present_rows I _ f (rowMap_inj I t ht) ?_).mpr hp
    intro a
    funext b
    rw [he, pairRows_mono, one_smul]
