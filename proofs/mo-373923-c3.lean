import OMAStatements.S_mo_373923_c3

/-!
Use a parameter section to decrease the dimension until the ideal contains a
power of the maximal ideal. In that case use successive binomial equations
between parameters. The weights are powers of a common base with a common
offset. Normal monomials of equal weight coincide in the binomial quotient.

A power series quotient supplies a domain where the parameters in the
binomial equations become powers of one element. The weight filtration shows
that the binomial quotient injects into this domain. Lifting the resulting
chain through the parameter sections gives the required height.

The regular-parameter quotient and domain lemmas use the corresponding
regular local ring arguments in
SerreMultiplicityConjectures.supportDim_add_supportDim_le_ringKrullDim.R1.H4.
-/

section

open IsLocalRing Module Ideal

namespace OMA.P_mo_373923_c3

section RegularLocal

lemma isRegularLocalRing_quotient_span_singleton
    {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (hdim : (maximalIdeal R).spanFinrank = n + 1)
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    let I := Ideal.span ({x} : Set R)
    let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (fun h => (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
    let _ : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    IsRegularLocalRing (R ⧸ I) ∧ (maximalIdeal (R ⧸ I)).spanFinrank = n := by
  classical
  intro I _ _
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hm_map : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hkrull_R : ringKrullDim R = (n + 1 : ℕ) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hdim]
  have hspan_le_n : (maximalIdeal (R ⧸ I)).spanFinrank ≤ n := by
    let k := ResidueField R
    have hfinrank : Module.finrank k (CotangentSpace R) = n + 1 := by
      have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
      rw [hkrull_R] at h1
      exact_mod_cast h1
    let v : CotangentSpace R := (maximalIdeal R).toCotangent ⟨x, hx⟩
    have hv : v ≠ 0 := by
      intro h0
      rw [Ideal.toCotangent_eq_zero] at h0
      exact hx2 (by simpa [pow_two] using h0)
    let L : Submodule k (CotangentSpace R) := Submodule.span k {v}
    have hL_rank : Module.finrank k L = 1 := finrank_span_singleton hv
    let Q := CotangentSpace R ⧸ L
    have hQ_rank : Module.finrank k Q = n := by
      have hadd := Submodule.finrank_quotient_add_finrank L
      dsimp only [Q]
      omega
    let b := Module.finBasisOfFinrankEq k Q hQ_rank
    have hlift (i : Fin n) : ∃ y : maximalIdeal R,
        L.mkQ ((maximalIdeal R).toCotangent y) = b i := by
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective L (b i)
      obtain ⟨y, hy⟩ := Ideal.toCotangent_surjective (maximalIdeal R) w
      exact ⟨y, by rw [hy, hw]⟩
    choose y hy using hlift
    let yf : Fin n → R := fun i => (y i : R)
    let s : Set (maximalIdeal R) := insert ⟨x, hx⟩ (Set.range y)
    have hspan_cot : Submodule.span k ((maximalIdeal R).toCotangent '' s) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hbw : L.mkQ w ∈ Submodule.span k (Set.range b) := by
        rw [b.span_eq]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hbw
      obtain ⟨c, hc⟩ := hbw
      have hdiff : w - ∑ i : Fin n, c i • (maximalIdeal R).toCotangent (y i) ∈ L := by
        rw [← Submodule.ker_mkQ L, LinearMap.mem_ker, map_sub, map_sum]
        simp_rw [map_smul, hy]
        rw [hc, sub_self]
      rw [Submodule.mem_span_singleton] at hdiff
      obtain ⟨a, ha⟩ := hdiff
      have hw_eq : w = a • v + ∑ i : Fin n, c i • (maximalIdeal R).toCotangent (y i) := by
        rw [ha]; abel
      rw [hw_eq]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨x, hx⟩, Set.mem_insert _ _, rfl⟩)
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i)
          (Submodule.subset_span ⟨y i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩)
    have hspan_top : Submodule.span R s = ⊤ :=
      (CotangentSpace.span_image_eq_top_iff).mp hspan_cot
    have hm_eq : maximalIdeal R = Ideal.span (insert x (Set.range yf)) := by
      have hmap := congrArg (Submodule.map (maximalIdeal R).subtype) hspan_top
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span] at hmap
      convert hmap.symm using 2
      ext z
      simp [s, yf, eq_comm]
    have hmq_eq : maximalIdeal (R ⧸ I) =
        Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))) := by
      rw [← hm_map, hm_eq, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨z, hz, rfl⟩
        rcases hz with rfl | ⟨i, rfl⟩
        · have hx0 : Ideal.Quotient.mk I z = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [hx0]
          exact Submodule.zero_mem _
        · exact Ideal.subset_span ⟨i, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨yf i, Or.inr ⟨i, rfl⟩, rfl⟩
    rw [hmq_eq]
    calc (Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i)))).spanFinrank
        ≤ (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
      _ ≤ n := by
          have h1 : (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))) =
              ((Finset.univ.image (fun i : Fin n => Ideal.Quotient.mk I (yf i))) : Set (R ⧸ I)) := by
            ext z; simp
          rw [h1, Set.ncard_coe_finset]
          exact Finset.card_image_le.trans (by simp)
  have hI_sf : I.spanFinrank ≤ 1 := by
    simpa [I] using Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)
  have hI_jac : I ≤ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact le_sInf fun m hm => (IsLocalRing.eq_maximalIdeal hm).symm ▸ hI_le
  have hkd := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I hI_jac
  have hkd_ge : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
    rw [hkrull_R] at hkd
    have h1 : (I.spanFinrank : WithBot ℕ∞) ≤ 1 := by exact_mod_cast hI_sf
    have h2 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) + 1 :=
      hkd.trans (add_le_add le_rfl h1)
    cases hd : ringKrullDim (R ⧸ I) with
    | bot =>
      rw [hd] at h2
      simp at h2
    | coe a =>
      rw [hd] at h2
      have h2' : ((n + 1 : ℕ) : ℕ∞) ≤ a + 1 := WithBot.coe_le_coe.mp h2
      have ha : (n : ℕ∞) ≤ a := by
        cases a with
        | top => exact le_top
        | coe m =>
          norm_cast at h2' ⊢
          omega
      exact WithBot.coe_le_coe.mpr ha
  have hreg : IsRegularLocalRing (R ⧸ I) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R ⧸ I)
      ((Nat.cast_le.mpr hspan_le_n).trans hkd_ge)
  have hkd_le : ringKrullDim (R ⧸ I) ≤ (n : WithBot ℕ∞) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)]
    exact_mod_cast hspan_le_n
  have heq : ((maximalIdeal (R ⧸ I)).spanFinrank : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)]
    exact le_antisymm hkd_le hkd_ge
  exact ⟨hreg, by exact_mod_cast heq⟩

lemma maximalIdeal_not_le_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n : ℕ} (hdim : (maximalIdeal R).spanFinrank = n + 1) :
    ¬ (maximalIdeal R ≤ maximalIdeal R ^ 2) := by
  intro hle
  have hm_bot : maximalIdeal R = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
      (IsNoetherian.noetherian _)
      (by simpa [smul_eq_mul, pow_two] using hle)
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
  have h0 : (maximalIdeal R).spanFinrank = 0 := by simp [hm_bot]
  omega

/-- Every regular local ring is an integral domain. -/
theorem isDomain_of_isRegularLocalRing_aux (d : ℕ) :
    ∀ (R : Type*) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → IsDomain R := by
  induction d with
  | zero =>
    intro R _ _ h0
    have hm_bot : maximalIdeal R = ⊥ := by
      have h1 : Module.finrank (ResidueField R) (CotangentSpace R) = 0 := by
        have h2 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), h0] at h2
        exact_mod_cast h2
      have hsub : Subsingleton (CotangentSpace R) :=
        Module.finrank_zero_iff.mp h1
      have hfield : IsField R := subsingleton_cotangentSpace_iff.mp hsub
      exact (IsLocalRing.isField_iff_maximalIdeal_eq).mp hfield
    let _ : Field R := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm_bot).toField
    infer_instance
  | succ n ih =>
    intro R _ _ hdim
    have hm_ne_sq := maximalIdeal_not_le_sq hdim
    have hm_not_min (p : Ideal R) (hp : p ∈ minimalPrimes R) : ¬ (maximalIdeal R ≤ p) := by
      intro hle
      have hp_prime : p.IsPrime := hp.1.1
      have hp_eq : p = maximalIdeal R :=
        le_antisymm (IsLocalRing.le_maximalIdeal hp_prime.ne_top) hle
      have hkd0 : Ring.KrullDimLE 0 R := by
        rw [Ring.krullDimLE_zero_iff]
        intro q hq
        have hqp : q ≤ p := hp_eq ▸ IsLocalRing.le_maximalIdeal hq.ne_top
        have heq : q = p := le_antisymm hqp (hp.2 ⟨hq, bot_le⟩ hqp)
        rw [heq, hp_eq]
        exact maximalIdeal.isMaximal R
      have hle0 : ringKrullDim R ≤ 0 := Ring.krullDimLE_iff.mp hkd0
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hdim] at hle0
      have : (n + 1 : ℕ) ≤ 0 := by exact_mod_cast hle0
      omega
    have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hex : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
      by_contra! hall
      have hsub' : (maximalIdeal R : Set R) ⊆
          ⋃ I ∈ insert (maximalIdeal R ^ 2) (minimalPrimes R), (I : Set R) := by
        intro x hx
        by_cases hx2 : x ∈ maximalIdeal R ^ 2
        · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
        · obtain ⟨p, hp, hxp⟩ := hall x hx hx2
          exact Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hxp
      have havoid := Ideal.subset_union_prime_finite (I := maximalIdeal R)
        (hfin.insert (maximalIdeal R ^ 2))
        (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
        (fun I hI hne1 _ => by
          rcases Set.mem_insert_iff.mp hI with rfl | hmin
          · exact (hne1 rfl).elim
          · exact hmin.1.1)
      obtain ⟨I, hI, hle⟩ := havoid.mp hsub'
      rcases Set.mem_insert_iff.mp hI with rfl | hmin
      · exact hm_ne_sq hle
      · exact hm_not_min I hmin hle
    obtain ⟨x, hx, hx2, hx_min⟩ := hex
    let I := Ideal.span ({x} : Set R)
    have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hI_le))
    let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
    let _ : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    obtain ⟨hreg_q, hdim_q⟩ := isRegularLocalRing_quotient_span_singleton hdim hx hx2
    have hdom_q : IsDomain (R ⧸ I) := ih (R ⧸ I) hdim_q
    have hI_prime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hdom_q
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := I) bot_le
    have hp_prime : p.IsPrime := hp_min.1.1
    have hp_le_mul : p ≤ maximalIdeal R • p := by
      intro y hy
      have hyI : y ∈ I := hp_le hy
      rw [Ideal.mem_span_singleton] at hyI
      obtain ⟨r, rfl⟩ := hyI
      have hr : r ∈ p := (hp_prime.mem_or_mem hy).resolve_left (hx_min p hp_min)
      simpa [smul_eq_mul] using Submodule.smul_mem_smul hx hr
    have hp_bot : p = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
        (IsNoetherian.noetherian p)
        hp_le_mul
        (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
    have hbot_prime : (⊥ : Ideal R).IsPrime := hp_bot ▸ hp_prime
    let _ : NoZeroDivisors R := ⟨fun {a b} hab => by
      have hmem : a * b ∈ (⊥ : Ideal R) := by simpa using hab
      rcases hbot_prime.mem_or_mem hmem with ha | hb
      · exact Or.inl (by simpa using ha)
      · exact Or.inr (by simpa using hb)⟩
    exact NoZeroDivisors.to_isDomain R

theorem isDomain_of_isRegularLocalRing (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl

end RegularLocal
end OMA.P_mo_373923_c3
end

section

open IsLocalRing Ideal
namespace OMA.P_mo_373923_c3

variable {R : Type} [CommRing R]

lemma exists_parameter_avoiding [IsRegularLocalRing R] {n : ℕ}
    (hd : (maximalIdeal R).spanFinrank = n + 1) {s : Set (Ideal R)}
    (hs : s.Finite) (hp : ∀ p ∈ s, p.IsPrime ∧ p ≠ maximalIdeal R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ p ∈ s, x ∉ p := by
  by_contra! h
  have hcover : (maximalIdeal R : Set R) ⊆
      ⋃ p ∈ insert (maximalIdeal R ^ 2) s, (p : Set R) := by
    intro x hx
    by_cases hx₂ : x ∈ maximalIdeal R ^ 2
    · exact Set.mem_biUnion (Set.mem_insert _ _) hx₂
    · obtain ⟨p, hp', hx'⟩ := h x hx hx₂
      exact Set.mem_biUnion (Set.mem_insert_of_mem _ hp') hx'
  obtain ⟨p, hp', hle⟩ := (Ideal.subset_union_prime_finite (I := maximalIdeal R)
    (hs.insert _) (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
    (fun p hp' hne _ => (hp p ((Set.mem_insert_iff.mp hp').resolve_left hne)).1)).mp hcover
  rcases Set.mem_insert_iff.mp hp' with rfl | hp'
  · exact maximalIdeal_not_le_sq hd hle
  · obtain ⟨hp₁, hp₂⟩ := hp p hp'
    exact hp₂ (le_antisymm (le_maximalIdeal hp₁.ne_top) hle)

lemma height_map_gt_of_avoids [IsRegularLocalRing R] {I : Ideal R} {x : R} {h : ℕ}
    (hh : (h : ℕ∞) < I.height)
    (ha : ∀ p ∈ I.minimalPrimes, p.height = h + 1 → x ∉ p) :
    (h : ℕ∞) < (I.map (Ideal.Quotient.mk (Ideal.span {x}))).height := by
  let K : Ideal R := Ideal.span {x}
  let f := Ideal.Quotient.mk K
  change (h : ℕ∞) < (I.map f).height
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top h), Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun q hq => ?_
  by_contra! hl
  have hle := (ENat.lt_add_one_iff (ENat.natCast_ne_top h)).1 hl
  let p := q.comap f
  letI : p.IsPrime := hq.isPrime.comap f
  have hip : I ≤ p := Ideal.map_le_iff_le_comap.mp hq.le
  have hxp : x ∈ p := by
    change f x ∈ q
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))) ▸ q.zero_mem
  have hmap : p.map f = q := Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective q
  have hp_le : p.height ≤ h + 1 := by
    calc
      p.height ≤ (p.map f).height + 1 := Ideal.height_le_height_add_one_of_mem hxp
      _ = q.height + 1 := by rw [hmap]
      _ ≤ h + 1 := add_le_add_left hle _
  have hmin : p ∈ I.minimalPrimes :=
    Ideal.mem_minimalPrimes_of_height_le hip (hp_le.trans (by
      apply (ENat.add_one_le_iff (ENat.natCast_ne_top h)).2
      exact hh))
  have heq : p.height = h + 1 := le_antisymm hp_le
    ((ENat.add_one_le_iff (ENat.natCast_ne_top h)).2 (hh.trans_le (Ideal.height_mono hip)))
  exact ha p hmin heq hxp

lemma ideal_le_span_ofradical [IsRegularLocalRing R] {I : Ideal R} {h : ℕ}
    (hh : (h : ℕ∞) < I.height) (hd : (maximalIdeal R).spanFinrank = h + 1) :
    ∃ k : ℕ, maximalIdeal R ^ k ≤ I := by
  have hm : (maximalIdeal R).height = h + 1 := by
    have ha := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hd] at ha
    exact_mod_cast ha
  have hr : maximalIdeal R ≤ I.radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro p hp
    letI : p.IsPrime := hp.2
    have hle := le_maximalIdeal hp.2.ne_top
    by_contra! hc
    have hlt : p < maximalIdeal R := lt_of_le_not_ge hle hc
    have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h₂ := (ENat.add_one_le_iff (ENat.natCast_ne_top h)).2
      (hh.trans_le (Ideal.height_mono hp.1))
    rw [hm] at h₁
    have := (add_le_add_left h₂ 1).trans h₁
    norm_cast at this
    omega
  obtain ⟨k, hk⟩ := I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing
  exact ⟨k, (pow_le_pow_left' hr k).trans hk⟩

lemma height_comap_succ [IsRegularLocalRing R] {x : R} (hx : x ≠ 0)
    (Q : Ideal (R ⧸ Ideal.span {x})) [Q.IsPrime] :
    Q.height + 1 ≤ (Q.comap (Ideal.Quotient.mk (Ideal.span {x}))).height := by
  let K : Ideal R := Ideal.span {x}
  let f := Ideal.Quotient.mk K
  letI := isDomain_of_isRegularLocalRing R
  letI : Nontrivial (R ⧸ K) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun h => ‹Q.IsPrime›.ne_top (by
      letI : Subsingleton (R ⧸ K) := Ideal.Quotient.subsingleton_iff.mpr h
      exact Subsingleton.elim _ _))
  letI : IsLocalRing (R ⧸ K) :=
    IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
  obtain ⟨l, hl, hlen⟩ := Q.exists_ltSeries_length_eq_height
  have hmono : StrictMono (PrimeSpectrum.comap f) := by
    intro a b hab
    exact lt_of_le_of_ne (Ideal.comap_mono hab.le) (fun he =>
      hab.ne (PrimeSpectrum.ext ((Ideal.comap_injective_of_surjective f
        Ideal.Quotient.mk_surjective) (congrArg PrimeSpectrum.asIdeal he))))
  let L := l.map (PrimeSpectrum.comap f) hmono
  let b : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  have hb : b < L.head := by
    refine lt_of_le_of_ne bot_le ?_
    intro he
    have hx' : x ∈ L.head.asIdeal := by
      change f x ∈ l.head.asIdeal
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))) ▸
        l.head.asIdeal.zero_mem
    rw [← he] at hx'
    exact hx (by simpa [b] using hx')
  have hh := Order.length_le_height_last (p := L.cons b hb)
  simpa [L, hl, hlen, ← PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.comap] using hh

lemma lift_prime [IsRegularLocalRing R] {x : R} (hx : x ≠ 0)
    (J : Ideal R) (Q : Ideal (R ⧸ Ideal.span {x})) [Q.IsPrime]
    (hmap : J.map (Ideal.Quotient.mk (Ideal.span {x})) = Q)
    (hgen : (J.spanFinrank : ℕ∞) ≤ Q.height) : J.IsPrime := by
  let K : Ideal R := Ideal.span {x}
  let f := Ideal.Quotient.mk K
  let P := Q.comap f
  letI : P.IsPrime := ‹Q.IsPrime›.comap f
  have hJP : J ≤ P := Ideal.map_le_iff_le_comap.mp hmap.le
  obtain ⟨p, hp, hpP⟩ := J.exists_minimalPrimes_le hJP
  letI : p.IsPrime := hp.isPrime
  have hpht : p.height ≤ J.spanFinrank :=
    by simpa [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr J.fg_of_isNoetherianRing]
      using J.height_le_spanRank_toENat_of_mem_minimalPrimes p hp
  have hP : P = J ⊔ K := by
    rw [show P = (J.map f).comap f from congrArg (Ideal.comap f) hmap.symm,
      Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective J, ← RingHom.ker_eq_comap_bot]
    exact congrArg (J ⊔ ·) (Ideal.mk_ker (I := K))
  have hxp : x ∉ p := by
    intro hx'
    have hPp : P ≤ p := by
      rw [hP]
      exact sup_le hp.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx'))
    letI : Q.FiniteHeight := by
      letI : Nontrivial (R ⧸ K) := ⟨⟨0, 1, fun hz =>
        ‹Q.IsPrime›.ne_top (Q.eq_top_iff_one.mpr (hz ▸ Q.zero_mem))⟩⟩
      letI : IsLocalRing (R ⧸ K) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
      infer_instance
    have hlt := (ENat.add_one_le_iff (Q.height_ne_top ‹Q.IsPrime›.ne_top)).1
      (height_comap_succ hx Q)
    have hle : P.height ≤ Q.height := (hPp.antisymm hpP).symm ▸ hpht.trans hgen
    exact (not_lt_of_ge hle) hlt
  have hpJ : p ≤ J := by
    let g := Ideal.Quotient.mk J
    letI : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
      (fun e => ‹P.IsPrime›.ne_top (top_unique (e ▸ hJP)))
    letI : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' g Ideal.Quotient.mk_surjective
    letI : IsLocalHom g := Ideal.Quotient.mk_surjective.isLocalHom
    have hlt : p.map g ≤ maximalIdeal (R ⧸ J) • p.map g := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective g
        Ideal.Quotient.mk_surjective).mp ha
      have hbP := hpP hb
      rw [hP, Submodule.mem_sup] at hbP
      obtain ⟨j, hj, k, hk, rfl⟩ := hbP
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hk
      have hxc : x * c ∈ p := by
        simpa using p.sub_mem hb (hp.le hj)
      have hc : c ∈ p := (‹p.IsPrime›.mem_or_mem hxc).resolve_left hxp
      have hKP : K ≤ P := hP.symm ▸ le_sup_right
      have hxN : x ∈ maximalIdeal R :=
        (le_maximalIdeal ‹P.IsPrime›.ne_top : P ≤ maximalIdeal R)
          (hKP (Ideal.subset_span (Set.mem_singleton x)))
      have hxg : g x ∈ maximalIdeal (R ⧸ J) := by
        exact map_nonunit g x hxN
      have hj0 : g j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
      simpa [map_add, map_mul, hj0, smul_eq_mul] using
        Submodule.smul_mem_smul hxg (Ideal.mem_map_of_mem g hc)
    have hpbot : p.map g = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal (R ⧸ J)) (p.map g)
        (IsNoetherian.noetherian _) hlt
        (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal (R ⧸ J)) bot_ne_top).ge
    intro b hb
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have := Ideal.mem_map_of_mem g hb
    rwa [hpbot, Ideal.mem_bot] at this
  exact (hpJ.antisymm hp.le) ▸ ‹p.IsPrime›

end OMA.P_mo_373923_c3
end

section

open IsLocalRing Ideal
open scoped BigOperators
namespace OMA.P_mo_373923_c3

def monomial {B : Type} [CommRing B] {h : ℕ} (x : B) (a : Fin h → B)
    (j : ℕ) (v : Fin h → ℕ) : B :=
  x ^ j * ∏ i, a i ^ v i

def weight (h r j : ℕ) (v : Fin h → ℕ) : ℕ :=
  j * r ^ h + ∑ i : Fin h, (r ^ h + r ^ (i : ℕ)) * v i

def digitValue {h : ℕ} (r : ℕ) (v : Fin h → ℕ) : ℕ :=
  ∑ i : Fin h, r ^ (i : ℕ) * v i

lemma digitValue_bound {h r : ℕ} (hr : 0 < r) (v : Fin h → ℕ)
    (hv : ∀ i, v i < r) : digitValue r v < r ^ h := by
  induction h with
  | zero => simp [digitValue]
  | succ n ih =>
    have ht := ih (fun i => v i.succ) (fun i => hv i.succ)
    have hs : digitValue r v = v 0 + r * digitValue r (fun i => v i.succ) := by
      simp [digitValue, Fin.sum_univ_succ, pow_succ', Finset.mul_sum, ← mul_assoc]
    rw [hs, pow_succ']
    have h0 := hv 0
    have hmul := Nat.mul_le_mul_left r (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hmul
    omega

lemma digitValue_injective {h r : ℕ} (hr : 0 < r) (v w : Fin h → ℕ)
    (hv : ∀ i, v i < r) (hw : ∀ i, w i < r)
    (he : digitValue r v = digitValue r w) : v = w := by
  induction h with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have hs (z : Fin (n + 1) → ℕ) :
        digitValue r z = z 0 + r * digitValue r (fun i => z i.succ) := by
      simp [digitValue, Fin.sum_univ_succ, pow_succ', Finset.mul_sum, ← mul_assoc]
    rw [hs v, hs w] at he
    have h0 : v 0 = w 0 := by
      have hm := congrArg (fun a : ℕ => a % r) he
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (hv 0), Nat.mod_eq_of_lt (hw 0)] using hm
    have ht := ih (fun i => v i.succ) (fun i => w i.succ) (fun i => hv i.succ)
      (fun i => hw i.succ) (by
        rw [h0, Nat.add_left_cancel_iff, Nat.mul_left_cancel_iff hr] at he
        exact he)
    funext i
    exact Fin.cases h0 (fun k => congrFun ht k) i

lemma weight_normal_injective {h r : ℕ} (hr : 0 < r) {j k : ℕ} {v w : Fin h → ℕ}
    (hv : ∀ i, v i < r) (hw : ∀ i, w i < r)
    (he : weight h r j v = weight h r k w) : j = k ∧ v = w := by
  have hform (j : ℕ) (v : Fin h → ℕ) :
      weight h r j v = (j + ∑ i, v i) * r ^ h + digitValue r v := by
    simp only [weight, digitValue, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hform, hform] at he
  have hvw : v = w := by
    apply digitValue_injective hr v w hv hw
    have hm := congrArg (fun n : ℕ => n % (r ^ h)) he
    simpa [Nat.add_mod, Nat.mod_eq_of_lt (digitValue_bound hr v hv),
      Nat.mod_eq_of_lt (digitValue_bound hr w hw)] using hm
  subst w
  have hp : 0 < r ^ h := pow_pos hr _
  exact ⟨by rwa [Nat.add_right_cancel_iff, Nat.mul_right_cancel_iff hp,
    Nat.add_right_cancel_iff] at he, rfl⟩


def delta {h : ℕ} (i : Fin h) (n : ℕ) : Fin h → ℕ :=
  fun k => if k = i then n else 0

lemma weight_add {h r j k : ℕ} (v w : Fin h → ℕ) :
    weight h r (j + k) (v + w) = weight h r j v + weight h r k w := by
  simp only [weight, Pi.add_apply, Nat.mul_add, Nat.add_mul, Finset.sum_add_distrib]
  ac_rfl

lemma monomial_add {B : Type} [CommRing B] {h j k : ℕ} (x : B) (a : Fin h → B)
    (v w : Fin h → ℕ) :
    monomial x a (j + k) (v + w) = monomial x a j v * monomial x a k w := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ac_rfl

lemma weight_delta {h r j k : ℕ} (i : Fin h) :
    weight h r j (delta i k) = j * r ^ h + (r ^ h + r ^ (i : ℕ)) * k := by
  dsimp [weight]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [delta]
  · intro y _ hy
    simp [delta, hy]
  · simp

lemma monomial_delta {B : Type} [CommRing B] {h j k : ℕ} (x : B) (a : Fin h → B)
    (i : Fin h) : monomial x a j (delta i k) = x ^ j * a i ^ k := by
  dsimp [monomial]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [delta]
  · intro y _ hy
    simp [delta, hy]
  · simp

lemma sum_delta {h k : ℕ} (i : Fin h) : (∑ j, delta i k j) = k := by
  rw [Finset.sum_eq_single i]
  · simp [delta]
  · intro y _ hy
    simp [delta, hy]
  · simp

lemma weight_zero {h r j : ℕ} : weight h r j (0 : Fin h → ℕ) = j * r ^ h := by
  simp [weight]

lemma monomial_zero {B : Type} [CommRing B] {h j : ℕ} (x : B) (a : Fin h → B) :
    monomial x a j (0 : Fin h → ℕ) = x ^ j := by
  simp [monomial]

def binomial {B : Type} [CommRing B] {h : ℕ} (r : ℕ)
    (x : B) (a : Fin h → B) (i : Fin h) : B :=
  a i ^ r -
    if hi : (i : ℕ) + 1 < h then x ^ (r - 1) * a ⟨(i : ℕ) + 1, hi⟩
    else x ^ (r + 1)

lemma normalize_monomial {B : Type} [CommRing B] {h r : ℕ} (hr : 2 ≤ r)
    (x : B) (a : Fin h → B) (hz : ∀ i, binomial r x a i = 0)
    (j : ℕ) (v : Fin h → ℕ) :
    ∃ k w, (∀ i, w i < r) ∧
      weight h r k w = weight h r j v ∧ monomial x a k w = monomial x a j v := by
  have hnorm (m : ℕ) : ∀ (j : ℕ) (v : Fin h → ℕ), (∑ i, v i) = m →
      ∃ k w, (∀ i, w i < r) ∧
        weight h r k w = weight h r j v ∧ monomial x a k w = monomial x a j v := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j v hv
      by_cases hall : ∀ i, v i < r
      · exact ⟨j, v, hall, rfl, rfl⟩
      push_neg at hall
      obtain ⟨i, hi⟩ := hall
      let u : Fin h → ℕ := v - delta i r
      have hvu : v = u + delta i r := by
        funext k
        by_cases hk : k = i
        · subst k
          simp [u, delta, Nat.sub_add_cancel hi]
        · simp [u, delta, hk]
      have hs : (∑ k, u k) + r = m := by
        have he := congrArg (fun z : Fin h → ℕ => ∑ k, z k) hvu
        simpa [Finset.sum_add_distrib, sum_delta, hv] using he.symm
      have hw : weight h r j v = weight h r j u + (r ^ h + r ^ (i : ℕ)) * r := by
        conv_lhs => rw [hvu, ← Nat.add_zero j, weight_add, weight_delta]
        simp
      have hm : monomial x a j v = monomial x a j u * a i ^ r := by
        conv_lhs => rw [hvu, ← Nat.add_zero j, monomial_add, monomial_delta]
        simp
      unfold binomial at hz
      have he := sub_eq_zero.mp (hz i)
      split at he
      next ht =>
        let s : Fin h := ⟨(i : ℕ) + 1, ht⟩
        let w := u + delta s 1
        have hsw : (∑ k, w k) = (∑ k, u k) + 1 := by
          simp [w, Finset.sum_add_distrib, sum_delta]
        obtain ⟨k, z, hz, hwz, hmz⟩ :=
          ih _ (by rw [hsw]; omega) (j + (r - 1)) w rfl
        refine ⟨k, z, hz, hwz.trans ?_, hmz.trans ?_⟩
        · dsimp only [w]
          rw [weight_add, weight_delta, hw]
          have hr' : r - 1 + 1 = r := by omega
          change _ + ((r - 1) * r ^ h + (r ^ h + r ^ ((i : ℕ) + 1)) * 1) = _
          have hh : (r - 1) * r ^ h + r ^ h = r * r ^ h := by
            calc
              _ = (r - 1 + 1) * r ^ h := by rw [Nat.add_mul, one_mul]
              _ = _ := by rw [hr']
          rw [mul_one, ← add_assoc ((r - 1) * r ^ h), hh, pow_succ]
          ring
        · dsimp only [w]
          rw [monomial_add, monomial_delta, hm, he, pow_one]
      next ht =>
        have hi' : (i : ℕ) + 1 = h := by omega
        obtain ⟨k, z, hz, hwz, hmz⟩ :=
          ih _ (by omega) (j + (r + 1)) u rfl
        refine ⟨k, z, hz, hwz.trans ?_, hmz.trans ?_⟩
        · rw [← add_zero u, weight_add, weight_zero, hw]
          have hh : r ^ (i : ℕ) * r = r ^ h := by rw [← pow_succ, hi']
          rw [Nat.add_mul, Nat.add_mul _ _ r, hh]
          ring
        · rw [← add_zero u, monomial_add, monomial_zero, hm, he]
  exact hnorm _ j v rfl

end OMA.P_mo_373923_c3
end

section

open IsLocalRing Ideal
open PowerSeries
namespace OMA.P_mo_373923_c3

variable {R : Type} [CommRing R]

lemma spanFinrank_range_bound {ι : Type} [Fintype ι] (a : ι → R) :
    (Ideal.span (Set.range a)).spanFinrank ≤ Fintype.card ι := by
  classical
  let s := Finset.univ.image a
  have hs : (s : Set R) = Set.range a := by simp [s]
  rw [← hs]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans
    (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le)

lemma spanFinrank_two_ranges {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → R) (b : κ → R) :
    (Ideal.span (Set.range a ∪ Set.range b)).spanFinrank ≤ Fintype.card ι + Fintype.card κ := by
  simpa [Set.Sum.elim_range] using spanFinrank_range_bound (Sum.elim a b)

lemma dim_le_add_spanFinrank [IsLocalRing R] [IsNoetherianRing R] (J : Ideal R) (hJ : J ≠ ⊤) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ J) + J.spanFinrank := by
  apply ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact le_maximalIdeal hJ

lemma dim_lower_of_dim_add (D : WithBot ℕ∞) {n k : ℕ}
    (h : (↑(n + k : ℕ) : WithBot ℕ∞) ≤ D + (k : WithBot ℕ∞)) :
    (n : WithBot ℕ∞) ≤ D := by
  cases D with
  | bot => simp at h
  | coe a =>
    cases a with
    | top => simp
    | coe m =>
      norm_cast at h ⊢
      omega

lemma series_ker_constant : RingHom.ker (constantCoeff (R := R)) = span {X} := by
  ext u
  simp [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

lemma series_maximal [IsLocalRing R] :
    maximalIdeal R⟦X⟧ = (maximalIdeal R).map PowerSeries.C ⊔ Ideal.span {X} := by
  have hcc : IsLocalHom (constantCoeff (R := R)) :=
    IsLocalHom.of_surjective _ PowerSeries.constantCoeff_surj
  have hcomp : (constantCoeff (R := R)).comp PowerSeries.C = RingHom.id R := by ext; simp
  have hm : ((maximalIdeal R).map PowerSeries.C).map constantCoeff = maximalIdeal R := by
    rw [Ideal.map_map, hcomp, Ideal.map_id]
  calc
    _ = (maximalIdeal R).comap constantCoeff :=
      (IsLocalRing.maximalIdeal_comap (constantCoeff (R := R))).symm
    _ = _ := by
      conv_lhs => rw [← hm]
      rw [Ideal.comap_map_of_surjective _ PowerSeries.constantCoeff_surj,
        ← RingHom.ker_eq_comap_bot, series_ker_constant]

lemma series_dim [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim R⟦X⟧ = ringKrullDim R + 1 := by
  have he := (constantCoeff (R := R)).quotientKerEquivOfSurjective
    PowerSeries.constantCoeff_surj
  have hdim := ringKrullDim_eq_of_ringEquiv he
  rw [series_ker_constant] at hdim
  have hx : (X : R⟦X⟧) ∈ maximalIdeal R⟦X⟧ :=
    by
    rw [series_maximal (R := R)]
    exact (le_sup_right : Ideal.span {X} ≤ _) (Ideal.subset_span (Set.mem_singleton _))
  have hreg : IsSMulRegular R⟦X⟧ (X : R⟦X⟧) := PowerSeries.X_mul_injective
  rw [← hdim]
  exact (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hreg hx).symm

lemma image_span_range {S ι : Type} [CommRing S] (f : R →+* S) (a : ι → R) :
    (Ideal.span (Set.range a)).map f = Ideal.span (Set.range (f ∘ a)) := by
  rw [Ideal.map_span, Set.range_comp]

lemma series_model [IsRegularLocalRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → R) (b : κ → R)
    (hm : maximalIdeal R = Ideal.span (Set.range a ∪ Set.range b))
    (hd : (maximalIdeal R).spanFinrank = Fintype.card ι + Fintype.card κ)
    (e : ι → ℕ) (he : ∀ i, 0 < e i) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (f : R →+* B) (t : B),
      t ≠ 0 ∧ (∀ i, f (a i) = t ^ e i) ∧
      (Ideal.span {t}).comap f = Ideal.span (Set.range a) := by
  classical
  let S := R⟦X⟧
  let c : ι → S := fun i => PowerSeries.C (a i) - X ^ e i
  let J : Ideal S := Ideal.span (Set.range c)
  have hx : (X : S) ∈ maximalIdeal S :=
    by
    rw [series_maximal (R := R)]
    exact (le_sup_right : Ideal.span {X} ≤ _) (Ideal.subset_span (Set.mem_singleton _))
  have hJ : J ≤ maximalIdeal S := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have ha : a i ∈ maximalIdeal R := by
      rw [hm]
      exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    have hc : PowerSeries.C (a i) ∈ maximalIdeal S :=
      by
      rw [series_maximal (R := R)]
      exact (le_sup_left : (maximalIdeal R).map PowerSeries.C ≤ _)
        (Ideal.mem_map_of_mem PowerSeries.C ha)
    exact sub_mem hc ((maximalIdeal S).pow_mem_of_mem hx _ (he i))
  let B := S ⧸ J
  let g : S →+* B := Ideal.Quotient.mk J
  letI : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr
    (fun h => (maximalIdeal.isMaximal S).ne_top (top_unique (h ▸ hJ)))
  letI : IsLocalRing B := IsLocalRing.of_surjective' g Ideal.Quotient.mk_surjective
  let f : R →+* B := g.comp PowerSeries.C
  let t : B := g X
  have hfa (i : ι) : f (a i) = t ^ e i := by
    have hi := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_range_self (f := c) (x := i))
    change g (PowerSeries.C (a i) - X ^ e i) = 0 at hi
    simpa [f, t, sub_eq_zero] using hi
  have ht : t ∈ maximalIdeal B := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective g Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem g hx
  have hdim : ringKrullDim S =
      ((Fintype.card ι + Fintype.card κ + 1 : ℕ) : WithBot ℕ∞) := by
    rw [series_dim, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hd]
    norm_cast
  have hlo : ((Fintype.card κ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B := by
    apply dim_lower_of_dim_add (k := Fintype.card ι)
    have hle := dim_le_add_spanFinrank J (fun h => (maximalIdeal.isMaximal S).ne_top
      (top_unique (h ▸ hJ)))
    have hb : J.spanFinrank ≤ Fintype.card ι := spanFinrank_range_bound c
    calc
      _ = ringKrullDim S := by rw [hdim]; norm_cast; omega
      _ ≤ _ := hle.trans (by gcongr)
  have hmax : maximalIdeal B = Ideal.span ({t} ∪ Set.range (f ∘ b)) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective g Ideal.Quotient.mk_surjective,
      series_maximal, Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      hm, Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp, Ideal.span_union]
    change Ideal.span (Set.range (f ∘ a)) ⊔ Ideal.span (Set.range (f ∘ b)) ⊔
      Ideal.span {t} = _
    rw [Ideal.span_union]
    refine le_antisymm (sup_le (sup_le ?_ le_sup_right) le_sup_left) ?_
    · apply le_sup_left.trans' _
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change f (a i) ∈ _
      rw [hfa]
      exact (Ideal.span {t}).pow_mem_of_mem
        (Ideal.subset_span (Set.mem_singleton _)) _ (he i)
    · exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
  have hgen : (maximalIdeal B).spanFinrank ≤ Fintype.card κ + 1 := by
    rw [hmax, Set.union_comm, ← Set.range_const (ι := Unit) (c := t)]
    simpa using spanFinrank_two_ranges (f ∘ b) (fun _ : Unit => t)
  letI : IsRegularLocalRing B := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le B
    (le_trans (by exact_mod_cast hgen) hlo)
  letI : IsDomain B := isDomain_of_isRegularLocalRing B
  have htne : t ≠ 0 := by
    intro hz
    have hspan : (maximalIdeal B).spanFinrank ≤ Fintype.card κ := by
      rw [hmax, Ideal.span_union, hz, Ideal.span_singleton_zero, bot_sup_eq]
      exact spanFinrank_range_bound (f ∘ b)
    have hdimB : ringKrullDim B ≤ (Fintype.card κ : WithBot ℕ∞) :=
      (ringKrullDim_le_spanFinrank_maximalIdeal B).trans (by exact_mod_cast hspan)
    have han := hlo.trans hdimB
    norm_cast at han
    omega
  refine ⟨B, inferInstance, inferInstance, f, t, htne, hfa, ?_⟩
  apply le_antisymm
  · intro y hy
    have hk : J ≤ (Ideal.span (Set.range a)).comap constantCoeff := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change constantCoeff (PowerSeries.C (a i) - X ^ e i) ∈ Ideal.span (Set.range a)
      simpa [Nat.ne_of_gt (he i)] using Ideal.mem_span_range_self (f := a) (x := i)
    let l := Ideal.Quotient.lift J ((Ideal.Quotient.mk (Ideal.span (Set.range a))).comp
      constantCoeff) (fun u hu => Ideal.Quotient.eq_zero_iff_mem.mpr (hk hu))
    have hlt : l t = 0 := by
      change Ideal.Quotient.mk (Ideal.span (Set.range a)) (constantCoeff X) = 0
      simp
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hy
    have hl : l (f y) = Ideal.Quotient.mk (Ideal.span (Set.range a)) y := by
      change Ideal.Quotient.mk (Ideal.span (Set.range a)) (constantCoeff (PowerSeries.C y)) = _
      rw [constantCoeff_C]
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hl, hz, map_mul, hlt, zero_mul]
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change f (a i) ∈ Ideal.span {t}
    rw [hfa]
    exact (Ideal.span {t}).pow_mem_of_mem (Ideal.subset_span (Set.mem_singleton _))
      _ (he i)

end OMA.P_mo_373923_c3
end

section

open IsLocalRing Ideal
open scoped BigOperators
namespace OMA.P_mo_373923_c3

def weightIdeal {B : Type} [CommRing B] {h : ℕ} (r : ℕ)
    (x : B) (a : Fin h → B) (n : ℕ) : Ideal B :=
  Ideal.span {y | ∃ j v, n ≤ weight h r j v ∧ y = monomial x a j v}

lemma monomial_mem_weightIdeal {B : Type} [CommRing B] {h r n j : ℕ} {v : Fin h → ℕ}
    (x : B) (a : Fin h → B) (hw : n ≤ weight h r j v) :
    monomial x a j v ∈ weightIdeal r x a n :=
  Ideal.subset_span ⟨j, v, hw, rfl⟩

lemma map_monomial_to_pow {B C : Type} [CommRing B] [CommRing C] {h r : ℕ}
    (x : B) (a : Fin h → B) (f : B →+* C) (t : C)
    (hx : f x = t ^ (r ^ h)) (ha : ∀ i, f (a i) = t ^ (r ^ h + r ^ (i : ℕ)))
    (j : ℕ) (v : Fin h → ℕ) :
    f (monomial x a j v) = t ^ weight h r j v := by
  classical
  simp only [monomial, map_mul, map_pow, map_prod, hx, ha, ← pow_mul]
  rw [weight, pow_add, Finset.prod_pow_eq_pow_sum, Nat.mul_comm (r ^ h) j]

lemma weightIdeal_le_comap_pow {B C : Type} [CommRing B] [CommRing C] {h r : ℕ}
    (x : B) (a : Fin h → B) (f : B →+* C) (t : C)
    (hx : f x = t ^ (r ^ h)) (ha : ∀ i, f (a i) = t ^ (r ^ h + r ^ (i : ℕ)))
    (n : ℕ) :
    weightIdeal r x a n ≤ (Ideal.span {t ^ n}).comap f := by
  rw [weightIdeal, Ideal.span_le]
  rintro _ ⟨j, v, hw, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, map_monomial_to_pow x a f t hx ha,
    Ideal.mem_span_singleton]
  exact pow_dvd_pow t hw

lemma smul_monomial_mem_succ_weightIdeal {B : Type} [CommRing B] {h r n j : ℕ}
    (hr : 0 < r) (x : B) (a : Fin h → B) (v : Fin h → ℕ)
    (hw : n ≤ weight h r j v) {b : B} (hb : b ∈ Ideal.span ({x} ∪ Set.range a)) :
    b * monomial x a j v ∈ weightIdeal r x a (n + 1) := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    rcases hb with hx | ⟨i, rfl⟩
    · change b = x at hx
      subst b
      have hp : 0 < r ^ h := pow_pos hr _
      have hle : n + 1 ≤ weight h r (1 + j) ((0 : Fin h → ℕ) + v) := by
        rw [weight_add, weight_zero, one_mul]
        omega
      have := monomial_mem_weightIdeal x a hle
      rwa [monomial_add, monomial_zero, pow_one] at this
    · have hp : 0 < r ^ h := pow_pos hr _
      have hle : n + 1 ≤ weight h r (0 + j) (delta i 1 + v) := by
        rw [weight_add, weight_delta, zero_mul, zero_add, mul_one]
        omega
      have := monomial_mem_weightIdeal x a hle
      rwa [monomial_add, monomial_delta, pow_zero, one_mul, pow_one] at this
  | zero => simp
  | add u w _ _ hu hw => rw [add_mul]; exact add_mem hu hw
  | smul c u _ hu => simpa [smul_eq_mul, mul_assoc] using
      (weightIdeal r x a (n + 1)).mul_mem_left c hu

lemma weightIdeal_le_maximal_pow {B : Type} [CommRing B] [IsLocalRing B] {h r : ℕ}
    (hr : 0 < r) (x : B) (a : Fin h → B) (hx : x ∈ maximalIdeal B)
    (ha : ∀ i, a i ∈ maximalIdeal B) (k : ℕ) :
    weightIdeal r x a (k * (2 * r ^ h)) ≤ maximalIdeal B ^ k := by
  rw [weightIdeal, Ideal.span_le]
  rintro _ ⟨j, v, hv, rfl⟩
  have hp : 0 < 2 * r ^ h := by positivity
  have hle : weight h r j v ≤ (j + ∑ i, v i) * (2 * r ^ h) := by
    unfold weight
    rw [Nat.add_mul, Finset.sum_mul]
    apply Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
    apply Finset.sum_le_sum
    intro i _
    have hi : r ^ (i : ℕ) ≤ r ^ h := Nat.pow_le_pow_right hr i.isLt.le
    calc
      (r ^ h + r ^ (i : ℕ)) * v i ≤ (2 * r ^ h) * v i :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := Nat.mul_comm _ _
  have hk : k ≤ j + ∑ i, v i := Nat.le_of_mul_le_mul_right (hv.trans hle) hp
  refine Ideal.pow_le_pow_right hk ?_
  rw [monomial, pow_add]
  apply Ideal.mul_mem_mul (Ideal.pow_mem_pow hx j)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (ha i) (v i))

lemma injective_of_weight_model {B C : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [CommRing C] [IsDomain C] {h r : ℕ} (hr : 2 ≤ r)
    (x : B) (a : Fin h → B) (hxM : x ∈ maximalIdeal B)
    (haM : ∀ i, a i ∈ maximalIdeal B)
    (hz : ∀ i, binomial r x a i = 0)
    (f : B →+* C) (t : C) (ht : t ≠ 0)
    (hx : f x = t ^ (r ^ h)) (ha : ∀ i, f (a i) = t ^ (r ^ h + r ^ (i : ℕ)))
    (hc : (Ideal.span {t}).comap f = Ideal.span ({x} ∪ Set.range a)) :
    Function.Injective f := by
  classical
  have hr' : 0 < r := by omega
  have hsame {j k : ℕ} {v w : Fin h → ℕ}
      (he : weight h r j v = weight h r k w) : monomial x a j v = monomial x a k w := by
    obtain ⟨j', v', hv, hwv, hm⟩ := normalize_monomial hr x a hz j v
    obtain ⟨k', w', hw, hww, hn⟩ := normalize_monomial hr x a hz k w
    obtain ⟨hjk, hvw⟩ := weight_normal_injective hr' hv hw (hwv.trans (he.trans hww.symm))
    rw [← hm, ← hn, hjk, hvw]
  apply (injective_iff_map_eq_zero f).mpr
  intro y hy
  have hf (n : ℕ) : y ∈ weightIdeal r x a n := by
    induction n with
    | zero =>
      have hon : (1 : B) ∈ weightIdeal r x a 0 := by
        simpa [monomial_zero] using
          monomial_mem_weightIdeal x a (j := 0) (v := 0) (Nat.zero_le _)
      rw [(Ideal.eq_top_iff_one _).mpr hon]
      simp
    | succ n ih =>
      by_cases hhit : ∃ j v, weight h r j v = n
      · obtain ⟨j, v, hn⟩ := hhit
        let u := monomial x a j v
        have hle : weightIdeal r x a n ≤ Ideal.span {u} ⊔ weightIdeal r x a (n + 1) := by
          rw [weightIdeal, Ideal.span_le]
          rintro _ ⟨k, w, hw, rfl⟩
          rcases eq_or_lt_of_le hw with e | e
          · exact (le_sup_left : Ideal.span {u} ≤ _) (Ideal.subset_span
              (Set.mem_singleton_iff.mpr (hsame (e.symm.trans hn.symm))))
          · exact (le_sup_right : weightIdeal r x a (n + 1) ≤ _) (monomial_mem_weightIdeal x a (Nat.succ_le_of_lt e))
        obtain ⟨b, hb, z, hz', rfl⟩ := Submodule.mem_sup.mp (hle ih)
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
        have hfu : f u = t ^ n := by
          dsimp only [u]
          rw [map_monomial_to_pow x a f t hx ha, hn]
        have hfz := (weightIdeal_le_comap_pow x a f t hx ha (n + 1)) hz'
        have hfx : f (u * c) ∈ Ideal.span {t ^ (n + 1)} := by
          change f z ∈ Ideal.span {t ^ (n + 1)} at hfz
          have he : f (u * c) = -f z := by
            exact eq_neg_of_add_eq_zero_left (by simpa only [map_add] using hy)
          exact he.symm ▸ neg_mem hfz
        obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hfx
        have hfd : f c ∈ Ideal.span {t} := by
          rw [map_mul, hfu, pow_succ, mul_assoc] at hd
          exact Ideal.mem_span_singleton.mpr ⟨d, mul_left_cancel₀ (pow_ne_zero _ ht) hd⟩
        have hc' : c ∈ Ideal.span ({x} ∪ Set.range a) := hc ▸ hfd
        exact add_mem (by
          rw [mul_comm]
          exact smul_monomial_mem_succ_weightIdeal hr' x a v hn.ge hc') hz'
      · refine (show weightIdeal r x a n ≤ weightIdeal r x a (n + 1) from ?_) ih
        rw [weightIdeal, Ideal.span_le]
        rintro _ ⟨j, v, hw, rfl⟩
        exact monomial_mem_weightIdeal x a (Nat.succ_le_of_lt
          (lt_of_le_of_ne hw (fun e => hhit ⟨j, v, e.symm⟩)))
  have hy' : y ∈ (⨅ k : ℕ, maximalIdeal B ^ k : Ideal B) := by
    rw [Ideal.mem_iInf]
    intro k
    exact weightIdeal_le_maximal_pow hr' x a hxM haM k (hf (k * (2 * r ^ h)))
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal B) (maximalIdeal.isMaximal B).ne_top,
    Ideal.mem_bot] at hy'

end OMA.P_mo_373923_c3
end

section

open IsLocalRing Ideal
namespace OMA.P_mo_373923_c3

variable {R : Type} [CommRing R]

lemma range_option_elim {ι : Type} (x : R) (a : ι → R) :
    Set.range (fun i => Option.elim i x a) = {x} ∪ Set.range a := by
  ext y
  constructor
  · rintro ⟨(_ | i), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩

lemma parameter_subspan_prime [IsRegularLocalRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → R) (b : κ → R)
    (hm : maximalIdeal R = Ideal.span (Set.range a ∪ Set.range b))
    (hd : (maximalIdeal R).spanFinrank = Fintype.card ι + Fintype.card κ) :
    (Ideal.span (Set.range a)).IsPrime := by
  let K := Ideal.span (Set.range a)
  have hk : K ≤ maximalIdeal R := by
    rw [hm, Ideal.span_union]
    exact le_sup_left
  have hK : K ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hk))
  letI : Nontrivial (R ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr hK
  let f := Ideal.Quotient.mk K
  letI : IsLocalRing (R ⧸ K) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
  have hdim : (Fintype.card κ : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ K) := by
    apply dim_lower_of_dim_add (k := Fintype.card ι)
    rw [Nat.add_comm, ← hd, IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact (dim_le_add_spanFinrank K hK).trans (by
      have hb : K.spanFinrank ≤ Fintype.card ι := spanFinrank_range_bound a
      gcongr)
  have hmax : maximalIdeal (R ⧸ K) = Ideal.span (Set.range (f ∘ b)) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective,
      hm, Ideal.span_union, Ideal.map_sup, image_span_range f b]
    have hh : K.map f = ⊥ := Ideal.map_quotient_self K
    exact (congrArg (· ⊔ _) hh).trans (bot_sup_eq _ )
  letI : IsRegularLocalRing (R ⧸ K) := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (by
    have hb := spanFinrank_range_bound (f ∘ b)
    rw [hmax]
    exact (by exact_mod_cast hb : ((Ideal.span (Set.range (f ∘ b))).spanFinrank : WithBot ℕ∞)
      ≤ (Fintype.card κ : WithBot ℕ∞)).trans hdim)
  exact (Ideal.Quotient.isDomain_iff_prime K).mp (isDomain_of_isRegularLocalRing _)

lemma binomial_mem_pow {h r : ℕ} (hr : 2 ≤ r) (x : R) (a : Fin h → R)
    (I : Ideal R) (hx : x ∈ I) (ha : ∀ i, a i ∈ I) (i : Fin h) :
    binomial r x a i ∈ I ^ r := by
  dsimp [binomial]
  apply sub_mem (Ideal.pow_mem_pow (ha i) r)
  split
  · have hh : r - 1 + 1 = r := by omega
    exact hh ▸ (pow_add I (r - 1) 1).symm ▸
      Ideal.mul_mem_mul (Ideal.pow_mem_pow hx (r - 1)) (by simpa using ha _)
  · exact Ideal.pow_le_pow_right (Nat.le_succ r) (Ideal.pow_mem_pow hx (r + 1))

lemma binomial_span_prime [IsRegularLocalRing R] {κ : Type} [Fintype κ]
    {h r : ℕ} (hr : 2 ≤ r) (x : R) (a : Fin h → R) (b : κ → R)
    (hm : maximalIdeal R = Ideal.span (({x} ∪ Set.range a) ∪ Set.range b))
    (hd : (maximalIdeal R).spanFinrank = h + 1 + Fintype.card κ) :
    (Ideal.span (Set.range (binomial r x a))).IsPrime := by
  let z : Option (Fin h) → R := fun i => i.elim x a
  let e : Option (Fin h) → ℕ := fun i => i.elim (r ^ h) (fun k => r ^ h + r ^ (k : ℕ))
  have hp : 0 < r ^ h := by positivity
  obtain ⟨C, _, _, f, t, ht, hf, htc⟩ := series_model z b
    (by rw [show Set.range z = {x} ∪ Set.range a from range_option_elim x a]; exact hm)
    (by simpa using hd) e (by rintro (_ | i); exact hp; exact Nat.add_pos_left hp _)
  change (Ideal.span {t}).comap f = Ideal.span (Set.range z) at htc
  rw [show Set.range z = {x} ∪ Set.range a from range_option_elim x a] at htc
  have hfx : f x = t ^ (r ^ h) := hf none
  have hfa (i : Fin h) : f (a i) = t ^ (r ^ h + r ^ (i : ℕ)) := hf (some i)
  have hxM : x ∈ maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (Or.inl (Or.inl rfl))
  have haM (i : Fin h) : a i ∈ maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))
  let J := Ideal.span (Set.range (binomial r x a))
  have hJm : J ≤ (maximalIdeal R) ^ r := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact binomial_mem_pow hr x a _ hxM haM i
  have hpow : (maximalIdeal R) ^ r ≤ maximalIdeal R := by
    simpa using (Ideal.pow_le_pow_right (I := maximalIdeal R) (show 1 ≤ r by omega))
  have hJ : J ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top
    (top_unique (h ▸ hJm.trans hpow))
  have hkill (i : Fin h) : f (binomial r x a i) = 0 := by
    unfold binomial
    rw [map_sub, sub_eq_zero, map_pow, hfa]
    split
    next hi =>
      rw [map_mul, map_pow, hfx, hfa, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have hr' : r - 1 + 1 = r := by omega
      change (r ^ h + r ^ (i : ℕ)) * r = r ^ h * (r - 1) + (r ^ h + r ^ ((i : ℕ) + 1))
      have hh : r ^ h * (r - 1) + r ^ h = r ^ h * r := by
        calc
          _ = r ^ h * (r - 1 + 1) := by rw [Nat.mul_add, mul_one]
          _ = _ := by rw [hr']
      rw [← add_assoc, hh, pow_succ]
      ring
    next hi =>
      rw [map_pow, hfx, ← pow_mul, ← pow_mul]
      congr 1
      have hs : (i : ℕ) + 1 = h := by omega
      have hn : r ^ (i : ℕ) * r = r ^ h := by rw [← pow_succ, hs]
      rw [Nat.add_mul, hn, Nat.mul_add, mul_one]
  let g := Ideal.Quotient.mk J
  letI : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  letI : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' g Ideal.Quotient.mk_surjective
  let f' := Ideal.Quotient.lift J f (by
    have hh : J ≤ RingHom.ker f := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hkill i)
    exact hh)
  have hgM : ∀ u ∈ maximalIdeal R, g u ∈ maximalIdeal (R ⧸ J) := by
    intro u hu
    rw [← IsLocalRing.map_maximalIdeal_of_surjective g Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem g hu
  have hrel : ∀ i, binomial r (g x) (g ∘ a) i = 0 := by
    intro i
    have hh : g (binomial r x a i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr Ideal.mem_span_range_self
    unfold binomial at hh ⊢
    split <;> simpa [*] using hh
  have hcomp : f'.comp g = f := rfl
  have hf' (y : R) : f' (g y) = f y := DFunLike.congr_fun hcomp y
  have hc : (Ideal.span {t}).comap f' = Ideal.span ({g x} ∪ Set.range (g ∘ a)) := by
    apply Ideal.comap_injective_of_surjective g Ideal.Quotient.mk_surjective
    rw [Ideal.comap_comap, hcomp, htc]
    have hmap : Ideal.span ({g x} ∪ Set.range (g ∘ a)) =
        (Ideal.span ({x} ∪ Set.range a)).map g := by
      rw [Ideal.map_span, Set.image_union, Set.image_singleton, ← Set.range_comp]
    rw [hmap, Ideal.comap_map_mk]
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    unfold binomial
    apply sub_mem
    · exact (Ideal.span ({x} ∪ Set.range a)).pow_mem_of_mem (Ideal.subset_span
        (Or.inr ⟨i, rfl⟩)) _ (by omega)
    · split
      · exact (Ideal.span ({x} ∪ Set.range a)).mul_mem_left _ (Ideal.subset_span
          (Or.inr ⟨_, rfl⟩))
      · exact (Ideal.span ({x} ∪ Set.range a)).pow_mem_of_mem (Ideal.subset_span
          (Or.inl rfl)) _ (by omega)
  have hinj := injective_of_weight_model hr (g x) (g ∘ a) (hgM x hxM)
    (fun i => hgM (a i) (haM i)) hrel f' t ht ((hf' x).trans hfx)
    (fun i => (hf' (a i)).trans (hfa i)) hc
  exact (Ideal.Quotient.isDomain_iff_prime J).mp (Function.Injective.isDomain f' hinj)

end OMA.P_mo_373923_c3
end

section

open IsLocalRing Ideal
namespace OMA.P_mo_373923_c3

variable {R : Type} [CommRing R]

def prefixIdeal {h : ℕ} (s : Fin h → R) (k : ℕ) (hk : k ≤ h) : Ideal R :=
  Ideal.span (Set.range (fun i : Fin k => s (Fin.castLE hk i)))

lemma prefix_card {h : ℕ} (s : Fin h → R) (k : ℕ) (hk : k ≤ h) :
    (prefixIdeal s k hk).spanFinrank ≤ k := by
  simpa [prefixIdeal] using spanFinrank_range_bound (fun i : Fin k => s (Fin.castLE hk i))

lemma prefix_map {S : Type} [CommRing S] {h : ℕ} (f : R →+* S) (s : Fin h → R)
    (k : ℕ) (hk : k ≤ h) :
    (prefixIdeal s k hk).map f = prefixIdeal (f ∘ s) k hk := by
  rw [prefixIdeal, prefixIdeal, image_span_range]
  rfl

lemma prefix_le {h k l : ℕ} (s : Fin h → R) (hk : k ≤ h) (hl : l ≤ h) (hkl : k ≤ l) :
    prefixIdeal s k hk ≤ prefixIdeal s l hl := by
  apply Ideal.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castLE hkl i, rfl⟩

lemma prefix_height [IsNoetherianRing R] {h : ℕ} (s : Fin h → R)
    (hp : ∀ k (hk : k ≤ h), (prefixIdeal s k hk).IsPrime)
    (hs : ∀ k (hk : k + 1 ≤ h),
      prefixIdeal s k (by omega) < prefixIdeal s (k + 1) hk)
    (k : ℕ) (hk : k ≤ h) : (prefixIdeal s k hk).height = k := by
  apply le_antisymm
  · exact (Ideal.height_le_spanFinrank _ (hp k hk).ne_top).trans
      (by exact_mod_cast prefix_card s k hk)
  · induction k with
    | zero => simp
    | succ n ih =>
      letI := hp n (by omega)
      letI := hp (n + 1) hk
      have hle := Ideal.height_add_one_le_of_lt_of_isPrime (hs n hk)
      have hn : (n : ℕ∞) ≤ (prefixIdeal s n (by omega)).height := ih (by omega)
      exact (ENat.coe_add n 1).symm ▸ (add_le_add_left hn 1).trans hle

def backward {h : ℕ} (r : ℕ) (x : R) (a : Fin h → R) (i : Fin h) : R :=
  a i ^ r -
    if hi : 0 < (i : ℕ) then x ^ (r - 1) * a ⟨(i : ℕ) - 1, by omega⟩
    else x ^ (r + 1)

lemma prefix_backward_eq {h : ℕ} (r : ℕ) (x : R) (a : Fin h → R) {k : ℕ} (hk : k ≤ h) :
    prefixIdeal (backward r x a) k hk =
      Ideal.span (Set.range (binomial r x (fun i : Fin k => a (Fin.castLE hk i.rev)))) := by
  have hh (i : Fin k) :
      backward r x a (Fin.castLE hk i.rev) =
        binomial r x (fun i : Fin k => a (Fin.castLE hk i.rev)) i := by
    unfold backward binomial
    have he (j : Fin k) : ((Fin.castLE hk j.rev : Fin h) : ℕ) = k - 1 - j := by
      simp [Fin.val_rev]
      omega
    split
    next hi =>
      rw [dif_pos (show (i : ℕ) + 1 < k by have := he i; omega)]
      congr 4
    next hi =>
      rw [dif_neg (show ¬ (i : ℕ) + 1 < k from fun h => hi (by have := he i; omega))]
  unfold prefixIdeal
  congr 1
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.rev, by simpa using (hh i.rev).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.rev, hh i⟩

lemma backward_mem_pow {h r : ℕ} (hr : 2 ≤ r) (x : R) (a : Fin h → R)
    (I : Ideal R) (hx : x ∈ I) (ha : ∀ i, a i ∈ I) (i : Fin h) :
    backward r x a i ∈ I ^ r := by
  dsimp [backward]
  apply sub_mem (Ideal.pow_mem_pow (ha i) r)
  split
  · have hh : r - 1 + 1 = r := by omega
    exact hh ▸ (pow_add I (r - 1) 1).symm ▸
      Ideal.mul_mem_mul (Ideal.pow_mem_pow hx (r - 1)) (by simpa using ha _)
  · exact Ideal.pow_le_pow_right (Nat.le_succ r) (Ideal.pow_mem_pow hx (r + 1))

lemma range_split {h : ℕ} (a : Fin h → R) {k : ℕ} (hk : k ≤ h) :
    Set.range a =
      Set.range (fun i : Fin k => a (Fin.castLE hk i.rev)) ∪
      Set.range (fun i : Fin (h - k) => a ⟨k + i, by omega⟩) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < k
    · exact Or.inl ⟨(⟨i, hi⟩ : Fin k).rev, by simp⟩
    · exact Or.inr ⟨⟨(i : ℕ) - k, by omega⟩, by
        apply congrArg a
        apply Fin.ext
        change k + ((i : ℕ) - k) = i
        omega⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩

def PrimeTower (I : Ideal R) (h : ℕ) : Prop :=
  ∃ s : Fin h → R, (∀ i, s i ∈ I) ∧
    ∀ k (hk : k ≤ h), (prefixIdeal s k hk).IsPrime ∧ (prefixIdeal s k hk).height = k

lemma primary_tower [IsRegularLocalRing R] (I : Ideal R) {h : ℕ}
    (hd : (maximalIdeal R).spanFinrank = h + 1) {n : ℕ}
    (hn : maximalIdeal R ^ n ≤ I) : PrimeTower I h := by
  classical
  obtain ⟨s, hs, hs'⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (p := maximalIdeal R)
      (IsNoetherian.noetherian _)
  let e : Fin (h + 1) ≃ s := (s.equivFinOfCardEq (hs.trans hd)).symm
  let a : Fin h → R := fun i => (e i.castSucc).val
  let x : R := (e (Fin.last h)).val
  have hgen : maximalIdeal R = Ideal.span ({x} ∪ Set.range a) := by
    rw [← hs']
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
      refine Fin.lastCases ?_ (fun j => ?_) i hi
      · intro hh
        exact Or.inl (congrArg Subtype.val hh).symm
      · intro hh
        exact Or.inr ⟨j, congrArg Subtype.val hh⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact (e _).property
      · exact (e _).property
  have hx : x ∈ maximalIdeal R := hgen.symm ▸ Ideal.subset_span (Or.inl rfl)
  have ha (i : Fin h) : a i ∈ maximalIdeal R :=
    hgen.symm ▸ Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  let r := max n 2
  have hr : 2 ≤ r := le_max_right _ _
  let p := backward r x a
  have hmem (i : Fin h) : p i ∈ I :=
    (Ideal.pow_le_pow_right (le_max_left n 2)).trans hn
      (backward_mem_pow hr x a (maximalIdeal R) hx ha i)
  have hp (k : ℕ) (hk : k ≤ h) : (prefixIdeal p k hk).IsPrime := by
    rw [show p = backward r x a from rfl, prefix_backward_eq]
    let b : Fin (h - k) → R := fun i => a ⟨k + i, by omega⟩
    apply binomial_span_prime hr _ _ b
    · rw [hgen, range_split a hk, Set.union_assoc]
    · simp only [Fintype.card_fin]
      omega
  have hstrict (k : ℕ) (hk : k + 1 ≤ h) :
      prefixIdeal p k (by omega) < prefixIdeal p (k + 1) hk := by
    let P := prefixIdeal p k (by omega)
    let u : Fin h := ⟨k, by omega⟩
    let b : Fin (h - k) → R := fun i => a ⟨k + i, by omega⟩
    let A : Fin k → R := fun i => a (Fin.castLE (by omega : k ≤ h) i.rev)
    let G := Ideal.span ({x} ∪ Set.range A)
    have hG : G.IsPrime := by
      have hspan : maximalIdeal R =
          Ideal.span (Set.range (fun i : Option (Fin k) => i.elim x A) ∪ Set.range b) := by
        rw [range_option_elim, hgen, range_split a (by omega : k ≤ h), Set.union_assoc]
      have hg := parameter_subspan_prime _ b hspan (by simp [hd]; omega)
      simpa only [range_option_elim] using hg
    have hpG : P ≤ G := by
      change prefixIdeal p k (by omega) ≤ G
      rw [prefixIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hxi : x ∈ G := Ideal.subset_span (Or.inl rfl)
      have hai : a (Fin.castLE (by omega : k ≤ h) i) ∈ G :=
        Ideal.subset_span (Or.inr ⟨i.rev, by simp [A]⟩)
      unfold p backward
      apply sub_mem (G.pow_mem_of_mem hai r (by omega))
      split
      · exact G.mul_mem_right _ (G.pow_mem_of_mem hxi _ (by omega))
      · exact G.pow_mem_of_mem hxi _ (by omega)
    have hnG : a u ∉ G := by
      intro hu
      let T : Fin (h - (k + 1)) → R := fun i => a ⟨k + 1 + i, by omega⟩
      have ht : Set.range b ⊆ insert (a u) (Set.range T) := by
        rintro _ ⟨i, rfl⟩
        by_cases hi : (i : ℕ) = 0
        · left
          simp [b, u, hi]
        · right
          refine ⟨⟨(i : ℕ) - 1, by omega⟩, ?_⟩
          apply congrArg a
          apply Fin.ext
          change k + 1 + ((i : ℕ) - 1) = k + i
          omega
      have hle : maximalIdeal R ≤ Ideal.span (({x} ∪ Set.range A) ∪ Set.range T) := by
        have hgen' : maximalIdeal R = Ideal.span (({x} ∪ Set.range A) ∪ Set.range b) := by
          rw [hgen, range_split a (by omega : k ≤ h), Set.union_assoc]
        rw [hgen', Ideal.span_le]
        rintro _ (hy | hy)
        · exact Ideal.subset_span (Or.inl hy)
        · rcases Set.mem_insert_iff.mp (ht hy) with rfl | hp
          · exact (Ideal.span_mono Set.subset_union_left : G ≤ _) hu
          · exact Ideal.subset_span (Or.inr hp)
      have hsym : Ideal.span (({x} ∪ Set.range A) ∪ Set.range T) = maximalIdeal R := by
        refine le_antisymm (Ideal.span_le.mpr ?_) hle
        rintro _ ((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩)
        · exact hx
        · exact ha _
        · exact ha _
      have hc := spanFinrank_two_ranges (fun i : Option (Fin k) => i.elim x A) T
      rw [range_option_elim, hsym] at hc
      simp only [Fintype.card_option, Fintype.card_fin] at hc
      omega
    have hnp : p u ∉ P := by
      intro hu
      have hGx : x ∈ G := Ideal.subset_span (Or.inl rfl)
      have hlast : (if hi : 0 < (u : ℕ) then x ^ (r - 1) * a ⟨(u : ℕ) - 1, by omega⟩
            else x ^ (r + 1)) ∈ G := by
        split
        · exact G.mul_mem_right _ (G.pow_mem_of_mem hGx _ (by omega))
        · exact G.pow_mem_of_mem hGx _ (by omega)
      have hsum := G.add_mem (hpG hu) hlast
      unfold p backward at hsum
      rw [sub_add_cancel] at hsum
      exact hnG (hG.mem_of_pow_mem _ hsum)
    refine lt_of_le_of_ne (prefix_le _ _ _ (Nat.le_succ _)) ?_
    intro he
    apply hnp
    change p u ∈ prefixIdeal p k (by omega)
    rw [he]
    exact Ideal.subset_span ⟨Fin.last k, rfl⟩
  exact ⟨p, hmem, fun k hk => ⟨hp k hk, prefix_height p hp hstrict k hk⟩⟩

lemma exists_primeTower (d : ℕ) :
    ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (I : Ideal R) (h : ℕ),
      (maximalIdeal R).spanFinrank = d → I ≠ ⊤ → (h : ℕ∞) < I.height → PrimeTower I h := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro R _ _ I h hd hI hh
    have hm : (maximalIdeal R).height = d := by
      have e := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hd] at e
      exact_mod_cast e
    have hhd : h < d := by
      have hle := hh.trans_le (Ideal.height_mono (le_maximalIdeal hI))
      rw [hm] at hle
      exact_mod_cast hle
    by_cases he : d = h + 1
    · obtain ⟨n, hn⟩ := ideal_le_span_ofradical hh (hd.trans he)
      exact primary_tower I (hd.trans he) hn
    · let S := I.minimalPrimes ∩ {p | p.height = h + 1}
      have hS : S.Finite := (I.finite_minimalPrimes_of_isNoetherianRing).subset
        Set.inter_subset_left
      have hSp : ∀ p ∈ S, p.IsPrime ∧ p ≠ maximalIdeal R := by
        intro p hp
        refine ⟨hp.1.isPrime, ?_⟩
        intro heq
        have hpp := hp.2
        change p.height = h + 1 at hpp
        rw [heq, hm] at hpp
        apply he
        exact_mod_cast hpp
      have hd' : (maximalIdeal R).spanFinrank = (d - 1) + 1 := by omega
      obtain ⟨x, hx, hx₂, hxS⟩ := exists_parameter_avoiding hd' hS hSp
      let K : Ideal R := Ideal.span {x}
      let f := Ideal.Quotient.mk K
      have hx0 : x ≠ 0 := fun heq => hx₂ (heq ▸ zero_mem _)
      letI : Nontrivial (R ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr
        (fun h => (maximalIdeal.isMaximal R).ne_top (top_unique
          (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
      letI : IsLocalRing (R ⧸ K) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
      obtain ⟨hR, hdim⟩ := isRegularLocalRing_quotient_span_singleton hd' hx hx₂
      letI : IsRegularLocalRing (R ⧸ K) := hR
      have hh' : (h : ℕ∞) < (I.map f).height :=
        height_map_gt_of_avoids hh (fun p hp hh => hxS p ⟨hp, hh⟩)
      have hI' : I.map f ≠ ⊤ := fun heq =>
        (maximalIdeal.isMaximal (R ⧸ K)).ne_top (top_unique (heq ▸
          (Ideal.map_mono (le_maximalIdeal hI)).trans
            (IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective).le))
      obtain ⟨s, hsm, hs⟩ := ih (d - 1) (by omega) (R ⧸ K) (I.map f) h hdim hI' hh'
      have hex (i : Fin h) : ∃ y ∈ I, f y = s i :=
        (Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective).mp (hsm i)
      choose y hym hy using hex
      have hys : f ∘ y = s := funext hy
      have hmap (k : ℕ) (hk : k ≤ h) :
          (prefixIdeal y k hk).map f = prefixIdeal s k hk := by rw [prefix_map, hys]
      have hyp (k : ℕ) (hk : k ≤ h) : (prefixIdeal y k hk).IsPrime := by
        obtain ⟨hQ, hQh⟩ := hs k hk
        letI := hQ
        exact lift_prime hx0 _ _ (hmap k hk) (by
          rw [hQh]
          exact_mod_cast prefix_card y k hk)
      have hyl (k : ℕ) (hk : k + 1 ≤ h) :
          prefixIdeal y k (by omega) < prefixIdeal y (k + 1) hk := by
        refine lt_of_le_of_ne (prefix_le _ _ _ (Nat.le_succ _)) ?_
        intro he
        have he' := congrArg (fun J : Ideal R => (J.map f).height) he
        simp only [hmap, (hs _ _).2] at he'
        norm_cast at he'
        omega
      exact ⟨y, hym, fun k hk => ⟨hyp k hk, prefix_height y hyp hyl k hk⟩⟩

end OMA.P_mo_373923_c3
end

open IsLocalRing Ideal OMA.P_mo_373923_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_373923_c3.main := by
  intro R _ _ I hI h hh
  obtain ⟨s, hs, hp⟩ := exists_primeTower (maximalIdeal R).spanFinrank R I h rfl hI hh
  let P := prefixIdeal s h le_rfl
  exact ⟨P, (hp h le_rfl).1, (hp h le_rfl).2,
    Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hs _)⟩
