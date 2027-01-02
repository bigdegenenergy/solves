import OMAStatements.S_mo_240224_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_240224_c2

namespace OMA.P_mo_240224_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma mem_low_iff (X : Scheme.{0}) (x : X) :
    x ∈ low X ↔ Nonempty (X.residueField x ⟶ .of E) := by
  constructor
  · rintro ⟨f, rfl⟩
    have hd : (default : T) = IsLocalRing.closedPoint E := Subsingleton.elim _ _
    rw [hd]
    exact ⟨X.descResidueField (Scheme.stalkClosedPointTo f)⟩
  · rintro ⟨φ⟩
    refine ⟨Spec.map φ ≫ X.fromSpecResidueField x, ?_⟩
    simp [Scheme.fromSpecResidueField_apply]

private lemma isIso_residueFieldMap_of_surjectiveOnStalks
    {Z X : Scheme.{0}} (f : Z ⟶ X) [SurjectiveOnStalks f] (z : Z) :
    IsIso (f.residueFieldMap z) := by
  have hsurj : Function.Surjective (f.residueFieldMap z) := by
    intro y
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨t, rfl⟩ := f.stalkMap_surjective z s
    exact ⟨X.residue (f z) t, rfl⟩
  have hinj : Function.Injective (f.residueFieldMap z) :=
    RingHom.injective (f.residueFieldMap z).hom
  exact (ConcreteCategory.isIso_iff_bijective (f.residueFieldMap z)).mpr ⟨hinj, hsurj⟩

private lemma mem_low_iff_of_surjectiveOnStalks
    {Z X : Scheme.{0}} (f : Z ⟶ X) [SurjectiveOnStalks f] (z : Z) :
    z ∈ low Z ↔ f z ∈ low X := by
  rw [mem_low_iff, mem_low_iff]
  have : IsIso (f.residueFieldMap z) := isIso_residueFieldMap_of_surjectiveOnStalks f z
  exact ⟨fun ⟨φ⟩ => ⟨f.residueFieldMap z ≫ φ⟩,
    fun ⟨ψ⟩ => ⟨inv (f.residueFieldMap z) ≫ ψ⟩⟩

private lemma image_low_eq_inter_range
    {Z X : Scheme.{0}} (f : Z ⟶ X) [SurjectiveOnStalks f] :
    f '' low Z = low X ∩ Set.range f := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(mem_low_iff_of_surjectiveOnStalks f z).mp hz, z, rfl⟩
  · rintro ⟨hx, z, rfl⟩
    exact ⟨z, (mem_low_iff_of_surjectiveOnStalks f z).mpr hx, rfl⟩

private lemma ncard_low_eq_inter_range
    {Z X : Scheme.{0}} (f : Z ⟶ X) [SurjectiveOnStalks f]
    (hf : Function.Injective f) :
    (low Z).ncard = (low X ∩ Set.range f).ncard := by
  rw [← image_low_eq_inter_range f, Set.ncard_image_of_injective _ hf]

private lemma finite_ringHom_of_finiteType
    (R : Type 0) [CommRing R] (φ : ZMod 2 →+* R) (hφ : φ.FiniteType) :
    Finite (R →+* E) := by
  algebraize [φ]
  have : Algebra.FiniteType (ZMod 2) R := hφ
  obtain ⟨s, hs⟩ := hφ.out
  have hsub : Subsingleton (ZMod 2 →+* E) := inferInstance
  have hinj : Function.Injective (fun f : R →+* E => fun a : s => f a) := by
    intro f g hfg
    let f' : R →ₐ[ZMod 2] E :=
      { f with commutes' := fun c => RingHom.congr_fun (Subsingleton.elim (f.comp φ) (algebraMap (ZMod 2) E)) c }
    let g' : R →ₐ[ZMod 2] E :=
      { g with commutes' := fun c => RingHom.congr_fun (Subsingleton.elim (g.comp φ) (algebraMap (ZMod 2) E)) c }
    have hfg' : f' = g' := by
      apply AlgHom.ext_of_adjoin_eq_top (s := (s : Set R)) hs
      intro a ha
      exact congr_fun hfg ⟨a, ha⟩
    ext r
    exact AlgHom.congr_fun hfg' r
  exact Finite.of_injective _ hinj

private lemma low_finite_of_affine_ft (S : CommRingCat.{0})
    (f : Spec S ⟶ base) [LocallyOfFiniteType f] :
    (low (Spec S)).Finite := by
  obtain ⟨φ, rfl : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  have hft : φ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ‹LocallyOfFiniteType (Spec.map φ)›
  have hfinHom : Finite (S →+* E) := finite_ringHom_of_finiteType S φ.hom hft
  have hfinMor : Finite (T ⟶ Spec S) :=
    Finite.of_equiv (S →+* E) (by
      refine Equiv.trans ?_ Spec.homEquiv.symm
      exact { toFun := fun g => CommRingCat.ofHom g
              invFun := fun g => g.hom
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl })
  exact Set.finite_range _

private lemma low_finite (A : Variety) : (low A.X).Finite := by
  have : QuasiCompact A.p := A.qc
  have : LocallyOfFiniteType A.p := A.ft
  have : CompactSpace A.X :=
    ⟨by simpa using A.p.isCompact_preimage (U := ⊤) isCompact_univ⟩
  let 𝒰 := A.X.affineCover
  have hpart : ∀ i : 𝒰.I₀, (low A.X ∩ Set.range (𝒰.f i)).Finite := by
    intro i
    let e := (𝒰.X i).isoSpec
    have hft : LocallyOfFiniteType (e.inv ≫ 𝒰.f i ≫ A.p) := inferInstance
    have hlow : (low (Spec Γ(𝒰.X i, ⊤))).Finite := low_finite_of_affine_ft _ (e.inv ≫ 𝒰.f i ≫ A.p)
    have hlowX : (low (𝒰.X i)).Finite := by
      have himg : (low (𝒰.X i)) = e.inv '' low (Spec Γ(𝒰.X i, ⊤)) := by
        have h := image_low_eq_inter_range e.inv
        have hr : Set.range e.inv = Set.univ := (ConcreteCategory.bijective_of_isIso e.inv.base).2.range_eq
        simpa [hr] using h.symm
      rw [himg]
      exact hlow.image _
    rw [← image_low_eq_inter_range (𝒰.f i)]
    exact hlowX.image _
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : A.X => Set.range (𝒰.f (𝒰.idx x)))
    (fun x => (𝒰.f (𝒰.idx x)).isOpenEmbedding.isOpen_range.mem_nhds (𝒰.covers x))
  apply Set.Finite.subset (t.finite_toSet.biUnion fun x _ => hpart (𝒰.idx x))
  intro y hy
  have hy' : y ∈ ⋃ x ∈ t, Set.range (𝒰.f (𝒰.idx x)) := by
    rw [ht]
    trivial
  simp only [Set.mem_iUnion, exists_prop] at hy' ⊢
  obtain ⟨x, hx, hxy⟩ := hy'
  exact ⟨x, hx, hy, hxy⟩

private noncomputable def chiFun (A : Variety) : ℤ := ((low A.X).ncard : ℤ)

private lemma chiFun_iso {A B : Variety} (i : A.X ⟶ B.X) [IsIso i] :
    chiFun A = chiFun B := by
  dsimp [chiFun]
  have h := ncard_low_eq_inter_range i (ConcreteCategory.bijective_of_isIso i.base).1
  have hr : Set.range i = Set.univ := (ConcreteCategory.bijective_of_isIso i.base).2.range_eq
  rw [hr, Set.inter_univ] at h
  exact congrArg (Nat.cast (R := ℤ)) h

private lemma chiFun_scissor {A Z U : Variety}
    (i : Z.X ⟶ A.X) (j : U.X ⟶ A.X)
    [IsClosedImmersion i] [IsOpenImmersion j]
    (hcompl : Set.range j = (Set.range i)ᶜ) :
    chiFun A = chiFun Z + chiFun U := by
  dsimp [chiFun]
  have hfinA : (low A.X).Finite := low_finite A
  have hi : (low Z.X).ncard = (low A.X ∩ Set.range i).ncard :=
    ncard_low_eq_inter_range i i.isClosedEmbedding.injective
  have hj : (low U.X).ncard = (low A.X ∩ Set.range j).ncard :=
    ncard_low_eq_inter_range j j.isOpenEmbedding.injective
  have hunion : low A.X = (low A.X ∩ Set.range i) ∪ (low A.X ∩ Set.range j) := by
    rw [hcompl]
    ext x
    by_cases hx : x ∈ Set.range i <;> simp
  have hdisj : Disjoint (low A.X ∩ Set.range i) (low A.X ∩ Set.range j) := by
    rw [hcompl]
    exact Set.disjoint_left.mpr fun x h1 h2 => h2.2 h1.2
  have hcard : (low A.X).ncard = (low Z.X).ncard + (low U.X).ncard := by
    rw [hi, hj, ← Set.ncard_union_eq hdisj (hfinA.inter_of_left _) (hfinA.inter_of_left _),
      ← hunion]
  exact_mod_cast hcard

private noncomputable def chiHom : K₀ →+ ℤ :=
  QuotientAddGroup.lift (AddSubgroup.closure relations) (FreeAbelianGroup.lift chiFun) (by
    intro r hr
    refine AddSubgroup.closure_induction (p := fun x _ => FreeAbelianGroup.lift chiFun x = 0)
      ?_ ?_ ?_ ?_ hr
    · intro x hx
      rcases hx with ⟨A, B, i, hi, _, rfl⟩ | ⟨A, Z, U, i, j, hi, hj, _, _, hcompl, rfl⟩
      · have := hi
        simp [map_sub, chiFun_iso i]
      · have := hi
        have := hj
        simp [map_sub, map_add, chiFun_scissor i j hcompl]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro x _ hx; simp [hx])

private lemma chiHom_cl (A : Variety) : chiHom (cl A) = ((low A.X).ncard : ℤ) := by
  change FreeAbelianGroup.lift chiFun (FreeAbelianGroup.of A) = ((low A.X).ncard : ℤ)
  simp [chiFun]

private lemma card_hom_quad (n : ℕ) :
    Nat.card (E →+* GaloisField 2 (n + 1)) = if 2 ∣ (n + 1) then 2 else 0 := by
  let F := GaloisField 2 (n + 1)
  have hE_finrank : Module.finrank (ZMod 2) E = 2 := GaloisField.finrank 2 (by norm_num)
  have hF_finrank : Module.finrank (ZMod 2) F = n + 1 :=
    GaloisField.finrank 2 (Nat.succ_ne_zero n)
  have heq : (E →+* F) ≃ (E →ₐ[ZMod 2] F) :=
    { toFun := fun f =>
        { toRingHom := f
          commutes' := fun c => by
            exact RingHom.congr_fun
              (Subsingleton.elim (f.comp (algebraMap (ZMod 2) E)) (algebraMap (ZMod 2) F)) c }
      invFun := fun f => f.toRingHom
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext x; rfl }
  rw [Nat.card_congr heq]
  by_cases hd : 2 ∣ (n + 1)
  · simp only [hd, ↓reduceIte]
    have hd' : Module.finrank (ZMod 2) E ∣ Module.finrank (ZMod 2) F := by
      rwa [hE_finrank, hF_finrank]
    rw [FiniteField.natCard_algHom_of_finrank_dvd hd', hE_finrank]
  · simp only [hd, ↓reduceIte]
    have hnot : ¬ Nonempty (E →ₐ[ZMod 2] F) := by
      rw [FiniteField.nonempty_algHom_iff_finrank_dvd, hE_finrank, hF_finrank]
      exact hd
    have : IsEmpty (E →ₐ[ZMod 2] F) := not_nonempty_iff.mp hnot
    exact Nat.card_of_isEmpty

private lemma pointCounts_quad (n : ℕ) :
    pointCounts quad n = if 2 ∣ (n + 1) then 2 else 0 := by
  dsimp [pointCounts, quad, T]
  have heq : (Spec (.of (GaloisField 2 (n + 1))) ⟶ Spec (.of E)) ≃ (E →+* GaloisField 2 (n + 1)) :=
    Spec.homEquiv.trans
      { toFun := fun f => f.hom
        invFun := fun f => CommRingCat.ofHom f
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, card_hom_quad n]
  split_ifs <;> rfl

private lemma chiHom_pt : chiHom (cl pt) = 1 := by
  rw [chiHom_cl]
  change ((low (Spec (.of (ZMod 2)))).ncard : ℤ) = 1
  have huniv : low (Spec (.of (ZMod 2))) = Set.univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      refine ⟨Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) E)), ?_⟩
      exact Subsingleton.elim _ _
  rw [huniv, Set.ncard_univ]
  have h1 : Nat.card (Spec (.of (ZMod 2))) = 1 := Nat.card_unique
  rw [h1]
  rfl

private lemma chiHom_quad : chiHom (cl quad) = 1 := by
  rw [chiHom_cl]
  change ((low (Spec (.of E))).ncard : ℤ) = 1
  have huniv : low (Spec (.of E)) = Set.univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      refine ⟨𝟙 T, ?_⟩
      exact Subsingleton.elim _ _
  rw [huniv, Set.ncard_univ]
  have h1 : Nat.card (Spec (.of E)) = 1 := Nat.card_unique
  rw [h1]
  rfl

private noncomputable def tensorEquivProd : E ⊗[ZMod 2] E ≃ₐ[ZMod 2] (E × E) := by
  have hE_finrank : Module.finrank (ZMod 2) E = 2 := GaloisField.finrank 2 (by norm_num)
  have hcard : Nat.card (E →ₐ[ZMod 2] E) = 2 := by
    rw [FiniteField.natCard_algHom_of_finrank_dvd (dvd_refl _), hE_finrank]
  have hex : ∃ σ : E →ₐ[ZMod 2] E, σ ≠ AlgHom.id (ZMod 2) E := by
    by_contra h
    push Not at h
    have : Subsingleton (E →ₐ[ZMod 2] E) := ⟨fun f g => (h f).trans (h g).symm⟩
    have : Nat.card (E →ₐ[ZMod 2] E) = 1 := Nat.card_unique
    omega
  let σ : E →ₐ[ZMod 2] E := Classical.choose hex
  have hσ : σ ≠ AlgHom.id (ZMod 2) E := Classical.choose_spec hex
  have hex_b : ∃ b : E, σ b ≠ b := by
    by_contra h
    push Not at h
    exact hσ (AlgHom.ext h)
  let b : E := Classical.choose hex_b
  have hb : σ b ≠ b := Classical.choose_spec hex_b
  let φ : E ⊗[ZMod 2] E →ₐ[ZMod 2] (E × E) :=
    Algebra.TensorProduct.lift
      (AlgHom.prod (AlgHom.id (ZMod 2) E) (AlgHom.id (ZMod 2) E))
      (AlgHom.prod (AlgHom.id (ZMod 2) E) σ)
      (fun _ _ => Commute.all _ _)
  have hsurj : Function.Surjective φ := by
    intro ⟨x, y⟩
    have hd : b - σ b ≠ 0 := sub_ne_zero.mpr hb.symm
    let e₁ : E ⊗[ZMod 2] E := (b - σ b)⁻¹ ⊗ₜ b - ((b - σ b)⁻¹ * σ b) ⊗ₜ 1
    let e₂ : E ⊗[ZMod 2] E := 1 ⊗ₜ 1 - e₁
    have hφ1 : φ e₁ = (1, 0) := by
      ext
      · simp only [e₁, φ, map_sub, Algebra.TensorProduct.lift_tmul, AlgHom.prod_apply,
          AlgHom.id_apply, Prod.fst_sub, Prod.fst_mul, mul_one]
        rw [← mul_sub, inv_mul_cancel₀ hd]
      · simp [e₁, φ, Algebra.TensorProduct.lift_tmul]
    have hφ2 : φ e₂ = (0, 1) := by
      ext <;> simp [e₂, hφ1, φ, Algebra.TensorProduct.lift_tmul]
    refine ⟨(x ⊗ₜ 1) * e₁ + (y ⊗ₜ 1) * e₂, ?_⟩
    simp [map_add, map_mul, hφ1, hφ2, φ, Algebra.TensorProduct.lift_tmul]
  have hfr : Module.finrank (ZMod 2) (E ⊗[ZMod 2] E) = Module.finrank (ZMod 2) (E × E) := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, hE_finrank]
  have hbij : Function.Bijective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr hsurj |> fun h => ⟨h, hsurj⟩
  exact AlgEquiv.ofBijective φ hbij

private lemma ncard_low_spec_prod : (low (Spec (.of (E × E)))).ncard = 2 := by
  let p₁ : Spec (.of (E × E)) :=
    Spec.map (CommRingCat.ofHom (RingHom.fst E E)) default
  let p₂ : Spec (.of (E × E)) :=
    Spec.map (CommRingCat.ofHom (RingHom.snd E E)) default
  have hp₁ : p₁ ∈ low (Spec (.of (E × E))) := ⟨_, rfl⟩
  have hp₂ : p₂ ∈ low (Spec (.of (E × E))) := ⟨_, rfl⟩
  have hbot : ∀ y : Spec (.of E), y.asIdeal = ⊥ := fun y =>
    (Ideal.eq_bot_or_top _).resolve_right y.isPrime.ne_top
  have hp₁_mem : ∀ x : E × E, x ∈ p₁.asIdeal ↔ x.1 = 0 := by
    intro x
    simp only [p₁, Spec.map_apply]
    change x.1 ∈ (default : Spec (.of E)).asIdeal ↔ x.1 = 0
    rw [hbot default, Ideal.mem_bot]
  have hp₂_mem : ∀ x : E × E, x ∈ p₂.asIdeal ↔ x.2 = 0 := by
    intro x
    simp only [p₂, Spec.map_apply]
    change x.2 ∈ (default : Spec (.of E)).asIdeal ↔ x.2 = 0
    rw [hbot default, Ideal.mem_bot]
  have hne : p₁ ≠ p₂ := by
    intro h
    have hmem : ((0 : E), (1 : E)) ∈ p₁.asIdeal := (hp₁_mem (0, 1)).mpr rfl
    rw [h, hp₂_mem] at hmem
    exact one_ne_zero hmem
  have hlow_eq : low (Spec (.of (E × E))) = {p₁, p₂} := by
    ext q
    constructor
    · intro _
      have hmul : ((1 : E), (0 : E)) * ((0 : E), (1 : E)) ∈ q.asIdeal := by
        rw [show ((1 : E), (0 : E)) * ((0 : E), (1 : E)) = 0 from by ext <;> simp]
        exact q.asIdeal.zero_mem
      rcases q.isPrime.mem_or_mem hmul with h10 | h01
      · right
        apply PrimeSpectrum.ext
        ext ⟨a, b⟩
        rw [hp₂_mem]
        constructor
        · intro hab
          have h0b : ((0 : E), b) ∈ q.asIdeal := by
            have := q.asIdeal.mul_mem_left ((0 : E), (1 : E)) hab
            simpa using this
          by_contra hb
          have h01' : ((0 : E), (1 : E)) ∈ q.asIdeal := by
            have := q.asIdeal.mul_mem_left ((0 : E), b⁻¹) h0b
            simpa [hb] using this
          have htop : (1 : E × E) ∈ q.asIdeal := by
            have := q.asIdeal.add_mem h10 h01'
            rwa [show ((1 : E), (0 : E)) + ((0 : E), (1 : E)) = (1 : E × E) from by ext <;> simp] at this
          exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ htop isUnit_one)
        · rintro rfl
          have := q.asIdeal.mul_mem_left (a, (0 : E)) h10
          simpa using this
      · left
        apply PrimeSpectrum.ext
        ext ⟨a, b⟩
        rw [hp₁_mem]
        constructor
        · intro hab
          have ha0 : (a, (0 : E)) ∈ q.asIdeal := by
            have := q.asIdeal.mul_mem_left ((1 : E), (0 : E)) hab
            simpa using this
          by_contra ha
          have h10' : ((1 : E), (0 : E)) ∈ q.asIdeal := by
            have := q.asIdeal.mul_mem_left (a⁻¹, (0 : E)) ha0
            simpa [ha] using this
          have htop : (1 : E × E) ∈ q.asIdeal := by
            have := q.asIdeal.add_mem h10' h01
            rwa [show ((1 : E), (0 : E)) + ((0 : E), (1 : E)) = (1 : E × E) from by ext <;> simp] at this
          exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ htop isUnit_one)
        · rintro rfl
          have := q.asIdeal.mul_mem_left ((0 : E), b) h01
          simpa using this
    · rintro (rfl | rfl)
      · exact hp₁
      · exact hp₂
  rw [hlow_eq, Set.ncard_pair hne]

private lemma chiHom_quad_sq : chiHom (cl (product quad quad)) = 2 := by
  let iso1 : (product quad quad).X ≅ Spec (.of (E ⊗[ZMod 2] E)) :=
    pullbackSpecIso (ZMod 2) E E
  let iso2 : Spec (.of (E ⊗[ZMod 2] E)) ≅ Spec (.of (E × E)) :=
    Scheme.Spec.mapIso tensorEquivProd.toRingEquiv.toCommRingCatIso.symm.op
  let isoAll : (product quad quad).X ≅ Spec (.of (E × E)) := iso1 ≪≫ iso2
  rw [chiHom_cl]
  have h := ncard_low_eq_inter_range isoAll.hom (ConcreteCategory.bijective_of_isIso isoAll.hom.base).1
  have hr : Set.range isoAll.hom = Set.univ := (ConcreteCategory.bijective_of_isIso isoAll.hom.base).2.range_eq
  rw [hr, Set.inter_univ, ncard_low_spec_prod] at h
  rw [h]
  rfl

end OMA.P_mo_240224_c2

theorem OMA.solution : type_of% @OMA.S_mo_240224_c2.main := by
  refine ⟨OMA.P_mo_240224_c2.chiHom, ?_, OMA.P_mo_240224_c2.chiHom_pt,
    OMA.P_mo_240224_c2.chiHom_quad, ?_, ?_, ?_⟩
  · intro A
    exact ⟨OMA.P_mo_240224_c2.low_finite A, OMA.P_mo_240224_c2.chiHom_cl A⟩
  · rw [OMA.P_mo_240224_c2.chiHom_quad_sq, OMA.P_mo_240224_c2.chiHom_quad]
    norm_num
  · rintro ⟨μ, g, hμpt, hμmul, hcomp⟩
    have hg1 : g 1 = 1 := by
      have := congrArg (fun f : K₀ →+ ℤ => f (cl pt)) hcomp
      simp only [AddMonoidHom.comp_apply, hμpt, OMA.P_mo_240224_c2.chiHom_pt] at this
      exact this.symm
    have hgid : ∀ z : ℤ, g z = z := by
      intro z
      have := map_zsmul g z (1 : ℤ)
      simp only [smul_eq_mul, mul_one, hg1] at this
      exact this
    have hχμ : ∀ x : K₀, OMA.P_mo_240224_c2.chiHom x = μ x := by
      intro x
      have := congrArg (fun f : K₀ →+ ℤ => f x) hcomp
      simp only [AddMonoidHom.comp_apply, hgid] at this
      exact this
    have hsq := hμmul quad quad
    rw [← hχμ, ← hχμ, OMA.P_mo_240224_c2.chiHom_quad_sq, OMA.P_mo_240224_c2.chiHom_quad] at hsq
    omega
  · rintro ⟨g, hg⟩
    let z : ℕ → ℤ := fun n => if 2 ∣ (n + 1) then 1 else 0
    have hpc : pointCounts quad = (2 : ℤ) • z := by
      ext n
      rw [OMA.P_mo_240224_c2.pointCounts_quad n]
      simp [z, Pi.smul_apply]
    have h1 := hg quad
    rw [OMA.P_mo_240224_c2.chiHom_quad, hpc, map_zsmul] at h1
    simp only [smul_eq_mul] at h1
    omega
