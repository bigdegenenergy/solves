import OMAStatements.S_mo_352463_c3

/-!
Proof of `OMA.S_mo_352463_c3.main`.

Some elementary cokernel lemmas and the `GrpCat` quotient-pair characterization build on
`mo-352463-c2`. The semi-abelian category framework (`GrpCat` and abelian categories as instances,
protomodular-implies-Malcev, direct images of normal monomorphisms, full short exactness of the
octahedral and 3 x 3 diagrams, and full short exactness of both group diagrams) is proved here.
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_352463_c3

namespace OMA.P_mo_352463_c3

section BasicExact

variable {C : Type 1} [Category.{0} C] [HasZeroMorphisms C]

private lemma cancel_cokernel {A B D T : C} {f : A ⟶ B} {q : B ⟶ D}
    (h : IsCokernel f q) {u v : D ⟶ T} (e : q ≫ u = q ≫ v) : u = v := by
  have hz : f ≫ (q ≫ v) = 0 := by rw [← Category.assoc, h.1, zero_comp]
  exact (h.2 T _ hz).unique e rfl

private lemma epi_of_isCokernel {A B D : C} {f : A ⟶ B} {q : B ⟶ D}
    (h : IsCokernel f q) : Epi q :=
  ⟨fun _ _ e => cancel_cokernel h e⟩

private lemma cancel_kernel {A B D T : C} {f : A ⟶ B} {g : B ⟶ D}
    (h : IsKernel f g) {u v : T ⟶ A} (e : u ≫ f = v ≫ f) : u = v := by
  have hz : (v ≫ f) ≫ g = 0 := by rw [Category.assoc, h.1, comp_zero]
  exact (h.2 T _ hz).unique e rfl

private lemma mono_of_isKernel {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (h : IsKernel f g) : Mono f :=
  ⟨fun _ _ e => cancel_kernel h e⟩

private lemma isRegularEpi_of_isCokernel {A B D : C} {f : A ⟶ B} {q : B ⟶ D}
    (h : IsCokernel f q) : IsRegularEpi q := by
  have hcoeq : IsColimit (Cofork.ofπ q (show f ≫ q = 0 ≫ q by simp [h.1])) :=
    Cofork.IsColimit.mk _
      (fun s => (h.2 s.pt s.π (by simpa using s.condition)).choose)
      (fun s => (h.2 s.pt s.π (by simpa using s.condition)).choose_spec.1)
      (fun s m hm => (h.2 s.pt s.π (by simpa using s.condition)).choose_spec.2 m hm)
  exact ⟨⟨Cofork.IsColimit.regularEpi hcoeq⟩⟩

private lemma isKernel_kernel_ι {B D : C} (g : B ⟶ D) [HasKernel g] :
    IsKernel (kernel.ι g) g := by
  refine ⟨kernel.condition g, fun T t ht => ?_⟩
  refine ⟨kernel.lift g t ht, kernel.lift_ι g t ht, ?_⟩
  intro u hu
  rw [← cancel_mono (kernel.ι g), hu, kernel.lift_ι]

private lemma isKernel_of_iso_comp {A A' B D : C} {u : A ⟶ B} {k : A' ⟶ B} {g : B ⟶ D}
    (w : A ⟶ A') [IsIso w] (hw : w ≫ k = u) (hk : IsKernel k g) : IsKernel u g := by
  refine ⟨by rw [← hw, Category.assoc, hk.1, comp_zero], fun T t ht => ?_⟩
  obtain ⟨a, ha, ha_uniq⟩ := hk.2 T t ht
  refine ⟨a ≫ inv w, by dsimp; rw [Category.assoc, ← hw, IsIso.inv_hom_id_assoc, ha], ?_⟩
  intro b hb
  have h1 : b ≫ w = a := ha_uniq (b ≫ w) (by dsimp; rw [Category.assoc, hw, hb])
  rw [← h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private lemma isCokernel_of_comp_iso {A B D D' : C} {f : A ⟶ B} {g : B ⟶ D} {g' : B ⟶ D'}
    (e : D ⟶ D') [IsIso e] (he : g ≫ e = g') (hg : IsCokernel f g) : IsCokernel f g' := by
  refine ⟨by rw [← he, ← Category.assoc, hg.1, zero_comp], fun T t ht => ?_⟩
  obtain ⟨u, hu, hu_uniq⟩ := hg.2 T t ht
  refine ⟨inv e ≫ u, by dsimp; rw [← he, Category.assoc, IsIso.hom_inv_id_assoc, hu], ?_⟩
  intro v hv
  have h1 : e ≫ v = u := hu_uniq (e ≫ v) (by dsimp; rw [← Category.assoc, he, hv])
  rw [← h1, IsIso.inv_hom_id_assoc]

private lemma isKernel_of_comp_mono {A B D E : C} {f : A ⟶ B} {e : B ⟶ D} {m : D ⟶ E}
    [Mono m] (h : IsKernel f (e ≫ m)) : IsKernel f e := by
  have h0 : f ≫ e = 0 := by
    rw [← cancel_mono m, Category.assoc, h.1, zero_comp]
  refine ⟨h0, fun T t ht => h.2 T t (by rw [← Category.assoc, ht, zero_comp])⟩

private lemma isCokernel_of_epi_comp {A B D E : C} {e : A ⟶ B} {m : B ⟶ D} {r : D ⟶ E}
    [Epi e] (h : IsCokernel (e ≫ m) r) : IsCokernel m r := by
  have h0 : m ≫ r = 0 := by
    rw [← cancel_epi e, ← Category.assoc, h.1, comp_zero]
  refine ⟨h0, fun T t ht => h.2 T t (by rw [Category.assoc, ht, comp_zero])⟩

private lemma isKernel_of_comp_iso_right {A B D D' : C} {f : A ⟶ B} {g : B ⟶ D} {g' : B ⟶ D'}
    (e : D ⟶ D') [IsIso e] (he : g ≫ e = g') (hg : IsKernel f g) : IsKernel f g' := by
  have : Mono e := inferInstance
  refine ⟨by rw [← he, ← Category.assoc, hg.1, zero_comp], fun T t ht => ?_⟩
  apply hg.2 T t
  rw [← cancel_mono e, Category.assoc, he, ht, zero_comp]

private lemma isCokernel_of_iso_comp_left {A A' B D : C} {f : A ⟶ B} {f' : A' ⟶ B} {g : B ⟶ D}
    (e : A ⟶ A') [IsIso e] (he : e ≫ f' = f) (hg : IsCokernel f' g) : IsCokernel f g := by
  refine ⟨by rw [← he, Category.assoc, hg.1, comp_zero], fun T t ht => ?_⟩
  apply hg.2 T t
  rw [← cancel_epi e, ← Category.assoc, he, ht, comp_zero]

private lemma shortExact_of_iso_left {A A' B D : C} {f : A ⟶ B} {f' : A' ⟶ B} {g : B ⟶ D}
    (e : A ⟶ A') [IsIso e] (he : e ≫ f' = f) (h : ShortExactSeq f' g) : ShortExactSeq f g :=
  ⟨isKernel_of_iso_comp e he h.1, isCokernel_of_iso_comp_left e he h.2⟩

private lemma shortExact_of_iso_right {A B D D' : C} {f : A ⟶ B} {g : B ⟶ D} {g' : B ⟶ D'}
    (e : D ⟶ D') [IsIso e] (he : g ≫ e = g') (h : ShortExactSeq f g) : ShortExactSeq f g' :=
  ⟨isKernel_of_comp_iso_right e he h.1, isCokernel_of_comp_iso e he h.2⟩

private lemma iso_of_isCokernel {A B P Q : C} {f : A ⟶ B} {p : B ⟶ P} {q : B ⟶ Q}
    (hp : IsCokernel f p) (hq : IsCokernel f q) : ∃! e : P ≅ Q, p ≫ e.hom = q := by
  obtain ⟨u, hu, hu_uniq⟩ := hp.2 Q q hq.1
  obtain ⟨v, hv, _⟩ := hq.2 P p hp.1
  have h1 : u ≫ v = 𝟙 P := cancel_cokernel hp (by rw [← Category.assoc, hu, hv, Category.comp_id])
  have h2 : v ≫ u = 𝟙 Q := cancel_cokernel hq (by rw [← Category.assoc, hv, hu, Category.comp_id])
  refine ⟨⟨u, v, h1, h2⟩, hu, fun e he => Iso.ext (hu_uniq e.hom he)⟩

private lemma isIso_of_isCokernel_zero {I X Q : C} {f : I ⟶ X} {e : X ⟶ Q}
    (hI : IsZero I) (he : IsCokernel f e) : IsIso e := by
  have hf : f = 0 := hI.eq_of_src f 0
  obtain ⟨u, hu, _⟩ := he.2 X (𝟙 X) (by rw [hf, zero_comp])
  have hu2 : u ≫ e = 𝟙 Q := cancel_cokernel he (by rw [← Category.assoc, hu, Category.id_comp, Category.comp_id])
  exact ⟨⟨u, hu, hu2⟩⟩

private lemma isZero_of_isCokernel_iso {I X Q : C} {f : I ⟶ X} {e : X ⟶ Q}
    [IsIso f] (he : IsCokernel f e) : IsZero Q := by
  have he0 : e = 0 := by
    calc e = inv f ≫ (f ≫ e) := by rw [IsIso.inv_hom_id_assoc]
      _ = 0 := by rw [he.1, comp_zero]
  have : Epi e := epi_of_isCokernel he
  have hid : (𝟙 Q : Q ⟶ Q) = 0 := by
    rw [← cancel_epi e, Category.comp_id, comp_zero, he0]
  exact ⟨fun X => ⟨⟨⟨0⟩, fun f => by change f = 0; rw [← Category.id_comp f, hid, zero_comp]⟩⟩,
    fun X => ⟨⟨⟨0⟩, fun f => by change f = 0; rw [← Category.comp_id f, hid, comp_zero]⟩⟩⟩

private lemma descend_cokernel {X Y Z A D T : C} {x : X ⟶ Z} {y : Y ⟶ Z}
    {p : Z ⟶ A} {r : A ⟶ D} (hp : IsCokernel x p)
    (hr : IsCokernel (y ≫ p) r) (t : Z ⟶ T) (hx : x ≫ t = 0) (hy : y ≫ t = 0) :
    ∃ w : D ⟶ T, (p ≫ r) ≫ w = t := by
  obtain ⟨u, hu, _⟩ := hp.2 T t hx
  obtain ⟨w, hw, _⟩ := hr.2 T u (by rw [Category.assoc, hu, hy])
  exact ⟨w, by rw [Category.assoc, hw, hu]⟩

private lemma interchange_cokernel {X Y Z A B D E : C} {x : X ⟶ Z} {y : Y ⟶ Z}
    {p : Z ⟶ A} {q : Z ⟶ B} {r : A ⟶ D} {s : B ⟶ E}
    (hp : IsCokernel x p) (hq : IsCokernel y q)
    (hr : IsCokernel (y ≫ p) r) (hs : IsCokernel (x ≫ q) s) :
    ∃! e : D ≅ E, (p ≫ r) ≫ e.hom = q ≫ s := by
  obtain ⟨u, hu⟩ := descend_cokernel hp hr (q ≫ s)
    (by rw [← Category.assoc, hs.1]) (by rw [← Category.assoc, hq.1, zero_comp])
  obtain ⟨v, hv⟩ := descend_cokernel hq hs (p ≫ r)
    (by rw [← Category.assoc, hr.1]) (by rw [← Category.assoc, hp.1, zero_comp])
  have h1 : u ≫ v = 𝟙 D := by
    apply cancel_cokernel hr
    apply cancel_cokernel hp
    rw [← Category.assoc p, ← Category.assoc p, ← Category.assoc, hu, hv, Category.comp_id]
  have h2 : v ≫ u = 𝟙 E := by
    apply cancel_cokernel hs
    apply cancel_cokernel hq
    rw [← Category.assoc q, ← Category.assoc q, ← Category.assoc, hv, hu, Category.comp_id]
  refine ⟨⟨u, v, h1, h2⟩, hu, fun e he => ?_⟩
  apply Iso.ext
  change e.hom = u
  apply cancel_cokernel hr
  apply cancel_cokernel hp
  rw [← Category.assoc, ← Category.assoc p r u, he, hu]

end BasicExact

section SemiAbelianTheory

variable {C : Type 1} [Category.{0} C] [SemiAbelian C] [HasZeroMorphisms C]

/-- In a semi-abelian category, every regular epimorphism is the cokernel of its kernel. -/
private lemma isCokernel_of_isRegularEpi_of_isKernel {K X Y : C} {k : K ⟶ X} {p : X ⟶ Y}
    [IsRegularEpi p] (hk : IsKernel k p) : IsCokernel k p := by
  refine ⟨hk.1, fun T t ht => ?_⟩
  let R := pullback p p
  let π₁ : R ⟶ X := pullback.fst p p
  let π₂ : R ⟶ X := pullback.snd p p
  have hR : IsKernelPair p π₁ π₂ := IsKernelPair.of_hasPullback p
  let e : equalizer (π₁ ≫ t) (π₂ ≫ t) ⟶ R := equalizer.ι (π₁ ≫ t) (π₂ ≫ t)
  let δ : X ⟶ R := pullback.lift (𝟙 X) (𝟙 X) rfl
  have hδ1 : δ ≫ π₁ = 𝟙 X := pullback.lift_fst _ _ _
  have hδ2 : δ ≫ π₂ = 𝟙 X := pullback.lift_snd _ _ _
  let j : K ⟶ R := pullback.lift 0 k (by simp [hk.1])
  have hj1 : j ≫ π₁ = 0 := pullback.lift_fst _ _ _
  have hj2 : j ≫ π₂ = k := pullback.lift_snd _ _ _
  obtain ⟨Z0, hZ0⟩ := HasZeroObject.zero (C := C)
  have hpb : IsPullback (0 : K ⟶ Z0) j (0 : Z0 ⟶ X) π₁ := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (0 : K ⟶ Z0) j (by simp [hj1])) fun s => ?_)
    have hs1 : s.snd ≫ π₁ = 0 := by rw [← s.condition]; simp
    have hs2 : (s.snd ≫ π₂) ≫ p = 0 := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs1, zero_comp]
    let u := (hk.2 s.pt (s.snd ≫ π₂) hs2).choose
    have hu : u ≫ k = s.snd ≫ π₂ := (hk.2 s.pt (s.snd ≫ π₂) hs2).choose_spec.1
    have hu_uniq := (hk.2 s.pt (s.snd ≫ π₂) hs2).choose_spec.2
    refine ⟨u, hZ0.eq_of_tgt _ _, ?_, fun {m} _ hm2 => ?_⟩
    · dsimp
      apply pullback.hom_ext
      · calc (u ≫ j) ≫ π₁ = u ≫ (j ≫ π₁) := Category.assoc _ _ _
          _ = u ≫ 0 := by rw [hj1]
          _ = 0 := comp_zero
          _ = s.snd ≫ π₁ := hs1.symm
      · calc (u ≫ j) ≫ π₂ = u ≫ (j ≫ π₂) := Category.assoc _ _ _
          _ = u ≫ k := by rw [hj2]
          _ = s.snd ≫ π₂ := hu
    · let m' : s.pt ⟶ K := m
      have hm2' : m' ≫ j = s.snd := hm2
      exact hu_uniq m' (by
        dsimp
        calc m' ≫ k = m' ≫ (j ≫ π₂) := by rw [hj2]
          _ = (m' ≫ j) ≫ π₂ := (Category.assoc _ _ _).symm
          _ = s.snd ≫ π₂ := by rw [hm2'])
  have hu : ∃ u : K ⟶ equalizer (π₁ ≫ t) (π₂ ≫ t), u ≫ e = j :=
    ⟨equalizer.lift j (by rw [← Category.assoc, hj1, zero_comp, ← Category.assoc, hj2, ht]),
      equalizer.lift_ι _ _⟩
  have hv : ∃ v : X ⟶ equalizer (π₁ ≫ t) (π₂ ≫ t), v ≫ e = δ :=
    ⟨equalizer.lift δ (by rw [← Category.assoc, hδ1, Category.id_comp, ← Category.assoc, hδ2, Category.id_comp]),
      equalizer.lift_ι _ _⟩
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  have : IsIso e :=
    Protomodular.isIso_of_splitEpi_pullback (0 : Z0 ⟶ X) π₁ δ hδ1 j (0 : K ⟶ Z0) hpb e u hu v hv
  have heq : π₁ ≫ t = π₂ ≫ t := by
    rw [← cancel_epi e]
    exact equalizer.condition (π₁ ≫ t) (π₂ ≫ t)
  have reg : RegularEpi p := IsRegularEpi.getStruct p
  have hreg : reg.left ≫ t = reg.right ≫ t := by
    let l : reg.W ⟶ R := pullback.lift reg.left reg.right reg.w
    calc reg.left ≫ t = (l ≫ π₁) ≫ t := by rw [pullback.lift_fst]
      _ = l ≫ (π₁ ≫ t) := by rw [Category.assoc]
      _ = l ≫ (π₂ ≫ t) := by rw [heq]
      _ = (l ≫ π₂) ≫ t := by rw [← Category.assoc]
      _ = reg.right ≫ t := by rw [pullback.lift_snd]
  let cof := Cofork.ofπ t hreg
  let d : Y ⟶ T := reg.isColimit.desc cof
  have hd : p ≫ d = t := reg.isColimit.fac cof WalkingParallelPair.one
  refine ⟨d, hd, fun d' hd' => ?_⟩
  have : Epi p := reg.epi
  exact (cancel_epi p).1 (hd'.trans hd.symm)

private lemma normalMonosHaveShortExactSeq : NormalMonosHaveShortExactSeq C := by
  intro A B f ⟨Z, h, hf⟩
  let F := Regular.strongEpiMonoFactorisation h
  have hker : IsKernel f F.e := isKernel_of_comp_mono (m := F.m) (by rw [F.fac]; exact hf)
  have hcok : IsCokernel f F.e := isCokernel_of_isRegularEpi_of_isKernel hker
  exact ⟨F.I, F.e, hker, hcok⟩

private lemma octahedral_thm : OctahedralAxiom C := by
  intro A B D P Q R f g p q r hp hq hr
  have : Mono f := mono_of_isKernel hp.1
  have : Mono g := mono_of_isKernel hq.1
  have : Epi p := epi_of_isCokernel hp.2
  have : Epi r := epi_of_isCokernel hr.2
  obtain ⟨u, hu, hu_uniq⟩ := hp.2.2 R (g ≫ r) (by rw [← Category.assoc, hr.1.1])
  obtain ⟨v, hv, hv_uniq⟩ := hr.2.2 Q q (by rw [Category.assoc, hq.1.1, comp_zero])
  have huv : u ≫ v = 0 := by
    apply cancel_cokernel hp.2
    rw [← Category.assoc, hu, Category.assoc, hv, hq.1.1, comp_zero]
  have hcok_uv : IsCokernel u v := by
    refine ⟨huv, fun T t ht => ?_⟩
    obtain ⟨w, hw, _⟩ := hq.2.2 T (r ≫ t) (by rw [← Category.assoc, ← hu, Category.assoc, ht, comp_zero])
    refine ⟨w, cancel_cokernel hr.2 (by rw [← Category.assoc, hv, hw]), fun z hz => ?_⟩
    apply cancel_cokernel hq.2
    rw [hw, ← hv, Category.assoc, hz]
  let kv : kernel v ⟶ R := kernel.ι v
  have hkv : IsKernel kv v := isKernel_kernel_ι v
  let w : P ⟶ kernel v := kernel.lift v u huv
  have hw : w ≫ kv = u := kernel.lift_ι v u huv
  have hpb : IsPullback (p ≫ w) g kv r := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (p ≫ w) g (by rw [Category.assoc, hw, hu])) fun s => ?_)
    have hs : s.snd ≫ q = 0 := by
      rw [← hv, ← Category.assoc, ← s.condition, Category.assoc, hkv.1, comp_zero]
    let h := (hq.1.2 s.pt s.snd hs).choose
    have hh : h ≫ g = s.snd := (hq.1.2 s.pt s.snd hs).choose_spec.1
    have hh_uniq := (hq.1.2 s.pt s.snd hs).choose_spec.2
    refine ⟨h, ?_, hh, fun {m} _ hm2 => hh_uniq m (by exact hm2)⟩
    apply (cancel_mono kv).1
    change (h ≫ (p ≫ w)) ≫ kv = s.fst ≫ kv
    calc (h ≫ (p ≫ w)) ≫ kv = h ≫ (p ≫ (w ≫ kv)) := by simp [Category.assoc]
      _ = h ≫ (p ≫ u) := by rw [hw]
      _ = h ≫ (g ≫ r) := by rw [hu]
      _ = (h ≫ g) ≫ r := (Category.assoc _ _ _).symm
      _ = s.snd ≫ r := by rw [hh]
      _ = s.fst ≫ kv := s.condition.symm
  have : IsRegularEpi r := isRegularEpi_of_isCokernel hr.2
  have : IsRegularEpi (p ≫ w) := by
    have hst := Regular.regularEpiIsStableUnderBaseChange.of_isPullback hpb.flip
      (by dsimp [MorphismProperty.regularEpi]; infer_instance)
    exact hst
  have hker_pw : IsKernel f (p ≫ w) := by
    refine ⟨by rw [← Category.assoc, hp.1.1, zero_comp], fun T t ht => ?_⟩
    have ht' : (t ≫ g) ≫ r = 0 := by
      calc (t ≫ g) ≫ r = t ≫ (g ≫ r) := Category.assoc _ _ _
        _ = t ≫ (p ≫ u) := by rw [hu]
        _ = t ≫ (p ≫ (w ≫ kv)) := by rw [hw]
        _ = (t ≫ (p ≫ w)) ≫ kv := by simp [Category.assoc]
        _ = 0 := by rw [ht, zero_comp]
    obtain ⟨a, ha, ha_uniq⟩ := hr.1.2 T (t ≫ g) ht'
    refine ⟨a, (cancel_mono g).1 (by rw [Category.assoc, ha]),
      fun b hb => ha_uniq b (by dsimp; rw [← Category.assoc, hb])⟩
  have hcok_pw : IsCokernel f (p ≫ w) := isCokernel_of_isRegularEpi_of_isKernel hker_pw
  obtain ⟨e, he, _⟩ := iso_of_isCokernel hp.2 hcok_pw
  have hwe : w = e.hom := cancel_cokernel hp.2 he.symm
  have : IsIso w := by rw [hwe]; infer_instance
  have hker_uv : IsKernel u v := isKernel_of_iso_comp w hw hkv
  refine ⟨(u, v), ⟨hu, hv, hker_uv, hcok_uv⟩, fun ⟨u', v'⟩ ⟨hu', hv', _⟩ => ?_⟩
  ext
  · exact hu_uniq u' hu'
  · exact hv_uniq v' hv'

/-- In any finitely complete protomodular category, every internal reflexive relation is an
equivalence relation (Bourn's theorem: protomodular implies Malcev). -/
private noncomputable def malcev_equivalenceRelation
    {D : Type 1} [Category.{0} D] [HasFiniteLimits D] [Protomodular D]
    {R A : D} {p₁ p₂ : R ⟶ A} (e : ReflexiveRelation p₁ p₂) : EquivalenceRelation p₁ p₂ := by
  haveI : JointlyMono₂ p₁ p₂ := e.toJointlyMono₂
  let Q := pullback p₁ p₁
  let q₁ : Q ⟶ R := pullback.fst p₁ p₁
  let q₂ : Q ⟶ R := pullback.snd p₁ p₁
  let σ₁ : R ⟶ Q := pullback.lift (𝟙 R) (𝟙 R) rfl
  have hσ₁ : σ₁ ≫ q₁ = 𝟙 R := pullback.lift_fst _ _ _
  let σ₂ : R ⟶ Q := pullback.lift (p₁ ≫ e.r) (𝟙 R) (by simp)
  have hpb_σ : IsPullback p₁ σ₂ e.r q₁ := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk p₁ σ₂ (by simp only [σ₂, q₁, pullback.lift_fst])) fun s => ?_)
    refine ⟨s.snd ≫ q₂, ?_, ?_, ?_⟩
    · dsimp
      calc (s.snd ≫ q₂) ≫ p₁ = s.snd ≫ (q₂ ≫ p₁) := Category.assoc _ _ _
        _ = s.snd ≫ (q₁ ≫ p₁) := by rw [← pullback.condition]
        _ = (s.snd ≫ q₁) ≫ p₁ := (Category.assoc _ _ _).symm
        _ = (s.fst ≫ e.r) ≫ p₁ := by rw [← s.condition]
        _ = s.fst := by simp
    · dsimp
      apply pullback.hom_ext
      · calc ((s.snd ≫ q₂) ≫ σ₂) ≫ q₁ = (s.snd ≫ q₂) ≫ (σ₂ ≫ q₁) := Category.assoc _ _ _
          _ = (s.snd ≫ q₂) ≫ (p₁ ≫ e.r) := by rw [pullback.lift_fst]
          _ = (s.snd ≫ (q₂ ≫ p₁)) ≫ e.r := by simp [Category.assoc]
          _ = (s.snd ≫ (q₁ ≫ p₁)) ≫ e.r := by rw [← pullback.condition]
          _ = ((s.snd ≫ q₁) ≫ p₁) ≫ e.r := by simp [Category.assoc]
          _ = ((s.fst ≫ e.r) ≫ p₁) ≫ e.r := by rw [← s.condition]
          _ = s.fst ≫ e.r := by simp
          _ = s.snd ≫ q₁ := s.condition
      · calc ((s.snd ≫ q₂) ≫ σ₂) ≫ q₂ = (s.snd ≫ q₂) ≫ (σ₂ ≫ q₂) := Category.assoc _ _ _
          _ = (s.snd ≫ q₂) ≫ 𝟙 R := by rw [pullback.lift_snd]
          _ = s.snd ≫ q₂ := Category.comp_id _
    · intro m _ hm2
      have hm2' : m ≫ σ₂ = s.snd := hm2
      have hσ2 : σ₂ ≫ q₂ = 𝟙 R := pullback.lift_snd _ _ _
      exact (Category.comp_id m).symm.trans
        ((congrArg (m ≫ ·) hσ2.symm).trans
          ((Category.assoc m σ₂ q₂).symm.trans (congrArg (· ≫ q₂) hm2')))
  let φ : Q ⟶ A ⨯ A := prod.lift (q₁ ≫ p₂) (q₂ ≫ p₂)
  let ι : R ⟶ A ⨯ A := prod.lift p₁ p₂
  haveI : Mono ι := ⟨fun f g h => e.right_cancellation f g
    (by calc f ≫ p₁ = f ≫ (ι ≫ prod.fst) := by rw [prod.lift_fst]
          _ = (f ≫ ι) ≫ prod.fst := (Category.assoc _ _ _).symm
          _ = (g ≫ ι) ≫ prod.fst := by rw [h]
          _ = g ≫ (ι ≫ prod.fst) := Category.assoc _ _ _
          _ = g ≫ p₁ := by rw [prod.lift_fst])
    (by calc f ≫ p₂ = f ≫ (ι ≫ prod.snd) := by rw [prod.lift_snd]
          _ = (f ≫ ι) ≫ prod.snd := (Category.assoc _ _ _).symm
          _ = (g ≫ ι) ≫ prod.snd := by rw [h]
          _ = g ≫ (ι ≫ prod.snd) := Category.assoc _ _ _
          _ = g ≫ p₂ := by rw [prod.lift_snd])⟩
  let M := pullback φ ι
  let m : M ⟶ Q := pullback.fst φ ι
  let n : M ⟶ R := pullback.snd φ ι
  haveI : Mono m := pullback.fst_of_mono
  have hu_eq : σ₂ ≫ φ = 𝟙 R ≫ ι := by
    apply prod.hom_ext
    · calc (σ₂ ≫ φ) ≫ prod.fst = σ₂ ≫ (φ ≫ prod.fst) := Category.assoc _ _ _
        _ = σ₂ ≫ (q₁ ≫ p₂) := by rw [prod.lift_fst]
        _ = (σ₂ ≫ q₁) ≫ p₂ := (Category.assoc _ _ _).symm
        _ = (p₁ ≫ e.r) ≫ p₂ := by rw [pullback.lift_fst]
        _ = p₁ := by simp
        _ = (𝟙 R ≫ ι) ≫ prod.fst := by rw [Category.id_comp, prod.lift_fst]
    · calc (σ₂ ≫ φ) ≫ prod.snd = σ₂ ≫ (φ ≫ prod.snd) := Category.assoc _ _ _
        _ = σ₂ ≫ (q₂ ≫ p₂) := by rw [prod.lift_snd]
        _ = (σ₂ ≫ q₂) ≫ p₂ := (Category.assoc _ _ _).symm
        _ = 𝟙 R ≫ p₂ := by rw [pullback.lift_snd]
        _ = (𝟙 R ≫ ι) ≫ prod.snd := by rw [Category.id_comp, Category.id_comp, prod.lift_snd]
  have hv_eq : σ₁ ≫ φ = (p₂ ≫ e.r) ≫ ι := by
    apply prod.hom_ext
    · calc (σ₁ ≫ φ) ≫ prod.fst = σ₁ ≫ (φ ≫ prod.fst) := Category.assoc _ _ _
        _ = σ₁ ≫ (q₁ ≫ p₂) := by rw [prod.lift_fst]
        _ = (σ₁ ≫ q₁) ≫ p₂ := (Category.assoc _ _ _).symm
        _ = p₂ := by rw [pullback.lift_fst, Category.id_comp]
        _ = ((p₂ ≫ e.r) ≫ ι) ≫ prod.fst := by rw [Category.assoc, prod.lift_fst, Category.assoc, e.reflexivity₁, Category.comp_id]
    · calc (σ₁ ≫ φ) ≫ prod.snd = σ₁ ≫ (φ ≫ prod.snd) := Category.assoc _ _ _
        _ = σ₁ ≫ (q₂ ≫ p₂) := by rw [prod.lift_snd]
        _ = (σ₁ ≫ q₂) ≫ p₂ := (Category.assoc _ _ _).symm
        _ = p₂ := by rw [pullback.lift_snd, Category.id_comp]
        _ = ((p₂ ≫ e.r) ≫ ι) ≫ prod.snd := by rw [Category.assoc, prod.lift_snd, Category.assoc, e.reflexivity₂, Category.comp_id]
  let u : R ⟶ M := pullback.lift σ₂ (𝟙 R) hu_eq
  let v : R ⟶ M := pullback.lift σ₁ (p₂ ≫ e.r) hv_eq
  haveI : IsIso m :=
    Protomodular.isIso_of_splitEpi_pullback e.r q₁ σ₁ hσ₁ σ₂ p₁ hpb_σ m u
      (pullback.lift_fst _ _ _) v (pullback.lift_fst _ _ _)
  let d : Q ⟶ R := inv m ≫ n
  have hd_eq : d ≫ ι = φ := by rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  have hd1 : d ≫ p₁ = q₁ ≫ p₂ := by
    calc d ≫ p₁ = d ≫ (ι ≫ prod.fst) := by rw [prod.lift_fst]
      _ = (d ≫ ι) ≫ prod.fst := (Category.assoc _ _ _).symm
      _ = φ ≫ prod.fst := by rw [hd_eq]
      _ = q₁ ≫ p₂ := prod.lift_fst _ _
  have hd2 : d ≫ p₂ = q₂ ≫ p₂ := by
    calc d ≫ p₂ = d ≫ (ι ≫ prod.snd) := by rw [prod.lift_snd]
      _ = (d ≫ ι) ≫ prod.snd := (Category.assoc _ _ _).symm
      _ = φ ≫ prod.snd := by rw [hd_eq]
      _ = q₂ ≫ p₂ := prod.lift_snd _ _
  let sym : R ⟶ R := pullback.lift (𝟙 R) (p₁ ≫ e.r) (by simp) ≫ d
  have hsym1 : sym ≫ p₁ = p₂ := by
    calc sym ≫ p₁ = pullback.lift (𝟙 R) (p₁ ≫ e.r) (by simp) ≫ (d ≫ p₁) := Category.assoc _ _ _
      _ = pullback.lift (𝟙 R) (p₁ ≫ e.r) (by simp) ≫ (q₁ ≫ p₂) := by rw [hd1]
      _ = (pullback.lift (𝟙 R) (p₁ ≫ e.r) (by simp) ≫ q₁) ≫ p₂ := (Category.assoc _ _ _).symm
      _ = p₂ := by rw [pullback.lift_fst, Category.id_comp]
  have hsym2 : sym ≫ p₂ = p₁ := by
    calc sym ≫ p₂ = pullback.lift (𝟙 R) (p₁ ≫ e.r) (by simp) ≫ (d ≫ p₂) := Category.assoc _ _ _
      _ = pullback.lift (𝟙 R) (p₁ ≫ e.r) (by simp) ≫ (q₂ ≫ p₂) := by rw [hd2]
      _ = (pullback.lift (𝟙 R) (p₁ ≫ e.r) (by simp) ≫ q₂) ≫ p₂ := (Category.assoc _ _ _).symm
      _ = (p₁ ≫ e.r) ≫ p₂ := by rw [pullback.lift_snd]
      _ = p₁ := by simp
  let c : PullbackCone p₂ p₁ := PullbackCone.mk (pullback.fst p₂ p₁) (pullback.snd p₂ p₁) pullback.condition
  let hc : IsLimit c := pullbackIsPullback p₂ p₁
  let trans_map : c.pt ⟶ R :=
    pullback.lift (c.fst ≫ sym) c.snd (by simp [Category.assoc, hsym1, c.condition]) ≫ d
  have htr1 : trans_map ≫ p₁ = c.fst ≫ p₁ := by
    calc trans_map ≫ p₁ = pullback.lift (c.fst ≫ sym) c.snd _ ≫ (d ≫ p₁) := Category.assoc _ _ _
      _ = pullback.lift (c.fst ≫ sym) c.snd _ ≫ (q₁ ≫ p₂) := by rw [hd1]
      _ = (pullback.lift (c.fst ≫ sym) c.snd _ ≫ q₁) ≫ p₂ := (Category.assoc _ _ _).symm
      _ = (c.fst ≫ sym) ≫ p₂ := by rw [pullback.lift_fst]
      _ = c.fst ≫ (sym ≫ p₂) := Category.assoc _ _ _
      _ = c.fst ≫ p₁ := by rw [hsym2]
  have htr2 : trans_map ≫ p₂ = c.snd ≫ p₂ := by
    calc trans_map ≫ p₂ = pullback.lift (c.fst ≫ sym) c.snd _ ≫ (d ≫ p₂) := Category.assoc _ _ _
      _ = pullback.lift (c.fst ≫ sym) c.snd _ ≫ (q₂ ≫ p₂) := by rw [hd2]
      _ = (pullback.lift (c.fst ≫ sym) c.snd _ ≫ q₂) ≫ p₂ := (Category.assoc _ _ _).symm
      _ = c.snd ≫ p₂ := by rw [pullback.lift_snd]
  exact
    { toReflexiveRelation := e
      s := sym
      symmetry₁ := hsym1
      symmetry₂ := hsym2
      c := c
      isLimit := hc
      t := trans_map
      transitivity₁ := htr1
      transitivity₂ := htr2 }

private lemma strongEpi_diagonal_lift {D : Type 1} [Category.{0} D]
    {A B X Y : D} (e : A ⟶ B) [StrongEpi e] (m : X ⟶ Y) [Mono m]
    (f : A ⟶ X) (g : B ⟶ Y) (h : f ≫ m = e ≫ g) :
    ∃ l : B ⟶ X, e ≫ l = f ∧ l ≫ m = g := by
  have sq : CommSq f e m g := ⟨h⟩
  have : HasLiftingProperty e m := StrongEpi.llp m
  have : sq.HasLift := HasLiftingProperty.sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private lemma isIso_of_strongEpi_factor {D : Type 1} [Category.{0} D]
    {A B E : D} (e : A ⟶ E) [StrongEpi e] (a : A ⟶ B) (w : B ⟶ E) [Mono w]
    (h : a ≫ w = e) : IsIso w := by
  obtain ⟨l, _, hl2⟩ := strongEpi_diagonal_lift e w a (𝟙 E) (by rw [h, Category.comp_id])
  have hl1 : w ≫ l = 𝟙 B := by
    rw [← cancel_mono w, Category.assoc, hl2, Category.comp_id, Category.id_comp]
  exact ⟨⟨l, hl1, hl2⟩⟩

/-- Direct image of a normal monomorphism along a regular epimorphism in a semi-abelian category:
constructs the bottom-right quotient `Q` and `r : Z_X ⟶ Q` such that `ShortExactSeq m_Y r` and
`IsCokernel (y ≫ p) r`. -/
private lemma directImage_normal {X Y Z Z_X Z_Y Y' : C}
    {x : X ⟶ Z} {p : Z ⟶ Z_X} {y : Y ⟶ Z} {q : Z ⟶ Z_Y}
    {e_Y : Y ⟶ Y'} {m_Y : Y' ⟶ Z_X}
    (hx : ShortExactSeq x p) (hy : ShortExactSeq y q)
    [IsRegularEpi e_Y] [Mono m_Y] (hfac : e_Y ≫ m_Y = y ≫ p) :
    ∃ (Q : C) (r : Z_X ⟶ Q), IsCokernel (y ≫ p) r ∧ ShortExactSeq m_Y r := by
  have : IsRegularEpi p := isRegularEpi_of_isCokernel hx.2
  have : IsRegularEpi q := isRegularEpi_of_isCokernel hy.2
  have : Epi e_Y := inferInstance
  -- Step 1: Image S of the kernel pair R_q of q under p x p
  let R_q := pullback q q
  let q₁ : R_q ⟶ Z := pullback.fst q q
  let q₂ : R_q ⟶ Z := pullback.snd q q
  let φ : R_q ⟶ Z_X ⨯ Z_X := prod.lift (q₁ ≫ p) (q₂ ≫ p)
  let FS := Regular.strongEpiMonoFactorisation φ
  let S := FS.I
  let e_R : R_q ⟶ S := FS.e
  let ι_S : S ⟶ Z_X ⨯ Z_X := FS.m
  have : IsRegularEpi e_R := inferInstance
  have : Mono ι_S := inferInstance
  let s₁ : S ⟶ Z_X := ι_S ≫ prod.fst
  let s₂ : S ⟶ Z_X := ι_S ≫ prod.snd
  have hs_jm : JointlyMono₂ s₁ s₂ := ⟨fun _ f g h1 h2 => by
    rw [← cancel_mono ι_S]
    apply prod.hom_ext
    · simpa [s₁, Category.assoc] using h1
    · simpa [s₂, Category.assoc] using h2⟩
  let δ_q : Z ⟶ R_q := pullback.lift (𝟙 Z) (𝟙 Z) rfl
  have hdiag : (δ_q ≫ e_R) ≫ ι_S = p ≫ prod.lift (𝟙 Z_X) (𝟙 Z_X) := by
    rw [Category.assoc, FS.fac]
    apply prod.hom_ext
    · calc (δ_q ≫ φ) ≫ prod.fst = δ_q ≫ (φ ≫ prod.fst) := Category.assoc _ _ _
        _ = δ_q ≫ (q₁ ≫ p) := by rw [prod.lift_fst]
        _ = (δ_q ≫ q₁) ≫ p := (Category.assoc _ _ _).symm
        _ = p := by rw [pullback.lift_fst, Category.id_comp]
        _ = (p ≫ prod.lift (𝟙 Z_X) (𝟙 Z_X)) ≫ prod.fst := by rw [Category.assoc, prod.lift_fst, Category.comp_id]
    · calc (δ_q ≫ φ) ≫ prod.snd = δ_q ≫ (φ ≫ prod.snd) := Category.assoc _ _ _
        _ = δ_q ≫ (q₂ ≫ p) := by rw [prod.lift_snd]
        _ = (δ_q ≫ q₂) ≫ p := (Category.assoc _ _ _).symm
        _ = p := by rw [pullback.lift_snd, Category.id_comp]
        _ = (p ≫ prod.lift (𝟙 Z_X) (𝟙 Z_X)) ≫ prod.snd := by rw [Category.assoc, prod.lift_snd, Category.comp_id]
  obtain ⟨δ_S, _, hδ_S⟩ := strongEpi_diagonal_lift p ι_S (δ_q ≫ e_R) (prod.lift (𝟙 Z_X) (𝟙 Z_X)) hdiag
  let reflS : ReflexiveRelation s₁ s₂ :=
    { toJointlyMono₂ := hs_jm
      r := δ_S
      reflexivity₁ := by
        calc δ_S ≫ s₁ = (δ_S ≫ ι_S) ≫ prod.fst := (Category.assoc _ _ _).symm
          _ = prod.lift (𝟙 Z_X) (𝟙 Z_X) ≫ prod.fst := by rw [hδ_S]
          _ = 𝟙 Z_X := prod.lift_fst _ _
      reflexivity₂ := by
        calc δ_S ≫ s₂ = (δ_S ≫ ι_S) ≫ prod.snd := (Category.assoc _ _ _).symm
          _ = prod.lift (𝟙 Z_X) (𝟙 Z_X) ≫ prod.snd := by rw [hδ_S]
          _ = 𝟙 Z_X := prod.lift_snd _ _ }
  have : IsEquivalenceRelation s₁ s₂ := (malcev_equivalenceRelation reflS).isEquivalenceRelation
  obtain ⟨effS⟩ := (BarrExact.isEffective s₁ s₂).nonempty_effectiveEquivalenceRelation
  let Q := effS.B
  let r : Z_X ⟶ Q := effS.π
  have hcoeq_r : IsColimit (Cofork.ofπ r effS.isPushout.w) := effS.isCoequalizer
  have he_R1 : e_R ≫ s₁ = q₁ ≫ p := by
    calc e_R ≫ s₁ = (e_R ≫ ι_S) ≫ prod.fst := (Category.assoc _ _ _).symm
      _ = φ ≫ prod.fst := by rw [FS.fac]
      _ = q₁ ≫ p := prod.lift_fst _ _
  have he_R2 : e_R ≫ s₂ = q₂ ≫ p := by
    calc e_R ≫ s₂ = (e_R ≫ ι_S) ≫ prod.snd := (Category.assoc _ _ _).symm
      _ = φ ≫ prod.snd := by rw [FS.fac]
      _ = q₂ ≫ p := prod.lift_snd _ _
  -- Step 2: Prove IsCokernel (y ≫ p) r (hence IsCokernel m_Y r)
  let j_Y : Y ⟶ R_q := pullback.lift y 0 (by simp [hy.1.1])
  have hyp_r : (y ≫ p) ≫ r = 0 := by
    have h1 : (j_Y ≫ e_R) ≫ s₁ = y ≫ p := by
      calc (j_Y ≫ e_R) ≫ s₁ = j_Y ≫ (e_R ≫ s₁) := Category.assoc _ _ _
        _ = j_Y ≫ (q₁ ≫ p) := by rw [he_R1]
        _ = (j_Y ≫ q₁) ≫ p := (Category.assoc _ _ _).symm
        _ = y ≫ p := by rw [pullback.lift_fst]
    have h2 : (j_Y ≫ e_R) ≫ s₂ = 0 := by
      calc (j_Y ≫ e_R) ≫ s₂ = j_Y ≫ (e_R ≫ s₂) := Category.assoc _ _ _
        _ = j_Y ≫ (q₂ ≫ p) := by rw [he_R2]
        _ = (j_Y ≫ q₂) ≫ p := (Category.assoc _ _ _).symm
        _ = 0 ≫ p := by rw [pullback.lift_snd]
        _ = 0 := zero_comp
    calc (y ≫ p) ≫ r = ((j_Y ≫ e_R) ≫ s₁) ≫ r := by rw [h1]
      _ = (j_Y ≫ e_R) ≫ (s₁ ≫ r) := by rw [Category.assoc]
      _ = (j_Y ≫ e_R) ≫ (s₂ ≫ r) := by rw [effS.isPushout.w]
      _ = ((j_Y ≫ e_R) ≫ s₂) ≫ r := by rw [← Category.assoc]
      _ = 0 := by rw [h2, zero_comp]
  have hcok_yp : IsCokernel (y ≫ p) r := by
    refine ⟨hyp_r, fun T t ht => ?_⟩
    obtain ⟨t', ht', _⟩ := hy.2.2 T (p ≫ t) (by rw [← Category.assoc, ht])
    have hst : s₁ ≫ t = s₂ ≫ t := by
      apply (cancel_epi e_R).1
      calc e_R ≫ (s₁ ≫ t) = (e_R ≫ s₁) ≫ t := (Category.assoc _ _ _).symm
        _ = (q₁ ≫ p) ≫ t := by rw [he_R1]
        _ = q₁ ≫ (p ≫ t) := Category.assoc _ _ _
        _ = q₁ ≫ (q ≫ t') := by rw [ht']
        _ = (q₁ ≫ q) ≫ t' := (Category.assoc _ _ _).symm
        _ = (q₂ ≫ q) ≫ t' := by rw [pullback.condition]
        _ = q₂ ≫ (q ≫ t') := Category.assoc _ _ _
        _ = q₂ ≫ (p ≫ t) := by rw [ht']
        _ = (q₂ ≫ p) ≫ t := (Category.assoc _ _ _).symm
        _ = (e_R ≫ s₂) ≫ t := by rw [he_R2]
        _ = e_R ≫ (s₂ ≫ t) := Category.assoc _ _ _
    let cof := Cofork.ofπ t hst
    have hfac_cof : r ≫ hcoeq_r.desc cof = t := hcoeq_r.fac cof WalkingParallelPair.one
    refine ⟨hcoeq_r.desc cof, hfac_cof, fun u hu => ?_⟩
    have : IsRegularEpi r := inferInstance
    have : Epi r := inferInstance
    exact (cancel_epi r).1 (hu.trans hfac_cof.symm)
  have hcok_mY : IsCokernel m_Y r := isCokernel_of_epi_comp (e := e_Y) (by rw [hfac]; exact hcok_yp)
  -- Step 3: Relational composite M = R_p o R_q and proof that M is the kernel pair of p ≫ r
  let R_p := pullback p p
  let p₁ : R_p ⟶ Z := pullback.fst p p
  let p₂ : R_p ⟶ Z := pullback.snd p p
  let δ_p : Z ⟶ R_p := pullback.lift (𝟙 Z) (𝟙 Z) rfl
  let W := pullback p₂ q₁
  let w_p : W ⟶ R_p := pullback.fst p₂ q₁
  let w_q : W ⟶ R_q := pullback.snd p₂ q₁
  let ψ : W ⟶ Z ⨯ Z := prod.lift (w_p ≫ p₁) (w_q ≫ q₂)
  let FM := Regular.strongEpiMonoFactorisation ψ
  let M := FM.I
  let e_W : W ⟶ M := FM.e
  let ι_M : M ⟶ Z ⨯ Z := FM.m
  have : IsRegularEpi e_W := inferInstance
  have : Mono ι_M := inferInstance
  let m₁ : M ⟶ Z := ι_M ≫ prod.fst
  let m₂ : M ⟶ Z := ι_M ≫ prod.snd
  have hm_jm : JointlyMono₂ m₁ m₂ := ⟨fun _ f g h1 h2 => by
    rw [← cancel_mono ι_M]
    apply prod.hom_ext
    · simpa [m₁, Category.assoc] using h1
    · simpa [m₂, Category.assoc] using h2⟩
  have he_W1 : e_W ≫ m₁ = w_p ≫ p₁ := by
    calc e_W ≫ m₁ = (e_W ≫ ι_M) ≫ prod.fst := (Category.assoc _ _ _).symm
      _ = ψ ≫ prod.fst := by rw [FM.fac]
      _ = w_p ≫ p₁ := prod.lift_fst _ _
  have he_W2 : e_W ≫ m₂ = w_q ≫ q₂ := by
    calc e_W ≫ m₂ = (e_W ≫ ι_M) ≫ prod.snd := (Category.assoc _ _ _).symm
      _ = ψ ≫ prod.snd := by rw [FM.fac]
      _ = w_q ≫ q₂ := prod.lift_snd _ _
  let δ_W : Z ⟶ W := pullback.lift δ_p δ_q (by rw [pullback.lift_snd, pullback.lift_fst])
  let reflM : ReflexiveRelation m₁ m₂ :=
    { toJointlyMono₂ := hm_jm
      r := δ_W ≫ e_W
      reflexivity₁ := by
        calc (δ_W ≫ e_W) ≫ m₁ = δ_W ≫ (e_W ≫ m₁) := Category.assoc _ _ _
          _ = δ_W ≫ (w_p ≫ p₁) := by rw [he_W1]
          _ = (δ_W ≫ w_p) ≫ p₁ := (Category.assoc _ _ _).symm
          _ = δ_p ≫ p₁ := by rw [pullback.lift_fst]
          _ = 𝟙 Z := pullback.lift_fst _ _ _
      reflexivity₂ := by
        calc (δ_W ≫ e_W) ≫ m₂ = δ_W ≫ (e_W ≫ m₂) := Category.assoc _ _ _
          _ = δ_W ≫ (w_q ≫ q₂) := by rw [he_W2]
          _ = (δ_W ≫ w_q) ≫ q₂ := (Category.assoc _ _ _).symm
          _ = δ_q ≫ q₂ := by rw [pullback.lift_snd]
          _ = 𝟙 Z := pullback.lift_snd _ _ _ }
  have : IsEquivalenceRelation m₁ m₂ := (malcev_equivalenceRelation reflM).isEquivalenceRelation
  obtain ⟨effM⟩ := (BarrExact.isEffective m₁ m₂).nonempty_effectiveEquivalenceRelation
  -- Show R_p and R_q factor through M, so effM.π factors through p ≫ r
  let inc_Rp : R_p ⟶ W := pullback.lift (𝟙 R_p) (p₂ ≫ δ_q) (by rw [Category.id_comp, Category.assoc, pullback.lift_fst, Category.comp_id])
  have hRp_eq : p₁ ≫ effM.π = p₂ ≫ effM.π := by
    have h1 : (inc_Rp ≫ e_W) ≫ m₁ = p₁ := by
      calc (inc_Rp ≫ e_W) ≫ m₁ = inc_Rp ≫ (e_W ≫ m₁) := Category.assoc _ _ _
        _ = inc_Rp ≫ (w_p ≫ p₁) := by rw [he_W1]
        _ = (inc_Rp ≫ w_p) ≫ p₁ := (Category.assoc _ _ _).symm
        _ = p₁ := by rw [pullback.lift_fst, Category.id_comp]
    have h2 : (inc_Rp ≫ e_W) ≫ m₂ = p₂ := by
      calc (inc_Rp ≫ e_W) ≫ m₂ = inc_Rp ≫ (e_W ≫ m₂) := Category.assoc _ _ _
        _ = inc_Rp ≫ (w_q ≫ q₂) := by rw [he_W2]
        _ = (inc_Rp ≫ w_q) ≫ q₂ := (Category.assoc _ _ _).symm
        _ = (p₂ ≫ δ_q) ≫ q₂ := by rw [pullback.lift_snd]
        _ = p₂ ≫ (δ_q ≫ q₂) := Category.assoc _ _ _
        _ = p₂ := by rw [pullback.lift_snd, Category.comp_id]
    calc p₁ ≫ effM.π = ((inc_Rp ≫ e_W) ≫ m₁) ≫ effM.π := by rw [h1]
      _ = (inc_Rp ≫ e_W) ≫ (m₁ ≫ effM.π) := by rw [Category.assoc]
      _ = (inc_Rp ≫ e_W) ≫ (m₂ ≫ effM.π) := by rw [effM.isPushout.w]
      _ = ((inc_Rp ≫ e_W) ≫ m₂) ≫ effM.π := by rw [← Category.assoc]
      _ = p₂ ≫ effM.π := by rw [h2]
  let inc_Rq : R_q ⟶ W := pullback.lift (q₁ ≫ δ_p) (𝟙 R_q) (by rw [Category.id_comp, Category.assoc, pullback.lift_snd, Category.comp_id])
  have hRq_eq : q₁ ≫ effM.π = q₂ ≫ effM.π := by
    have h1 : (inc_Rq ≫ e_W) ≫ m₁ = q₁ := by
      calc (inc_Rq ≫ e_W) ≫ m₁ = inc_Rq ≫ (e_W ≫ m₁) := Category.assoc _ _ _
        _ = inc_Rq ≫ (w_p ≫ p₁) := by rw [he_W1]
        _ = (inc_Rq ≫ w_p) ≫ p₁ := (Category.assoc _ _ _).symm
        _ = (q₁ ≫ δ_p) ≫ p₁ := by rw [pullback.lift_fst]
        _ = q₁ ≫ (δ_p ≫ p₁) := Category.assoc _ _ _
        _ = q₁ := by rw [pullback.lift_fst, Category.comp_id]
    have h2 : (inc_Rq ≫ e_W) ≫ m₂ = q₂ := by
      calc (inc_Rq ≫ e_W) ≫ m₂ = inc_Rq ≫ (e_W ≫ m₂) := Category.assoc _ _ _
        _ = inc_Rq ≫ (w_q ≫ q₂) := by rw [he_W2]
        _ = (inc_Rq ≫ w_q) ≫ q₂ := (Category.assoc _ _ _).symm
        _ = q₂ := by rw [pullback.lift_snd, Category.id_comp]
    calc q₁ ≫ effM.π = ((inc_Rq ≫ e_W) ≫ m₁) ≫ effM.π := by rw [h1]
      _ = (inc_Rq ≫ e_W) ≫ (m₁ ≫ effM.π) := by rw [Category.assoc]
      _ = (inc_Rq ≫ e_W) ≫ (m₂ ≫ effM.π) := by rw [effM.isPushout.w]
      _ = ((inc_Rq ≫ e_W) ≫ m₂) ≫ effM.π := by rw [← Category.assoc]
      _ = q₂ ≫ effM.π := by rw [h2]
  let j_X : X ⟶ R_p := pullback.lift x 0 (by simp [hx.1.1])
  have hx_πM : x ≫ effM.π = 0 := by
    calc x ≫ effM.π = (j_X ≫ p₁) ≫ effM.π := by rw [pullback.lift_fst]
      _ = j_X ≫ (p₁ ≫ effM.π) := by rw [Category.assoc]
      _ = j_X ≫ (p₂ ≫ effM.π) := by rw [hRp_eq]
      _ = (j_X ≫ p₂) ≫ effM.π := by rw [← Category.assoc]
      _ = 0 ≫ effM.π := by rw [pullback.lift_snd]
      _ = 0 := zero_comp
  obtain ⟨u1, hu1, _⟩ := hx.2.2 effM.B effM.π hx_πM
  have hy_πM : y ≫ effM.π = 0 := by
    calc y ≫ effM.π = (j_Y ≫ q₁) ≫ effM.π := by rw [pullback.lift_fst]
      _ = j_Y ≫ (q₁ ≫ effM.π) := by rw [Category.assoc]
      _ = j_Y ≫ (q₂ ≫ effM.π) := by rw [hRq_eq]
      _ = (j_Y ≫ q₂) ≫ effM.π := by rw [← Category.assoc]
      _ = 0 ≫ effM.π := by rw [pullback.lift_snd]
      _ = 0 := zero_comp
  obtain ⟨u2, hu2, _⟩ := hcok_yp.2 effM.B u1 (by rw [Category.assoc, hu1, hy_πM])
  have hπM_fac : effM.π = (p ≫ r) ≫ u2 := by rw [Category.assoc, hu2, hu1]
  have hm_pr : m₁ ≫ (p ≫ r) = m₂ ≫ (p ≫ r) := by
    apply (cancel_epi e_W).1
    calc e_W ≫ (m₁ ≫ (p ≫ r)) = (e_W ≫ m₁) ≫ (p ≫ r) := (Category.assoc _ _ _).symm
      _ = (w_p ≫ p₁) ≫ (p ≫ r) := by rw [he_W1]
      _ = w_p ≫ (p₁ ≫ p) ≫ r := by simp [Category.assoc]
      _ = w_p ≫ (p₂ ≫ p) ≫ r := by rw [pullback.condition]
      _ = (w_p ≫ p₂) ≫ (p ≫ r) := by simp [Category.assoc]
      _ = (w_q ≫ q₁) ≫ (p ≫ r) := by rw [pullback.condition]
      _ = w_q ≫ (q₁ ≫ p) ≫ r := by simp [Category.assoc]
      _ = w_q ≫ (e_R ≫ s₁) ≫ r := by rw [he_R1]
      _ = w_q ≫ e_R ≫ (s₁ ≫ r) := by simp [Category.assoc]
      _ = w_q ≫ e_R ≫ (s₂ ≫ r) := by rw [effS.isPushout.w]
      _ = w_q ≫ (e_R ≫ s₂) ≫ r := by simp [Category.assoc]
      _ = w_q ≫ (q₂ ≫ p) ≫ r := by rw [he_R2]
      _ = (w_q ≫ q₂) ≫ (p ≫ r) := by simp [Category.assoc]
      _ = (e_W ≫ m₂) ≫ (p ≫ r) := by rw [he_W2]
      _ = e_W ≫ (m₂ ≫ (p ≫ r)) := Category.assoc _ _ _
  have hkp_pr : IsKernelPair (p ≫ r) m₁ m₂ := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk m₁ m₂ hm_pr) fun s => ?_)
    have hs : s.fst ≫ effM.π = s.snd ≫ effM.π := by
      rw [hπM_fac, ← Category.assoc, s.condition, Category.assoc]
    refine ⟨effM.isKernelPair.lift s.fst s.snd hs,
      effM.isKernelPair.lift_fst _ _ _,
      effM.isKernelPair.lift_snd _ _ _,
      fun {l} hl1 hl2 =>
        have hl1' : l ≫ m₁ = s.fst := hl1
        have hl2' : l ≫ m₂ = s.snd := hl2
        effM.isKernelPair.hom_ext
          (hl1'.trans (effM.isKernelPair.lift_fst _ _ _).symm)
          (hl2'.trans (effM.isKernelPair.lift_snd _ _ _).symm)⟩
  -- Step 4: Prove IsKernel m_Y r by lifting along F = pullback e_W j_M
  let kr : kernel r ⟶ Z_X := kernel.ι r
  have hkr : IsKernel kr r := isKernel_kernel_ι r
  let kpr : kernel (p ≫ r) ⟶ Z := kernel.ι (p ≫ r)
  let p_K : kernel (p ≫ r) ⟶ kernel r := kernel.lift r (kpr ≫ p) (by rw [Category.assoc, kernel.condition])
  have hp_K : p_K ≫ kr = kpr ≫ p := kernel.lift_ι _ _ _
  have hpb_K : IsPullback p_K kpr kr p := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk p_K kpr hp_K) fun s => ?_)
    have hs : s.snd ≫ (p ≫ r) = 0 := by
      rw [← Category.assoc, ← s.condition, Category.assoc, hkr.1, comp_zero]
    refine ⟨kernel.lift (p ≫ r) s.snd hs, ?_, kernel.lift_ι _ _ _, fun {l} _ hl2 => ?_⟩
    · apply (cancel_mono kr).1
      change (kernel.lift (p ≫ r) s.snd hs ≫ p_K) ≫ kr = s.fst ≫ kr
      calc (kernel.lift (p ≫ r) s.snd hs ≫ p_K) ≫ kr = kernel.lift (p ≫ r) s.snd hs ≫ (p_K ≫ kr) := Category.assoc _ _ _
        _ = kernel.lift (p ≫ r) s.snd hs ≫ (kpr ≫ p) := by rw [hp_K]
        _ = (kernel.lift (p ≫ r) s.snd hs ≫ kpr) ≫ p := (Category.assoc _ _ _).symm
        _ = s.snd ≫ p := by rw [kernel.lift_ι]
        _ = s.fst ≫ kr := s.condition.symm
    · have hl2' : l ≫ kpr = s.snd := hl2
      exact (cancel_mono kpr).1 (hl2'.trans (kernel.lift_ι _ _ _).symm)
  have : IsRegularEpi p_K := by
    have hst := Regular.regularEpiIsStableUnderBaseChange.of_isPullback hpb_K.flip
      (by dsimp [MorphismProperty.regularEpi]; infer_instance)
    exact hst
  let j_M : kernel (p ≫ r) ⟶ M := hkp_pr.lift kpr 0 (by simp [kpr, kernel.condition])
  have hj_M1 : j_M ≫ m₁ = kpr := hkp_pr.lift_fst _ _ _
  have hj_M2 : j_M ≫ m₂ = 0 := hkp_pr.lift_snd _ _ _
  let F := pullback e_W j_M
  let f_W : F ⟶ W := pullback.fst e_W j_M
  let f_K : F ⟶ kernel (p ≫ r) := pullback.snd e_W j_M
  have : IsRegularEpi f_K := inferInstance
  have hq_zero : (f_W ≫ w_q ≫ q₁) ≫ q = 0 := by
    calc (f_W ≫ w_q ≫ q₁) ≫ q = f_W ≫ w_q ≫ (q₁ ≫ q) := by simp [Category.assoc]
      _ = f_W ≫ w_q ≫ (q₂ ≫ q) := by rw [pullback.condition]
      _ = f_W ≫ (e_W ≫ m₂) ≫ q := by rw [he_W2]; simp [Category.assoc]
      _ = (f_W ≫ e_W) ≫ m₂ ≫ q := by simp [Category.assoc]
      _ = (f_K ≫ j_M) ≫ m₂ ≫ q := by rw [pullback.condition]
      _ = f_K ≫ (j_M ≫ m₂) ≫ q := by simp [Category.assoc]
      _ = 0 := by rw [hj_M2, zero_comp, comp_zero]
  obtain ⟨α, hα, _⟩ := hy.1.2 F (f_W ≫ w_q ≫ q₁) hq_zero
  let w_Y : Y' ⟶ kernel r := kernel.lift r m_Y hcok_mY.1
  have hw_Y : w_Y ≫ kr = m_Y := kernel.lift_ι _ _ _
  have : Mono w_Y := mono_of_mono_fac hw_Y
  have hcomp : (α ≫ e_Y) ≫ w_Y = f_K ≫ p_K := by
    apply (cancel_mono kr).1
    calc ((α ≫ e_Y) ≫ w_Y) ≫ kr = α ≫ (e_Y ≫ (w_Y ≫ kr)) := by simp [Category.assoc]
      _ = α ≫ (e_Y ≫ m_Y) := by rw [hw_Y]
      _ = α ≫ (y ≫ p) := by rw [hfac]
      _ = (α ≫ y) ≫ p := by rw [Category.assoc]
      _ = (f_W ≫ w_q ≫ q₁) ≫ p := by rw [hα]
      _ = f_W ≫ (w_q ≫ q₁) ≫ p := by simp [Category.assoc]
      _ = f_W ≫ (w_p ≫ p₂) ≫ p := by rw [← pullback.condition]
      _ = f_W ≫ w_p ≫ (p₂ ≫ p) := by simp [Category.assoc]
      _ = f_W ≫ w_p ≫ (p₁ ≫ p) := by rw [← pullback.condition]
      _ = (f_W ≫ (w_p ≫ p₁)) ≫ p := by simp [Category.assoc]
      _ = (f_W ≫ (e_W ≫ m₁)) ≫ p := by rw [he_W1]
      _ = ((f_W ≫ e_W) ≫ m₁) ≫ p := by simp [Category.assoc]
      _ = ((f_K ≫ j_M) ≫ m₁) ≫ p := by rw [pullback.condition]
      _ = (f_K ≫ (j_M ≫ m₁)) ≫ p := by simp [Category.assoc]
      _ = (f_K ≫ kpr) ≫ p := by rw [hj_M1]
      _ = f_K ≫ (kpr ≫ p) := by simp [Category.assoc]
      _ = f_K ≫ (p_K ≫ kr) := by rw [hp_K]
      _ = (f_K ≫ p_K) ≫ kr := by simp [Category.assoc]
  have : StrongEpi (f_K ≫ p_K) := strongEpi_comp f_K p_K
  have : IsIso w_Y := isIso_of_strongEpi_factor (f_K ≫ p_K) (α ≫ e_Y) w_Y hcomp
  have hker_mY : IsKernel m_Y r := isKernel_of_iso_comp w_Y hw_Y hkr
  exact ⟨Q, r, hcok_yp, hker_mY, hcok_mY⟩

private lemma threeByThree_thm : ThreeByThree C := by
  intro X Y Z Z_X Z_Y I x p y q i_X i_Y hx hy hpb
  have : Mono x := mono_of_isKernel hx.1
  have : Mono y := mono_of_isKernel hy.1
  have : Epi p := epi_of_isCokernel hx.2
  have : Epi q := epi_of_isCokernel hy.2
  -- Top-left kernels
  have hker_iX : IsKernel i_X (x ≫ q) := by
    refine ⟨by rw [← Category.assoc, hpb.w, Category.assoc, hy.1.1, comp_zero], fun T t ht => ?_⟩
    obtain ⟨b, hb, _⟩ := hy.1.2 T (t ≫ x) (by rw [Category.assoc, ht])
    refine ⟨hpb.lift t b hb.symm, hpb.lift_fst _ _ _, fun u hu => hpb.hom_ext
      (by rw [hu, hpb.lift_fst])
      ((cancel_mono y).1 <| by
        calc (u ≫ i_Y) ≫ y = u ≫ (i_Y ≫ y) := Category.assoc _ _ _
          _ = u ≫ (i_X ≫ x) := by rw [hpb.w]
          _ = (u ≫ i_X) ≫ x := (Category.assoc _ _ _).symm
          _ = t ≫ x := by rw [hu]
          _ = b ≫ y := hb.symm
          _ = (hpb.lift t b hb.symm ≫ i_Y) ≫ y := by rw [hpb.lift_snd])⟩
  have hker_iY : IsKernel i_Y (y ≫ p) := by
    refine ⟨by rw [← Category.assoc, ← hpb.w, Category.assoc, hx.1.1, comp_zero], fun T t ht => ?_⟩
    obtain ⟨a, ha, _⟩ := hx.1.2 T (t ≫ y) (by rw [Category.assoc, ht])
    refine ⟨hpb.lift a t ha, hpb.lift_snd _ _ _, fun u hu => hpb.hom_ext
      ((cancel_mono x).1 <| by
        calc (u ≫ i_X) ≫ x = u ≫ (i_X ≫ x) := Category.assoc _ _ _
          _ = u ≫ (i_Y ≫ y) := by rw [hpb.w]
          _ = (u ≫ i_Y) ≫ y := (Category.assoc _ _ _).symm
          _ = t ≫ y := by rw [hu]
          _ = a ≫ x := ha.symm
          _ = (hpb.lift a t ha ≫ i_X) ≫ x := by rw [hpb.lift_fst])
      (by rw [hu, hpb.lift_snd])⟩
  -- Image factorizations of x ≫ q and y ≫ p
  let FX := Regular.strongEpiMonoFactorisation (x ≫ q)
  let FY := Regular.strongEpiMonoFactorisation (y ≫ p)
  have : IsRegularEpi FX.e := inferInstance
  have : Mono FX.m := inferInstance
  have : IsRegularEpi FY.e := inferInstance
  have : Mono FY.m := inferInstance
  have hsex_top : ShortExactSeq i_X FX.e := by
    have hk : IsKernel i_X FX.e := isKernel_of_comp_mono (m := FX.m) (by rw [FX.fac]; exact hker_iX)
    exact ⟨hk, isCokernel_of_isRegularEpi_of_isKernel hk⟩
  have hsex_left : ShortExactSeq i_Y FY.e := by
    have hk : IsKernel i_Y FY.e := isKernel_of_comp_mono (m := FY.m) (by rw [FY.fac]; exact hker_iY)
    exact ⟨hk, isCokernel_of_isRegularEpi_of_isKernel hk⟩
  -- Direct images on both sides
  obtain ⟨Q, r, hcok_yp, hsex_bot⟩ := directImage_normal hx hy FY.fac
  obtain ⟨Q', s', hcok_xq', hsex_right'⟩ := directImage_normal hy hx FX.fac
  obtain ⟨s, hs, _⟩ := hy.2.2 Q (p ≫ r) (by rw [← Category.assoc, hcok_yp.1])
  have hcok_xq : IsCokernel (x ≫ q) s := by
    refine ⟨by rw [Category.assoc, hs, ← Category.assoc, hx.1.1, zero_comp], fun T t ht => ?_⟩
    obtain ⟨t', ht', _⟩ := hx.2.2 T (q ≫ t) (by rw [← Category.assoc, ht])
    obtain ⟨u, hu, _⟩ := hcok_yp.2 T t' (by rw [Category.assoc, ht', ← Category.assoc, hy.1.1, zero_comp])
    refine ⟨u, cancel_cokernel hy.2 (by rw [← Category.assoc, hs, Category.assoc, hu, ht']), fun v hv => ?_⟩
    have : Epi r := epi_of_isCokernel hcok_yp
    apply cancel_cokernel hcok_yp
    apply cancel_cokernel hx.2
    rw [← Category.assoc p, ← Category.assoc p]
    calc (p ≫ r) ≫ v = (q ≫ s) ≫ v := by rw [hs]
      _ = q ≫ (s ≫ v) := Category.assoc _ _ _
      _ = q ≫ t := by rw [hv]
      _ = p ≫ t' := ht'.symm
      _ = p ≫ (r ≫ u) := by rw [hu]
      _ = (p ≫ r) ≫ u := (Category.assoc _ _ _).symm
  obtain ⟨eQ, heQ, _⟩ := iso_of_isCokernel hcok_xq' hcok_xq
  have hsex_right : ShortExactSeq FX.m s := shortExact_of_iso_right eQ.hom heQ hsex_right'
  refine ⟨FX.I, FY.I, Q, FX.e, FX.m, FY.e, FY.m, r, s,
    FX.fac, FY.fac, hs.symm, hsex_top, hsex_left, hsex_bot, hsex_right, ?_, ?_⟩
  · intro hI
    have : IsIso FX.e := isIso_of_isCokernel_zero hI hsex_top.2
    have : IsIso FY.e := isIso_of_isCokernel_zero hI hsex_left.2
    exact ⟨inferInstance, inferInstance,
      shortExact_of_iso_left FY.e FY.fac hsex_bot,
      shortExact_of_iso_left FX.e FX.fac hsex_right⟩
  · intro f hf
    let g : X ⟶ I := hpb.lift (𝟙 X) f (by rw [Category.id_comp, hf])
    have hg1 : g ≫ i_X = 𝟙 X := hpb.lift_fst _ _ _
    have : Mono i_X := mono_of_isKernel hsex_top.1
    have hg2 : i_X ≫ g = 𝟙 I := by
      rw [← cancel_mono i_X, Category.assoc, hg1, Category.comp_id, Category.id_comp]
    have : IsIso i_X := ⟨⟨g, hg2, hg1⟩⟩
    have hX' : IsZero FX.I := isZero_of_isCokernel_iso hsex_top.2
    have : IsIso s := isIso_of_isCokernel_zero hX' hsex_right.2
    exact ⟨inferInstance, hX', inferInstance⟩

end SemiAbelianTheory

section GrpCatSemiAbelian

/-- The free-group morphism `Multiplicative ℤ → G` sending generator `1` to `g`. -/
private def zHom {G : GrpCat.{0}} (g : G) : GrpCat.of (Multiplicative ℤ) ⟶ G :=
  GrpCat.ofHom (zpowersHom G g)

private lemma zHom_apply_one {G : GrpCat.{0}} (g : G) :
    (zHom g).hom (Multiplicative.ofAdd (1 : ℤ)) = g := by
  change (zpowersHom G g) (Multiplicative.ofAdd (1 : ℤ)) = g
  rw [zpowersHom_apply]
  exact zpow_one g

private lemma zHom_comp {G H : GrpCat.{0}} (g : G) (f : G ⟶ H) :
    zHom g ≫ f = zHom (f.hom g) := by
  apply GrpCat.ext
  intro n
  let k : ℤ := Multiplicative.toAdd n
  change f.hom ((zpowersHom G g) n) = (zpowersHom H (f.hom g)) n
  rw [zpowersHom_apply, zpowersHom_apply]
  exact map_zpow f.hom g k

private lemma grp_jointlyMono_eq {R A : GrpCat.{0}} (p₁ p₂ : R ⟶ A) [h : JointlyMono₂ p₁ p₂]
    {r₁ r₂ : R} (h1 : p₁.hom r₁ = p₁.hom r₂) (h2 : p₂.hom r₁ = p₂.hom r₂) : r₁ = r₂ := by
  have hz : zHom r₁ = zHom r₂ :=
    h.right_cancellation (zHom r₁) (zHom r₂)
      (by rw [zHom_comp, zHom_comp, h1])
      (by rw [zHom_comp, zHom_comp, h2])
  have h1 := congrArg (fun k : GrpCat.of (Multiplicative ℤ) ⟶ R =>
    k.hom (Multiplicative.ofAdd (1 : ℤ))) hz
  rw [zHom_apply_one, zHom_apply_one] at h1
  exact h1

private lemma grp_pullback_exists {P X Y Z : GrpCat.{0}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (hpb : IsPullback fst snd f g)
    (x : X) (y : Y) (hxy : f.hom x = g.hom y) :
    ∃ w : P, fst.hom w = x ∧ snd.hom w = y := by
  have hw : zHom x ≫ f = zHom y ≫ g := by rw [zHom_comp, zHom_comp, hxy]
  let l : GrpCat.of (Multiplicative ℤ) ⟶ P := hpb.lift (zHom x) (zHom y) hw
  refine ⟨l.hom (Multiplicative.ofAdd (1 : ℤ)), ?_, ?_⟩
  · have h1 := congrArg (fun k : GrpCat.of (Multiplicative ℤ) ⟶ X =>
      k.hom (Multiplicative.ofAdd (1 : ℤ))) (hpb.lift_fst (zHom x) (zHom y) hw)
    change fst.hom (l.hom (Multiplicative.ofAdd (1 : ℤ))) =
      (zHom x).hom (Multiplicative.ofAdd (1 : ℤ)) at h1
    rw [zHom_apply_one] at h1
    exact h1
  · have h2 := congrArg (fun k : GrpCat.of (Multiplicative ℤ) ⟶ Y =>
      k.hom (Multiplicative.ofAdd (1 : ℤ))) (hpb.lift_snd (zHom x) (zHom y) hw)
    change snd.hom (l.hom (Multiplicative.ofAdd (1 : ℤ))) =
      (zHom y).hom (Multiplicative.ofAdd (1 : ℤ)) at h2
    rw [zHom_apply_one] at h2
    exact h2

private lemma grp_hasBinaryCoproducts : HasBinaryCoproducts GrpCat.{0} := by
  have : ∀ X Y : GrpCat.{0}, HasColimit (pair X Y) := fun X Y => ⟨⟨⟨
    BinaryCofan.mk (P := GrpCat.of (Monoid.Coprod X Y))
      (GrpCat.ofHom Monoid.Coprod.inl) (GrpCat.ofHom Monoid.Coprod.inr),
    BinaryCofan.IsColimit.mk _
      (fun f g => GrpCat.ofHom (Monoid.Coprod.lift f.hom g.hom))
      (fun _ _ => GrpCat.ext fun _ => rfl)
      (fun _ _ => GrpCat.ext fun _ => rfl)
      (fun f g m h1 h2 => by
        apply GrpCat.ext
        have hm1 : m.hom.comp Monoid.Coprod.inl = f.hom := by
          ext x; exact congrArg (fun k : X ⟶ _ => k.hom x) h1
        have hm2 : m.hom.comp Monoid.Coprod.inr = g.hom := by
          ext y; exact congrArg (fun k : Y ⟶ _ => k.hom y) h2
        exact DFunLike.congr_fun (Monoid.Coprod.lift_unique hm1 hm2))⟩⟩⟩
  exact hasBinaryCoproducts_of_hasColimit_pair GrpCat.{0}

private lemma grp_coeq_of_isKernelPair {X Y Z : GrpCat.{0}} {f : X ⟶ Y} {g₁ g₂ : Z ⟶ X}
    (hkp : IsKernelPair f g₁ g₂) : HasCoequalizer g₁ g₂ := by
  let N := f.hom.ker
  let π : X ⟶ GrpCat.of (X ⧸ N) := GrpCat.ofHom (QuotientGroup.mk' N)
  have hw : g₁ ≫ π = g₂ ≫ π := by
    apply GrpCat.ext
    intro z
    apply (QuotientGroup.eq).2
    change (g₁.hom z)⁻¹ * g₂.hom z ∈ f.hom.ker
    have hfz : f.hom (g₁.hom z) = f.hom (g₂.hom z) :=
      congrArg (fun k : Z ⟶ Y => k.hom z) hkp.w
    simp [N, MonoidHom.mem_ker, hfz]
  refine ⟨⟨⟨Cofork.ofπ π hw, Cofork.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)⟩⟩⟩
  · have hker : N ≤ s.π.hom.ker := by
      intro x hx
      obtain ⟨z, hz1, hz2⟩ := grp_pullback_exists hkp x 1 (by simpa [N, MonoidHom.mem_ker] using hx)
      have hs := congrArg (fun k : Z ⟶ s.pt => k.hom z) s.condition
      change s.π.hom (g₁.hom z) = s.π.hom (g₂.hom z) at hs
      rw [hz1, hz2, map_one] at hs
      exact hs
    exact GrpCat.ofHom (QuotientGroup.lift N s.π.hom hker)
  · apply GrpCat.ext; intro x; rfl
  · apply GrpCat.ext
    intro q
    refine QuotientGroup.induction_on (s := N) q fun x => ?_
    exact congrArg (fun k : X ⟶ s.pt => k.hom x) hm

private lemma grp_isRegularEpi_of_surjective {X Y : GrpCat.{0}} (f : X ⟶ Y)
    (hf : Function.Surjective f.hom) : IsRegularEpi f := by
  let N := f.hom.ker
  let e : (X ⧸ N) ≃* Y := QuotientGroup.quotientKerEquivOfSurjective f.hom hf
  let k : GrpCat.of N ⟶ X := GrpCat.ofHom N.subtype
  have hw : k ≫ f = (0 : GrpCat.of N ⟶ X) ≫ f := by
    apply GrpCat.ext; intro x
    change f.hom x.1 = f.hom 1
    rw [map_one]
    exact x.2
  have hker : ∀ s : Cofork k 0, N ≤ s.π.hom.ker := by
    intro s x hx
    have hs := congrArg (fun h : GrpCat.of N ⟶ s.pt => h.hom ⟨x, hx⟩) s.condition
    change s.π.hom x = s.π.hom 1 at hs
    rw [map_one] at hs
    exact hs
  have hcol : IsColimit (Cofork.ofπ f hw) := by
    refine Cofork.IsColimit.mk _
      (fun s => GrpCat.ofHom ((QuotientGroup.lift N s.π.hom (hker s)).comp e.symm.toMonoidHom))
      (fun s => ?_) (fun s m hm => ?_)
    · apply GrpCat.ext
      intro x
      change QuotientGroup.lift N s.π.hom (hker s) (e.symm (f.hom x)) = s.π.hom x
      have hfx : e (QuotientGroup.mk x) = f.hom x := rfl
      rw [← hfx, e.symm_apply_apply]
      rfl
    · apply GrpCat.ext
      intro y
      obtain ⟨x, rfl⟩ := hf y
      have h1 := congrArg (fun h : X ⟶ s.pt => h.hom x) hm
      have hfx : e (QuotientGroup.mk x) = f.hom x := rfl
      change m.hom (f.hom x) = QuotientGroup.lift N s.π.hom (hker s) (e.symm (f.hom x))
      rw [← hfx, e.symm_apply_apply]
      exact h1
  exact ⟨⟨Cofork.IsColimit.regularEpi hcol⟩⟩

private lemma grp_regular : Regular GrpCat.{0} := by
  haveI : HasFiniteLimits GrpCat.{0} := hasFiniteLimits_of_hasLimits GrpCat.{0}
  refine
    { hasCoequalizer_of_isKernelPair := fun hkp => grp_coeq_of_isKernelPair hkp
      regularEpiIsStableUnderBaseChange := ⟨fun {X Y Y' S} {f g f' g'} sq hg => ?_⟩ }
  have : IsRegularEpi g := hg
  have hsurj : Function.Surjective g.hom := (GrpCat.epi_iff_surjective g).1 inferInstance
  apply grp_isRegularEpi_of_surjective g'
  intro x
  obtain ⟨y, hy⟩ := hsurj (f.hom x)
  obtain ⟨w, _, hw2⟩ := grp_pullback_exists sq y x hy
  exact ⟨w, hw2⟩

private lemma grp_barrExact : BarrExact GrpCat.{0} := by
  letI : Regular GrpCat.{0} := grp_regular
  refine
    { toRegular := grp_regular
      isEffective := fun {R A} p₁ p₂ hEq => ?_ }
  obtain ⟨e⟩ := hEq.nonempty_equivalenceRelation
  refine ⟨⟨?_⟩⟩
  have : JointlyMono₂ p₁ p₂ := e.toJointlyMono₂
  let N : Subgroup A :=
    { carrier := {a : A | ∃ r : R, p₁.hom r = a ∧ p₂.hom r = 1}
      mul_mem' := by
        rintro a b ⟨ra, ha1, ha2⟩ ⟨rb, hb1, hb2⟩
        exact ⟨ra * rb, by simp [ha1, hb1], by simp [ha2, hb2]⟩
      one_mem' := ⟨e.r.hom 1, by simp, by simp⟩
      inv_mem' := by
        rintro a ⟨r, h1, h2⟩
        exact ⟨r⁻¹, by simp [h1], by simp [h2]⟩ }
  have : N.Normal := ⟨fun a ⟨r, h1, h2⟩ g => by
    refine ⟨e.r.hom g * r * (e.r.hom g)⁻¹, ?_, ?_⟩
    · have hg1 : p₁.hom (e.r.hom g) = g :=
        congrArg (fun k : A ⟶ A => k.hom g) e.reflexivity₁
      simp [map_mul, map_inv, hg1, h1]
    · have hg2 : p₂.hom (e.r.hom g) = g :=
        congrArg (fun k : A ⟶ A => k.hom g) e.reflexivity₂
      simp [map_mul, map_inv, hg2, h2]⟩
  let π : A ⟶ GrpCat.of (A ⧸ N) := GrpCat.ofHom (QuotientGroup.mk' N)
  have hr1 : ∀ a : A, p₁.hom (e.r.hom a) = a := fun a =>
    congrArg (fun k : A ⟶ A => k.hom a) e.reflexivity₁
  have hr2 : ∀ a : A, p₂.hom (e.r.hom a) = a := fun a =>
    congrArg (fun k : A ⟶ A => k.hom a) e.reflexivity₂
  have hw : p₁ ≫ π = p₂ ≫ π := by
    apply GrpCat.ext
    intro r
    apply (QuotientGroup.eq).2
    change (p₁.hom r)⁻¹ * p₂.hom r ∈ N
    refine ⟨r⁻¹ * e.r.hom (p₂.hom r), ?_, ?_⟩
    · simp [map_mul, map_inv, hr1]
    · simp [map_mul, map_inv, hr2]
  have hkp : IsKernelPair π p₁ p₂ := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk p₁ p₂ hw) fun s => ?_)
    have hex : ∀ t : s.pt, ∃ r : R, p₁.hom r = s.fst.hom t ∧ p₂.hom r = s.snd.hom t := by
      intro t
      have ht : π.hom (s.fst.hom t) = π.hom (s.snd.hom t) :=
        congrArg (fun k : s.pt ⟶ GrpCat.of (A ⧸ N) => k.hom t) s.condition
      have hmem : (s.fst.hom t)⁻¹ * s.snd.hom t ∈ N := (QuotientGroup.eq).1 ht
      obtain ⟨r0, h01, h02⟩ := hmem
      refine ⟨e.r.hom (s.snd.hom t) * r0⁻¹, ?_, ?_⟩
      · simp [map_mul, map_inv, hr1, h01]
      · simp [map_mul, map_inv, hr2, h02]
    let f_fn : s.pt → R := fun t => (hex t).choose
    have hf1 : ∀ t, p₁.hom (f_fn t) = s.fst.hom t := fun t => (hex t).choose_spec.1
    have hf2 : ∀ t, p₂.hom (f_fn t) = s.snd.hom t := fun t => (hex t).choose_spec.2
    let f_hom : s.pt ⟶ R := GrpCat.ofHom
      { toFun := f_fn
        map_one' := grp_jointlyMono_eq p₁ p₂ (by simp [hf1]) (by simp [hf2])
        map_mul' := fun x y => grp_jointlyMono_eq p₁ p₂
          (by simp [hf1, map_mul]) (by simp [hf2, map_mul]) }
    refine ⟨f_hom, GrpCat.ext fun t => hf1 t, GrpCat.ext fun t => hf2 t, fun {m} hm1 hm2 => ?_⟩
    have hm1' : m ≫ p₁ = s.fst := hm1
    have hm2' : m ≫ p₂ = s.snd := hm2
    exact e.right_cancellation m f_hom
      (hm1'.trans (GrpCat.ext fun t => (hf1 t).symm))
      (hm2'.trans (GrpCat.ext fun t => (hf2 t).symm))
  have hpo : IsPushout p₁ p₂ π π := by
    refine IsPushout.of_isColimit (PushoutCocone.isColimitAux'
      (PushoutCocone.mk π π hw) fun s => ?_)
    have hin : s.inl = s.inr := by
      calc s.inl = (e.r ≫ p₁) ≫ s.inl := by rw [e.reflexivity₁, Category.id_comp]
        _ = e.r ≫ (p₁ ≫ s.inl) := by rw [Category.assoc]
        _ = e.r ≫ (p₂ ≫ s.inr) := by rw [s.condition]
        _ = (e.r ≫ p₂) ≫ s.inr := by rw [← Category.assoc]
        _ = s.inr := by rw [e.reflexivity₂, Category.id_comp]
    have hker : N ≤ s.inl.hom.ker := by
      rintro a ⟨r, h1, h2⟩
      have hs := congrArg (fun k : R ⟶ s.pt => k.hom r) s.condition
      change s.inl.hom (p₁.hom r) = s.inr.hom (p₂.hom r) at hs
      rw [h1, h2, map_one] at hs
      exact hs
    let d : GrpCat.of (A ⧸ N) ⟶ s.pt := GrpCat.ofHom (QuotientGroup.lift N s.inl.hom hker)
    refine ⟨d, GrpCat.ext fun _ => rfl, ?_, fun {m} hm1 _ => ?_⟩
    · rw [← hin]; exact GrpCat.ext fun _ => rfl
    · have hm1' : π ≫ m = s.inl := hm1
      apply GrpCat.ext
      intro q
      refine QuotientGroup.induction_on (s := N) q fun a => ?_
      exact congrArg (fun k : A ⟶ s.pt => k.hom a) hm1'
  exact
    { toEquivalenceRelation := e
      B := GrpCat.of (A ⧸ N)
      π := π
      isKernelPair := hkp
      isPushout := hpo }

private lemma grp_protomodular :
    letI : HasFiniteLimits GrpCat.{0} := hasFiniteLimits_of_hasLimits GrpCat.{0}
    Protomodular GrpCat.{0} := by
  letI : HasFiniteLimits GrpCat.{0} := hasFiniteLimits_of_hasLimits GrpCat.{0}
  refine ⟨fun {X Y E P M} f p s hs f' p' hpb m hm u hu v hv => ?_⟩
  have hinj : Function.Injective m.hom := (GrpCat.mono_iff_injective m).1 hm
  have hsurj : Function.Surjective m.hom := by
    intro e
    have hsp : p.hom (s.hom (p.hom e)) = p.hom e :=
      congrArg (fun k : Y ⟶ Y => k.hom (p.hom e)) hs
    have hker : f.hom 1 = p.hom (e * (s.hom (p.hom e))⁻¹) := by
      simp [map_mul, map_inv, hsp]
    obtain ⟨w, _, hw⟩ := grp_pullback_exists hpb 1 (e * (s.hom (p.hom e))⁻¹) hker
    refine ⟨u.hom w * v.hom (p.hom e), ?_⟩
    have hmu : m.hom (u.hom w) = f'.hom w := congrArg (fun k : P ⟶ E => k.hom w) hu
    have hmv : m.hom (v.hom (p.hom e)) = s.hom (p.hom e) :=
      congrArg (fun k : Y ⟶ E => k.hom (p.hom e)) hv
    rw [map_mul, hmu, hmv, hw, inv_mul_cancel_right]
  have hbij : Function.Bijective m.hom := ⟨hinj, hsurj⟩
  let eqv : M ≃* E := MulEquiv.ofBijective m.hom hbij
  exact ⟨⟨GrpCat.ofHom eqv.symm.toMonoidHom,
    GrpCat.ext fun x => eqv.symm_apply_apply x,
    GrpCat.ext fun y => eqv.apply_symm_apply y⟩⟩

private lemma semiAbelianGrpCat : SemiAbelian GrpCat.{0} :=
  letI : HasBinaryCoproducts GrpCat.{0} := grp_hasBinaryCoproducts
  letI : BarrExact GrpCat.{0} := grp_barrExact
  letI : Protomodular GrpCat.{0} := grp_protomodular
  {}

end GrpCatSemiAbelian

section AbelianSemiAbelian

variable (C : Type 1) [Category.{0} C] [Abelian C]

private lemma abelian_regular : Regular C where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange := ⟨fun {X Y Y' S} {f g f' g'} sq hg => by
    have : IsRegularEpi g := hg
    have : Epi g' := Abelian.epi_snd_of_isLimit g f sq.isLimit
    letI : NormalEpi g' := Classical.choice (IsNormalEpiCategory.normalEpiOfEpi g')
    show IsRegularEpi g'
    exact inferInstance⟩

private lemma abelian_barrExact : BarrExact C := by
  let : Regular C := abelian_regular C
  refine
    { toRegular := abelian_regular C
      isEffective := fun {R A} p₁ p₂ hEq => ?_ }
  obtain ⟨e⟩ := hEq.nonempty_equivalenceRelation
  refine ⟨⟨?_⟩⟩
  have : JointlyMono₂ p₁ p₂ := e.toJointlyMono₂
  let k : kernel p₂ ⟶ R := kernel.ι p₂
  let g : kernel p₂ ⟶ A := k ≫ p₁
  have : Mono g := ⟨fun u v h => by
    rw [← cancel_mono k]
    apply e.right_cancellation
    · simpa [g, Category.assoc] using h
    · simp [k, Category.assoc]⟩
  let q : R ⟶ kernel p₂ := kernel.lift p₂ (𝟙 R - p₂ ≫ e.r) (by simp)
  have hqg : q ≫ g = p₁ - p₂ := by
    calc q ≫ (k ≫ p₁) = (q ≫ k) ≫ p₁ := by rw [← Category.assoc]
      _ = (𝟙 R - p₂ ≫ e.r) ≫ p₁ := by rw [kernel.lift_ι]
      _ = p₁ - p₂ := by simp
  let π : A ⟶ cokernel g := cokernel.π g
  have hw : p₁ ≫ π = p₂ ≫ π := by
    rw [← sub_eq_zero, ← Preadditive.sub_comp, ← hqg, Category.assoc, cokernel.condition, comp_zero]
  have hker_g : IsKernel g π := by
    refine ⟨cokernel.condition g, fun T t ht => ?_⟩
    obtain ⟨nm⟩ := IsNormalMonoCategory.normalMonoOfMono g
    let d : cokernel g ⟶ nm.Z := cokernel.desc g nm.g nm.w
    have ht' : t ≫ nm.g = 0 := by
      calc t ≫ nm.g = t ≫ (π ≫ d) := by simp [d, π]
        _ = (t ≫ π) ≫ d := by rw [← Category.assoc]
        _ = 0 := by rw [ht, zero_comp]
    let fork := KernelFork.ofι t ht'
    have hfac : nm.isLimit.lift fork ≫ g = t := nm.isLimit.fac fork WalkingParallelPair.zero
    refine ⟨nm.isLimit.lift fork, hfac, fun u hu => ?_⟩
    rw [← cancel_mono g, hu, hfac]
  have hkp : IsKernelPair π p₁ p₂ := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk p₁ p₂ hw) fun s => ?_)
    have hsub : (s.fst - s.snd) ≫ π = 0 := by
      rw [Preadditive.sub_comp, s.condition, sub_self]
    let w := (hker_g.2 s.pt (s.fst - s.snd) hsub).choose
    have hw_g : w ≫ g = s.fst - s.snd := (hker_g.2 s.pt (s.fst - s.snd) hsub).choose_spec.1
    refine ⟨w ≫ k + s.snd ≫ e.r, ?_, ?_, fun {m} hm1 hm2 => ?_⟩
    · calc (w ≫ k + s.snd ≫ e.r) ≫ p₁ = w ≫ g + s.snd ≫ (e.r ≫ p₁) := by simp [Preadditive.add_comp, g, Category.assoc]
        _ = (s.fst - s.snd) + s.snd := by rw [hw_g]; simp
        _ = s.fst := sub_add_cancel _ _
    · calc (w ≫ k + s.snd ≫ e.r) ≫ p₂ = w ≫ (k ≫ p₂) + s.snd ≫ (e.r ≫ p₂) := by simp [Preadditive.add_comp, Category.assoc]
        _ = s.snd := by simp [k]
    · apply e.right_cancellation
      · have hm1' : m ≫ p₁ = s.fst := hm1
        have h1 : (w ≫ k + s.snd ≫ e.r) ≫ p₁ = s.fst := by
          calc (w ≫ k + s.snd ≫ e.r) ≫ p₁ = w ≫ g + s.snd ≫ (e.r ≫ p₁) := by simp [Preadditive.add_comp, g, Category.assoc]
            _ = (s.fst - s.snd) + s.snd := by rw [hw_g]; simp
            _ = s.fst := sub_add_cancel _ _
        exact hm1'.trans h1.symm
      · have hm2' : m ≫ p₂ = s.snd := hm2
        have h2 : (w ≫ k + s.snd ≫ e.r) ≫ p₂ = s.snd := by
          calc (w ≫ k + s.snd ≫ e.r) ≫ p₂ = w ≫ (k ≫ p₂) + s.snd ≫ (e.r ≫ p₂) := by simp [Preadditive.add_comp, Category.assoc]
            _ = s.snd := by simp [k]
        exact hm2'.trans h2.symm
  have hpo : IsPushout p₁ p₂ π π := by
    refine IsPushout.of_isColimit (PushoutCocone.isColimitAux'
      (PushoutCocone.mk π π hw) fun s => ?_)
    have hin : s.inl = s.inr := by
      calc s.inl = (e.r ≫ p₁) ≫ s.inl := by rw [e.reflexivity₁, Category.id_comp]
        _ = e.r ≫ (p₁ ≫ s.inl) := by rw [Category.assoc]
        _ = e.r ≫ (p₂ ≫ s.inr) := by rw [s.condition]
        _ = (e.r ≫ p₂) ≫ s.inr := by rw [← Category.assoc]
        _ = s.inr := by rw [e.reflexivity₂, Category.id_comp]
    have hg0 : g ≫ s.inl = 0 := by
      calc (k ≫ p₁) ≫ s.inl = k ≫ (p₁ ≫ s.inl) := by rw [Category.assoc]
        _ = k ≫ (p₂ ≫ s.inr) := by rw [s.condition]
        _ = (k ≫ p₂) ≫ s.inr := by rw [← Category.assoc]
        _ = 0 := by simp [k]
    refine ⟨cokernel.desc g s.inl hg0, cokernel.π_desc _ _ _, ?_, fun {m} hm1 _ => ?_⟩
    · rw [← hin]; exact cokernel.π_desc _ _ _
    · have hm1' : π ≫ m = s.inl := hm1
      exact (cancel_epi π).1 (hm1'.trans (cokernel.π_desc g s.inl hg0).symm)
  exact
    { toEquivalenceRelation := e
      B := cokernel g
      π := π
      isKernelPair := hkp
      isPushout := hpo }

private lemma abelian_protomodular : Protomodular C where
  isIso_of_splitEpi_pullback {X Y E P M} f p s hs f' p' hpb m hm u hu v hv := by
    have h0 : (0 : E ⟶ X) ≫ f = (𝟙 E - p ≫ s) ≫ p := by
      simp [Preadditive.sub_comp, Category.assoc, hs]
    let w : E ⟶ P := hpb.lift 0 (𝟙 E - p ≫ s) h0
    have hw : w ≫ f' = 𝟙 E - p ≫ s := hpb.lift_snd _ _ _
    have hsplit : (w ≫ u + p ≫ v) ≫ m = 𝟙 E := by
      calc (w ≫ u + p ≫ v) ≫ m = w ≫ (u ≫ m) + p ≫ (v ≫ m) := by simp [Preadditive.add_comp, Category.assoc]
        _ = w ≫ f' + p ≫ s := by rw [hu, hv]
        _ = (𝟙 E - p ≫ s) + p ≫ s := by rw [hw]
        _ = 𝟙 E := sub_add_cancel _ _
    have : Epi m := ⟨fun a b hab => by
      calc a = 𝟙 E ≫ a := (Category.id_comp a).symm
        _ = (w ≫ u + p ≫ v) ≫ (m ≫ a) := by rw [← hsplit, Category.assoc]
        _ = (w ≫ u + p ≫ v) ≫ (m ≫ b) := by rw [hab]
        _ = 𝟙 E ≫ b := by rw [← Category.assoc, hsplit]
        _ = b := Category.id_comp b⟩
    exact isIso_of_mono_of_epi m

private lemma semiAbelianOfAbelian : SemiAbelian C :=
  letI : BarrExact C := abelian_barrExact C
  letI : Protomodular C := abelian_protomodular C
  {}

end AbelianSemiAbelian

section GrpConcrete

private lemma grp_isCokernel_of_image {W Z : Type} [Group W] [Group Z]
    (f : GrpCat.of W ⟶ GrpCat.of Z) (N : Subgroup Z) [N.Normal]
    (himg : ∀ z : Z, z ∈ N ↔ ∃ w : W, f.hom w = z) :
    IsCokernel f (proj N) := by
  constructor
  · apply GrpCat.ext
    intro w
    exact (QuotientGroup.eq_one_iff (N := N) (f.hom w)).2 ((himg _).2 ⟨w, rfl⟩)
  intro T t ht
  have hk : N ≤ t.hom.ker := by
    intro z hz
    obtain ⟨w, rfl⟩ := (himg z).1 hz
    exact congrArg (fun a : GrpCat.of W ⟶ T => a.hom w) ht
  refine ⟨GrpCat.ofHom (QuotientGroup.lift N t.hom hk), GrpCat.ext fun _ => rfl, fun a ha => ?_⟩
  apply GrpCat.ext
  intro z
  refine QuotientGroup.induction_on (s := N) z fun b => ?_
  exact congrArg (fun k : GrpCat.of Z ⟶ T => k.hom b) ha

private lemma grp_shortExact_of_injective_image {W Z : Type} [Group W] [Group Z]
    (f : GrpCat.of W ⟶ GrpCat.of Z) (N : Subgroup Z) [N.Normal]
    (hinj : Function.Injective f.hom)
    (himg : ∀ z : Z, z ∈ N ↔ ∃ w : W, f.hom w = z) :
    ShortExactSeq f (proj N) := by
  have hcok : IsCokernel f (proj N) := grp_isCokernel_of_image f N himg
  refine ⟨⟨hcok.1, fun T t ht => ?_⟩, hcok⟩
  have hmem : ∀ x : T, ∃ w : W, f.hom w = t.hom x := fun x => by
    have hx : (proj N).hom (t.hom x) = 1 :=
      congrArg (fun k : T ⟶ GrpCat.of (Z ⧸ N) => k.hom x) ht
    exact (himg (t.hom x)).1 ((QuotientGroup.eq_one_iff (N := N) (t.hom x)).1 hx)
  let u_fn : T → W := fun x => (hmem x).choose
  have hu : ∀ x, f.hom (u_fn x) = t.hom x := fun x => (hmem x).choose_spec
  let u : T ⟶ GrpCat.of W := GrpCat.ofHom
    { toFun := u_fn
      map_one' := hinj (by simp [hu])
      map_mul' := fun x y => hinj (by simp [hu, map_mul]) }
  refine ⟨u, GrpCat.ext fun x => hu x, fun v hv => ?_⟩
  apply GrpCat.ext
  intro x
  apply hinj
  change f.hom (v.hom x) = f.hom (u_fn x)
  rw [hu]
  exact congrArg (fun k : T ⟶ GrpCat.of Z => k.hom x) hv

private lemma grp_shortExact_inc_proj {Z : Type} [Group Z] (X : Subgroup Z) [X.Normal] :
    ShortExactSeq (inc X) (proj X) :=
  grp_shortExact_of_injective_image (inc X) X Subtype.val_injective
    (fun z => ⟨fun h => ⟨⟨z, h⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.property⟩)

private lemma grp_isCokernel_residual {Z : Type} [Group Z]
    (X Y : Subgroup Z) [X.Normal] [Y.Normal] :
    IsCokernel (inc Y ≫ proj X) (residual X Y) :=
  grp_isCokernel_of_image (inc Y ≫ proj X) (Y.map (QuotientGroup.mk' X))
    (fun z => ⟨by rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, h⟩,
               by rintro ⟨a, rfl⟩; exact ⟨a.val, a.property, rfl⟩⟩)

private lemma grp_shortExact_mapToImage {Z : Type} [Group Z]
    {X Y : Subgroup Z} [X.Normal] [Y.Normal] (h : X ≤ Y) :
    ShortExactSeq (GrpCat.ofHom (Subgroup.inclusion h)) (mapToImage X Y) := by
  let f : GrpCat.of X ⟶ GrpCat.of Y := GrpCat.ofHom (Subgroup.inclusion h)
  let p : GrpCat.of Y ⟶ GrpCat.of (Y.map (QuotientGroup.mk' X)) := mapToImage X Y
  have hfp : f ≫ p = 0 := by
    apply GrpCat.ext
    intro x
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff (N := X) x.val).2 x.property
  have hker : IsKernel f p := by
    refine ⟨hfp, fun T t ht => ?_⟩
    have hmem : ∀ a : T, (t.hom a).val ∈ X := fun a => by
      have ha := congrArg (fun k : T ⟶ GrpCat.of (Y.map (QuotientGroup.mk' X)) => (k.hom a).val) ht
      exact (QuotientGroup.eq_one_iff (N := X) (t.hom a).val).1 ha
    let u : T ⟶ GrpCat.of X := GrpCat.ofHom
      { toFun := fun a => ⟨(t.hom a).val, hmem a⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by simp) }
    refine ⟨u, GrpCat.ext fun a => Subtype.ext rfl, fun v hv => ?_⟩
    apply GrpCat.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun k : T ⟶ GrpCat.of Y => (k.hom a).val) hv
  have hsurj : Function.Surjective p.hom := by
    rintro ⟨q, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩
  have : SemiAbelian GrpCat.{0} := semiAbelianGrpCat
  have : IsRegularEpi p := grp_isRegularEpi_of_surjective p hsurj
  exact ⟨hker, isCokernel_of_isRegularEpi_of_isKernel hker⟩

private lemma grp_main (Z : Type) [Group Z] (X Y : Subgroup Z) [X.Normal] [Y.Normal] :
    ShortExactSeq (inc X) (proj X) ∧
    ShortExactSeq (inc Y) (proj Y) ∧
    ShortExactSeq (inc (Y.map (QuotientGroup.mk' X))) (residual X Y) ∧
    (∃! e : GrpCat.of ((Z ⧸ X) ⧸ Y.map (QuotientGroup.mk' X)) ≅
        GrpCat.of ((Z ⧸ Y) ⧸ X.map (QuotientGroup.mk' Y)),
      (proj X ≫ residual X Y) ≫ e.hom = proj Y ≫ residual Y X) ∧
    (∀ h : X ≤ Y,
      ShortExactSeq (GrpCat.ofHom (Subgroup.inclusion h)) (mapToImage X Y) ∧
      (∃! v : GrpCat.of (Z ⧸ X) ⟶ GrpCat.of (Z ⧸ Y),
        proj X ≫ v = proj Y ∧ ShortExactSeq (inc (Y.map (QuotientGroup.mk' X))) v) ∧
      (∃! e : GrpCat.of ((Z ⧸ X) ⧸ Y.map (QuotientGroup.mk' X)) ≅ GrpCat.of (Z ⧸ Y),
        (proj X ≫ residual X Y) ≫ e.hom = proj Y)) ∧
    (X ⊓ Y = ⊥ →
      ShortExactSeq (inc Y ≫ proj X) (residual X Y) ∧
      ShortExactSeq (inc X ≫ proj Y) (residual Y X)) := by
  have : SemiAbelian GrpCat.{0} := semiAbelianGrpCat
  have hX : ShortExactSeq (inc X) (proj X) := grp_shortExact_inc_proj X
  have hY : ShortExactSeq (inc Y) (proj Y) := grp_shortExact_inc_proj Y
  have hYX : ShortExactSeq (inc (Y.map (QuotientGroup.mk' X))) (residual X Y) :=
    grp_shortExact_inc_proj (Y.map (QuotientGroup.mk' X))
  have hcokXY : IsCokernel (inc Y ≫ proj X) (residual X Y) := grp_isCokernel_residual X Y
  have hcokYX : IsCokernel (inc X ≫ proj Y) (residual Y X) := grp_isCokernel_residual Y X
  refine ⟨hX, hY, hYX, interchange_cokernel hX.2 hY.2 hcokXY hcokYX, ?_, ?_⟩
  · intro h
    have hmap : ShortExactSeq (GrpCat.ofHom (Subgroup.inclusion h)) (mapToImage X Y) :=
      grp_shortExact_mapToImage h
    have hcomp : GrpCat.ofHom (Subgroup.inclusion h) ≫ inc Y = inc X := by
      apply GrpCat.ext; intro x; rfl
    have hX' : ShortExactSeq (GrpCat.ofHom (Subgroup.inclusion h) ≫ inc Y) (proj X) := by
      simpa [hcomp] using hX
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, huv_uniq⟩ :=
      octahedral_thm (GrpCat.ofHom (Subgroup.inclusion h)) (inc Y) (mapToImage X Y) (proj Y) (proj X)
        hmap hY hX'
    have hu_eq : u = inc (Y.map (QuotientGroup.mk' X)) := by
      apply cancel_cokernel hmap.2
      rw [hu]
      rfl
    have hv_sex : ShortExactSeq (inc (Y.map (QuotientGroup.mk' X))) v := by
      simpa [hu_eq] using huv
    have hv_uniq : ∃! v' : GrpCat.of (Z ⧸ X) ⟶ GrpCat.of (Z ⧸ Y),
        proj X ≫ v' = proj Y ∧ ShortExactSeq (inc (Y.map (QuotientGroup.mk' X))) v' :=
      ⟨v, ⟨hv, hv_sex⟩, fun v' ⟨hv', _⟩ => cancel_cokernel hX.2 (hv'.trans hv.symm)⟩
    have hcok_nest : IsCokernel (inc X ≫ proj Y) (𝟙 (GrpCat.of (Z ⧸ Y))) := by
      refine ⟨?_, fun T t _ => ⟨t, Category.id_comp t, fun u hu => (Category.id_comp u).symm.trans hu⟩⟩
      rw [Category.comp_id]
      apply GrpCat.ext
      intro a
      exact (QuotientGroup.eq_one_iff (N := Y) a.val).2 (h a.property)
    have hiso := interchange_cokernel hX.2 hY.2 hcokXY hcok_nest
    rw [Category.comp_id] at hiso
    exact ⟨hmap, hv_uniq, hiso⟩
  · intro hbot
    have hinjY : Function.Injective (inc Y ≫ proj X).hom := by
      rw [← MonoidHom.ker_eq_bot_iff]
      apply le_bot_iff.mp
      intro a ha
      have hx : a.val ∈ X := (QuotientGroup.eq_one_iff (N := X) a.val).mp ha
      have hb : a.val ∈ X ⊓ Y := ⟨hx, a.property⟩
      rw [hbot] at hb
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hb))
    have hinjX : Function.Injective (inc X ≫ proj Y).hom := by
      rw [← MonoidHom.ker_eq_bot_iff]
      apply le_bot_iff.mp
      intro a ha
      have hy : a.val ∈ Y := (QuotientGroup.eq_one_iff (N := Y) a.val).mp ha
      have hb : a.val ∈ X ⊓ Y := ⟨a.property, hy⟩
      rw [hbot] at hb
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hb))
    exact ⟨grp_shortExact_of_injective_image (inc Y ≫ proj X) (Y.map (QuotientGroup.mk' X)) hinjY
        (fun z => ⟨by rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, h⟩,
                   by rintro ⟨a, rfl⟩; exact ⟨a.val, a.property, rfl⟩⟩),
      grp_shortExact_of_injective_image (inc X ≫ proj Y) (X.map (QuotientGroup.mk' Y)) hinjX
        (fun z => ⟨by rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, h⟩,
                   by rintro ⟨a, rfl⟩; exact ⟨a.val, a.property, rfl⟩⟩)⟩

end GrpConcrete

end OMA.P_mo_352463_c3

theorem OMA.solution : type_of% @OMA.S_mo_352463_c3.main :=
  ⟨⟨OMA.P_mo_352463_c3.semiAbelianGrpCat⟩,
   fun C _ _ => ⟨OMA.P_mo_352463_c3.semiAbelianOfAbelian C⟩,
   fun _ _ _ _ => ⟨OMA.P_mo_352463_c3.normalMonosHaveShortExactSeq,
     OMA.P_mo_352463_c3.octahedral_thm,
     OMA.P_mo_352463_c3.threeByThree_thm⟩,
   OMA.P_mo_352463_c3.grp_main⟩
