import OMAStatements.S_mo_333475_c3

/-!
The global incidence formulas from mo-333475-c2 are used below.
On each open connected set, the proper incidences have zero measure.
This yields a generic plane and the componentwise description of both loci.
-/

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace OMA.P_mo_333475_c3

open OMA.S_mo_333475_c3

private theorem local_zero_null {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    {g : X → ℝ} {x : X} (hg : ContDiffAt ℝ 1 g x) (hne : fderiv ℝ g x ≠ 0) :
    ∃ B : Set X, x ∈ B ∧ IsOpen B ∧ μ (B ∩ {y | g y = 0}) = 0 := by
  let L := fderiv ℝ g x
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  let w := (L v)⁻¹ • v
  have hw : L w = 1 := by simp [w, hv]
  let F := fun y => y + (g y - L y) • w
  let e : X ≃L[ℝ] X := ContinuousLinearEquiv.refl ℝ X
  have hF : HasStrictFDerivAt F (e : X →L[ℝ] X) x := by
    simpa [F, e, L, Pi.add_def] using
      (hasStrictFDerivAt_id x).add (((hg.hasStrictFDerivAt one_ne_zero).sub
        L.hasStrictFDerivAt).smul_const w)
  obtain ⟨B, hxB, hB, happrox⟩ := hF.approximates_deriv_on_open_nhds
  have hsmall : Subsingleton X ∨
      ‖(e.symm : X →L[ℝ] X)‖₊⁻¹ / 2 < ‖(e.symm : X →L[ℝ] X)‖₊⁻¹ :=
    e.subsingleton_or_nnnorm_symm_pos.imp id fun h => half_lt_self (inv_pos.mpr h)
  let d : ℝ := Module.finrank ℝ X
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hker : (μH[d] : Measure X) (L.ker : Set X) = 0 := by
    apply Measure.addHaar_submodule
    intro he
    exact hv (by simpa using (show v ∈ L.ker by rw [he]; trivial))
  have hz : (μH[d] : Measure B) (B.domRestrict F ⁻¹' (L.ker : Set X)) = 0 := by
    refine le_antisymm ?_ bot_le
    simpa [hker] using (happrox.antilipschitz hsmall).hausdorffMeasure_preimage_le hd
      (L.ker : Set X)
  have hi : (μH[d] : Measure X)
      (Subtype.val '' (B.domRestrict F ⁻¹' (L.ker : Set X))) = 0 :=
    (isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd) _).trans hz
  refine ⟨B, hxB, hB, Measure.absolutelyContinuous_isAddHaarMeasure μ μH[d] ?_⟩
  apply measure_mono_null _ hi
  rintro y ⟨hy, hgy⟩
  refine ⟨⟨y, hy⟩, ?_, rfl⟩
  change L (F y) = 0
  simp [F, hw, show g y = 0 from hgy]

private theorem regular_zero_null {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure X) [μ.IsAddHaarMeasure] {f : X → Y} {C : Set X}
    (hf : ∀ x ∈ C, ContDiffAt ℝ 1 f x) :
    μ {x | x ∈ C ∧ f x = 0 ∧ fderiv ℝ f x ≠ 0} = 0 := by
  classical
  let S := {x | x ∈ C ∧ f x = 0 ∧ fderiv ℝ f x ≠ 0}
  have hlocal (x : S) : ∃ B : Set X, x.val ∈ B ∧ IsOpen B ∧ μ (B ∩ S) = 0 := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f x.val v ≠ 0 := by
      by_contra! h
      exact x.property.2.2 (ContinuousLinearMap.ext h)
    obtain ⟨l, _, hl⟩ := exists_dual_vector ℝ (fderiv ℝ f x.val v) (norm_ne_zero_iff.mpr hv)
    let g := fun y => l (f y)
    have hfx := hf x.val x.property.1
    have hg : ContDiffAt ℝ 1 g x.val := l.contDiff.contDiffAt.comp x.val hfx
    have hg' : fderiv ℝ g x.val ≠ 0 := by
      intro he
      have hh := (l.hasFDerivAt.comp x.val hfx.differentiableAt_one.hasFDerivAt).fderiv
      change fderiv ℝ g x.val = l.comp (fderiv ℝ f x.val) at hh
      rw [he] at hh
      have hzero : l (fderiv ℝ f x.val v) = 0 :=
        (congrArg (fun L : X →L[ℝ] ℝ => L v) hh).symm
      exact hv (norm_eq_zero.mp (hl.symm.trans hzero))
    obtain ⟨B, hxB, hB, hz⟩ := local_zero_null μ hg hg'
    refine ⟨B, hxB, hB, measure_mono_null ?_ hz⟩
    rintro y ⟨hy, hys⟩
    exact ⟨hy, by simp [g, hys.2.1]⟩
  choose B hmem hopen hnull using hlocal
  obtain ⟨I, hI, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover B hopen (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  apply measure_mono_null (t := ⋃ i ∈ I, B i ∩ S)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hiI, hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiI, hix, hx⟩⟩
  · exact (measure_biUnion_null_iff hI).mpr fun i _ => hnull i

private theorem analytic_zero_null {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    {g : X → ℝ} {C : Set X} (hg : AnalyticOnNhd ℝ g C) (hC : IsPreconnected C)
    (hne : ∃ y ∈ C, g y ≠ 0) :
    μ (C ∩ {x | g x = 0}) = 0 := by
  classical
  let S := fun n : ℕ => {x | x ∈ C ∧ iteratedFDeriv ℝ n g x = 0 ∧
    fderiv ℝ (iteratedFDeriv ℝ n g) x ≠ 0}
  apply measure_mono_null (t := ⋃ n, S n)
  · rintro x ⟨hx, hxzero⟩
    have hsome : ∃ n, iteratedFDeriv ℝ n g x ≠ 0 := by
      by_contra! h
      obtain ⟨p, r, hp⟩ := hg x hx
      have hdiag (n : ℕ) (z : X) : p n (fun _ => z) = 0 := by
        have hh := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ => z)
        rw [h n] at hh
        have hfact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        exact (mul_eq_zero.mp (show (n.factorial : ℝ) * p n (fun _ => z) = 0 by
          simpa [Fintype.card_perm, nsmul_eq_mul] using hh.symm)).resolve_left hfact
      have he : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [hp.eventually_hasSum_sub] with y hy
        exact hy.unique (by simp [hdiag])
      obtain ⟨y, hy, hgy⟩ := hne
      exact hgy (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hC hx he hy)
    have hzero : iteratedFDeriv ℝ 0 g x = 0 := by
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, show g x = 0 from hxzero]
      exact (continuousMultilinearCurryFin0 ℝ X ℝ).symm.map_zero
    have hfind : Nat.find hsome ≠ 0 := fun h =>
      (Nat.find_spec hsome) (h.symm ▸ hzero)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hfind
    have hprev : iteratedFDeriv ℝ n g x = 0 := by
      by_contra h
      exact (Nat.not_lt_of_ge (Nat.find_min' hsome h)) (by omega)
    have hnext := Nat.find_spec hsome
    rw [hn] at hnext
    refine mem_iUnion.mpr ⟨n, hx, hprev, ?_⟩
    intro hz
    apply hnext
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hz]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => X) ℝ).symm.map_zero
  · apply measure_iUnion_null_iff.mpr
    intro n
    exact regular_zero_null μ fun x hx => (hg.iteratedFDeriv n x hx).contDiffAt

private theorem fullMeasure_dense {k : ℕ} {C : Set (Space k)} (hC : IsOpen C)
    {A : Set C} (hA : FullMeasureIn C A) : Dense A := by
  apply dense_iff_inter_open.mpr
  intro O hO hOn
  by_contra! hn
  have hsub : Subtype.val '' O ⊆ Subtype.val '' Aᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, fun ha => (notMem_empty x) (hn ▸ (show x ∈ O ∩ A from ⟨hx, ha⟩)), rfl⟩
  exact ((hC.isOpenMap_subtype_val _ hO).measure_pos volume (hOn.image _)).ne'
    (measure_mono_null hsub hA)

private theorem incidence_closed {m k n : ℕ}
    {C : Set (Space k)} {f : Fin n → Space k → Space m}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) C) (W : Submodule ℝ (Space m)) :
    IsClosed (incidence C f W) := by
  unfold incidence
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => W.closed_of_finiteDimensional.preimage
    ((hf i).continuousOn.domRestrict)

private theorem incidence_analytic {m k n : ℕ}
    {C : Set (Space k)} {f : Fin n → Space k → Space m}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) C) (W : Submodule ℝ (Space m)) :
    RealAnalyticZeroSetIn C (incidence C f W) := by
  let b := Module.finBasis ℝ (Space m ⧸ W)
  let J := Fin (Module.finrank ℝ (Space m ⧸ W))
  let L : J → Space m →L[ℝ] ℝ := fun j => ((b.coord j).comp W.mkQ).toContinuousLinearMap
  let g := fun x => ∑ ij : Fin n × J, (L ij.2 (f ij.1 x)) ^ 2
  refine ⟨g, Finset.analyticOnNhd_fun_sum Finset.univ fun ij _ => ?_, ?_⟩
  · exact ((L ij.2).comp_analyticOnNhd (hf ij.1).restrictScalars).pow _
  ext x
  change (∀ i, f i x.val ∈ W) ↔ g x.val = 0
  change _ ↔ (∑ ij : Fin n × J, (L ij.2 (f ij.1 x.val)) ^ 2) = 0
  rw [Fintype.sum_eq_zero_iff_of_nonneg fun _ => sq_nonneg _]
  constructor
  · intro hx
    funext ij
    have hq : W.mkQ (f ij.1 x.val) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hx _)
    simp [L, hq]
  · intro hx i
    apply (Submodule.Quotient.mk_eq_zero W).mp
    apply b.repr.injective
    ext j
    have hj : (L j (f i x.val)) ^ 2 = 0 := congrFun hx (i, j)
    have hcoord : L j (f i x.val) = 0 := by
      simpa [pow_two] using hj
    simpa [L, Module.Basis.coord_apply] using hcoord

private theorem incidence_dichotomy {m k n : ℕ}
    {C : Set (Space k)} (hC : IsOpen C) (hc : IsPreconnected C)
    {f : Fin n → Space k → Space m}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) C) (W : Submodule ℝ (Space m)) :
    incidence C f W = univ ∨
      (IsClosed (incidence C f W) ∧ IsNowhereDense (incidence C f W) ∧
        FullMeasureIn C (incidence C f W)ᶜ) := by
  classical
  by_cases h : incidence C f W = univ
  · exact Or.inl h
  obtain ⟨g, hg, hg_eq⟩ := incidence_analytic hf W
  have hne : ∃ y ∈ C, g y ≠ 0 := by
    by_contra! hzero
    apply h
    rw [hg_eq]
    exact eq_univ_of_forall fun x => hzero x.val x.property
  have hnull : FullMeasureIn C (incidence C f W)ᶜ := by
    unfold FullMeasureIn
    rw [compl_compl, hg_eq]
    apply measure_mono_null _ (analytic_zero_null volume hg hc hne)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  have hclosed := incidence_closed hf W
  exact Or.inr ⟨hclosed, hclosed.isNowhereDense_iff.mpr (interior_eq_empty_iff_dense_compl.mpr
    (fullMeasure_dense hC hnull)), hnull⟩

private theorem rank_locus {m k n : ℕ} (b : Module.Basis (Fin (2*m)) ℝ (Space m))
    {C : Set (Space k)} {f : Fin n → Space k → Space m}
    (V : C → Submodule ℝ (Space m))
    (hrat : ∀ p, ∃ s, V p = plane b s)
    (hmem : ∀ p, p ∈ incidence C f (V p))
    (hleast : ∀ p s, p ∈ incidence C f (plane b s) → V p ≤ plane b s)
    (q : C) (hmax : ∀ p, Module.finrank ℝ (V p) ≤ Module.finrank ℝ (V q)) :
    {p : C | Module.finrank ℝ (V p) = Module.finrank ℝ (V q)} =
      ⋂ s : {s // Module.finrank ℝ (plane b s) < Module.finrank ℝ (V q)},
        (incidence C f (plane b s.val))ᶜ := by
  ext p
  rw [Set.mem_iInter]
  constructor
  · intro hp s hs
    change Module.finrank ℝ (V p) = Module.finrank ℝ (V q) at hp
    exact s.property.not_ge (hp.ge.trans (Submodule.finrank_mono (hleast p s.val hs)))
  · intro hp
    apply le_antisymm (hmax p)
    by_contra! h
    obtain ⟨s, hs⟩ := hrat p
    exact hp ⟨s, hs ▸ h⟩ (hs ▸ hmem p)

private theorem plane_locus {m k n : ℕ} (b : Module.Basis (Fin (2*m)) ℝ (Space m))
    {C : Set (Space k)} {f : Fin n → Space k → Space m}
    (V : C → Submodule ℝ (Space m))
    (hrat : ∀ p, ∃ s, V p = plane b s)
    (hmem : ∀ p, p ∈ incidence C f (V p))
    (hleast : ∀ p s, p ∈ incidence C f (plane b s) → V p ≤ plane b s)
    (q : C) :
    {p : C | V p = V q} =
      {p : C | Module.finrank ℝ (V p) = Module.finrank ℝ (V q)} ∩ incidence C f (V q) := by
  ext p
  constructor
  · intro (hp : V p = V q)
    exact ⟨congrArg (fun W : Submodule ℝ (Space m) => Module.finrank ℝ W) hp,
      hp ▸ hmem p⟩
  · rintro ⟨hdp, hp⟩
    apply Submodule.eq_of_le_of_finrank_eq _ hdp
    obtain ⟨s, hs⟩ := hrat q
    rw [hs] at hp ⊢
    exact hleast p s hp

private theorem connected_generic {m k n : ℕ} (b : Module.Basis (Fin (2*m)) ℝ (Space m))
    {C : Set (Space k)} (hC : IsOpen C) (hc : IsPreconnected C)
    {f : Fin n → Space k → Space m} (hf : ∀ i, AnalyticOnNhd ℂ (f i) C)
    (V : C → Submodule ℝ (Space m))
    (hrat : ∀ p, ∃ s, V p = plane b s)
    (hmem : ∀ p, p ∈ incidence C f (V p))
    (hleast : ∀ p s, p ∈ incidence C f (plane b s) → V p ≤ plane b s)
    (q : C) (hmax : ∀ p, Module.finrank ℝ (V p) ≤ Module.finrank ℝ (V q)) :
    let D := {p : C | Module.finrank ℝ (V p) = Module.finrank ℝ (V q)}
    (∀ p, V p ≤ V q) ∧ {p : C | V p = V q} = D ∧
      IsGδ D ∧ Dense D ∧ FullMeasureIn C D := by
  classical
  dsimp only
  let I := {s // Module.finrank ℝ (plane b s) ≤ Module.finrank ℝ (V q)}
  have hcover : C ⊆ ⋃ s : I, Subtype.val '' incidence C f (plane b s.val) := by
    intro x hx
    let p : C := ⟨x, hx⟩
    obtain ⟨s, hs⟩ := hrat p
    exact mem_iUnion.mpr ⟨⟨s, hs ▸ hmax p⟩, p, hs ▸ hmem p, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : I, incidence C f (plane b s.val) = univ := by
    by_contra! hn
    have hnull (s : I) : volume (Subtype.val '' incidence C f (plane b s.val)) = 0 := by
      have hh := (incidence_dichotomy hC hc hf (plane b s.val)).resolve_left (hn s)
      simpa [FullMeasureIn] using hh.2.2
    exact (hC.measure_pos volume ⟨q.val, q.property⟩).ne'
      (measure_mono_null hcover (measure_iUnion_null_iff.mpr hnull))
  have hq : V q = plane b s.val := by
    have hle := hleast q s.val (by rw [hs]; trivial)
    exact Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) s.property)
  have hle p : V p ≤ V q := by
    rw [hq]
    exact hleast p s.val (by rw [hs]; trivial)
  have he := plane_locus b V hrat hmem hleast q
  have hi : incidence C f (V q) = univ := hq.symm ▸ hs
  rw [hi, inter_univ] at he
  have hd := rank_locus b V hrat hmem hleast q hmax
  refine ⟨hle, he, ?_, ?_⟩
  · rw [hd]
    exact IsGδ.iInter_of_isOpen fun s => (incidence_closed hf (plane b s.val)).isOpen_compl
  · suffices hnull : FullMeasureIn C
        {p : C | Module.finrank ℝ (V p) = Module.finrank ℝ (V q)} from
      ⟨fullMeasure_dense hC hnull, hnull⟩
    unfold FullMeasureIn
    rw [hd, compl_iInter]
    simp only [compl_compl, image_iUnion]
    apply measure_iUnion_null_iff.mpr
    intro s
    have hproper : incidence C f (plane b s.val) ≠ univ := by
      intro h
      exact s.property.not_ge (Submodule.finrank_mono
        (hleast q s.val (by rw [h]; trivial)))
    have hh := (incidence_dichotomy hC hc hf (plane b s.val)).resolve_left hproper
    simpa [FullMeasureIn] using hh.2.2

end OMA.P_mo_333475_c3

open OMA.S_mo_333475_c3 OMA.P_mo_333475_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_333475_c3.main := by
  classical
  intro m k n b U hU f hf V hrat hmem hleast p₀ hmax
  let D := {p : U | Module.finrank ℝ (V p) = Module.finrank ℝ (V p₀)}
  let E := {p : U | V p = V p₀}
  have hd := rank_locus b V hrat hmem hleast p₀ hmax
  have he := plane_locus b V hrat hmem hleast p₀
  have hg : IsGδ D := by
    change IsGδ {p : U | Module.finrank ℝ (V p) = Module.finrank ℝ (V p₀)}
    rw [hd]
    exact IsGδ.iInter_of_isOpen fun s => (incidence_closed hf (plane b s.val)).isOpen_compl
  have eg : IsGδ E := by
    change IsGδ {p : U | V p = V p₀}
    rw [he]
    exact hg.inter (incidence_closed hf (V p₀)).isGδ
  refine ⟨hd, he, hg, eg, incidence_analytic hf, ?_, ?_⟩
  · intro C hCU hC hc
    have hfC i := (hf i).mono hCU
    refine ⟨incidence_dichotomy hC hc.isPreconnected hfC, ?_⟩
    let Vc := V ∘ Set.inclusion hCU
    let d := fun p : C => Module.finrank ℝ (Vc p)
    have hR : (range d).Finite := BddAbove.finite ⟨Module.finrank ℝ (V p₀), by
      rintro _ ⟨p, rfl⟩
      exact hmax (Set.inclusion hCU p)⟩
    have hrne : (range d).Nonempty := by
      obtain ⟨p, hp⟩ := hc.nonempty
      exact ⟨d ⟨p, hp⟩, mem_range_self _⟩
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Set.exists_max_image (range d) id hR hrne
    have hloc := connected_generic b hC hc.isPreconnected hfC Vc
      (fun p => hrat (Set.inclusion hCU p))
      (fun p => hmem (Set.inclusion hCU p))
      (fun p s h => hleast (Set.inclusion hCU p) s h)
      q (fun p => hq (d p) (mem_range_self p))
    obtain ⟨hle, hG, hgδ, hden, hfull⟩ := hloc
    refine ⟨q, hle, hG, hG.symm ▸ hgδ, hG.symm ▸ hden, hG.symm ▸ hfull, ?_, ?_⟩
    · ext p
      change d p = Module.finrank ℝ (V p₀) ↔
        Vc p = Vc q ∧ d q = Module.finrank ℝ (V p₀)
      constructor
      · intro hp
        have hqp : d p = d q := le_antisymm (hq (d p) (mem_range_self p))
          (hp.symm ▸ hmax (Set.inclusion hCU q))
        have hpG : Vc p = Vc q := (Set.ext_iff.mp hG p).2 hqp
        exact ⟨hpG, hqp.symm.trans hp⟩
      · rintro ⟨hp, hq₀⟩
        exact (congrArg (fun W : Submodule ℝ (Space m) => Module.finrank ℝ W) hp).trans hq₀
    · ext p
      change Vc p = V p₀ ↔ Vc p = Vc q ∧ Vc q = V p₀
      constructor
      · intro hp
        have hqle : d q ≤ d p := by
          change d q ≤ Module.finrank ℝ (Vc p)
          rw [hp]
          exact hmax (Set.inclusion hCU q)
        have heq : Vc p = Vc q := Submodule.eq_of_le_of_finrank_eq
          (hle p) (le_antisymm (hq (d p) (mem_range_self p)) hqle)
        exact ⟨heq, heq.symm.trans hp⟩
      · rintro ⟨hp, hq₀⟩
        exact hp.trans hq₀
  · intro hconn
    exact (connected_generic b hU hconn.isPreconnected hf V hrat hmem hleast p₀ hmax).2.imp
      (fun h => h) (fun h => h.2)
