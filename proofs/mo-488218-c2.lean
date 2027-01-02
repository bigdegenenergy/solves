import OMAStatements.S_mo_488218_c2

open CategoryTheory IsLocalRing OMA.S_mo_488218_c2

variable {K : Type} [Field K]

private theorem cell_le {x : K} {B : Subring K} :
    cell x ≤ B ↔ x ∈ B := by
  rw [cell, Subring.closure_le, Set.singleton_subset_iff]
  rfl

private theorem compatible_down {A B C : Subring K} [IsLocalRing A]
    (hAB : A ≤ B) (hBC : B ≤ C) (hC : Compatible A C) : Compatible A B := by
  obtain ⟨hAC, hC⟩ := hC
  refine ⟨hAB, fun hB => hC ?_⟩
  change (maximalIdeal A).map ((Subring.inclusion hBC).comp (Subring.inclusion hAB)) = ⊤
  rw [← Ideal.map_map, hB, Ideal.map_top]

private theorem compatible_valuation {A B : Subring K} [IsLocalRing A]
    (hB : Compatible A B) :
    ∃ (V : ValuationSubring K) (hBV : B ≤ V.toSubring) (hAV : A ≤ V.toSubring),
      IsLocalHom (Subring.inclusion hAV) := by
  obtain ⟨hAB, hB⟩ := hB
  obtain ⟨V, hV, hm⟩ := Ideal.image_subset_nonunits_valuationSubring _ hB
  refine ⟨V, hV, hAB.trans hV, ⟨?_⟩⟩
  intro a hu
  by_contra hn
  have ha : a ∈ maximalIdeal A := hn
  have hv : (a : K) ∈ V.nonunits := hm ⟨Subring.inclusion hAB a, Ideal.mem_map_of_mem _ ha, rfl⟩
  exact (V.coe_mem_nonunits_iff.mp hv) hu

private theorem compatible_sup {A : Subring K} [IsLocalRing A]
    {ι : Type} [Nonempty ι] (B : ι → Subring K) (hd : Directed (· ≤ ·) B)
    (hB : ∀ i, Compatible A (B i)) : Compatible A (⨆ i, B i) := by
  let C := ⨆ i, B i
  let h (i : ι) : A ≤ B i := (hB i).choose
  let J (i : ι) : Ideal (B i) := (maximalIdeal A).map (Subring.inclusion (h i))
  have hJ {i j : ι} (hij : B i ≤ B j) {a : B i} (ha : a ∈ J i) :
      Subring.inclusion hij a ∈ J j := by
    have he : (J i).map (Subring.inclusion hij) = J j := Ideal.map_map _ _
    exact he ▸ Ideal.mem_map_of_mem _ ha
  let i₀ : ι := Classical.choice inferInstance
  let hAC : A ≤ C := (h i₀).trans (le_iSup B i₀)
  refine ⟨hAC, fun ht => ?_⟩
  have hh : (1 : C) ∈ (maximalIdeal A).map (Subring.inclusion hAC) := (Ideal.eq_top_iff_one _).mp ht
  change (1 : C) ∈ Ideal.span _ at hh
  have lift_mem (b : C) (hb : b ∈ Ideal.span (Subring.inclusion hAC '' (maximalIdeal A : Set A))) :
      ∃ (i : ι) (a : B i), a ∈ J i ∧ (a : K) = b := by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨i₀, Subring.inclusion (h i₀) a, Ideal.mem_map_of_mem _ ha, rfl⟩
    | zero => exact ⟨i₀, 0, (J i₀).zero_mem, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨i, a, ha, ea⟩ := hx
      obtain ⟨j, b, hb, eb⟩ := hy
      obtain ⟨k, hik, hjk⟩ := hd i j
      exact ⟨k, _ + _, (J k).add_mem (hJ hik ha) (hJ hjk hb), by simpa using congrArg₂ (· + ·) ea eb⟩
    | smul x y _ hy =>
      obtain ⟨i, a, ha, ea⟩ := hy
      obtain ⟨j, hx⟩ := (Subring.mem_iSup_of_directed hd).mp x.property
      obtain ⟨k, hik, hjk⟩ := hd i j
      exact ⟨k, ⟨x, hjk hx⟩ * _, (J k).mul_mem_left _ (hJ hik ha), by simpa using congrArg ((x : K) * ·) ea⟩
  obtain ⟨i, a, ha, he⟩ := lift_mem 1 hh
  have ha1 : a = 1 := Subtype.ext he
  exact (hB i).choose_spec ((Ideal.eq_top_iff_one _).mpr (ha1 ▸ ha))

private theorem compatible_base (A : Subring K) [IsLocalRing A] : Compatible A A := by
  exact ⟨le_rfl, by simpa [show Subring.inclusion (le_rfl : A ≤ A) = RingHom.id A from rfl]
    using (maximalIdeal.isMaximal A).ne_top⟩

private theorem local_of_compatible {A : Subring K} [IsLocalRing A]
    (V : ValuationSubring K) (h : A ≤ V.toSubring) (hc : Compatible A V.toSubring) :
    IsLocalHom (Subring.inclusion h) := by
  letI : IsLocalRing V.toSubring := inferInstanceAs (IsLocalRing V)
  have hm : (maximalIdeal A).map (Subring.inclusion h) ≠ ⊤ := hc.choose_spec
  obtain ⟨M, hM, hmM⟩ := Ideal.exists_le_maximal _ hm
  exact ((local_hom_TFAE _).out 2 0).mp (hmM.trans (le_maximalIdeal hM.ne_top))

private theorem rlp_cells (d : K → K) {X Y : Subring K} (p : X ⟶ Y) :
    (generators d).rlp p ↔ ∀ z, cell (d z) ≤ Y → cell (d z) ≤ X := by
  constructor
  · intro hp z hz
    have hl := hp (homOfLE (bot_le : ⊥ ≤ cell (d z))) ⟨rfl, z, rfl⟩
    let sq : CommSq (homOfLE (bot_le : ⊥ ≤ X))
        (homOfLE (bot_le : ⊥ ≤ cell (d z))) p (homOfLE hz) := ⟨Subsingleton.elim _ _⟩
    letI : sq.HasLift := hl.sq_hasLift sq
    exact leOfHom sq.lift
  · intro h U V i hi
    obtain ⟨rfl, z, rfl⟩ := hi
    exact ⟨fun {_ g} _ => ⟨⟨homOfLE (h z (leOfHom g)), Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩⟩⟩

private theorem llp_cells (d : K → K) {A B : Subring K} (i : A ⟶ B)
    (h : B ≤ A ⊔ ⨆ z : {z // cell (d z) ≤ B}, cell (d z.1)) :
    (generators d).rlp.llp i := by
  intro X Y p hp
  refine ⟨fun {f g} _ => ⟨⟨homOfLE (h.trans (sup_le (leOfHom f) ?_)),
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  exact iSup_le fun z => (rlp_cells d p).mp hp z.1 (z.2.trans (leOfHom g))

private theorem cells_wfs (d : K → K) :
    MorphismProperty.IsWeakFactorizationSystem (generators d).rlp.llp (generators d).rlp := by
  refine ⟨(generators d).rlp_llp_rlp, rfl, ⟨?_⟩⟩
  intro A B f
  let C := A ⊔ ⨆ z : {z // cell (d z) ≤ B}, cell (d z.1)
  have hi : A ≤ C := le_sup_left
  have hp : C ≤ B := sup_le (leOfHom f) (iSup_le fun z => z.2)
  refine ⟨⟨C, homOfLE hi, homOfLE hp, Subsingleton.elim _ _, llp_cells d _ ?_,
    (rlp_cells d _).mpr ?_⟩⟩
  · let D (z : {z // cell (d z) ≤ C}) := cell (d z.1)
    refine sup_le le_sup_left (iSup_le ?_)
    intro z
    exact (le_iSup D ⟨z.1, (le_iSup (fun w : {w // cell (d w) ≤ B} => cell (d w.1)) z).trans le_sup_right⟩).trans le_sup_right
  · let D (z : {z // cell (d z) ≤ B}) := cell (d z.1)
    exact fun z hz => (le_iSup D ⟨z, hz⟩).trans le_sup_right

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_488218_c2.main := by
  intro K _
  classical
  let r : K → K → Prop := WellOrderingRel
  letI : IsWellOrder K r := WellOrderingRel.isWellOrder
  refine ⟨r, inferInstance, ?_⟩
  intro A _
  let wf : WellFounded r := IsWellFounded.wf
  let F (x : K) (prev : ∀ y, r y x → K) : K :=
    if Compatible A ((A ⊔ ⨆ y : {y // r y x}, cell (prev y.1 y.2)) ⊔ cell x)
    then x else x⁻¹
  let d := wf.fix F
  have hd (x : K) : d x = if Compatible A (stage r A d x ⊔ cell x) then x else x⁻¹ :=
    wf.fix_eq F x
  let B := stage r A d
  let C (x : K) := B x ⊔ cell (d x)
  have hd' (x : K) : d x = if Compatible A (B x ⊔ cell x) then x else x⁻¹ := hd x
  have hlt {x y : K} (hxy : r x y) : C x ≤ B y := by
    dsimp [C, B, stage]
    let D (z : {z // r z y}) := cell (d z.1)
    exact sup_le (sup_le le_sup_left
      (iSup_le fun z => (le_iSup D ⟨z.1, Trans.trans z.2 hxy⟩).trans le_sup_right))
      ((le_iSup D ⟨x, hxy⟩).trans le_sup_right)
  have hle {x y : K} (hxy : r x y) : C x ≤ C y := (hlt hxy).trans le_sup_left
  have hdir (x y : K) : C x ≤ C y ∨ C y ≤ C x := by
    rcases trichotomous_of r x y with h | rfl | h
    · exact Or.inl (hle h)
    · exact Or.inl le_rfl
    · exact Or.inr (hle h)
  have hgood (x : K) : Compatible A (C x) := by
    induction x using wf.induction with
    | h x ih =>
      have hb : Compatible A (B x) := by
        by_cases hn : Nonempty {y // r y x}
        · letI := hn
          let E (y : {y // r y x}) := C y.1
          have he : B x = ⨆ y, E y := by
            refine le_antisymm ?_ (iSup_le fun y => hlt y.2)
            refine sup_le ((le_sup_left.trans le_sup_left).trans (le_iSup E (Classical.choice hn))) ?_
            exact iSup_le fun y => le_sup_right.trans (le_iSup E y)
          rw [he]
          exact compatible_sup E (fun i j => (hdir i.1 j.1).elim
            (fun h => ⟨j, h, le_rfl⟩) (fun h => ⟨i, le_rfl, h⟩)) (fun y => ih y.1 y.2)
        · letI : IsEmpty {y // r y x} := not_nonempty_iff.mp hn
          simpa [B, stage] using compatible_base A
      rcases compatible_valuation hb with ⟨V, hBV, hAV, hv⟩
      letI : IsLocalRing V.toSubring := inferInstanceAs (IsLocalRing V)
      have hvC : Compatible A V.toSubring := ⟨hAV,
        ne_top_of_le_ne_top (maximalIdeal.isMaximal V.toSubring).ne_top
          (((local_hom_TFAE _).out 0 2).mp hv)⟩
      by_cases hx : Compatible A (B x ⊔ cell x)
      · simpa only [C, hd' x, if_pos hx] using hx
      · have hxV : x ∉ V.toSubring := fun h => hx (compatible_down
          (le_sup_left.trans le_sup_left) (sup_le hBV (cell_le.mpr h)) hvC)
        have hi : Compatible A (B x ⊔ cell x⁻¹) := compatible_down
          (le_sup_left.trans le_sup_left)
          (sup_le hBV (cell_le.mpr ((V.mem_or_inv_mem x).resolve_left hxV))) hvC
        simpa only [C, hd' x, if_neg hx] using hi
  have hg : Greedy r A d := by
    intro x
    change (Compatible A (B x ⊔ cell x) ∧ d x = x) ∨
      (¬ Compatible A (B x ⊔ cell x) ∧ d x = x⁻¹ ∧ Compatible A (B x ⊔ cell x⁻¹))
    by_cases hx : Compatible A (B x ⊔ cell x)
    · exact Or.inl ⟨hx, (hd' x).trans (if_pos hx)⟩
    · have he := (hd' x).trans (if_neg hx)
      exact Or.inr ⟨hx, he, by simpa only [C, he] using hgood x⟩
  let U := ⨆ x, C x
  have hU : U = A ⊔ ⨆ x, cell (d x) := by
    refine le_antisymm (iSup_le fun x => sup_le (sup_le le_sup_left ?_) ?_) ?_
    · exact iSup_le fun y => (le_iSup (fun x => cell (d x)) y.1).trans le_sup_right
    · exact (le_iSup (fun x => cell (d x)) x).trans le_sup_right
    · exact sup_le ((le_sup_left.trans le_sup_left).trans (le_iSup C 0))
        (iSup_le fun x => le_sup_right.trans (le_iSup C x))
  have hc : Compatible A U := compatible_sup C (fun i j => (hdir i j).elim
    (fun h => ⟨j, h, le_rfl⟩) (fun h => ⟨i, le_rfl, h⟩)) hgood
  let V : ValuationSubring K := ⟨U, fun x => by
    have hx : d x ∈ U := (le_iSup C x) ((show cell (d x) ≤ C x from le_sup_right) (cell_le.mp le_rfl))
    rcases hg x with ⟨_, he⟩ | ⟨_, he, _⟩
    · exact Or.inl (he ▸ hx)
    · exact Or.inr (he ▸ hx)⟩
  have hAV : A ≤ V.toSubring := hc.choose
  refine ⟨d, hg, cells_wfs d, V, hAV, llp_cells d _ ?_,
    (rlp_cells d _).mpr (fun x _ => le_sup_right.trans (le_iSup C x)),
    local_of_compatible V hAV hc⟩
  change U ≤ _
  rw [hU]
  let D (x : {x // cell (d x) ≤ V.toSubring}) := cell (d x.1)
  exact sup_le_sup_left (iSup_le fun x => le_iSup D ⟨x, le_sup_right.trans (le_iSup C x)⟩) _
