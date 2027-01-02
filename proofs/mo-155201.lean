import OMAStatements.S_mo_155201

open OMA.S_mo_155201 Manifold Set Filter Topology
open scoped ContDiff

namespace OMA.P_mo_155201

abbrev AC1 := AddCircle (1 : ℝ)
abbrev I01 := Icc (0 : ℝ) 1
abbrev I01_0 : I01 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
abbrev I01_1 : I01 := ⟨1, right_mem_Icc.mpr zero_le_one⟩

lemma preconnected_Ioo_subset {s : Set ℝ} (hs : IsPreconnected s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    Ioo a b ⊆ s := Ioo_subset_Icc_self.trans (hs.Icc_subset ha hb)

/-! Section 1: AddCircle 1 and Circle helpers -/

noncomputable def unitCircleHomeo : AC1 ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

lemma coe_int_zero (k : ℤ) : ((k : ℝ) : AC1) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩

lemma coe_one_zero : ((1 : ℝ) : AC1) = 0 := AddCircle.coe_period (1 : ℝ)

lemma equivIco_coe (a : ℝ) (z : AC1) : (((AddCircle.equivIco (1 : ℝ) a z).1 : ℝ) : AC1) = z :=
  AddCircle.coe_equivIco

lemma locallyConnectedSpace_addCircle : LocallyConnectedSpace (AC1) :=
  (QuotientAddGroup.isQuotientMap_mk _).isCoinducing.locallyConnectedSpace

lemma locallyConnectedSpace_circle : LocallyConnectedSpace Circle :=
  haveI := locallyConnectedSpace_addCircle
  unitCircleHomeo.isQuotientMap.isCoinducing.locallyConnectedSpace

lemma addCircle_coe_ne_of_mem_Ioo {a x : ℝ} (hx : x ∈ Ioo a (a + 1)) :
    (x : AC1) ≠ (a : AC1) := by
  intro h
  have h1 : x ∈ Ico a (a + 1) := ⟨hx.1.le, hx.2⟩
  have h2 : a ∈ Ico a (a + 1) := ⟨le_rfl, by linarith⟩
  have h3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).mp h
  linarith [hx.1]

noncomputable def addCircleIooHomeo (a : ℝ) :
    Ioo a (a + 1) ≃ₜ {z : AC1 // z ≠ (a : AC1)} := by
  refine Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective
      (fun x : Ioo a (a + 1) => ⟨(x.1 : AC1), addCircle_coe_ne_of_mem_Ioo x.2⟩)
      ⟨?_, ?_⟩) ?_ ?_
  · intro x y hxy
    have h1 : (x.1 : AC1) = (y.1 : AC1) := congrArg Subtype.val hxy
    have hx : x.1 ∈ Ico a (a + 1) := ⟨x.2.1.le, x.2.2⟩
    have hy : y.1 ∈ Ico a (a + 1) := ⟨y.2.1.le, y.2.2⟩
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp h1)
  · intro ⟨z, hz⟩
    let y := AddCircle.equivIco (1 : ℝ) a z
    have hy_coe : (y.1 : AC1) = z := equivIco_coe a z
    have hy_ne : y.1 ≠ a := by
      intro h
      apply hz
      rw [← hy_coe, h]
    refine ⟨⟨y.1, lt_of_le_of_ne y.2.1 hy_ne.symm, y.2.2⟩, Subtype.ext hy_coe⟩
  · exact (QuotientAddGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  · intro U hU
    rw [isOpen_induced_iff] at hU ⊢
    rcases hU with ⟨V, hV, rfl⟩
    refine ⟨((↑) : ℝ → AC1) '' (V ∩ Ioo a (a + 1)),
      QuotientAddGroup.isOpenMap_coe _ (hV.inter isOpen_Ioo), ?_⟩
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨x, ⟨hxV, hxI⟩, hxz⟩
      exact ⟨⟨x, hxI⟩, hxV, Subtype.ext hxz⟩
    · rintro ⟨⟨x, hxI⟩, hxV, hxz⟩
      exact ⟨x, ⟨hxV, hxI⟩, congrArg Subtype.val hxz⟩

lemma addCircleIooHomeo_symm_coe {a x : ℝ} (hx : x ∈ Ioo a (a + 1)) :
    ((addCircleIooHomeo a).symm ⟨(x : AC1), addCircle_coe_ne_of_mem_Ioo hx⟩).1 = x := by
  have h := (addCircleIooHomeo a).symm_apply_apply ⟨x, hx⟩
  exact congrArg Subtype.val h

lemma coe_addCircleIooHomeo_symm (a : ℝ) (z : {z : AC1 // z ≠ (a : AC1)}) :
    (((addCircleIooHomeo a).symm z).1 : AC1) = z.1 := by
  have h := (addCircleIooHomeo a).apply_symm_apply z
  exact congrArg Subtype.val h

lemma isPreconnected_Ioo_prod_diff_singleton {a b c d : ℝ} {x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo c d) :
    IsPreconnected (((Ioo a b) ×ˢ (Ioo c d)) \ {(x₀, y₀)}) := by
  let R₁ : Set (ℝ × ℝ) := Ioo a x₀ ×ˢ Ioo c d
  let R₂ : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c y₀
  let R₃ : Set (ℝ × ℝ) := Ioo x₀ b ×ˢ Ioo c d
  let R₄ : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo y₀ d
  have h1 : IsPreconnected R₁ := isPreconnected_Ioo.prod isPreconnected_Ioo
  have h2 : IsPreconnected R₂ := isPreconnected_Ioo.prod isPreconnected_Ioo
  have h3 : IsPreconnected R₃ := isPreconnected_Ioo.prod isPreconnected_Ioo
  have h4 : IsPreconnected R₄ := isPreconnected_Ioo.prod isPreconnected_Ioo
  have h12 : IsPreconnected (R₁ ∪ R₂) :=
    h1.union' ⟨((a + x₀) / 2, (c + y₀) / 2),
      ⟨⟨by linarith [hx₀.1], by linarith [hx₀.1]⟩, ⟨by linarith [hy₀.1], by (first | linarith [hy₀.2] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩⟩,
      ⟨⟨by linarith [hx₀.1], by (first | linarith [hx₀.2] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩, ⟨by linarith [hy₀.1], by linarith [hy₀.1]⟩⟩⟩ h2
  have h123 : IsPreconnected ((R₁ ∪ R₂) ∪ R₃) :=
    h12.union' ⟨((x₀ + b) / 2, (c + y₀) / 2),
      Or.inr ⟨⟨by (first | linarith [hx₀.1] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by linarith [hx₀.2]⟩, ⟨by linarith [hy₀.1], by linarith [hy₀.1]⟩⟩,
      ⟨⟨by linarith [hx₀.2], by linarith [hx₀.2]⟩, ⟨by linarith [hy₀.1], by (first | linarith [hy₀.2] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩⟩⟩ h3
  have h1234 : IsPreconnected (((R₁ ∪ R₂) ∪ R₃) ∪ R₄) :=
    h123.union' ⟨((x₀ + b) / 2, (y₀ + d) / 2),
      Or.inr ⟨⟨by linarith [hx₀.2], by linarith [hx₀.2]⟩, ⟨by (first | linarith [hy₀.1] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by linarith [hy₀.2]⟩⟩,
      ⟨⟨by (first | linarith [hx₀.1] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by linarith [hx₀.2]⟩, ⟨by linarith [hy₀.2], by linarith [hy₀.2]⟩⟩⟩ h4
  convert h1234 using 1
  ext ⟨x, y⟩
  simp only [R₁, R₂, R₃, R₄, mem_diff, mem_prod, mem_Ioo, mem_singleton_iff, Prod.mk.injEq,
    mem_union]
  constructor
  · rintro ⟨⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩, hne⟩
    by_cases hx : x = x₀
    · have hy : y ≠ y₀ := fun h => hne ⟨hx, h⟩
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hax, hxb⟩, ⟨hcy, hlt⟩⟩))
      · exact Or.inr ⟨⟨hax, hxb⟩, ⟨hgt, hyd⟩⟩
    · rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hax, hlt⟩, ⟨hcy, hyd⟩⟩))
      · exact Or.inl (Or.inr ⟨⟨hgt, hxb⟩, ⟨hcy, hyd⟩⟩)
  · rintro (((⟨⟨hax, hxx⟩, ⟨hcy, hyd⟩⟩ | ⟨⟨hax, hxb⟩, ⟨hcy, hyy⟩⟩) |
        ⟨⟨hxx, hxb⟩, ⟨hcy, hyd⟩⟩) | ⟨⟨hax, hxb⟩, ⟨hyy, hyd⟩⟩)
    · exact ⟨⟨⟨hax, hxx.trans hx₀.2⟩, ⟨hcy, hyd⟩⟩, fun h => hxx.ne h.1⟩
    · exact ⟨⟨⟨hax, hxb⟩, ⟨hcy, hyy.trans hy₀.2⟩⟩, fun h => hyy.ne h.2⟩
    · exact ⟨⟨⟨hx₀.1.trans hxx, hxb⟩, ⟨hcy, hyd⟩⟩, fun h => hxx.ne' h.1⟩
    · exact ⟨⟨⟨hax, hxb⟩, ⟨hy₀.1.trans hyy, hyd⟩⟩, fun h => hyy.ne' h.2⟩

lemma no_open_box_in_addCircle {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (f : ℝ × ℝ → AC1)
    (hcont : ContinuousOn f (Ioo a b ×ˢ Ioo c d))
    (hinj : InjOn f (Ioo a b ×ˢ Ioo c d))
    (hopen : ∀ U ⊆ Ioo a b ×ˢ Ioo c d, IsOpen U → IsOpen (f '' U)) : False := by
  let m₁ := (a + b) / 2
  let q : ℝ × ℝ := ((m₁ + b) / 2, (c + d) / 2)
  have hq : q ∈ Ioo a b ×ˢ Ioo c d :=
    ⟨⟨by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩, ⟨by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩⟩
  rcases QuotientAddGroup.mk_surjective (f q) with ⟨a₀, ha₀⟩
  let R : Set (ℝ × ℝ) := Ioo a m₁ ×ˢ Ioo c d
  have hR_sub : R ⊆ Ioo a b ×ˢ Ioo c d := by
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, hy⟩
    exact ⟨⟨h1, by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩, hy⟩
  have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hR_ne : ∀ p ∈ R, f p ≠ (a₀ : AC1) := by
    intro p hp hfp
    rw [ha₀] at hfp
    have := hinj (hR_sub hp) hq hfp
    have hpx : p.1 = q.1 := congrArg Prod.fst this
    (first | linarith [hp.1.2] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))
  let g : R → ℝ := fun p => ((addCircleIooHomeo a₀).symm ⟨f p.1, hR_ne p.1 p.2⟩).1
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun p : R => f p.1) := (hcont.mono hR_sub).restrict
    have h2 : Continuous (fun p : R => (⟨f p.1, hR_ne p.1 p.2⟩ :
        {z : AC1 // z ≠ (a₀ : AC1)})) := h1.subtype_mk _
    exact continuous_subtype_val.comp ((addCircleIooHomeo a₀).symm.continuous.comp h2)
  have hg_inj : Function.Injective g := by
    intro p₁ p₂ h
    have h1 : (addCircleIooHomeo a₀).symm ⟨f p₁.1, hR_ne p₁.1 p₁.2⟩ =
        (addCircleIooHomeo a₀).symm ⟨f p₂.1, hR_ne p₂.1 p₂.2⟩ := Subtype.ext h
    have h2 := (addCircleIooHomeo a₀).symm.injective h1
    exact Subtype.ext (hinj (hR_sub p₁.2) (hR_sub p₂.2) (congrArg Subtype.val h2))
  let p₀ : ℝ × ℝ := ((a + m₁) / 2, (c + d) / 2)
  have hp₀ : p₀ ∈ R := ⟨⟨by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩, ⟨by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩⟩
  have hrange_open : IsOpen (range g) := by
    have hfg : IsOpen (f '' R) := hopen R hR_sub hR_open
    have hpre : IsOpen ((Subtype.val : {z : AC1 // z ≠ (a₀ : AC1)} →
        AC1) ⁻¹' (f '' R)) := hfg.preimage continuous_subtype_val
    have himg : IsOpen ((addCircleIooHomeo a₀).symm ''
        ((Subtype.val : {z : AC1 // z ≠ (a₀ : AC1)} →
          AC1) ⁻¹' (f '' R))) :=
      (addCircleIooHomeo a₀).symm.isOpenMap _ hpre
    have hval : IsOpen (Subtype.val '' ((addCircleIooHomeo a₀).symm ''
        ((Subtype.val : {z : AC1 // z ≠ (a₀ : AC1)} →
          AC1) ⁻¹' (f '' R)))) :=
      isOpen_Ioo.isOpenMap_subtype_val _ himg
    convert hval using 1
    ext r
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      exact ⟨(addCircleIooHomeo a₀).symm ⟨f p, hR_ne p hp⟩,
        ⟨⟨f p, hR_ne p hp⟩, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨z, hz⟩, ⟨p, hp, hpz⟩, rfl⟩, rfl⟩
      obtain rfl : f p = z := hpz
      exact ⟨⟨p, hp⟩, rfl⟩
  have hgp₀_mem : g ⟨p₀, hp₀⟩ ∈ range g := mem_range_self _
  rcases Metric.isOpen_iff.mp hrange_open (g ⟨p₀, hp₀⟩) hgp₀_mem with ⟨ε, hε, hball⟩
  have hu_mem : g ⟨p₀, hp₀⟩ - ε / 2 ∈ range g :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hv_mem : g ⟨p₀, hp₀⟩ + ε / 2 ∈ range g :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hconn_R : IsPreconnected (R \ {p₀}) :=
    isPreconnected_Ioo_prod_diff_singleton ⟨by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩ ⟨by linarith, by linarith⟩
  have hconn_sub : IsPreconnected ((Subtype.val : R → ℝ × ℝ) ⁻¹' (R \ {p₀})) := by
    have hpre : (Subtype.val : R → ℝ × ℝ) ⁻¹' (R \ {p₀}) = {⟨p₀, hp₀⟩}ᶜ := by
      ext ⟨p, hp⟩; simp [hp]
    rw [hpre]
    have himg : IsPreconnected ((Subtype.val : R → ℝ × ℝ) '' ({⟨p₀, hp₀⟩}ᶜ : Set R)) := by
      convert hconn_R using 1
      ext p; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_diff, Subtype.exists]
      constructor
      · rintro ⟨q, hq, hne, rfl⟩; exact ⟨hq, fun h => hne (Subtype.ext h)⟩
      · rintro ⟨hp, hne⟩; exact ⟨p, hp, fun h => hne (congrArg Subtype.val h), rfl⟩
    exact isPreconnected_iff_subset_of_disjoint_closed.mpr (by
      intro U V hU hV hsub hdisj
      rw [isClosed_induced_iff] at hU hV
      rcases hU with ⟨U', hU', rfl⟩
      rcases hV with ⟨V', hV', rfl⟩
      have hsub' : R \ {p₀} ⊆ U' ∪ V' := by
        intro p hp
        have : (⟨p, hp.1⟩ : R) ∈ ({⟨p₀, hp₀⟩}ᶜ : Set R) := fun h => hp.2 (congrArg Subtype.val h)
        exact hsub this
      have hdisj' : ((R \ {p₀}) ∩ (U' ∩ V')).Nonempty → False := by
        rintro ⟨p, hp, hpU, hpV⟩
        exact Set.eq_empty_iff_forall_notMem.mp hdisj ⟨p, hp.1⟩
          ⟨fun h => hp.2 (congrArg Subtype.val h), hpU, hpV⟩
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn_R U' V' hU' hV' hsub'
          (Set.not_nonempty_iff_eq_empty.mp hdisj') with h | h
      · left; intro ⟨p, hp⟩ hp'; exact h ⟨hp, fun heq => hp' (Subtype.ext heq)⟩
      · right; intro ⟨p, hp⟩ hp'; exact h ⟨hp, fun heq => hp' (Subtype.ext heq)⟩)
  have hconn_img : IsPreconnected (g '' ((Subtype.val : R → ℝ × ℝ) ⁻¹' (R \ {p₀}))) :=
    hconn_sub.image g hg_cont.continuousOn
  have heq_img : g '' ((Subtype.val : R → ℝ × ℝ) ⁻¹' (R \ {p₀})) = range g \ {g ⟨p₀, hp₀⟩} := by
    ext y
    simp only [mem_image, mem_preimage, mem_diff, mem_singleton_iff, mem_range]
    constructor
    · rintro ⟨p, ⟨_, hne⟩, rfl⟩
      exact ⟨⟨p, rfl⟩, fun h => hne (congrArg Subtype.val (hg_inj h))⟩
    · rintro ⟨⟨p, rfl⟩, hne⟩
      exact ⟨p, ⟨p.2, fun h => hne (congrArg g (Subtype.ext h))⟩, rfl⟩
  rw [heq_img] at hconn_img
  have hmem : g ⟨p₀, hp₀⟩ ∈ range g \ {g ⟨p₀, hp₀⟩} :=
    preconnected_Ioo_subset hconn_img (a := g ⟨p₀, hp₀⟩ - ε / 2) (b := g ⟨p₀, hp₀⟩ + ε / 2)
      ⟨hu_mem, fun h => by rw [mem_singleton_iff] at h; linarith⟩
      ⟨hv_mem, fun h => by rw [mem_singleton_iff] at h; linarith⟩ ⟨by linarith, by linarith⟩
  exact hmem.2 rfl

lemma strictMonoOn_or_strictAntiOn_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioo a b)) (hinj : InjOn f (Ioo a b)) :
    StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  let x₀ := (2 * a + b) / 3
  let y₀ := (a + 2 * b) / 3
  have hx₀ : x₀ ∈ Ioo a b := ⟨by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩
  have hy₀ : y₀ ∈ Ioo a b := ⟨by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩
  have hxy₀ : x₀ < y₀ := by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))
  have hne : f x₀ ≠ f y₀ := fun h => hxy₀.ne (hinj hx₀ hy₀ h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    intro x hx y hy hxy
    let u := min x x₀
    let v := max y y₀
    have huv : u ≤ v := le_trans (min_le_left _ _) (le_trans hxy.le (le_max_left _ _))
    have hsub : Icc u v ⊆ Ioo a b := by
      intro z hz
      exact ⟨lt_of_lt_of_le (lt_min hx.1 hx₀.1) hz.1, lt_of_le_of_lt hz.2 (max_lt hy.2 hy₀.2)⟩
    rcases (hcont.mono hsub).strictMonoOn_of_injOn_Icc' huv (hinj.mono hsub) with hm | ha
    · exact hm ⟨min_le_left _ _, le_trans hxy.le (le_max_left _ _)⟩
        ⟨le_trans (min_le_left _ _) hxy.le, le_max_left _ _⟩ hxy
    · exfalso
      have := ha ⟨min_le_right _ _, le_trans hxy₀.le (le_max_right _ _)⟩
        ⟨le_trans (min_le_right _ _) hxy₀.le, le_max_right _ _⟩ hxy₀
      linarith
  · right
    intro x hx y hy hxy
    let u := min x x₀
    let v := max y y₀
    have huv : u ≤ v := le_trans (min_le_left _ _) (le_trans hxy.le (le_max_left _ _))
    have hsub : Icc u v ⊆ Ioo a b := by
      intro z hz
      exact ⟨lt_of_lt_of_le (lt_min hx.1 hx₀.1) hz.1, lt_of_le_of_lt hz.2 (max_lt hy.2 hy₀.2)⟩
    rcases (hcont.mono hsub).strictMonoOn_of_injOn_Icc' huv (hinj.mono hsub) with hm | ha
    · exfalso
      have := hm ⟨min_le_right _ _, le_trans hxy₀.le (le_max_right _ _)⟩
        ⟨le_trans (min_le_right _ _) hxy₀.le, le_max_right _ _⟩ hxy₀
      linarith
    · exact ha ⟨min_le_left _ _, le_trans hxy.le (le_max_left _ _)⟩
        ⟨le_trans (min_le_left _ _) hxy.le, le_max_left _ _⟩ hxy

lemma strictMonoOn_of_injOn_Ico_zero {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ico 0 b)) (hinj : InjOn f (Ico 0 b))
    (hf0 : f 0 = 0) (hf_nonneg : ∀ x ∈ Ico 0 b, 0 ≤ f x) :
    StrictMonoOn f (Ico 0 b) := by
  intro x hx y hy hxy
  have hsub : Icc 0 y ⊆ Ico 0 b := fun z hz => ⟨hz.1, lt_of_le_of_lt hz.2 hy.2⟩
  rcases (hcont.mono hsub).strictMonoOn_of_injOn_Icc' hy.1 (hinj.mono hsub) with hm | ha
  · exact hm ⟨hx.1, hxy.le⟩ ⟨hy.1, le_rfl⟩ hxy
  · exfalso
    have hypos : 0 < y := lt_of_le_of_lt hx.1 hxy
    have := ha ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩ hypos
    linarith [hf_nonneg y hy]

lemma addCircle_coe_ne_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : (x : AC1) ≠ 0 := fun h =>
  addCircle_coe_ne_of_mem_Ioo (a := 0) (x := x) ⟨hx.1, by linarith [hx.2]⟩ h

def IsOrientPreserving (g : AC1 ≃ₜ AC1) : Prop :=
  ∃ a₀ : ℝ, ∃ ha : (a₀ : AC1) = g 0,
    ∀ x y : ℝ, ∀ hx : x ∈ Ioo (0 : ℝ) 1, ∀ hy : y ∈ Ioo (0 : ℝ) 1, x < y →
      ((addCircleIooHomeo a₀).symm ⟨g (x : AC1), fun h =>
          addCircle_coe_ne_zero hx (g.injective (h.trans ha))⟩).1 <
      ((addCircleIooHomeo a₀).symm ⟨g (y : AC1), fun h =>
          addCircle_coe_ne_zero hy (g.injective (h.trans ha))⟩).1

lemma addCircle_sub_eq_int_of_coe_eq {x y : ℝ}
    (h : (x : AC1) = (y : AC1)) :
    ∃ k : ℤ, x - y = k := by
  have h0 : ((x - y : ℝ) : AC1) = 0 := by
    rw [QuotientAddGroup.mk_sub, h, sub_self]
  rcases (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0 with ⟨k, hk⟩
  exact ⟨k, by simpa using hk.symm⟩

lemma isOrientPreserving_of_local_strictMono (g : AC1 ≃ₜ AC1)
    {x₀ δ : ℝ} (hδ : 0 < δ) (φ : ℝ → ℝ)
    (hφ_cont : ContinuousOn φ (Ioo (x₀ - δ) (x₀ + δ)))
    (hφ_eq : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), (φ x : AC1) = g (x : AC1))
    (hφ_mono : StrictMonoOn φ (Ioo (x₀ - δ) (x₀ + δ))) :
    IsOrientPreserving g := by
  rcases QuotientAddGroup.mk_surjective (g 0) with ⟨a₀, ha₀⟩
  refine ⟨a₀, ha₀, ?_⟩
  have hne0 : ∀ x ∈ Ioo (0 : ℝ) 1, g (x : AC1) ≠ (a₀ : AC1) := by
    intro x hx h
    have := g.injective (h.trans ha₀)
    exact addCircle_coe_ne_zero hx this
  let F : ℝ → ℝ := fun x =>
    if hx : x ∈ Ioo (0 : ℝ) 1 then ((addCircleIooHomeo a₀).symm ⟨g x, hne0 x hx⟩).1 else 0
  have hF_cont : ContinuousOn F (Ioo 0 1) := by
    have h1 : Continuous (fun x : Ioo (0 : ℝ) 1 =>
        ((addCircleIooHomeo a₀).symm ⟨g x.1, hne0 x.1 x.2⟩).1) :=
      continuous_subtype_val.comp ((addCircleIooHomeo a₀).symm.continuous.comp
        ((g.continuous.comp (QuotientAddGroup.continuous_mk.comp continuous_subtype_val)).subtype_mk _))
    rw [continuousOn_iff_continuous_restrict]
    convert h1 using 1
    ext ⟨x, hx⟩; exact dif_pos hx
  have hF_inj : InjOn F (Ioo 0 1) := by
    intro x hx y hy hxy
    simp only [F, hx, hy, ↓reduceDIte] at hxy
    have h1 := (addCircleIooHomeo a₀).symm.injective (Subtype.ext hxy)
    have h2 := g.injective (congrArg Subtype.val h1)
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨hx.1.le, by linarith [hx.2]⟩ ⟨hy.1.le, by linarith [hy.2]⟩).mp h2
  rcases strictMonoOn_or_strictAntiOn_Ioo one_pos hF_cont hF_inj with hmono | hanti
  · intro x y hx hy hxy
    have h := hmono hx hy hxy
    simp only [F, hx, hy, ↓reduceDIte] at h
    exact h
  · exfalso
    let x₁ := if (x₀ : AC1) = 0 then x₀ + min (δ / 2) (1 / 4) else x₀
    have hx₁_mem : x₁ ∈ Ioo (x₀ - δ) (x₀ + δ) := by
      by_cases h : (x₀ : AC1) = 0
      · simp only [x₁, h, ↓reduceIte]
        have hm1 : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
        have hm2 : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
        exact ⟨by linarith, by linarith⟩
      · simp only [x₁, h, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
    have hx₁_ne : (x₁ : AC1) ≠ 0 := by
      by_cases h : (x₀ : AC1) = 0
      · simp only [x₁, h, ↓reduceIte]
        intro h0
        rw [QuotientAddGroup.mk_add, h, zero_add] at h0
        have hm1 : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
        have hm2 : min (δ / 2) (1 / 4) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        exact addCircle_coe_ne_of_mem_Ioo ⟨hm1, by linarith⟩ (by simpa using h0)
      · simpa [x₁, h] using h
    let k : ℤ := ⌊x₁⌋
    let t₁ : ℝ := x₁ - k
    have ht₁_mem : t₁ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have hle : (k : ℝ) ≤ x₁ := Int.floor_le x₁
        have hne : (k : ℝ) ≠ x₁ := by
          intro heq
          apply hx₁_ne
          rw [← heq]
          exact coe_int_zero k
        linarith [lt_of_le_of_ne hle hne]
      · linarith [Int.lt_floor_add_one x₁]
    let η := min (min t₁ (1 - t₁)) (min (x₁ - (x₀ - δ)) ((x₀ + δ) - x₁)) / 2
    have hη : 0 < η := by
      have h1 : 0 < t₁ := ht₁_mem.1
      have h2 : 0 < 1 - t₁ := by linarith [ht₁_mem.2]
      have h3 : 0 < x₁ - (x₀ - δ) := by linarith [hx₁_mem.1]
      have h4 : 0 < (x₀ + δ) - x₁ := by linarith [hx₁_mem.2]
      positivity
    let J := Ioo (t₁ - η) (t₁ + η)
    have hJ_sub1 : J ⊆ Ioo 0 1 := by
      intro t ht
      have hm1 : η ≤ t₁ / 2 := by
        have := min_le_left (min t₁ (1 - t₁)) (min (x₁ - (x₀ - δ)) ((x₀ + δ) - x₁))
        have := le_trans this (min_le_left t₁ (1 - t₁))
        (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))
      have hm2 : η ≤ (1 - t₁) / 2 := by
        have := min_le_left (min t₁ (1 - t₁)) (min (x₁ - (x₀ - δ)) ((x₀ + δ) - x₁))
        have := le_trans this (min_le_right t₁ (1 - t₁))
        (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hJ_sub2 : (fun t : ℝ => t + (k : ℝ)) '' J ⊆ Ioo (x₀ - δ) (x₀ + δ) := by
      rintro _ ⟨t, ht, rfl⟩
      have hm3 : η ≤ (x₁ - (x₀ - δ)) / 2 := by
        have := min_le_right (min t₁ (1 - t₁)) (min (x₁ - (x₀ - δ)) ((x₀ + δ) - x₁))
        have := le_trans this (min_le_left _ _)
        (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))
      have hm4 : η ≤ ((x₀ + δ) - x₁) / 2 := by
        have := min_le_right (min t₁ (1 - t₁)) (min (x₁ - (x₀ - δ)) ((x₀ + δ) - x₁))
        have := le_trans this (min_le_right _ _)
        (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let d : ℝ → ℝ := fun t => F t - φ (t + k)
    have hd_cont : ContinuousOn d J :=
      (hF_cont.mono hJ_sub1).sub (hφ_cont.comp (continuous_id.add continuous_const).continuousOn
        (fun t ht => hJ_sub2 ⟨t, ht, rfl⟩))
    have hd_int : ∀ t ∈ J, ∃ m : ℤ, d t = m := by
      intro t ht
      apply addCircle_sub_eq_int_of_coe_eq
      have hFt : (F t : AC1) = g (t : AC1) := by
        simp only [F, hJ_sub1 ht, ↓reduceDIte]
        exact coe_addCircleIooHomeo_symm a₀ _
      have hφt : (φ (t + k) : AC1) = g ((t + k : ℝ) : AC1) :=
        hφ_eq (t + k) (hJ_sub2 ⟨t, ht, rfl⟩)
      have htk : ((t + k : ℝ) : AC1) = (t : AC1) := by
        rw [QuotientAddGroup.mk_add]
        have hk0 : ((k : ℝ) : AC1) = 0 := coe_int_zero k
        rw [hk0, add_zero]
      rw [hFt, hφt, htk]
    have hd_const : ∀ t ∈ J, d t = d t₁ := by
      intro t ht
      rcases hd_int t₁ ⟨by linarith, by linarith⟩ with ⟨m₀, hm₀⟩
      have hconn : IsPreconnected (d '' J) := isPreconnected_Ioo.image d hd_cont
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmid : (m₀ : ℝ) - 1 / 2 ∈ d '' J := by
          rcases hd_int t ht with ⟨m, hm⟩
          have hmlt : m < m₀ := by exact_mod_cast (by linarith [hm, hm₀] : (m : ℝ) < (m₀ : ℝ))
          have hmle : (m : ℝ) ≤ (m₀ : ℝ) - 1 := by
            have : m ≤ m₀ - 1 := Int.le_sub_one_of_lt hmlt
            exact_mod_cast this
          exact preconnected_Ioo_subset hconn ⟨t, ht, rfl⟩ ⟨t₁, ⟨by linarith, by linarith⟩, rfl⟩
            ⟨by linarith, by linarith⟩
        rcases hmid with ⟨s, hs, hds⟩
        rcases hd_int s hs with ⟨ms, hms⟩
        have h1 : (2 * ms : ℤ) = 2 * m₀ - 1 := by
          exact_mod_cast (by linarith [hds, hms] : (2 * ms : ℝ) = (2 * m₀ - 1 : ℝ))
        omega
      · have hmid : (m₀ : ℝ) + 1 / 2 ∈ d '' J := by
          rcases hd_int t ht with ⟨m, hm⟩
          have hmlt : m₀ < m := by exact_mod_cast (by linarith [hm, hm₀] : (m₀ : ℝ) < (m : ℝ))
          have hmge : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by
            have : m₀ + 1 ≤ m := Int.add_one_le_of_lt hmlt
            exact_mod_cast this
          exact preconnected_Ioo_subset hconn ⟨t₁, ⟨by linarith, by linarith⟩, rfl⟩ ⟨t, ht, rfl⟩
            ⟨by linarith, by linarith⟩
        rcases hmid with ⟨s, hs, hds⟩
        rcases hd_int s hs with ⟨ms, hms⟩
        have h1 : (2 * ms : ℤ) = 2 * m₀ + 1 := by
          exact_mod_cast (by linarith [hds, hms] : (2 * ms : ℝ) = (2 * m₀ + 1 : ℝ))
        omega
    let t₂ := t₁ + η / 2
    have ht₁J : t₁ ∈ J := ⟨by linarith, by linarith⟩
    have ht₂J : t₂ ∈ J := ⟨by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩
    have hFlt : F t₂ < F t₁ := hanti (hJ_sub1 ht₁J) (hJ_sub1 ht₂J) (by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)))
    have hφlt : φ (t₁ + k) < φ (t₂ + k) :=
      hφ_mono (hJ_sub2 ⟨t₁, ht₁J, rfl⟩) (hJ_sub2 ⟨t₂, ht₂J, rfl⟩) (by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)))
    have heq := hd_const t₂ ht₂J
    dsimp only [d] at heq
    linarith

lemma orientation_preserving_isotopy (g : AC1 ≃ₜ AC1)
    (hg : IsOrientPreserving g) :
    ∃ H : I01 × AC1 → AC1,
      Continuous H ∧
      (∀ z, H (I01_0, z) = z) ∧
      (∀ z, H (I01_1, z) = g z) ∧
      (∀ s, Function.Bijective (fun z => H (s, z))) := by
  rcases hg with ⟨a₀, ha₀, hmono⟩
  have hne0 : ∀ x ∈ Ioo (0 : ℝ) 1, g (x : AC1) ≠ (a₀ : AC1) := by
    intro x hx h
    have := g.injective (h.trans ha₀)
    exact addCircle_coe_ne_zero hx this
  let f : ℝ → ℝ := fun x =>
    if hx : x ∈ Ioo (0 : ℝ) 1 then ((addCircleIooHomeo a₀).symm ⟨g x, hne0 x hx⟩).1
    else if x ≤ 0 then a₀ else a₀ + 1
  have hf0 : f 0 = a₀ := by simp [f]
  have hf1 : f 1 = a₀ + 1 := by simp [f]
  have hf_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, f x ∈ Ioo a₀ (a₀ + 1) := by
    intro x hx
    simp only [f, hx, ↓reduceDIte]
    exact ((addCircleIooHomeo a₀).symm ⟨g x, hne0 x hx⟩).2
  have hf_coe : ∀ x ∈ I01, (f x : AC1) = g (x : AC1) := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp [hf0, ha₀]
    · by_cases h1 : x = 1
      · subst h1
        rw [hf1, QuotientAddGroup.mk_add, ha₀]
        have h10 : ((1 : ℝ) : AC1) = 0 := coe_one_zero
        rw [h10, add_zero]
      · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
        simp only [f, hx', ↓reduceDIte]
        exact coe_addCircleIooHomeo_symm a₀ _
  have hf_mono : StrictMonoOn f (I01) := by
    intro x hx y hy hxy
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy1 : y = 1
      · subst hy1; rw [hf0, hf1]; linarith
      · have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hxy, lt_of_le_of_ne hy.2 hy1⟩
        rw [hf0]; exact (hf_Ioo y hy').1
    · by_cases hy1 : y = 1
      · subst hy1
        have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hxy⟩
        rw [hf1]; exact (hf_Ioo x hx').2
      · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_lt_of_le hxy hy.2⟩
        have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 hxy, lt_of_le_of_ne hy.2 hy1⟩
        simp only [f, hx', hy', ↓reduceDIte]
        exact hmono x y hx' hy' hxy
  have hf_cont : ContinuousOn f (I01) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let y := min (a₀ + ε / 2) (a₀ + 1 / 2)
      have hy : y ∈ Ioo a₀ (a₀ + 1) := ⟨lt_min (by linarith) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      let z := g.symm (y : AC1)
      have hz : z ≠ 0 := by
        intro h
        have hgy : (y : AC1) = g 0 := by
          calc (y : AC1) = g z := (g.apply_symm_apply _).symm
            _ = g 0 := by rw [h]
        exact addCircle_coe_ne_of_mem_Ioo hy (hgy.trans ha₀.symm)
      let δ := ((addCircleIooHomeo 0).symm ⟨z, by simpa using hz⟩).1
      have hδ_mem : δ ∈ Ioo (0 : ℝ) 1 := by
        have h := ((addCircleIooHomeo 0).symm ⟨z, by simpa using hz⟩).2
        exact ⟨h.1, h.2.trans_eq (zero_add 1)⟩
      have hfδ : f δ = y := by
        simp only [f, hδ_mem, ↓reduceDIte]
        have hδ_coe : (δ : AC1) = z := coe_addCircleIooHomeo_symm 0 _
        have hgδ : g (δ : AC1) = (y : AC1) := by
          rw [hδ_coe]; exact g.apply_symm_apply _
        have : (⟨g (δ : AC1), hne0 δ hδ_mem⟩ :
            {w : AC1 // w ≠ (a₀ : AC1)}) =
            ⟨(y : AC1), addCircle_coe_ne_of_mem_Ioo hy⟩ := Subtype.ext hgδ
        rw [this, addCircleIooHomeo_symm_coe hy]
      refine ⟨δ, hδ_mem.1, fun t ht htd => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at htd
      rw [Real.dist_eq, hf0]
      by_cases ht0 : t = 0
      · subst ht0; simp [hf0, hε]
      · have hft_gt : a₀ < f t := by
          rw [← hf0]; exact hf_mono ⟨le_rfl, zero_le_one⟩ ht (lt_of_le_of_ne ht.1 (Ne.symm ht0))
        have hft_lt : f t < y := by
          rw [← hfδ]; exact hf_mono ht ⟨hδ_mem.1.le, hδ_mem.2.le⟩ htd
        rw [abs_of_pos (by linarith)]
        have hy_le : y ≤ a₀ + ε / 2 := min_le_left _ _
        linarith
    · by_cases hx1 : x = 1
      · subst hx1
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        let y := max (a₀ + 1 - ε / 2) (a₀ + 1 / 2)
        have hy : y ∈ Ioo a₀ (a₀ + 1) := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith) (by linarith)⟩
        let z := g.symm (y : AC1)
        have hz : z ≠ 0 := by
          intro h
          have hgy : (y : AC1) = g 0 := by
            calc (y : AC1) = g z := (g.apply_symm_apply _).symm
              _ = g 0 := by rw [h]
          exact addCircle_coe_ne_of_mem_Ioo hy (hgy.trans ha₀.symm)
        let δ₀ := ((addCircleIooHomeo 0).symm ⟨z, by simpa using hz⟩).1
        have hδ₀_mem : δ₀ ∈ Ioo (0 : ℝ) 1 := by
          have h := ((addCircleIooHomeo 0).symm ⟨z, by simpa using hz⟩).2
          exact ⟨h.1, h.2.trans_eq (zero_add 1)⟩
        have hfδ₀ : f δ₀ = y := by
          simp only [f, hδ₀_mem, ↓reduceDIte]
          have hδ_coe : (δ₀ : AC1) = z := coe_addCircleIooHomeo_symm 0 _
          have hgδ : g (δ₀ : AC1) = (y : AC1) := by
            rw [hδ_coe]; exact g.apply_symm_apply _
          have : (⟨g (δ₀ : AC1), hne0 δ₀ hδ₀_mem⟩ :
              {w : AC1 // w ≠ (a₀ : AC1)}) =
              ⟨(y : AC1), addCircle_coe_ne_of_mem_Ioo hy⟩ := Subtype.ext hgδ
          rw [this, addCircleIooHomeo_symm_coe hy]
        refine ⟨1 - δ₀, by linarith [hδ₀_mem.2], fun t ht htd => ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])] at htd
        rw [Real.dist_eq, hf1]
        by_cases ht1 : t = 1
        · subst ht1; simp [hf1, hε]
        · have hft_lt : f t < a₀ + 1 := by
            rw [← hf1]; exact hf_mono ht ⟨zero_le_one, le_rfl⟩ (lt_of_le_of_ne ht.2 ht1)
          have hft_gt : y < f t := by
            rw [← hfδ₀]; exact hf_mono ⟨hδ₀_mem.1.le, hδ₀_mem.2.le⟩ ht (by linarith)
          rw [abs_of_neg (by linarith)]
          have hy_ge : a₀ + 1 - ε / 2 ≤ y := le_max_left _ _
          linarith
      · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
        have h1 : ContinuousOn f (Ioo 0 1) := by
          have hc : Continuous (fun t : Ioo (0 : ℝ) 1 =>
              ((addCircleIooHomeo a₀).symm ⟨g t.1, hne0 t.1 t.2⟩).1) :=
            continuous_subtype_val.comp ((addCircleIooHomeo a₀).symm.continuous.comp
              ((g.continuous.comp (QuotientAddGroup.continuous_mk.comp continuous_subtype_val)).subtype_mk _))
          rw [continuousOn_iff_continuous_restrict]
          convert hc using 1
          ext ⟨t, ht⟩; exact dif_pos ht
        exact (h1.continuousAt (isOpen_Ioo.mem_nhds hx')).continuousWithinAt
  let H_raw : I01 × I01 → AC1 :=
    fun p => (((1 - p.1.1) * p.2.1 + p.1.1 * f p.2.1 : ℝ) : AC1)
  have hH_raw_cont : Continuous H_raw := by
    have h1 : Continuous (fun p : I01 × I01 => (1 - p.1.1) * p.2.1) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous (fun p : I01 × I01 => p.1.1 * f p.2.1) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (hf_cont.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun p => p.2.2))
    exact QuotientAddGroup.continuous_mk.comp (h1.add h2)
  let q : I01 × I01 → I01 × AC1 :=
    fun p => (p.1, (p.2.1 : AC1))
  have hq_cont : Continuous q :=
    continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_snd))
  have hq_surj : Function.Surjective q := by
    rintro ⟨s, z⟩
    let y := AddCircle.equivIco (1 : ℝ) 0 z
    have hy_coe : (y.1 : AC1) = z := equivIco_coe 0 z
    exact ⟨(s, ⟨y.1, y.2.1, by linarith [y.2.2]⟩), Prod.ext rfl hy_coe⟩
  have hq_quot : Topology.IsQuotientMap q :=
    hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  have hH_resp : ∀ p₁ p₂, q p₁ = q p₂ → H_raw p₁ = H_raw p₂ := by
    rintro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ hqeq
    have hs : s₁ = s₂ := congrArg Prod.fst hqeq
    subst hs
    have hx : (x₁.1 : AC1) = (x₂.1 : AC1) := congrArg Prod.snd hqeq
    by_cases heq : x₁ = x₂
    · rw [heq]
    · have hcase : (x₁.1 = 0 ∧ x₂.1 = 1) ∨ (x₁.1 = 1 ∧ x₂.1 = 0) := by
        rcases addCircle_sub_eq_int_of_coe_eq hx with ⟨k, hk⟩
        have hlo : (-1 : ℝ) ≤ (k : ℝ) := by linarith [x₁.2.1, x₂.2.2, hk]
        have hhi : (k : ℝ) ≤ 1 := by linarith [x₁.2.2, x₂.2.1, hk]
        have hk1 : -1 ≤ k := by exact_mod_cast hlo
        have hk2 : k ≤ 1 := by exact_mod_cast hhi
        interval_cases k
        · left; push_cast at hk; constructor <;> linarith [x₁.2.1, x₂.2.2, hk]
        · exfalso; apply heq; push_cast at hk; exact Subtype.ext (by linarith)
        · right; push_cast at hk; constructor <;> linarith [x₁.2.2, x₂.2.1, hk]
      have h01 : H_raw (s₁, I01_0) =
          H_raw (s₁, I01_1) := by
        dsimp only [H_raw]
        rw [hf0, hf1]
        have hdiff : ((1 - s₁.1) * 1 + s₁.1 * (a₀ + 1)) = ((1 - s₁.1) * 0 + s₁.1 * a₀) + 1 := by ring
        rw [hdiff]
        exact (AddCircle.coe_add_period (1 : ℝ) _).symm
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hx1 : x₁ = I01_0 := Subtype.ext h1
        have hx2 : x₂ = I01_1 := Subtype.ext h2
        rw [hx1, hx2, h01]
      · have hx1 : x₁ = I01_1 := Subtype.ext h1
        have hx2 : x₂ = I01_0 := Subtype.ext h2
        rw [hx1, hx2, h01]
  let H : I01 × AC1 → AC1 :=
    fun p => H_raw (hq_surj p).choose
  have hH_comp : ∀ p, H (q p) = H_raw p := fun p => hH_resp _ _ (hq_surj (q p)).choose_spec
  have hH_cont : Continuous H := by
    rw [hq_quot.continuous_iff]
    convert hH_raw_cont using 1
    ext p; exact hH_comp p
  refine ⟨H, hH_cont, ?_, ?_, ?_⟩
  · intro z
    rcases hq_surj (I01_0, z) with ⟨⟨s, x⟩, hsx⟩
    have hs : s = I01_0 := congrArg Prod.fst hsx
    have hx : (x.1 : AC1) = z := congrArg Prod.snd hsx
    rw [← hsx, hH_comp]
    simp [H_raw, hs, hx]
  · intro z
    rcases hq_surj (I01_1, z) with ⟨⟨s, x⟩, hsx⟩
    have hs : s = I01_1 := congrArg Prod.fst hsx
    have hx : (x.1 : AC1) = z := congrArg Prod.snd hsx
    rw [← hsx, hH_comp]
    simp only [H_raw, hs, sub_self, zero_mul, one_mul, zero_add]
    rw [hf_coe x.1 x.2, hx]
  · intro s
    let hs_fun : ℝ → ℝ := fun x => (1 - s.1) * x + s.1 * f x
    have hs_mono : StrictMonoOn hs_fun (Icc 0 1) := by
      intro x hx y hy hxy
      have hfx : f x < f y := hf_mono hx hy hxy
      dsimp only [hs_fun]
      by_cases hs0 : s.1 = 0
      · rw [hs0]; linarith
      · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
        have h1 : (1 - s.1) * x ≤ (1 - s.1) * y := mul_le_mul_of_nonneg_left hxy.le (by linarith [s.2.2])
        have h2 : s.1 * f x < s.1 * f y := mul_lt_mul_of_pos_left hfx hspos
        linarith
    have hs_cont : ContinuousOn hs_fun (Icc 0 1) :=
      (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hf_cont)
    have hs0 : hs_fun 0 = s.1 * a₀ := by simp [hs_fun, hf0]
    have hs1 : hs_fun 1 = s.1 * a₀ + 1 := by simp [hs_fun, hf1]; ring
    constructor
    · intro z₁ z₂ hz
      let y₁ := AddCircle.equivIco (1 : ℝ) 0 z₁
      let y₂ := AddCircle.equivIco (1 : ℝ) 0 z₂
      have hy₁_coe : (y₁.1 : AC1) = z₁ := equivIco_coe 0 z₁
      have hy₂_coe : (y₂.1 : AC1) = z₂ := equivIco_coe 0 z₂
      have hy₁_Icc : y₁.1 ∈ I01 := ⟨y₁.2.1, by linarith [y₁.2.2]⟩
      have hy₂_Icc : y₂.1 ∈ I01 := ⟨y₂.2.1, by linarith [y₂.2.2]⟩
      have h1 : H (s, z₁) = (hs_fun y₁.1 : AC1) := by
        rw [← hy₁_coe]; exact hH_comp (s, ⟨y₁.1, hy₁_Icc⟩)
      have h2 : H (s, z₂) = (hs_fun y₂.1 : AC1) := by
        rw [← hy₂_coe]; exact hH_comp (s, ⟨y₂.1, hy₂_Icc⟩)
      change H (s, z₁) = H (s, z₂) at hz
      rw [h1, h2] at hz
      have h1_Ico : hs_fun y₁.1 ∈ Ico (s.1 * a₀) (s.1 * a₀ + 1) := by
        constructor
        · rw [← hs0]; exact hs_mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hy₁_Icc y₁.2.1
        · rw [← hs1]; exact hs_mono hy₁_Icc ⟨zero_le_one, le_rfl⟩ (by linarith [y₁.2.2])
      have h2_Ico : hs_fun y₂.1 ∈ Ico (s.1 * a₀) (s.1 * a₀ + 1) := by
        constructor
        · rw [← hs0]; exact hs_mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hy₂_Icc y₂.2.1
        · rw [← hs1]; exact hs_mono hy₂_Icc ⟨zero_le_one, le_rfl⟩ (by linarith [y₂.2.2])
      have heq_hs := (AddCircle.coe_eq_coe_iff_of_mem_Ico h1_Ico h2_Ico).mp hz
      have heq_y := hs_mono.injOn hy₁_Icc hy₂_Icc heq_hs
      rw [← hy₁_coe, ← hy₂_coe, heq_y]
    · intro w
      let y := AddCircle.equivIco (1 : ℝ) (s.1 * a₀) w
      have hy_coe : (y.1 : AC1) = w := equivIco_coe _ w
      have hy_mem : y.1 ∈ Icc (hs_fun 0) (hs_fun 1) := by
        rw [hs0, hs1]; exact ⟨y.2.1, y.2.2.le⟩
      rcases intermediate_value_Icc zero_le_one hs_cont hy_mem with ⟨x, hx, hfx⟩
      refine ⟨(x : AC1), ?_⟩
      refine (hH_comp (s, ⟨x, hx⟩)).trans ?_
      change ((hs_fun x : ℝ) : AC1) = w
      rw [hfx, hy_coe]

/-! Section 2: EuclideanHalfSpace 2 helpers, BoxChart, and leaf discreteness -/

noncomputable def mkE2 (t s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

@[simp] lemma mkE2_apply_zero (t s : ℝ) : mkE2 t s 0 = t := by
  simp [mkE2, EuclideanSpace.single_apply]

@[simp] lemma mkE2_apply_one (t s : ℝ) : mkE2 t s 1 = s := by
  simp [mkE2, EuclideanSpace.single_apply]

lemma mkE2_eta (p : EuclideanSpace ℝ (Fin 2)) : mkE2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp

lemma continuous_mkE2 : Continuous (fun p : ℝ × ℝ => mkE2 p.1 p.2) :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

lemma continuous_e2_coord (i : Fin 2) : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))

lemma halfSpace_isOpen_ball {U : Set (EuclideanHalfSpace 2)} (hU : IsOpen U)
    {p : EuclideanHalfSpace 2} (hp : p ∈ U) :
    ∃ ε > 0, ∀ q : EuclideanHalfSpace 2, dist q.1 p.1 < ε → q ∈ U := by
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  rcases Metric.isOpen_iff.mp hV p.1 hp with ⟨ε, hε, hball⟩
  exact ⟨ε, hε, fun q hq => hball hq⟩

noncomputable def mkHalf (t s : ℝ) (ht : 0 ≤ t) : EuclideanHalfSpace 2 :=
  ⟨mkE2 t s, by simpa using ht⟩

@[simp] lemma mkHalf_val_zero (t s : ℝ) (ht : 0 ≤ t) : (mkHalf t s ht).1 0 = t := by
  simp [mkHalf]

@[simp] lemma mkHalf_val_one (t s : ℝ) (ht : 0 ≤ t) : (mkHalf t s ht).1 1 = s := by
  simp [mkHalf]

lemma mkHalf_eta (p : EuclideanHalfSpace 2) : mkHalf (p.1 0) (p.1 1) p.2 = p :=
  Subtype.ext (mkE2_eta p.1)

lemma mem_range_halfSpace_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ range (𝓡∂ 2) ↔ 0 ≤ p 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

structure BoxChart (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (r : Setoid M) where
  e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)
  mem_atlas : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  target_eq : e.target = {p : EuclideanHalfSpace 2 | p.1 0 ∈ Ioo a b ∧ p.1 1 ∈ Ioo c d}
  plaque : ∀ y ∈ e.source, ∀ z ∈ e.source, (e y).1 0 = (e z).1 0 → r y z

section FoliationContext

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {r : Setoid M}

lemma leaf_isCompact (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x : M) :
    IsCompact {y : M | r x y} := by
  rcases hcirc x with ⟨h⟩
  haveI : CompactSpace {y : M | r x y} := h.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

lemma leaf_isClosed (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x : M) :
    IsClosed {y : M | r x y} :=
  (leaf_isCompact hcirc x).isClosed

lemma leaf_isPreconnected (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x : M) :
    IsPreconnected {y : M | r x y} := by
  rcases hcirc x with ⟨h⟩
  haveI : ConnectedSpace {y : M | r x y} := h.symm.surjective.connectedSpace h.symm.continuous
  exact isPreconnected_iff_subset_of_disjoint_closed.mpr (by
    intro U V hU hV hsub hdisj
    have hconn := isPreconnected_univ (α := {y : M | r x y})
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn
      (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' V)
      (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
      (fun ⟨y, hy⟩ _ => hsub hy)
      (by
        ext ⟨y, hy⟩
        simp only [mem_inter_iff, mem_univ, true_and, mem_preimage, mem_empty_iff_false, iff_false]
        intro ⟨h1, h2⟩
        have : y ∈ {y : M | r x y} ∩ (U ∩ V) := ⟨hy, h1, h2⟩
        rw [hdisj] at this
        exact this) with h1 | h2
    · left; intro y hy; exact h1 (mem_univ ⟨y, hy⟩)
    · right; intro y hy; exact h2 (mem_univ ⟨y, hy⟩))

lemma leaf_locallyConnected (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x : M) :
    LocallyConnectedSpace {y : M | r x y} := by
  rcases hcirc x with ⟨h⟩
  haveI : LocallyConnectedSpace Circle := locallyConnectedSpace_circle
  exact h.symm.isQuotientMap.isCoinducing.locallyConnectedSpace

lemma boxChart_mem_target_iff (B : BoxChart M r) (p : EuclideanHalfSpace 2) :
    p ∈ B.e.target ↔ p.1 0 ∈ Ioo B.a B.b ∧ p.1 1 ∈ Ioo B.c B.d := by
  rw [B.target_eq]; rfl

lemma leaf_plaques_no_Ioo (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B : BoxChart M r) (x : M) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hsub : Ioo u v ⊆ {t : ℝ | ∃ y ∈ B.e.source, (B.e y).1 0 = t ∧ r x y}) : False := by
  have hcd : B.c < B.d := by
    rcases hsub (show (u + v) / 2 ∈ Ioo u v from ⟨by linarith, by linarith⟩) with ⟨y, hy, _, _⟩
    have ht := (boxChart_mem_target_iff B (B.e y)).mp (B.e.map_source hy)
    linarith [ht.2.1, ht.2.2]
  have huv_ab : Ioo u v ⊆ Ioo B.a B.b := by
    intro t ht
    rcases hsub ht with ⟨y, hy, hyt, _⟩
    have hmt := (boxChart_mem_target_iff B (B.e y)).mp (B.e.map_source hy)
    rw [← hyt]; exact hmt.1
  rcases hcirc x with ⟨hL⟩
  let eC : {y : M | r x y} ≃ₜ AC1 := hL.trans unitCircleHomeo.symm
  have hmem_L : ∀ p : ℝ × ℝ, p ∈ Ioo u v ×ˢ Ioo B.c B.d →
      ∃ ht : 0 ≤ p.1, B.e.symm (mkHalf p.1 p.2 ht) ∈ {y : M | r x y} := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have ht0 : 0 ≤ t := le_trans hu ht.1.le
    refine ⟨ht0, ?_⟩
    rcases hsub ht with ⟨y, hy, hyt, hxy⟩
    have hp_tgt : mkHalf t s ht0 ∈ B.e.target := by
      rw [boxChart_mem_target_iff]; exact ⟨by simpa using huv_ab ht, by simpa using hs⟩
    have hp_src : B.e.symm (mkHalf t s ht0) ∈ B.e.source := B.e.map_target hp_tgt
    have h0eq : (B.e (B.e.symm (mkHalf t s ht0))).1 0 = (B.e y).1 0 := by
      rw [B.e.right_inv hp_tgt, mkHalf_val_zero, hyt]
    exact r.trans hxy (r.symm (B.plaque _ hp_src _ hy h0eq))
  let f : ℝ × ℝ → AC1 := fun p =>
    if hp : p ∈ Ioo u v ×ˢ Ioo B.c B.d then
      eC ⟨B.e.symm (mkHalf p.1 p.2 (le_trans hu hp.1.1.le)), (hmem_L p hp).2⟩
    else 0
  apply no_open_box_in_addCircle huv hcd f
  · -- ContinuousOn f
    have hcont_sub : Continuous (fun p : (Ioo u v ×ˢ Ioo B.c B.d : Set (ℝ × ℝ)) =>
        eC ⟨B.e.symm (mkHalf p.1.1 p.1.2 (le_trans hu p.2.1.1.le)), (hmem_L p.1 p.2).2⟩) := by
      refine eC.continuous.comp (Continuous.subtype_mk ?_ _)
      have hmk : Continuous (fun p : (Ioo u v ×ˢ Ioo B.c B.d : Set (ℝ × ℝ)) =>
          mkHalf p.1.1 p.1.2 (le_trans hu p.2.1.1.le)) :=
        (continuous_mkE2.comp continuous_subtype_val).subtype_mk _
      exact B.e.continuousOn_invFun.comp_continuous hmk (fun p => by
        rw [boxChart_mem_target_iff]
        exact ⟨by simpa using huv_ab p.2.1, by simpa using p.2.2⟩)
    rw [continuousOn_iff_continuous_restrict]
    convert hcont_sub using 1
    ext ⟨p, hp⟩; exact dif_pos hp
  · -- InjOn f
    intro p₁ hp₁ p₂ hp₂ hfeq
    simp only [f, hp₁, hp₂, ↓reduceDIte] at hfeq
    have h1 := congrArg Subtype.val (eC.injective hfeq)
    have ht1 : mkHalf p₁.1 p₁.2 (le_trans hu hp₁.1.1.le) ∈ B.e.target := by
      rw [boxChart_mem_target_iff]; exact ⟨by simpa using huv_ab hp₁.1, by simpa using hp₁.2⟩
    have ht2 : mkHalf p₂.1 p₂.2 (le_trans hu hp₂.1.1.le) ∈ B.e.target := by
      rw [boxChart_mem_target_iff]; exact ⟨by simpa using huv_ab hp₂.1, by simpa using hp₂.2⟩
    have h2 : mkHalf p₁.1 p₁.2 (le_trans hu hp₁.1.1.le) =
        mkHalf p₂.1 p₂.2 (le_trans hu hp₂.1.1.le) := by
      have := congrArg B.e h1
      rwa [B.e.right_inv ht1, B.e.right_inv ht2] at this
    ext
    · simpa using congrArg (fun q : EuclideanHalfSpace 2 => q.1 0) h2
    · simpa using congrArg (fun q : EuclideanHalfSpace 2 => q.1 1) h2
  · -- Open map on open subsets U ⊆ Ioo u v ×ˢ Ioo B.c B.d
    intro U hU_sub hU_open
    let W_H : Set (EuclideanHalfSpace 2) := {p | (p.1 0, p.1 1) ∈ U}
    have hW_H_open : IsOpen W_H :=
      hU_open.preimage (((continuous_e2_coord 0).comp continuous_subtype_val).prodMk
        ((continuous_e2_coord 1).comp continuous_subtype_val))
    have hW_H_sub : W_H ⊆ B.e.target := by
      intro p hp
      rw [boxChart_mem_target_iff]
      exact ⟨huv_ab (hU_sub hp).1, (hU_sub hp).2⟩
    have hW_M_open : IsOpen (B.e.symm '' W_H) :=
      B.e.isOpen_image_symm_of_subset_target hW_H_open hW_H_sub
    have hW_L_open : IsOpen ((Subtype.val : {y : M | r x y} → M) ⁻¹' (B.e.symm '' W_H)) :=
      hW_M_open.preimage continuous_subtype_val
    have himg : f '' U = eC '' ((Subtype.val : {y : M | r x y} → M) ⁻¹' (B.e.symm '' W_H)) := by
      ext z
      simp only [mem_image, mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨p, hpU, rfl⟩
        have hp := hU_sub hpU
        simp only [f, hp, ↓reduceDIte]
        refine ⟨B.e.symm (mkHalf p.1 p.2 (le_trans hu hp.1.1.le)), (hmem_L p hp).2,
          ⟨mkHalf p.1 p.2 (le_trans hu hp.1.1.le), by simpa [W_H] using hpU, rfl⟩, rfl⟩
      · rintro ⟨y, hyL, ⟨q, hqW, rfl⟩, rfl⟩
        have hqU : (q.1 0, q.1 1) ∈ U := hqW
        have hqbox := hU_sub hqU
        refine ⟨(q.1 0, q.1 1), hqU, ?_⟩
        simp only [f, hqbox, ↓reduceDIte]
        congr 1
        apply Subtype.ext
        dsimp only
        rw [mkHalf_eta]
    rw [himg]
    exact eC.isOpenMap _ hW_L_open

lemma leaf_plaques_isolated (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B : BoxChart M r) (x : M) {t₀ : ℝ}
    (ht₀ : ∃ y ∈ B.e.source, (B.e y).1 0 = t₀ ∧ r x y) :
    ∃ δ > 0, ∀ y ∈ B.e.source, r x y → |(B.e y).1 0 - t₀| < δ → (B.e y).1 0 = t₀ := by
  rcases ht₀ with ⟨x₀, hx₀_src, hx₀_t, hx₀_r⟩
  haveI : LocallyConnectedSpace {y : M | r x y} := leaf_locallyConnected hcirc x
  have hopen_L : IsOpen ((Subtype.val : {y : M | r x y} → M) ⁻¹' B.e.source) :=
    B.e.open_source.preimage continuous_subtype_val
  have hmem_L : (⟨x₀, hx₀_r⟩ : {y : M | r x y}) ∈ (Subtype.val ⁻¹' B.e.source) := hx₀_src
  let W := connectedComponentIn (Subtype.val ⁻¹' B.e.source) (⟨x₀, hx₀_r⟩ : {y : M | r x y})
  have hW_open : IsOpen W := hopen_L.connectedComponentIn
  have hW_sub : W ⊆ Subtype.val ⁻¹' B.e.source := connectedComponentIn_subset _ _
  have hW_conn : IsPreconnected W := isPreconnected_connectedComponentIn
  have hW_mem : (⟨x₀, hx₀_r⟩ : {y : M | r x y}) ∈ W := mem_connectedComponentIn hmem_L
  let proj0 : {y : M | r x y} → ℝ := fun y => (B.e y.1).1 0
  have hproj_cont : ContinuousOn proj0 W := by
    have h1 : ContinuousOn (fun y : M => (B.e y).1 0) B.e.source :=
      ((continuous_e2_coord 0).comp continuous_subtype_val).comp_continuousOn B.e.continuousOn
    exact h1.comp continuous_subtype_val.continuousOn (fun y hy => hW_sub hy)
  have himg_conn : IsPreconnected (proj0 '' W) := hW_conn.image proj0 hproj_cont
  have himg_const : ∀ y ∈ W, proj0 y = t₀ := by
    intro y hy
    by_contra hne
    have ht₀_mem : t₀ ∈ proj0 '' W := ⟨⟨x₀, hx₀_r⟩, hW_mem, hx₀_t⟩
    have hy_mem : proj0 y ∈ proj0 '' W := ⟨y, hy, rfl⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hIoo : Ioo (proj0 y) t₀ ⊆ proj0 '' W := preconnected_Ioo_subset himg_conn hy_mem ht₀_mem
      exact leaf_plaques_no_Ioo hcirc B x (B.e y.1).2 hlt (fun t ht => by
        rcases hIoo ht with ⟨z, hzW, rfl⟩
        exact ⟨z.1, hW_sub hzW, rfl, z.2⟩)
    · have hIoo : Ioo t₀ (proj0 y) ⊆ proj0 '' W := preconnected_Ioo_subset himg_conn ht₀_mem hy_mem
      exact leaf_plaques_no_Ioo hcirc B x (by rw [← hx₀_t]; exact (B.e x₀).2) hgt (fun t ht => by
        rcases hIoo ht with ⟨z, hzW, rfl⟩
        exact ⟨z.1, hW_sub hzW, rfl, z.2⟩)
  rw [isOpen_induced_iff] at hW_open
  rcases hW_open with ⟨U, hU_open, hU_eq⟩
  have hx₀_U : x₀ ∈ U ∩ B.e.source := by
    have : (⟨x₀, hx₀_r⟩ : {y : M | r x y}) ∈ Subtype.val ⁻¹' U := by rw [hU_eq]; exact hW_mem
    exact ⟨this, hx₀_src⟩
  have hEU_open : IsOpen (B.e '' (U ∩ B.e.source)) :=
    B.e.isOpen_image_of_subset_source (hU_open.inter B.e.open_source) inter_subset_right
  have hx₀_EU : B.e x₀ ∈ B.e '' (U ∩ B.e.source) := ⟨x₀, hx₀_U, rfl⟩
  let s₀ : ℝ := (B.e x₀).1 1
  rcases halfSpace_isOpen_ball hEU_open hx₀_EU with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun y hy_src hy_r hyd => ?_⟩
  let p : EuclideanHalfSpace 2 := mkHalf ((B.e y).1 0) s₀ (B.e y).2
  have hp_dist : dist p.1 (B.e x₀).1 < δ := by
    have hnorm : dist p.1 (B.e x₀).1 = |(B.e y).1 0 - t₀| := by
      rw [EuclideanSpace.dist_eq]
      simp only [Fin.sum_univ_two, p, mkHalf_val_zero, mkHalf_val_one, hx₀_t, s₀,
        Real.dist_eq, sub_self, abs_zero, sq_abs, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq_eq_abs]
    rw [hnorm]; exact hyd
  have hp_EU : p ∈ B.e '' (U ∩ B.e.source) := hball p hp_dist
  rcases hp_EU with ⟨z, ⟨hzU, hz_src⟩, hzp⟩
  have hz_r : r x z := by
    have h0eq : (B.e z).1 0 = (B.e y).1 0 := by rw [hzp]; simp [p]
    exact r.trans hy_r (B.plaque y hy_src z hz_src h0eq.symm)
  have hzW : (⟨z, hz_r⟩ : {y : M | r x y}) ∈ W := by rw [← hU_eq]; exact hzU
  have hz0 : proj0 ⟨z, hz_r⟩ = t₀ := himg_const ⟨z, hz_r⟩ hzW
  dsimp only [proj0] at hz0
  rw [hzp] at hz0
  simpa [p] using hz0

lemma shrink_boxChart (B : BoxChart M r) {a' b' c' d' : ℝ}
    (hab : ∀ t : ℝ, 0 ≤ t → t ∈ Ioo a' b' → t ∈ Ioo B.a B.b)
    (hcd : Ioo c' d' ⊆ Ioo B.c B.d) :
    ∃ B' : BoxChart M r,
      B'.a = a' ∧ B'.b = b' ∧ B'.c = c' ∧ B'.d = d' ∧
      B'.e.source = {x ∈ B.e.source | (B.e x).1 0 ∈ Ioo a' b' ∧ (B.e x).1 1 ∈ Ioo c' d'} ∧
      ∀ x ∈ B'.e.source, B'.e x = B.e x := by
  let S_tgt : Set (EuclideanHalfSpace 2) := {p | p.1 0 ∈ Ioo a' b' ∧ p.1 1 ∈ Ioo c' d'}
  have hS_open : IsOpen S_tgt :=
    (isOpen_Ioo.preimage ((continuous_e2_coord 0).comp continuous_subtype_val)).inter
      (isOpen_Ioo.preimage ((continuous_e2_coord 1).comp continuous_subtype_val))
  have hS_sub : S_tgt ⊆ B.e.target := by
    intro p hp
    rw [boxChart_mem_target_iff]
    exact ⟨hab (p.1 0) p.2 hp.1, hcd hp.2⟩
  let U : Set M := B.e.source ∩ B.e ⁻¹' S_tgt
  have hU_open : IsOpen U := B.e.continuousOn.isOpen_inter_preimage B.e.open_source hS_open
  let e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2) := B.e.restr U
  have he'_mem : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    restr_mem_maximalAtlas _ B.mem_atlas hU_open
  have he'_src : e'.source = U := by
    change (B.e.restr U).source = U
    rw [OpenPartialHomeomorph.restr_source, hU_open.interior_eq]
    exact inter_eq_right.mpr inter_subset_left
  have he'_tgt : e'.target = S_tgt := by
    ext p
    simp only [e', OpenPartialHomeomorph.restr_target, hU_open.interior_eq, mem_inter_iff,
      mem_preimage, U, S_tgt]
    constructor
    · rintro ⟨hpt, _, hp⟩; rwa [B.e.right_inv hpt] at hp
    · intro hp
      have hpB : p ∈ B.e.target := hS_sub hp
      exact ⟨hpB, B.e.map_target hpB, by rwa [B.e.right_inv hpB]⟩
  refine ⟨⟨e', he'_mem, a', b', c', d', he'_tgt, ?_⟩, rfl, rfl, rfl, rfl, ?_, fun x _ => rfl⟩
  · intro y hy z hz h0
    rw [he'_src] at hy hz
    exact B.plaque y hy.1 z hz.1 h0
  · rw [he'_src]; rfl

lemma single_plaque_boxChart (hfol : IsFoliation M r)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x : M) :
    ∃ B : BoxChart M r, x ∈ B.e.source ∧
      (∀ y ∈ B.e.source, r x y ↔ (B.e y).1 0 = (B.e x).1 0) ∧
      ((B.e x).1 0 = 0 ∨ 0 < B.a) := by
  rcases hfol x with ⟨e, he_mem, hx_src, ⟨a, b, c, d, htgt⟩, hplaque⟩
  let B0 : BoxChart M r := ⟨e, he_mem, a, b, c, d, htgt, hplaque⟩
  rcases leaf_plaques_isolated hcirc B0 x ⟨x, hx_src, rfl, r.refl x⟩ with ⟨δ, hδ, hisol⟩
  have hx_tgt := (boxChart_mem_target_iff B0 (e x)).mp (e.map_source hx_src)
  let t₀ : ℝ := (e x).1 0
  let s₀ : ℝ := (e x).1 1
  by_cases ht0 : t₀ = 0
  · let b' := min b (δ / 2)
    have hb' : 0 < b' := lt_min (by linarith [hx_tgt.1.2, ht0]) (by linarith)
    rcases shrink_boxChart B0 (a' := a) (b' := b') (c' := c) (d' := d)
      (fun t _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩) Subset.rfl with
      ⟨B, haB, hbB, _, _, hsrc, hval⟩
    have hxB : x ∈ B.e.source := by
      rw [hsrc]; exact ⟨hx_src, ⟨hx_tgt.1.1, by linarith [ht0, hb']⟩, hx_tgt.2⟩
    refine ⟨B, hxB, fun y hy => ?_, Or.inl (by rw [hval x hxB]; exact ht0)⟩
    constructor
    · intro hxy
      rw [hval y hy, hval x hxB]
      have hy0 : y ∈ B0.e.source := (by rw [hsrc] at hy; exact hy.1)
      have hy_b' : (e y).1 0 < b' := (by rw [hsrc] at hy; exact hy.2.1.2)
      have hdist : |(e y).1 0 - t₀| < δ := by
        rw [ht0, sub_zero, abs_of_nonneg (e y).2]
        exact lt_of_lt_of_le hy_b' (le_trans (min_le_right _ _) (by linarith))
      exact hisol y hy0 hxy hdist
    · intro h0; exact B.plaque x hxB y hy h0.symm
  · have ht0_pos : 0 < t₀ := lt_of_le_of_ne (e x).2 (Ne.symm ht0)
    let η := min (min (t₀ - max a 0) (b - t₀)) (δ / 2)
    have hη : 0 < η := by
      have h1 : 0 < t₀ - max a 0 := by
        have : max a 0 < t₀ := max_lt hx_tgt.1.1 ht0_pos
        linarith
      have h2 : 0 < b - t₀ := by linarith [hx_tgt.1.2]
      exact lt_min (lt_min h1 h2) (by linarith)
    let a' := t₀ - η / 2
    let b' := t₀ + η / 2
    have ha'_pos : 0 < a' := by
      have h1 : η ≤ t₀ - max a 0 := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : 0 ≤ max a 0 := le_max_right _ _
      (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))
    have ha'_gt : a < a' := by
      have h1 : η ≤ t₀ - max a 0 := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : a ≤ max a 0 := le_max_left _ _
      (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))
    have hb'_lt : b' < b := by
      have h1 : η ≤ b - t₀ := le_trans (min_le_left _ _) (min_le_right _ _)
      (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))
    rcases shrink_boxChart B0 (a' := a') (b' := b') (c' := c) (d' := d)
      (fun t _ ht => ⟨lt_trans ha'_gt ht.1, lt_trans ht.2 hb'_lt⟩) Subset.rfl with
      ⟨B, haB, hbB, _, _, hsrc, hval⟩
    have hxB : x ∈ B.e.source := by
      rw [hsrc]; exact ⟨hx_src, ⟨by dsimp [a', t₀, B0]; linarith, by dsimp [b', t₀, B0]; linarith⟩, hx_tgt.2⟩
    refine ⟨B, hxB, fun y hy => ?_, Or.inr (by rw [haB]; exact ha'_pos)⟩
    constructor
    · intro hxy
      rw [hval y hy, hval x hxB]
      have hy0 : y ∈ B0.e.source := (by rw [hsrc] at hy; exact hy.1)
      have hy_ab : (e y).1 0 ∈ Ioo a' b' := (by rw [hsrc] at hy; exact hy.2.1)
      have hη_δ : η ≤ δ / 2 := min_le_right _ _
      have hdist : |(e y).1 0 - t₀| < δ := by
        dsimp only [a', b'] at hy_ab; rw [abs_lt]; constructor <;> linarith [hy_ab.1, hy_ab.2]
      exact hisol y hy0 hxy hdist
    · intro h0; exact B.plaque x hxB y hy h0.symm

end FoliationContext

/-! Section 3: Orientation and transition maps -/

section Orientation

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

@[simp] lemma halfSpace_symm_val (p : EuclideanHalfSpace 2) : (𝓡∂ 2).symm p.1 = p :=
  (𝓡∂ 2).left_inv p

lemma halfSpace_val_symm {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ range (𝓡∂ 2)) :
    ((𝓡∂ 2).symm p).1 = p := (𝓡∂ 2).right_inv hp

lemma halfSpace_symm_mkE2 (t s : ℝ) (ht : 0 ≤ t) : (𝓡∂ 2).symm (mkE2 t s) = mkHalf t s ht :=
  Subtype.ext (halfSpace_val_symm ((mem_range_halfSpace_iff _).mpr (by simpa using ht)))

noncomputable def transMap (e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  (e'.extend (𝓡∂ 2)) ∘ (e.extend (𝓡∂ 2)).symm

lemma transMap_mkE2_src (e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) {y : M}
    (hy : y ∈ e.source) : transMap e e' (mkE2 ((e y).1 0) ((e y).1 1)) = (e' y).1 := by
  rw [mkE2_eta]
  change (e' (e.symm ((𝓡∂ 2).symm (e y).1))).1 = _
  rw [show (𝓡∂ 2).symm (e y).1 = e y from (𝓡∂ 2).left_inv (e y), e.left_inv hy]

noncomputable def transFDeriv (e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (x : M) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fderivWithin ℝ (transMap e e') (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x)

noncomputable def transDet (e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (x : M) : ℝ :=
  LinearMap.det ((transFDeriv e e' x : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

lemma det_clm_fin_two (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (L (EuclideanSpace.single 0 1)) 0 * (L (EuclideanSpace.single 1 1)) 1 -
      (L (EuclideanSpace.single 1 1)) 0 * (L (EuclideanSpace.single 0 1)) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = EuclideanSpace.single 0 1 := by
    ext i; simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  have hb1 : b 1 = EuclideanSpace.single 1 1 := by
    ext i; simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1]
  have hrepr : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), b.repr v i = v i := by
    intro v i; simp [b, EuclideanSpace.basisFun_repr]
  simp only [hrepr]

lemma transMap_contDiffWithinAt {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx : x ∈ e.source ∩ e'.source) :
    ContDiffWithinAt ℝ ∞ (transMap e e') (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) := by
  have hcomp : e.symm.trans e' ∈ contDiffGroupoid ∞ (𝓡∂ 2) :=
    IsManifold.compatible_of_mem_maximalAtlas he he'
  have hcd : ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (e.symm.trans e') ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ 2)) := hcomp.1
  have hopen : IsOpen ((𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source) :=
    (e.symm.trans e').open_source.preimage (𝓡∂ 2).continuous_symm
  have hmem_src : e.extend (𝓡∂ 2) x ∈ (𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source := by
    simp only [mem_preimage, OpenPartialHomeomorph.extend_coe, Function.comp_apply, ModelWithCorners.left_inv,
      OpenPartialHomeomorph.trans_source, mem_inter_iff, OpenPartialHomeomorph.symm_source]
    exact ⟨e.map_source hx.1, by rw [e.left_inv hx.1]; exact hx.2⟩
  have hmem_rng : e.extend (𝓡∂ 2) x ∈ range (𝓡∂ 2) := mem_range_self _
  have h1 := hcd.contDiffWithinAt ⟨hmem_src, hmem_rng⟩
  have hnhds : ((𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ 2)) ∈
      𝓝[range (𝓡∂ 2)] (e.extend (𝓡∂ 2) x) := by
    rw [inter_comm]; exact inter_mem_nhdsWithin _ (hopen.mem_nhds hmem_src)
  have h2 : ContDiffWithinAt ℝ ∞ ((𝓡∂ 2) ∘ (e.symm.trans e') ∘ (𝓡∂ 2).symm)
      (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) := h1.mono_of_mem_nhdsWithin hnhds
  convert h2 using 1
  ext p; rfl

lemma transMap_differentiableWithinAt {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx : x ∈ e.source ∩ e'.source) :
    DifferentiableWithinAt ℝ (transMap e e') (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) :=
  (transMap_contDiffWithinAt he he' hx).differentiableWithinAt (by simp)

lemma transMap_mapsTo_nhds {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    {x : M} (hx : x ∈ e.source ∩ e'.source) :
    MapsTo (transMap e e') (range (𝓡∂ 2)) (range (𝓡∂ 2)) :=
  fun _ _ => mem_range_self _

lemma transFDeriv_comp {e e' e'' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he'' : e'' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx : x ∈ e.source ∩ e'.source ∩ e''.source) :
    transFDeriv e e'' x = (transFDeriv e' e'' x).comp (transFDeriv e e' x) := by
  have hd1 := transMap_differentiableWithinAt he he' ⟨hx.1.1, hx.1.2⟩
  have hd2 := transMap_differentiableWithinAt he' he'' ⟨hx.1.2, hx.2⟩
  have heq_val : transMap e e' (e.extend (𝓡∂ 2) x) = e'.extend (𝓡∂ 2) x := by
    simp [transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      e.left_inv hx.1.1]
  have hcomp_eq : (transMap e' e'' ∘ transMap e e') =ᶠ[𝓝[range (𝓡∂ 2)] (e.extend (𝓡∂ 2) x)]
      transMap e e'' := by
    have hopen : IsOpen ((𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source) :=
      (e.symm.trans e').open_source.preimage (𝓡∂ 2).continuous_symm
    have hmem : e.extend (𝓡∂ 2) x ∈ (𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source := by
      simp only [mem_preimage, OpenPartialHomeomorph.extend_coe, Function.comp_apply, ModelWithCorners.left_inv,
        OpenPartialHomeomorph.trans_source, mem_inter_iff, OpenPartialHomeomorph.symm_source]
      exact ⟨e.map_source hx.1.1, by rw [e.left_inv hx.1.1]; exact hx.1.2⟩
    filter_upwards [inter_mem_nhdsWithin (range (𝓡∂ 2)) (hopen.mem_nhds hmem)] with p hp
    have hsrc : e.symm ((𝓡∂ 2).symm p) ∈ e'.source := hp.2.2
    simp only [Function.comp_apply, transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, ModelWithCorners.left_inv, e'.left_inv hsrc]
  have h1 : fderivWithin ℝ (transMap e e'') (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) =
      fderivWithin ℝ (transMap e' e'' ∘ transMap e e') (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) :=
    Filter.EventuallyEq.fderivWithin_eq hcomp_eq.symm (by
      simp [transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        e.left_inv hx.1.1, e'.left_inv hx.1.2])
  rw [transFDeriv, h1]
  have h2 := fderivWithin_comp (e.extend (𝓡∂ 2) x)
    (by rwa [heq_val]) hd1 (transMap_mapsTo_nhds ⟨hx.1.1, hx.1.2⟩)
    ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self _))
  rw [h2, heq_val]
  rfl

lemma transFDeriv_self {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    {x : M} (hx : x ∈ e.source) :
    transFDeriv e e x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hopen : IsOpen ((𝓡∂ 2).symm ⁻¹' e.target) := e.open_target.preimage (𝓡∂ 2).continuous_symm
  have hmem : e.extend (𝓡∂ 2) x ∈ (𝓡∂ 2).symm ⁻¹' e.target := by
    simp [OpenPartialHomeomorph.extend_coe, e.map_source hx]
  have heq : transMap e e =ᶠ[𝓝[range (𝓡∂ 2)] (e.extend (𝓡∂ 2) x)] id := by
    filter_upwards [inter_mem_nhdsWithin (range (𝓡∂ 2)) (hopen.mem_nhds hmem)] with p hp
    simp only [transMap, Function.comp_apply, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, e.right_inv hp.2, id_eq]
    exact (𝓡∂ 2).right_inv hp.1
  rw [transFDeriv, Filter.EventuallyEq.fderivWithin_eq heq (by
    simp [transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      e.left_inv hx])]
  exact fderivWithin_id ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self (e x)))

lemma transDet_comp {e e' e'' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he'' : e'' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx : x ∈ e.source ∩ e'.source ∩ e''.source) :
    transDet e e'' x = transDet e' e'' x * transDet e e' x := by
  unfold transDet
  rw [transFDeriv_comp he he' he'' hx]
  exact LinearMap.det_comp _ _

lemma transDet_self {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    {x : M} (hx : x ∈ e.source) : transDet e e x = 1 := by
  unfold transDet
  rw [transFDeriv_self hx]
  exact LinearMap.det_id

lemma transDet_ne_zero {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx : x ∈ e.source ∩ e'.source) : transDet e e' x ≠ 0 := by
  have h := transDet_comp he he' he ⟨hx, hx.1⟩
  rw [transDet_self hx.1] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero h

lemma transDet_continuousOn {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M) :
    ContinuousOn (transDet e e') (e.source ∩ e'.source) := by
  intro x hx
  have hcd := transMap_contDiffWithinAt he he' hx
  have hfd_cont : ContinuousWithinAt (fderivWithin ℝ (transMap e e') (range (𝓡∂ 2)))
      (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) :=
    hcd.continuousWithinAt_fderivWithin ((𝓡∂ 2).uniqueDiffOn) (by simp) (mem_range_self _)
  have hext_cont : ContinuousWithinAt (e.extend (𝓡∂ 2)) (e.source ∩ e'.source) x :=
    ((𝓡∂ 2).continuous.comp_continuousOn e.continuousOn).mono inter_subset_left |>.continuousWithinAt hx
  have hmaps : MapsTo (e.extend (𝓡∂ 2)) (e.source ∩ e'.source) (range (𝓡∂ 2)) :=
    fun _ _ => mem_range_self _
  have hcomp : ContinuousWithinAt (transFDeriv e e') (e.source ∩ e'.source) x :=
    hfd_cont.comp hext_cont hmaps
  have hdet_cont : Continuous (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) := by
    have heq : (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) =
        fun L => (L (EuclideanSpace.single 0 1)) 0 * (L (EuclideanSpace.single 1 1)) 1 -
          (L (EuclideanSpace.single 1 1)) 0 * (L (EuclideanSpace.single 0 1)) 1 := by
      ext L; exact det_clm_fin_two L
    rw [heq]
    have heval : ∀ v i, Continuous (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => (L v) i) :=
      fun v i => (continuous_e2_coord i).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v).continuous
    exact ((heval _ 0).mul (heval _ 1)).sub ((heval _ 0).mul (heval _ 1))
  exact hdet_cont.continuousAt.comp_continuousWithinAt hcomp

lemma boxChart_trans_first_locally_const_y {r : Setoid M}
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B B' : BoxChart M r) {x : M} (hx : x ∈ B.e.source ∩ B'.e.source) :
    ∃ δ > 0, ∀ t s₁ s₂ : ℝ, ∀ ht : 0 ≤ t,
      |t - (B.e x).1 0| < δ → |s₁ - (B.e x).1 1| < δ → |s₂ - (B.e x).1 1| < δ →
      mkHalf t s₁ ht ∈ B.e '' (B.e.source ∩ B'.e.source) ∧
      (transMap B.e B'.e (mkE2 t s₁)) 0 = (transMap B.e B'.e (mkE2 t s₂)) 0 := by
  have hopen : IsOpen (B.e '' (B.e.source ∩ B'.e.source)) :=
    B.e.isOpen_image_of_subset_source (B.e.open_source.inter B'.e.open_source) inter_subset_left
  have hx_mem : B.e x ∈ B.e '' (B.e.source ∩ B'.e.source) := ⟨x, hx, rfl⟩
  rcases halfSpace_isOpen_ball hopen hx_mem with ⟨ε, hε, hball⟩
  refine ⟨ε / 2, half_pos hε, fun t s₁ s₂ ht htd hs₁ hs₂ => ?_⟩
  have hmem : ∀ s : ℝ, |s - (B.e x).1 1| < ε / 2 →
      mkHalf t s ht ∈ B.e '' (B.e.source ∩ B'.e.source) := by
    intro s hsd
    apply hball
    rw [EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_two, mkHalf_val_zero, mkHalf_val_one, Real.dist_eq, sq_abs]
    have hsq : (t - (B.e x).1 0) ^ 2 + (s - (B.e x).1 1) ^ 2 < ε ^ 2 := by
      have h1 : (t - (B.e x).1 0) ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_lt.mp htd]
      have h2 : (s - (B.e x).1 1) ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_lt.mp hsd]
      nlinarith
    exact Real.sqrt_lt' hε |>.mpr hsq
  refine ⟨hmem s₁ hs₁, ?_⟩
  let s_mid : ℝ := (B.e x).1 1
  let I := Ioo (s_mid - ε / 2) (s_mid + ε / 2)
  have hs₁I : s₁ ∈ I := by
    have := abs_lt.mp hs₁; exact ⟨by linarith, by linarith⟩
  have hs₂I : s₂ ∈ I := by
    have := abs_lt.mp hs₂; exact ⟨by linarith, by linarith⟩
  let y₀ := B.e.symm (mkHalf t s₁ ht)
  have hy₀_mem : y₀ ∈ B.e.source ∩ B'.e.source := by
    rcases hmem s₁ hs₁ with ⟨y, hy, hy_eq⟩
    have : y₀ = y := by
      dsimp only [y₀]; rw [← hy_eq, B.e.left_inv hy.1]
    rwa [this]
  let g : ℝ → ℝ := fun s => (transMap B.e B'.e (mkE2 t s)) 0
  have hg_cont : ContinuousOn g I := by
    have h1 : Continuous (fun s : ℝ => mkHalf t s ht) :=
      (continuous_mkE2.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    have h2 : ContinuousOn (fun s : ℝ => (B'.e (B.e.symm (mkHalf t s ht))).1 0) I := by
      refine ((continuous_e2_coord 0).comp continuous_subtype_val).comp_continuousOn ?_
      refine B'.e.continuousOn.comp (B.e.continuousOn_invFun.comp h1.continuousOn ?_) ?_
      · intro s hs
        have hsd : |s - s_mid| < ε / 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rcases hmem s hsd with ⟨y, hy, hy_eq⟩
        change mkHalf t s ht ∈ B.e.target; rw [← hy_eq]; exact B.e.map_source hy.1
      · intro s hs
        have hsd : |s - s_mid| < ε / 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rcases hmem s hsd with ⟨y, hy, hy_eq⟩
        change B.e.symm (mkHalf t s ht) ∈ B'.e.source; rw [← hy_eq, B.e.left_inv hy.1]; exact hy.2
    refine h2.congr fun s hs => ?_
    simp [g, transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      halfSpace_symm_mkE2 t s ht]
  have hg_leaf : ∀ s ∈ I, ∃ y ∈ B'.e.source, (B'.e y).1 0 = g s ∧ r y₀ y := by
    intro s hs
    have hsd : |s - s_mid| < ε / 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases hmem s hsd with ⟨y, hy, hy_eq⟩
    refine ⟨y, hy.2, ?_, ?_⟩
    · have hy_symm : B.e.symm (mkHalf t s ht) = y := by rw [← hy_eq, B.e.left_inv hy.1]
      rw [← hy_symm]
      simp [g, transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        halfSpace_symm_mkE2 t s ht]
    · apply B.plaque y₀ hy₀_mem.1 y hy.1
      have h0 : B.e y₀ = mkHalf t s₁ ht := by
        rcases hmem s₁ hs₁ with ⟨z, hz, hz_eq⟩
        dsimp only [y₀]; rw [← hz_eq, B.e.left_inv hz.1, hz_eq]
      rw [h0, hy_eq]; simp
  have hconn : IsPreconnected (g '' I) := isPreconnected_Ioo.image g hg_cont
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hIoo : Ioo (g s₁) (g s₂) ⊆ g '' I := preconnected_Ioo_subset hconn ⟨s₁, hs₁I, rfl⟩ ⟨s₂, hs₂I, rfl⟩
    have hg1_nonneg : 0 ≤ g s₁ := by
      rcases hg_leaf s₁ hs₁I with ⟨y, _, hy0, _⟩; rw [← hy0]; exact (B'.e y).2
    exact leaf_plaques_no_Ioo hcirc B' y₀ hg1_nonneg hlt (fun u hu => by
      rcases hIoo hu with ⟨s, hsI, rfl⟩
      exact hg_leaf s hsI)
  · have hIoo : Ioo (g s₂) (g s₁) ⊆ g '' I := preconnected_Ioo_subset hconn ⟨s₂, hs₂I, rfl⟩ ⟨s₁, hs₁I, rfl⟩
    have hg2_nonneg : 0 ≤ g s₂ := by
      rcases hg_leaf s₂ hs₂I with ⟨y, _, hy0, _⟩; rw [← hy0]; exact (B'.e y).2
    exact leaf_plaques_no_Ioo hcirc B' y₀ hg2_nonneg hgt (fun u hu => by
      rcases hIoo hu with ⟨s, hsI, rfl⟩
      exact hg_leaf s hsI)

lemma boxChart_trans_fderiv_e1_zero {r : Setoid M}
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B B' : BoxChart M r) {x : M} (hx : x ∈ B.e.source ∩ B'.e.source) :
    (transFDeriv B.e B'.e x (EuclideanSpace.single 1 1)) 0 = 0 := by
  rcases boxChart_trans_first_locally_const_y hcirc B B' hx with ⟨δ, hδ, hconst⟩
  let p := B.e.extend (𝓡∂ 2) x
  let t₀ : ℝ := (B.e x).1 0
  let s₀ : ℝ := (B.e x).1 1
  have hp_eq : p = mkE2 t₀ s₀ := by
    have : p = (B.e x).1 := rfl
    rw [this, mkE2_eta]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => mkE2 t₀ s
  have hγ_maps : ∀ s : ℝ, γ s ∈ range (𝓡∂ 2) := fun s => by
    rw [mem_range_halfSpace_iff]; simp only [γ, mkE2_apply_zero]; exact (B.e x).2
  have hγ_deriv : HasDerivAt γ (EuclideanSpace.single 1 1) s₀ := by
    have h1 := ((hasDerivAt_id s₀).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
      (t₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simpa [γ, mkE2] using h1
  have hfd : HasFDerivWithinAt (transMap B.e B'.e) (transFDeriv B.e B'.e x) (range (𝓡∂ 2)) (γ s₀) := by
    have hγs₀ : γ s₀ = p := hp_eq.symm
    rw [hγs₀]
    exact (transMap_differentiableWithinAt B.mem_atlas B'.mem_atlas hx).hasFDerivWithinAt
  have hcomp : HasDerivAt (transMap B.e B'.e ∘ γ) (transFDeriv B.e B'.e x (EuclideanSpace.single 1 1)) s₀ :=
    hfd.comp_hasDerivAt s₀ hγ_deriv (Eventually.of_forall hγ_maps)
  have hproj : HasDerivAt (fun s => (transMap B.e B'.e (γ s)) 0)
      ((transFDeriv B.e B'.e x (EuclideanSpace.single 1 1)) 0) s₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 |>.comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt s₀ hcomp
  have hconst_ev : (fun s => (transMap B.e B'.e (γ s)) 0) =ᶠ[𝓝 s₀] fun _ => (transMap B.e B'.e (γ s₀)) 0 := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    exact (hconst t₀ s s₀ (B.e x).2 (by simp [t₀, hδ]) hs (by simp [s₀, hδ])).2
  have hderiv0 : HasDerivAt (fun s => (transMap B.e B'.e (γ s)) 0) 0 s₀ :=
    (hasDerivAt_const s₀ _).congr_of_eventuallyEq hconst_ev
  exact hproj.unique hderiv0

lemma boxChart_trans_det_eq_mul {r : Setoid M}
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B B' : BoxChart M r) {x : M} (hx : x ∈ B.e.source ∩ B'.e.source) :
    transDet B.e B'.e x =
      (transFDeriv B.e B'.e x (EuclideanSpace.single 0 1)) 0 *
      (transFDeriv B.e B'.e x (EuclideanSpace.single 1 1)) 1 := by
  unfold transDet
  rw [det_clm_fin_two, boxChart_trans_fderiv_e1_zero hcirc B B' hx, zero_mul, sub_zero]

lemma boxChart_trans_deriv_signs {r : Setoid M}
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B B' : BoxChart M r) {x : M} (hx : x ∈ B.e.source ∩ B'.e.source) :
    HasDerivWithinAt (fun t => (transMap B.e B'.e (mkE2 t ((B.e x).1 1))) 0)
      ((transFDeriv B.e B'.e x (EuclideanSpace.single 0 1)) 0) (Ici 0) ((B.e x).1 0) ∧
    HasDerivAt (fun s => (transMap B.e B'.e (mkE2 ((B.e x).1 0) s)) 1)
      ((transFDeriv B.e B'.e x (EuclideanSpace.single 1 1)) 1) ((B.e x).1 1) := by
  let t₀ : ℝ := (B.e x).1 0
  let s₀ : ℝ := (B.e x).1 1
  have hfd : HasFDerivWithinAt (transMap B.e B'.e) (transFDeriv B.e B'.e x) (range (𝓡∂ 2)) (mkE2 t₀ s₀) := by
    have hp : B.e.extend (𝓡∂ 2) x = mkE2 t₀ s₀ := (mkE2_eta (B.e x).1).symm
    rw [← hp]
    exact (transMap_differentiableWithinAt B.mem_atlas B'.mem_atlas hx).hasFDerivWithinAt
  constructor
  · let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => mkE2 t s₀
    have hγ₀ : HasDerivWithinAt γ₀ (EuclideanSpace.single 0 1) (Ici 0) t₀ := by
      have h1 := ((hasDerivAt_id t₀).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
        (s₀ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      have h2 : HasDerivAt γ₀ (EuclideanSpace.single 0 1) t₀ := by simpa [γ₀, mkE2] using h1
      exact h2.hasDerivWithinAt
    have hmaps : MapsTo γ₀ (Ici 0) (range (𝓡∂ 2)) := fun t ht => by
      rw [mem_range_halfSpace_iff]; simpa [γ₀] using ht
    have hcomp := hfd.comp_hasDerivWithinAt t₀ hγ₀ hmaps
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 |>.comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t₀ hcomp
  · let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => mkE2 t₀ s
    have hγ₁ : HasDerivAt γ₁ (EuclideanSpace.single 1 1) s₀ := by
      have h1 := ((hasDerivAt_id s₀).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
        (t₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      simpa [γ₁, mkE2] using h1
    have hmaps : ∀ s, γ₁ s ∈ range (𝓡∂ 2) := fun s => by
      rw [mem_range_halfSpace_iff]; simp only [γ₁, mkE2_apply_zero]; exact (B.e x).2
    have hcomp := hfd.comp_hasDerivAt s₀ hγ₁ (Eventually.of_forall hmaps)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 |>.comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt s₀ hcomp

def PosOriented (A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2)))
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) : Prop :=
  ∀ a ∈ A, ∀ x ∈ e.source ∩ a.source, 0 < transDet e a x

lemma posOriented_transDet_pos
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hpos : PosOriented A e) (hpos' : PosOriented A e')
    {x : M} (hx : x ∈ e.source ∩ e'.source) :
    0 < transDet e e' x := by
  rcases hA_cov x with ⟨a, ha, hxa⟩
  have h1 := transDet_comp he he' (hA_sub ha) ⟨hx, hxa⟩
  have hp1 : 0 < transDet e a x := hpos a ha x ⟨hx.1, hxa⟩
  have hp2 : 0 < transDet e' a x := hpos' a ha x ⟨hx.2, hxa⟩
  nlinarith

noncomputable def flipYCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 |>.comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) -
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 |>.comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

@[simp] lemma flipYCLM_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : (flipYCLM p) 0 = p 0 := by
  simp [flipYCLM, EuclideanSpace.single_apply]

@[simp] lemma flipYCLM_apply_one (p : EuclideanSpace ℝ (Fin 2)) : (flipYCLM p) 1 = -p 1 := by
  simp [flipYCLM, EuclideanSpace.single_apply]

lemma flipYCLM_det :
    LinearMap.det (flipYCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = -1 := by
  rw [det_clm_fin_two]
  simp [EuclideanSpace.single_apply]

noncomputable def flipYHomeo : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨flipYCLM p.1, by simpa using p.2⟩
  invFun p := ⟨flipYCLM p.1, by simpa using p.2⟩
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  continuous_toFun := continuous_induced_rng.mpr (flipYCLM.continuous.comp continuous_induced_dom)
  continuous_invFun := continuous_induced_rng.mpr (flipYCLM.continuous.comp continuous_induced_dom)

lemma flipY_mem_groupoid : flipYHomeo.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡∂ 2) := by
  have h1 : ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ flipYHomeo.toOpenPartialHomeomorph ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' flipYHomeo.toOpenPartialHomeomorph.source ∩ range (𝓡∂ 2)) := by
    refine flipYCLM.contDiff.contDiffOn.congr fun p hp => ?_
    simp only [Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply, flipYHomeo,
      Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, modelWithCornersEuclideanHalfSpace_toFun]
    ext i; fin_cases i <;> simp [halfSpace_val_symm hp.2]
  exact ⟨h1, h1⟩

lemma trans_mem_maximalAtlas_of_groupoid {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {g : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)}
    (hg : g ∈ contDiffGroupoid ∞ (𝓡∂ 2)) :
    e.trans g ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M := by
  rw [IsManifold.mem_maximalAtlas_iff] at he ⊢
  intro e' he'
  have hc1 : e.symm.trans e' ∈ contDiffGroupoid ∞ (𝓡∂ 2) := (he e' he').1
  have hc2 : e'.symm.trans e ∈ contDiffGroupoid ∞ (𝓡∂ 2) := (he e' he').2
  constructor
  · have htr := (contDiffGroupoid ∞ (𝓡∂ 2)).trans ((contDiffGroupoid ∞ (𝓡∂ 2)).symm hg) hc1
    refine (contDiffGroupoid ∞ (𝓡∂ 2)).mem_of_eqOnSource htr ?_
    refine ⟨?_, fun p hp => rfl⟩
    ext p
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_apply]
    tauto
  · have htr := (contDiffGroupoid ∞ (𝓡∂ 2)).trans hc2 hg
    refine (contDiffGroupoid ∞ (𝓡∂ 2)).mem_of_eqOnSource htr ?_
    refine ⟨?_, fun p hp => rfl⟩
    ext p
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.trans_apply]
    tauto

lemma flipY_boxChart {r : Setoid M} (B : BoxChart M r) :
    ∃ B' : BoxChart M r,
      B'.a = B.a ∧ B'.b = B.b ∧ B'.c = -B.d ∧ B'.d = -B.c ∧
      B'.e.source = B.e.source ∧
      (∀ x, (B'.e x).1 0 = (B.e x).1 0 ∧ (B'.e x).1 1 = -(B.e x).1 1) ∧
      (∀ a ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M, ∀ x ∈ B.e.source ∩ a.source,
        transDet B'.e a x = -transDet B.e a x) := by
  let e' := B.e.trans flipYHomeo.toOpenPartialHomeomorph
  have he'_mem : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    trans_mem_maximalAtlas_of_groupoid B.mem_atlas flipY_mem_groupoid
  have he'_src : e'.source = B.e.source := by
    simp [e', OpenPartialHomeomorph.trans_source]
  have he'_tgt : e'.target = {p : EuclideanHalfSpace 2 | p.1 0 ∈ Ioo B.a B.b ∧ p.1 1 ∈ Ioo (-B.d) (-B.c)} := by
    ext p
    simp only [e', OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      univ_inter, mem_preimage, Homeomorph.toOpenPartialHomeomorph_symm_apply, B.target_eq,
      mem_setOf_eq, flipYHomeo, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
      flipYCLM_apply_zero, flipYCLM_apply_one, mem_Ioo]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hval : ∀ x, (e' x).1 0 = (B.e x).1 0 ∧ (e' x).1 1 = -(B.e x).1 1 := fun x => by
    simp [e', flipYHomeo]
  refine ⟨⟨e', he'_mem, B.a, B.b, -B.d, -B.c, he'_tgt, ?_⟩, rfl, rfl, rfl, rfl, he'_src, hval, ?_⟩
  · intro y hy z hz h0
    rw [he'_src] at hy hz
    rw [(hval y).1, (hval z).1] at h0
    exact B.plaque y hy z hz h0
  · intro a ha x hx
    have hx' : x ∈ e'.source := by rw [he'_src]; exact hx.1
    have hcomp := transDet_comp he'_mem B.mem_atlas ha ⟨⟨hx', hx.1⟩, hx.2⟩
    rw [hcomp]
    have hflip : transDet e' B.e x = -1 := by
      have hopen : IsOpen ((𝓡∂ 2).symm ⁻¹' e'.target) := e'.open_target.preimage (𝓡∂ 2).continuous_symm
      have hmem : e'.extend (𝓡∂ 2) x ∈ (𝓡∂ 2).symm ⁻¹' e'.target := by
        simp [OpenPartialHomeomorph.extend_coe, e'.map_source hx']
      have heq : transMap e' B.e =ᶠ[𝓝[range (𝓡∂ 2)] (e'.extend (𝓡∂ 2) x)] flipYCLM := by
        filter_upwards [inter_mem_nhdsWithin (range (𝓡∂ 2)) (hopen.mem_nhds hmem)] with p hp
        have hq : flipYHomeo.symm ((𝓡∂ 2).symm p) ∈ B.e.target := by
          have := hp.2
          simpa [e', OpenPartialHomeomorph.trans_target] using this
        change (B.e (B.e.symm (flipYHomeo.symm ((𝓡∂ 2).symm p)))).1 = flipYCLM p
        rw [B.e.right_inv hq]
        change flipYCLM ((𝓡∂ 2).symm p).1 = flipYCLM p
        rw [halfSpace_val_symm hp.1]
      have hfd : transFDeriv e' B.e x = flipYCLM := by
        rw [transFDeriv, Filter.EventuallyEq.fderivWithin_eq heq (heq.self_of_nhdsWithin (mem_range_self (e' x)))]
        exact flipYCLM.hasFDerivWithinAt.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self (e' x)))
      unfold transDet
      rw [hfd]
      exact flipYCLM_det
    rw [hflip, mul_neg_one]

lemma rot180_boxChart {r : Setoid M} (B : BoxChart M r) (ha : 0 < B.a) :
    ∃ B' : BoxChart M r,
      B'.a = B.a ∧ B'.b = B.b ∧ B'.c = -B.d ∧ B'.d = -B.c ∧
      B'.e.source = B.e.source ∧
      (∀ x ∈ B.e.source, (B'.e x).1 0 = B.a + B.b - (B.e x).1 0 ∧ (B'.e x).1 1 = -(B.e x).1 1) ∧
      (∀ a ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M, ∀ x ∈ B.e.source ∩ a.source,
        transDet B'.e a x = transDet B.e a x) := by
  let S : Set (EuclideanHalfSpace 2) := {p | p.1 0 ∈ Ioo B.a B.b}
  have hS_open : IsOpen S := isOpen_Ioo.preimage ((continuous_e2_coord 0).comp continuous_subtype_val)
  let rotFun : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun p =>
    if hp : p.1 0 < B.a + B.b then ⟨mkE2 (B.a + B.b) 0 - p.1, by simp [hp.le]⟩
    else p
  let g : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) := {
    toFun := rotFun
    invFun := rotFun
    source := S
    target := S
    map_source' := fun p hp => by
      have hlt : p.1 0 < B.a + B.b := by linarith [hp.2]
      simp only [rotFun, hlt, ↓reduceDIte, S, mem_setOf_eq, PiLp.sub_apply, mkE2_apply_zero, mem_Ioo]
      exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
    map_target' := fun p hp => by
      have hlt : p.1 0 < B.a + B.b := by linarith [hp.2]
      simp only [rotFun, hlt, ↓reduceDIte, S, mem_setOf_eq, PiLp.sub_apply, mkE2_apply_zero, mem_Ioo]
      exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
    left_inv' := fun p hp => by
      have hlt : p.1 0 < B.a + B.b := by linarith [hp.2]
      have hlt2 : B.a + B.b - p.1 0 < B.a + B.b := by linarith [hp.1]
      simp only [rotFun, hlt, ↓reduceDIte]
      have hlt2' : (mkE2 (B.a + B.b) 0 - p.1) 0 < B.a + B.b := by simpa using hlt2
      simp only [hlt2', ↓reduceDIte]
      ext i; fin_cases i <;> simp
    right_inv' := fun p hp => by
      have hlt : p.1 0 < B.a + B.b := by linarith [hp.2]
      have hlt2 : B.a + B.b - p.1 0 < B.a + B.b := by linarith [hp.1]
      simp only [rotFun, hlt, ↓reduceDIte]
      have hlt2' : (mkE2 (B.a + B.b) 0 - p.1) 0 < B.a + B.b := by simpa using hlt2
      simp only [hlt2', ↓reduceDIte]
      ext i; fin_cases i <;> simp
    open_source := hS_open
    open_target := hS_open
    continuousOn_toFun := by
      have hc : Continuous (fun p : EuclideanHalfSpace 2 => mkE2 (B.a + B.b) 0 - p.1) :=
        continuous_const.sub continuous_subtype_val
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hc.continuousOn.congr fun p hp => ?_)
      have hlt : p.1 0 < B.a + B.b := by linarith [hp.2]
      simp [rotFun, hlt]
    continuousOn_invFun := by
      have hc : Continuous (fun p : EuclideanHalfSpace 2 => mkE2 (B.a + B.b) 0 - p.1) :=
        continuous_const.sub continuous_subtype_val
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hc.continuousOn.congr fun p hp => ?_)
      have hlt : p.1 0 < B.a + B.b := by linarith [hp.2]
      simp [rotFun, hlt]
  }
  have hg_mem : g ∈ contDiffGroupoid ∞ (𝓡∂ 2) := by
    have h1 : ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ g ∘ (𝓡∂ 2).symm)
        ((𝓡∂ 2).symm ⁻¹' g.source ∩ range (𝓡∂ 2)) := by
      refine ((contDiff_const (c := mkE2 (B.a + B.b) 0)).sub contDiff_id).contDiffOn.congr fun p hp => ?_
      have hpS : ((𝓡∂ 2).symm p).1 0 ∈ Ioo B.a B.b := hp.1
      have hlt : ((𝓡∂ 2).symm p).1 0 < B.a + B.b := by linarith [hpS.2]
      simp only [Function.comp_apply, g, OpenPartialHomeomorph.coe_mk, rotFun, hlt, ↓reduceDIte,
        modelWithCornersEuclideanHalfSpace_toFun]
      ext i; fin_cases i <;> simp [halfSpace_val_symm hp.2]
    exact ⟨h1, h1⟩
  let e' := B.e.trans g
  have he'_mem : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    trans_mem_maximalAtlas_of_groupoid B.mem_atlas hg_mem
  have hsub_S : B.e.target ⊆ S := fun p hp => by
    rw [boxChart_mem_target_iff] at hp; exact hp.1
  have he'_src : e'.source = B.e.source := by
    ext x
    simp only [e', OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, g,
      OpenPartialHomeomorph.coe_mk]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hsub_S (B.e.map_source hx)⟩⟩
  have he'_tgt : e'.target = {p : EuclideanHalfSpace 2 | p.1 0 ∈ Ioo B.a B.b ∧ p.1 1 ∈ Ioo (-B.d) (-B.c)} := by
    ext p
    change (p ∈ S ∧ rotFun p ∈ B.e.target) ↔ _
    rw [B.target_eq]
    simp only [mem_setOf_eq, S]
    constructor
    · rintro ⟨hpS, hpB⟩
      have hlt : p.1 0 < B.a + B.b := by linarith [hpS.2]
      simp only [rotFun, hlt, ↓reduceDIte, PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one,
        zero_sub, mem_Ioo] at hpB
      exact ⟨hpS, by (first | linarith [hpB.2.2] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith [hpB.2.1] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩
    · rintro ⟨hpS, h1, h2⟩
      have hlt : p.1 0 < B.a + B.b := by linarith [hpS.2]
      refine ⟨hpS, ?_⟩
      simp only [rotFun, hlt, ↓reduceDIte, PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one,
        zero_sub, mem_Ioo]
      exact ⟨⟨by (first | linarith [hpS.2] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith [hpS.1] | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩, by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind)), by (first | linarith | grind | (simp +zetaDelta only [mem_Ioo, mem_Icc, mem_Ico, mem_Ioc, mem_setOf_eq] at *; first | linarith | nlinarith | grind))⟩
  have hval : ∀ x ∈ B.e.source, (e' x).1 0 = B.a + B.b - (B.e x).1 0 ∧ (e' x).1 1 = -(B.e x).1 1 := by
    intro x hx
    have hlt : (B.e x).1 0 < B.a + B.b := by
      have := hsub_S (B.e.map_source hx); linarith [this.2]
    simp [e', g, rotFun, hlt]
  refine ⟨⟨e', he'_mem, B.a, B.b, -B.d, -B.c, he'_tgt, ?_⟩, rfl, rfl, rfl, rfl, he'_src, hval, ?_⟩
  · intro y hy z hz h0
    rw [he'_src] at hy hz
    rw [(hval y hy).1, (hval z hz).1] at h0
    exact B.plaque y hy z hz (by linarith)
  · intro a ha x hx
    have hx' : x ∈ e'.source := by rw [he'_src]; exact hx.1
    have hcomp := transDet_comp he'_mem B.mem_atlas ha ⟨⟨hx', hx.1⟩, hx.2⟩
    rw [hcomp]
    have hrot : transDet e' B.e x = 1 := by
      have hopen : IsOpen ((𝓡∂ 2).symm ⁻¹' e'.target) := e'.open_target.preimage (𝓡∂ 2).continuous_symm
      have hmem : e'.extend (𝓡∂ 2) x ∈ (𝓡∂ 2).symm ⁻¹' e'.target := by
        simp [OpenPartialHomeomorph.extend_coe, e'.map_source hx']
      have heq : transMap e' B.e =ᶠ[𝓝[range (𝓡∂ 2)] (e'.extend (𝓡∂ 2) x)] (fun p => mkE2 (B.a + B.b) 0 - p) := by
        filter_upwards [inter_mem_nhdsWithin (range (𝓡∂ 2)) (hopen.mem_nhds hmem)] with p hp
        have hpS : ((𝓡∂ 2).symm p).1 0 ∈ Ioo B.a B.b := by
          have := hp.2; rw [he'_tgt] at this; exact this.1
        have hlt : ((𝓡∂ 2).symm p).1 0 < B.a + B.b := by linarith [hpS.2]
        have hq : g.symm ((𝓡∂ 2).symm p) ∈ B.e.target := by
          have h : (𝓡∂ 2).symm p ∈ (B.e.trans g).target := hp.2
          rw [OpenPartialHomeomorph.trans_target] at h
          exact h.2
        change (B.e (B.e.symm (g.symm ((𝓡∂ 2).symm p)))).1 = _
        rw [B.e.right_inv hq]
        change (rotFun ((𝓡∂ 2).symm p)).1 = _
        simp only [rotFun, hlt, ↓reduceDIte]
        rw [halfSpace_val_symm hp.1]
      have hfd_neg : HasFDerivWithinAt (fun p : EuclideanSpace ℝ (Fin 2) => mkE2 (B.a + B.b) 0 - p)
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (range (𝓡∂ 2)) (e'.extend (𝓡∂ 2) x) := by
        exact (hasFDerivWithinAt_id _ _).const_sub _
      have hfd : transFDeriv e' B.e x = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [transFDeriv, Filter.EventuallyEq.fderivWithin_eq heq (heq.self_of_nhdsWithin (mem_range_self (e' x)))]
        exact hfd_neg.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self (e' x)))
      unfold transDet
      rw [hfd, det_clm_fin_two]
      simp [EuclideanSpace.single_apply]
    rw [hrot, mul_one]

lemma boxChart_isConnected_source {r : Setoid M} (B : BoxChart M r) (hne : B.e.source.Nonempty) :
    IsPreconnected B.e.source := by
  have hconn_tgt : IsPreconnected B.e.target := by
    rw [B.target_eq]
    have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ∈ Ioo B.a B.b ∧ p 1 ∈ Ioo B.c B.d} := by
      intro p hp q hq u v hu hv huv
      refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hp.1, hq.1]
      · exact ((convex_Ioo B.a B.b) hp.2.1 hq.2.1 hu hv huv).1
      · exact ((convex_Ioo B.a B.b) hp.2.1 hq.2.1 hu hv huv).2
      · exact ((convex_Ioo B.c B.d) hp.2.2 hq.2.2 hu hv huv).1
      · exact ((convex_Ioo B.c B.d) hp.2.2 hq.2.2 hu hv huv).2
    have hpc := hconv.isPreconnected
    exact isPreconnected_iff_subset_of_disjoint_closed.mpr (by
      intro U V hU hV hsub hdisj
      rw [isClosed_induced_iff] at hU hV
      rcases hU with ⟨U', hU', rfl⟩
      rcases hV with ⟨V', hV', rfl⟩
      have hsub' : {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ∈ Ioo B.a B.b ∧ p 1 ∈ Ioo B.c B.d} ⊆ U' ∪ V' :=
        fun p hp => hsub (show (⟨p, hp.1⟩ : EuclideanHalfSpace 2) ∈ {p : EuclideanHalfSpace 2 | p.1 0 ∈ Ioo B.a B.b ∧ p.1 1 ∈ Ioo B.c B.d} from hp.2)
      have hdisj' : {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ∈ Ioo B.a B.b ∧ p 1 ∈ Ioo B.c B.d} ∩ (U' ∩ V') = ∅ := by
        ext p
        simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h0, h1, h2⟩, hU', hV'⟩
        have : (⟨p, h0⟩ : EuclideanHalfSpace 2) ∈ {p : EuclideanHalfSpace 2 | p.1 0 ∈ Ioo B.a B.b ∧ p.1 1 ∈ Ioo B.c B.d} ∩
            ((Subtype.val ⁻¹' U') ∩ (Subtype.val ⁻¹' V')) := ⟨⟨h1, h2⟩, hU', hV'⟩
        rw [hdisj] at this; exact this
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpc U' V' hU' hV' hsub' hdisj' with h | h
      · left; intro p hp; exact h ⟨p.2, hp⟩
      · right; intro p hp; exact h ⟨p.2, hp⟩)
  have himg := hconn_tgt.image B.e.symm B.e.continuousOn_invFun
  rwa [B.e.symm_image_target_eq_source] at himg

lemma exists_posOriented_single_plaque_boxChart {r : Setoid M}
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hA_ori : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source, 0 < transDet a a' x)
    (hfol : IsFoliation M r)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x : M) :
    ∃ B : BoxChart M r, x ∈ B.e.source ∧ PosOriented A B.e ∧
      (∀ y ∈ B.e.source, r x y ↔ (B.e y).1 0 = (B.e x).1 0) ∧
      ((B.e x).1 0 = 0 ∨ 0 < B.a) := by
  rcases single_plaque_boxChart hfol hcirc x with ⟨B, hxB, hsp, hbdry⟩
  let S_pos : Set M := {y ∈ B.e.source | ∀ a ∈ A, y ∈ a.source → 0 < transDet B.e a y}
  let S_neg : Set M := {y ∈ B.e.source | ∀ a ∈ A, y ∈ a.source → transDet B.e a y < 0}
  have hS_pos_open : IsOpen S_pos := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rcases hA_cov y with ⟨a, ha, hya⟩
    have hpos_ya : 0 < transDet B.e a y := hy.2 a ha hya
    have hcont := (transDet_continuousOn B.mem_atlas (hA_sub ha)).continuousAt
      ((B.e.open_source.inter a.open_source).mem_nhds ⟨hy.1, hya⟩)
    have hmem : {z ∈ B.e.source ∩ a.source | 0 < transDet B.e a z} ∈ 𝓝 y :=
      Filter.inter_mem ((B.e.open_source.inter a.open_source).mem_nhds ⟨hy.1, hya⟩)
        (hcont.eventually (Ioi_mem_nhds hpos_ya))
    filter_upwards [hmem] with z ⟨⟨hzB, hza⟩, hzpos⟩
    refine ⟨hzB, fun a' ha' hza' => ?_⟩
    have h1 := transDet_comp B.mem_atlas (hA_sub ha) (hA_sub ha') ⟨⟨hzB, hza⟩, hza'⟩
    have h2 := hA_ori a ha a' ha' z ⟨hza, hza'⟩
    nlinarith
  have hS_neg_open : IsOpen S_neg := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rcases hA_cov y with ⟨a, ha, hya⟩
    have hneg_ya : transDet B.e a y < 0 := hy.2 a ha hya
    have hcont := (transDet_continuousOn B.mem_atlas (hA_sub ha)).continuousAt
      ((B.e.open_source.inter a.open_source).mem_nhds ⟨hy.1, hya⟩)
    have hmem : {z ∈ B.e.source ∩ a.source | transDet B.e a z < 0} ∈ 𝓝 y :=
      Filter.inter_mem ((B.e.open_source.inter a.open_source).mem_nhds ⟨hy.1, hya⟩)
        (hcont.eventually (Iio_mem_nhds hneg_ya))
    filter_upwards [hmem] with z ⟨⟨hzB, hza⟩, hzneg⟩
    refine ⟨hzB, fun a' ha' hza' => ?_⟩
    have h1 := transDet_comp B.mem_atlas (hA_sub ha) (hA_sub ha') ⟨⟨hzB, hza⟩, hza'⟩
    have h2 := hA_ori a ha a' ha' z ⟨hza, hza'⟩
    nlinarith
  have hcov : B.e.source ⊆ S_pos ∪ S_neg := by
    intro y hy
    rcases hA_cov y with ⟨a, ha, hya⟩
    have hne := transDet_ne_zero B.mem_atlas (hA_sub ha) ⟨hy, hya⟩
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right; refine ⟨hy, fun a' ha' hya' => ?_⟩
      have h1 := transDet_comp B.mem_atlas (hA_sub ha) (hA_sub ha') ⟨⟨hy, hya⟩, hya'⟩
      have h2 := hA_ori a ha a' ha' y ⟨hya, hya'⟩
      nlinarith
    · left; refine ⟨hy, fun a' ha' hya' => ?_⟩
      have h1 := transDet_comp B.mem_atlas (hA_sub ha) (hA_sub ha') ⟨⟨hy, hya⟩, hya'⟩
      have h2 := hA_ori a ha a' ha' y ⟨hya, hya'⟩
      nlinarith
  have hdisj : Disjoint S_pos S_neg := by
    rw [Set.disjoint_left]
    intro y h1 h2
    rcases hA_cov y with ⟨a, ha, hya⟩
    linarith [h1.2 a ha hya, h2.2 a ha hya]
  have hconn := boxChart_isConnected_source B ⟨x, hxB⟩
  rcases hconn.subset_or_subset hS_pos_open hS_neg_open hdisj hcov with hpos | hneg
  · exact ⟨B, hxB, fun a ha y hy => (hpos hy.1).2 a ha hy.2, hsp, hbdry⟩
  · rcases flipY_boxChart B with ⟨B', ha', _, _, _, hsrc', hval', hdet'⟩
    refine ⟨B', by rwa [hsrc'], fun a ha y hy => ?_, fun y hy => ?_, ?_⟩
    · rw [hsrc'] at hy
      rw [hdet' a (hA_sub ha) y hy]
      linarith [(hneg hy.1).2 a ha hy.2]
    · rw [hsrc'] at hy
      rw [(hval' y).1, (hval' x).1]
      exact hsp y hy
    · rcases hbdry with h0 | ha_pos
      · left; rw [(hval' x).1]; exact h0
      · right; rw [ha']; exact ha_pos

end Orientation

/-! Section 4: Trivial holonomy and local product neighborhoods -/

section LocalProduct

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {r : Setoid M}

lemma boundary_invariant_overlap
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B B' : BoxChart M r) {x : M} (hx : x ∈ B.e.source ∩ B'.e.source) :
    (B.e x).1 0 = 0 ↔ (B'.e x).1 0 = 0 := by
  have hdir : ∀ (C C' : BoxChart M r), x ∈ C.e.source ∩ C'.e.source →
      (C'.e x).1 0 = 0 → (C.e x).1 0 = 0 := by
    intro C C' hxc h0
    by_contra hne
    have ht_pos : 0 < (C.e x).1 0 := lt_of_le_of_ne (C.e x).2 (Ne.symm hne)
    have hderiv := (boxChart_trans_deriv_signs hcirc C C' hxc).1
    have hderiv_at : HasDerivAt (fun t => (transMap C.e C'.e (mkE2 t ((C.e x).1 1))) 0)
        ((transFDeriv C.e C'.e x (EuclideanSpace.single 0 1)) 0) ((C.e x).1 0) :=
      hderiv.hasDerivAt (Ici_mem_nhds ht_pos)
    have hmin : IsLocalMin (fun t => (transMap C.e C'.e (mkE2 t ((C.e x).1 1))) 0) ((C.e x).1 0) := by
      filter_upwards [Ioi_mem_nhds ht_pos] with t ht
      have hval_x : (transMap C.e C'.e (mkE2 ((C.e x).1 0) ((C.e x).1 1))) 0 = 0 := by
        rw [mkE2_eta]
        change (transMap C.e C'.e (C.e.extend (𝓡∂ 2) x)) 0 = 0
        simp [transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
          C.e.left_inv hxc.1, h0]
      rw [hval_x]
      have hmem : transMap C.e C'.e (mkE2 t ((C.e x).1 1)) ∈ range (𝓡∂ 2) := mem_range_self _
      exact (mem_range_halfSpace_iff _).mp hmem
    have hzero : (transFDeriv C.e C'.e x (EuclideanSpace.single 0 1)) 0 = 0 :=
      hmin.hasDerivAt_eq_zero hderiv_at
    have hdet := boxChart_trans_det_eq_mul hcirc C C' hxc
    rw [hzero, zero_mul] at hdet
    exact transDet_ne_zero C.mem_atlas C'.mem_atlas hxc hdet
  exact ⟨hdir B' B ⟨hx.2, hx.1⟩, hdir B B' hx⟩

lemma deriv_nonneg_of_strictMonoOn_Ici {f : ℝ → ℝ} {t₀ d δ : ℝ} (hδ : 0 < δ)
    (hd : HasDerivWithinAt f d (Ici t₀) t₀)
    (hmono : StrictMonoOn f (Ico t₀ (t₀ + δ))) : 0 ≤ d := by
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hd.mono Ioi_subset_Ici_self)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀ + δ by linarith)] with x hx
  rw [slope_def_field]
  exact div_nonneg (by linarith [hmono ⟨le_rfl, by linarith⟩ ⟨hx.1.le, hx.2⟩ hx.1]) (by linarith [hx.1])

lemma deriv_nonpos_of_strictAntiOn_Ici {f : ℝ → ℝ} {t₀ d δ : ℝ} (hδ : 0 < δ)
    (hd : HasDerivWithinAt f d (Ici t₀) t₀)
    (hanti : StrictAntiOn f (Ico t₀ (t₀ + δ))) : d ≤ 0 := by
  have h1 : HasDerivWithinAt (fun t => -f t) (-d) (Ici t₀) t₀ := hd.neg
  have h2 : StrictMonoOn (fun t => -f t) (Ico t₀ (t₀ + δ)) := fun x hx y hy hxy =>
    neg_lt_neg (hanti hx hy hxy)
  linarith [deriv_nonneg_of_strictMonoOn_Ici hδ h1 h2]

lemma trans_local_structure
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B B' : BoxChart M r) (hpos : PosOriented A B.e) (hpos' : PosOriented A B'.e)
    {x : M} (hx : x ∈ B.e.source ∩ B'.e.source) :
    ∃ δ > 0,
      let t₀ : ℝ := (B.e x).1 0
      let s₀ : ℝ := (B.e x).1 1
      let J := {t : ℝ | 0 ≤ t ∧ |t - t₀| < δ}
      let h := fun t => (transMap B.e B'.e (mkE2 t s₀)) 0
      let g := fun s => (transMap B.e B'.e (mkE2 t₀ s)) 1
      (∀ t ∈ J, ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ ht : 0 ≤ t,
        mkHalf t s ht ∈ B.e '' (B.e.source ∩ B'.e.source) ∧
        (transMap B.e B'.e (mkE2 t s)) 0 = h t) ∧
      ContinuousOn h J ∧ InjOn h J ∧
      ContinuousOn g (Ioo (s₀ - δ) (s₀ + δ)) ∧ InjOn g (Ioo (s₀ - δ) (s₀ + δ)) ∧
      ((StrictMonoOn h J ∧ StrictMonoOn g (Ioo (s₀ - δ) (s₀ + δ))) ∨
       (StrictAntiOn h J ∧ StrictAntiOn g (Ioo (s₀ - δ) (s₀ + δ)))) ∧
      (t₀ = 0 → StrictMonoOn h J ∧ StrictMonoOn g (Ioo (s₀ - δ) (s₀ + δ))) := by
  rcases boxChart_trans_first_locally_const_y hcirc B B' hx with ⟨δ₁, hδ₁, hconst₁⟩
  rcases boxChart_trans_first_locally_const_y hcirc B' B ⟨hx.2, hx.1⟩ with ⟨δ₂, hδ₂, hconst₂⟩
  let t₀ : ℝ := (B.e x).1 0
  let s₀ : ℝ := (B.e x).1 1
  let t₀' : ℝ := (B'.e x).1 0
  let s₀' : ℝ := (B'.e x).1 1
  have hcont_tr : ContinuousWithinAt (transMap B.e B'.e) (range (𝓡∂ 2)) (mkE2 t₀ s₀) := by
    have hp : B.e.extend (𝓡∂ 2) x = mkE2 t₀ s₀ := (mkE2_eta (B.e x).1).symm
    rw [← hp]
    exact (transMap_differentiableWithinAt B.mem_atlas B'.mem_atlas hx).continuousWithinAt
  have hval_x : transMap B.e B'.e (mkE2 t₀ s₀) = mkE2 t₀' s₀' := by
    have hp : B.e.extend (𝓡∂ 2) x = mkE2 t₀ s₀ := (mkE2_eta (B.e x).1).symm
    rw [← hp]
    simp [transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      B.e.left_inv hx.1, mkE2_eta, t₀', s₀']
  rw [Metric.continuousWithinAt_iff] at hcont_tr
  rcases hcont_tr (δ₂ / 2) (half_pos hδ₂) with ⟨δ₃, hδ₃, hball₃⟩
  let δ := min (δ₁ / 2) (δ₃ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₃)
  let J := {t : ℝ | 0 ≤ t ∧ |t - t₀| < δ}
  let h := fun t => (transMap B.e B'.e (mkE2 t s₀)) 0
  let g := fun s => (transMap B.e B'.e (mkE2 t₀ s)) 1
  have hmem_ov : ∀ t ∈ J, ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ ht : 0 ≤ t,
      mkHalf t s ht ∈ B.e '' (B.e.source ∩ B'.e.source) ∧
      (transMap B.e B'.e (mkE2 t s)) 0 = h t := by
    intro t htJ s hs ht
    have htd : |t - t₀| < δ₁ := lt_of_lt_of_le htJ.2 (le_trans (min_le_left _ _) (by linarith))
    have hsd : |s - s₀| < δ₁ := by
      have : |s - s₀| < δ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact lt_of_lt_of_le this (le_trans (min_le_left _ _) (by linarith))
    exact hconst₁ t s s₀ ht htd hsd (by change |s₀ - s₀| < δ₁; simp [hδ₁])
  have hh_cont : ContinuousOn h J := by
    have h1 : Continuous (fun t : ℝ => mkE2 t s₀) :=
      continuous_mkE2.comp (continuous_id.prodMk continuous_const)
    intro t htJ
    have hmem := (hmem_ov t htJ s₀ ⟨by linarith, by linarith⟩ htJ.1).1
    rcases hmem with ⟨y, hy, hy_eq⟩
    have hy_ext : B.e.extend (𝓡∂ 2) y = mkE2 t s₀ := by
      change (B.e y).1 = mkE2 t s₀; rw [hy_eq]; rfl
    have hcd := (transMap_differentiableWithinAt B.mem_atlas B'.mem_atlas hy).continuousWithinAt
    rw [hy_ext] at hcd
    have hproj : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 0) := continuous_e2_coord 0
    exact ContinuousWithinAt.comp (f := fun t => mkE2 t s₀) (t := range (𝓡∂ 2))
      (hproj.continuousAt.comp_continuousWithinAt hcd) h1.continuousWithinAt
      (fun u hu => (mem_range_halfSpace_iff _).mpr (by simpa using hu.1))
  have hh_inj : InjOn h J := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hclose : ∀ t ∈ J, dist (transMap B.e B'.e (mkE2 t s₀)) (mkE2 t₀' s₀') < δ₂ / 2 := by
      intro t ht
      rw [← hval_x]
      apply hball₃ (by rw [mem_range_halfSpace_iff]; simpa using ht.1)
      rw [EuclideanSpace.dist_eq]
      simp only [Fin.sum_univ_two, mkE2_apply_zero, mkE2_apply_one, Real.dist_eq, sub_self,
        abs_zero, sq_abs, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
      exact lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (by linarith))
    have hc1 := hclose t₁ ht₁
    have hc2 := hclose t₂ ht₂
    have hcoord : ∀ (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |p i - q i| ≤ dist p q := by
      intro p q i
      rw [← Real.dist_eq]
      exact PiLp.norm_apply_le (p - q) i
    let p₁ := transMap B.e B'.e (mkE2 t₁ s₀)
    let p₂ := transMap B.e B'.e (mkE2 t₂ s₀)
    have hp1_0 : p₁ 0 = p₂ 0 := heq
    have hp1_nonneg : 0 ≤ p₁ 0 := (mem_range_halfSpace_iff _).mp (mem_range_self _)
    have hp1_d0 : |p₁ 0 - t₀'| < δ₂ := lt_of_le_of_lt (by simpa using hcoord p₁ (mkE2 t₀' s₀') 0) (by linarith)
    have hp1_d1 : |p₁ 1 - s₀'| < δ₂ := lt_of_le_of_lt (by simpa using hcoord p₁ (mkE2 t₀' s₀') 1) (by linarith)
    have hp2_d1 : |p₂ 1 - s₀'| < δ₂ := lt_of_le_of_lt (by simpa using hcoord p₂ (mkE2 t₀' s₀') 1) (by linarith)
    have hinv_eq := (hconst₂ (p₁ 0) (p₁ 1) (p₂ 1) hp1_nonneg hp1_d0 hp1_d1 hp2_d1).2
    have hback : ∀ t ∈ J, (transMap B'.e B.e (transMap B.e B'.e (mkE2 t s₀))) 0 = t := by
      intro t ht
      rcases (hmem_ov t ht s₀ ⟨by linarith, by linarith⟩ ht.1).1 with ⟨y, hy, hy_eq⟩
      have hy_symm : B.e.symm (mkHalf t s₀ ht.1) = y := by rw [← hy_eq, B.e.left_inv hy.1]
      have h1 : transMap B.e B'.e (mkE2 t s₀) = B'.e.extend (𝓡∂ 2) y := by
        rw [← hy_symm]
        simp [transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
          halfSpace_symm_mkE2 t s₀ ht.1]
      rw [h1]
      simp [transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        B'.e.left_inv hy.2, hy_eq]
    have hp1_eta : mkE2 (p₁ 0) (p₁ 1) = p₁ := mkE2_eta p₁
    have hp2_eta : mkE2 (p₁ 0) (p₂ 1) = p₂ := by rw [hp1_0]; exact mkE2_eta p₂
    rw [hp1_eta, hp2_eta] at hinv_eq
    rw [← hback t₁ ht₁, ← hback t₂ ht₂]
    exact hinv_eq
  have hg_cont : ContinuousOn g (Ioo (s₀ - δ) (s₀ + δ)) := by
    have h1 : Continuous (fun s : ℝ => mkE2 t₀ s) :=
      continuous_mkE2.comp (continuous_const.prodMk continuous_id)
    intro s hs
    have ht₀J : t₀ ∈ J := ⟨(B.e x).2, by simp [hδ]⟩
    rcases (hmem_ov t₀ ht₀J s hs (B.e x).2).1 with ⟨y, hy, hy_eq⟩
    have hy_ext : B.e.extend (𝓡∂ 2) y = mkE2 t₀ s := by
      change (B.e y).1 = mkE2 t₀ s; rw [hy_eq]; rfl
    have hcd := (transMap_differentiableWithinAt B.mem_atlas B'.mem_atlas hy).continuousWithinAt
    rw [hy_ext] at hcd
    have hproj : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 1) := continuous_e2_coord 1
    exact (hproj.continuousAt.comp_continuousWithinAt hcd).comp h1.continuousWithinAt
      (fun u _ => by rw [mem_range_halfSpace_iff]; simpa using (B.e x).2)
  have hg_inj : InjOn g (Ioo (s₀ - δ) (s₀ + δ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have ht₀J : t₀ ∈ J := ⟨(B.e x).2, by simp [hδ]⟩
    rcases (hmem_ov t₀ ht₀J s₁ hs₁ (B.e x).2).1 with ⟨y₁, hy₁, hy₁_eq⟩
    rcases (hmem_ov t₀ ht₀J s₂ hs₂ (B.e x).2).1 with ⟨y₂, hy₂, hy₂_eq⟩
    have h0eq : (transMap B.e B'.e (mkE2 t₀ s₁)) 0 = (transMap B.e B'.e (mkE2 t₀ s₂)) 0 := by
      rw [(hmem_ov t₀ ht₀J s₁ hs₁ (B.e x).2).2, (hmem_ov t₀ ht₀J s₂ hs₂ (B.e x).2).2]
    have hB'y : B'.e y₁ = B'.e y₂ := by
      apply Subtype.ext
      ext i
      have h1 : (B'.e y₁).1 i = (transMap B.e B'.e (mkE2 t₀ s₁)) i := by
        have hsy : B.e.symm (mkHalf t₀ s₁ (B.e x).2) = y₁ := by rw [← hy₁_eq, B.e.left_inv hy₁.1]
        rw [← hsy]
        simp [transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
          halfSpace_symm_mkE2 t₀ s₁ (B.e x).2]
      have h2 : (B'.e y₂).1 i = (transMap B.e B'.e (mkE2 t₀ s₂)) i := by
        have hsy : B.e.symm (mkHalf t₀ s₂ (B.e x).2) = y₂ := by rw [← hy₂_eq, B.e.left_inv hy₂.1]
        rw [← hsy]
        simp [transMap, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
          halfSpace_symm_mkE2 t₀ s₂ (B.e x).2]
      rw [h1, h2]
      fin_cases i
      · exact h0eq
      · exact heq
    have hy_eq : y₁ = y₂ := B'.e.injOn hy₁.2 hy₂.2 hB'y
    rw [hy_eq] at hy₁_eq
    have hmk : mkHalf t₀ s₁ (B.e x).2 = mkHalf t₀ s₂ (B.e x).2 := hy₁_eq.symm.trans hy₂_eq
    simpa using congrArg (fun q : EuclideanHalfSpace 2 => q.1 1) hmk
  have hdet_pos : 0 < transDet B.e B'.e x :=
    posOriented_transDet_pos hA_sub hA_cov B.mem_atlas B'.mem_atlas hpos hpos' hx
  have hdet_mul := boxChart_trans_det_eq_mul hcirc B B' hx
  have ⟨hdh, hdg⟩ := boxChart_trans_deriv_signs hcirc B B' hx
  let dh := (transFDeriv B.e B'.e x (EuclideanSpace.single 0 1)) 0
  let dg := (transFDeriv B.e B'.e x (EuclideanSpace.single 1 1)) 1
  have hmul_pos : 0 < dh * dg := by rwa [← hdet_mul]
  have hg_dich : StrictMonoOn g (Ioo (s₀ - δ) (s₀ + δ)) ∨ StrictAntiOn g (Ioo (s₀ - δ) (s₀ + δ)) :=
    strictMonoOn_or_strictAntiOn_Ioo (by linarith) hg_cont hg_inj
  have hg_sign : (0 < dg → StrictMonoOn g (Ioo (s₀ - δ) (s₀ + δ))) ∧
      (dg < 0 → StrictAntiOn g (Ioo (s₀ - δ) (s₀ + δ))) := by
    constructor
    · intro hdg_pos
      rcases hg_dich with hm | ha
      · exact hm
      · exfalso
        have ha' : StrictAntiOn g (Ico s₀ (s₀ + δ)) := fun u hu v hv huv =>
          ha ⟨by linarith [hu.1], hu.2⟩ ⟨by linarith [hv.1], hv.2⟩ huv
        linarith [deriv_nonpos_of_strictAntiOn_Ici hδ hdg.hasDerivWithinAt ha']
    · intro hdg_neg
      rcases hg_dich with hm | ha
      · exfalso
        have hm' : StrictMonoOn g (Ico s₀ (s₀ + δ)) := fun u hu v hv huv =>
          hm ⟨by linarith [hu.1], hu.2⟩ ⟨by linarith [hv.1], hv.2⟩ huv
        linarith [deriv_nonneg_of_strictMonoOn_Ici hδ hdg.hasDerivWithinAt hm']
      · exact ha
  have hh_dich : (StrictMonoOn h J ∧ 0 < dh) ∨ (StrictAntiOn h J ∧ dh < 0) := by
    by_cases ht0 : t₀ = 0
    · have hJ_eq : J = Ico 0 δ := by
        ext t; simp only [J, mem_setOf_eq, ht0, sub_zero, mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [abs_of_nonneg h1] at h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, by rwa [abs_of_nonneg h1]⟩⟩
      have hh0 : h 0 = 0 := by
        have h0' : (B'.e x).1 0 = 0 := (boundary_invariant_overlap hcirc B B' hx).mp ht0
        dsimp only [h]
        have : mkE2 0 s₀ = mkE2 t₀ s₀ := by rw [ht0]
        rw [this, hval_x]; simpa [t₀'] using h0'
      have hh_nn : ∀ t ∈ Ico 0 δ, 0 ≤ h t := fun t _ =>
        (mem_range_halfSpace_iff _).mp (mem_range_self _)
      have hh_mono : StrictMonoOn h J := by
        rw [hJ_eq]
        exact strictMonoOn_of_injOn_Ico_zero hδ (hJ_eq ▸ hh_cont) (hJ_eq ▸ hh_inj) hh0 hh_nn
      have hdh_nn : 0 ≤ dh := by
        have hdh' : HasDerivWithinAt h dh (Ici 0) 0 := by
          have h' : HasDerivWithinAt h dh (Ici 0) t₀ := hdh
          rwa [show t₀ = 0 from ht0] at h'
        exact deriv_nonneg_of_strictMonoOn_Ici hδ hdh' (by simpa [hJ_eq] using hh_mono)
      have hdh_ne : dh ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul_pos; exact lt_irrefl 0 hmul_pos
      exact Or.inl ⟨hh_mono, lt_of_le_of_ne hdh_nn hdh_ne.symm⟩
    · have ht0_pos : 0 < t₀ := lt_of_le_of_ne (B.e x).2 (Ne.symm ht0)
      let aJ := max 0 (t₀ - δ)
      have haJ_lt : aJ < t₀ + δ := max_lt (by linarith) (by linarith)
      have hJ_sub_Icc : ∀ u v, u ∈ J → v ∈ J → u < v → Icc u v ⊆ J := by
        intro u v hu hv huv w hw
        exact ⟨le_trans hu.1 hw.1, abs_lt.mpr ⟨by linarith [(abs_lt.mp hu.2).1, hw.1],
          by linarith [(abs_lt.mp hv.2).2, hw.2]⟩⟩
      have hJ_mono_or_anti : StrictMonoOn h J ∨ StrictAntiOn h J := by
        have hIoo_sub : Ioo aJ (t₀ + δ) ⊆ J := fun t ht =>
          ⟨le_trans (le_max_left 0 _) ht.1.le,
            abs_lt.mpr ⟨by linarith [lt_of_le_of_lt (le_max_right 0 _) ht.1], by linarith [ht.2]⟩⟩
        rcases strictMonoOn_or_strictAntiOn_Ioo haJ_lt (hh_cont.mono hIoo_sub) (hh_inj.mono hIoo_sub) with hm | ha
        · left
          intro u hu v hv huv
          by_cases hu0 : u = 0
          · -- 0 ∈ J means t₀ < δ, so aJ = 0 and (0 + v)/2 ∈ Ioo aJ (t₀ + δ)
            have hsub := hJ_sub_Icc u v hu hv huv
            rcases (hh_cont.mono hsub).strictMonoOn_of_injOn_Icc' huv.le (hh_inj.mono hsub) with hm' | ha'
            · exact hm' ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv
            · exfalso
              have h1 : u < (u + v) / 2 := by linarith
              have h2 : (u + v) / 2 < v := by linarith
              have hv_mem : v ∈ Ioo aJ (t₀ + δ) := ⟨max_lt (by linarith) (by linarith [(abs_lt.mp hv.2).1]),
                by linarith [(abs_lt.mp hv.2).2]⟩
              have hm_mem : (u + v) / 2 ∈ Ioo aJ (t₀ + δ) := ⟨max_lt (by linarith)
                (by linarith [(abs_lt.mp hu.2).1]), by linarith [(abs_lt.mp hv.2).2]⟩
              have hlt1 := hm hm_mem hv_mem h2
              have hlt2 := ha' ⟨by linarith, by linarith⟩ ⟨huv.le, le_rfl⟩ h2
              linarith
          · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
            have hu_mem : u ∈ Ioo aJ (t₀ + δ) := ⟨max_lt hu_pos (by linarith [(abs_lt.mp hu.2).1]),
              by linarith [(abs_lt.mp hu.2).2]⟩
            have hv_mem : v ∈ Ioo aJ (t₀ + δ) := ⟨max_lt (lt_trans hu_pos huv) (by linarith [(abs_lt.mp hv.2).1]),
              by linarith [(abs_lt.mp hv.2).2]⟩
            exact hm hu_mem hv_mem huv
        · right
          intro u hu v hv huv
          by_cases hu0 : u = 0
          · have hsub := hJ_sub_Icc u v hu hv huv
            rcases (hh_cont.mono hsub).strictMonoOn_of_injOn_Icc' huv.le (hh_inj.mono hsub) with hm' | ha'
            · exfalso
              have h2 : (u + v) / 2 < v := by linarith
              have hv_mem : v ∈ Ioo aJ (t₀ + δ) := ⟨max_lt (by linarith) (by linarith [(abs_lt.mp hv.2).1]),
                by linarith [(abs_lt.mp hv.2).2]⟩
              have hm_mem : (u + v) / 2 ∈ Ioo aJ (t₀ + δ) := ⟨max_lt (by linarith)
                (by linarith [(abs_lt.mp hu.2).1]), by linarith [(abs_lt.mp hv.2).2]⟩
              have hlt1 := ha hm_mem hv_mem h2
              have hlt2 := hm' ⟨by linarith, by linarith⟩ ⟨huv.le, le_rfl⟩ h2
              linarith
            · exact ha' ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv
          · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
            have hu_mem : u ∈ Ioo aJ (t₀ + δ) := ⟨max_lt hu_pos (by linarith [(abs_lt.mp hu.2).1]),
              by linarith [(abs_lt.mp hu.2).2]⟩
            have hv_mem : v ∈ Ioo aJ (t₀ + δ) := ⟨max_lt (lt_trans hu_pos huv) (by linarith [(abs_lt.mp hv.2).1]),
              by linarith [(abs_lt.mp hv.2).2]⟩
            exact ha hu_mem hv_mem huv
      have hdh_ne : dh ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul_pos; exact lt_irrefl 0 hmul_pos
      have hdh_ici : HasDerivWithinAt h dh (Ici t₀) t₀ := hdh.mono (fun t ht => le_trans (B.e x).2 ht)
      rcases hJ_mono_or_anti with hm | ha
      · have hdh_nn := deriv_nonneg_of_strictMonoOn_Ici hδ hdh_ici (fun u hu v hv huv =>
          hm ⟨le_trans (B.e x).2 hu.1, abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
             ⟨le_trans (B.e x).2 hv.1, abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩ huv)
        exact Or.inl ⟨hm, lt_of_le_of_ne hdh_nn hdh_ne.symm⟩
      · have hdh_np := deriv_nonpos_of_strictAntiOn_Ici hδ hdh_ici (fun u hu v hv huv =>
          ha ⟨le_trans (B.e x).2 hu.1, abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
             ⟨le_trans (B.e x).2 hv.1, abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩ huv)
        exact Or.inr ⟨ha, lt_of_le_of_ne hdh_np hdh_ne⟩
  refine ⟨δ, hδ, hmem_ov, hh_cont, hh_inj, hg_cont, hg_inj, ?_, ?_⟩
  · rcases hh_dich with ⟨hm, hdh_pos⟩ | ⟨ha, hdh_neg⟩
    · have hdg_pos : 0 < dg := by nlinarith
      exact Or.inl ⟨hm, hg_sign.1 hdg_pos⟩
    · have hdg_neg : dg < 0 := by nlinarith
      exact Or.inr ⟨ha, hg_sign.2 hdg_neg⟩
  · intro ht0
    have hdh_pos : 0 < dh := by
      rcases hh_dich with ⟨_, hpos⟩ | ⟨ha, _⟩
      · exact hpos
      · exfalso
        have h0' : (B'.e x).1 0 = 0 := (boundary_invariant_overlap hcirc B B' hx).mp ht0
        have hh0 : h 0 = 0 := by
          dsimp only [h]; rw [show mkE2 0 s₀ = mkE2 t₀ s₀ by rw [show t₀ = 0 from ht0], hval_x]; simpa [t₀'] using h0'
        have hlt := ha ⟨le_rfl, by simp [show t₀ = 0 from ht0, hδ]⟩ ⟨by linarith, by rw [show t₀ = 0 from ht0, sub_zero, abs_of_pos (half_pos hδ)]; linarith⟩ (half_pos hδ)
        have hnn : 0 ≤ h (δ / 2) := (mem_range_halfSpace_iff _).mp (mem_range_self _)
        linarith
    rcases hh_dich with ⟨hm, _⟩ | ⟨_, hdh_neg⟩
    · exact ⟨hm, hg_sign.1 (by nlinarith)⟩
    · linarith

def PosOrientedAt
    (A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2)))
    (F : I01 × AC1 → M) (t : I01) : Prop :=
  ∃ (B : BoxChart M r), PosOriented A B.e ∧ ∃ (s₀ δ : ℝ), 0 < δ ∧
    (∀ t' : I01, |t'.1 - t.1| < δ → ∀ s : ℝ, |s - s₀| < δ →
      F (t', (s : AC1)) ∈ B.e.source) ∧
    (∀ t₁ t₂ : I01, |t₁.1 - t.1| < δ → |t₂.1 - t.1| < δ → t₁.1 < t₂.1 →
      (B.e (F (t₁, (s₀ : AC1)))).1 0 < (B.e (F (t₂, (s₀ : AC1)))).1 0) ∧
    (∀ s₁ s₂ : ℝ, |s₁ - s₀| < δ → |s₂ - s₀| < δ → s₁ < s₂ →
      (B.e (F (t, (s₁ : AC1)))).1 1 < (B.e (F (t, (s₂ : AC1)))).1 1)

lemma holonomy_eq_id_of_same_leaf
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B₀ : BoxChart M r) {t₀ s₀ ε : ℝ} (ht₀ : 0 ≤ t₀) (hε : 0 < ε)
    (hs₀ : s₀ ∈ Ioo B₀.c B₀.d)
    (hJ_tgt : ∀ t, 0 ≤ t → |t - t₀| < ε → t ∈ Ioo B₀.a B₀.b)
    (H : ℝ → ℝ)
    (hH_cont : ContinuousOn H {t | 0 ≤ t ∧ |t - t₀| < ε})
    (hH_mono : StrictMonoOn H {t | 0 ≤ t ∧ |t - t₀| < ε})
    (hH_fix : H t₀ = t₀)
    (hH_leaf : ∀ t, ∀ ht : 0 ≤ t, |t - t₀| < ε → ∃ hHt : 0 ≤ H t,
      H t ∈ Ioo B₀.a B₀.b ∧ r (B₀.e.symm (mkHalf t s₀ ht)) (B₀.e.symm (mkHalf (H t) s₀ hHt))) :
    ∀ t, 0 ≤ t → |t - t₀| < ε → H t = t := by
  let J := {t : ℝ | 0 ≤ t ∧ |t - t₀| < ε}
  have hmk_src : ∀ t, ∀ ht : 0 ≤ t, t ∈ Ioo B₀.a B₀.b →
      B₀.e.symm (mkHalf t s₀ ht) ∈ B₀.e.source ∧ (B₀.e (B₀.e.symm (mkHalf t s₀ ht))).1 0 = t := by
    intro t ht hab
    have htgt : mkHalf t s₀ ht ∈ B₀.e.target := by
      rw [boxChart_mem_target_iff]; exact ⟨by simpa using hab, by simpa using hs₀⟩
    exact ⟨B₀.e.map_target htgt, by rw [B₀.e.right_inv htgt, mkHalf_val_zero]⟩
  have hno_dec : ∀ (t : ℝ), ∀ ht : 0 ≤ t, t ∈ J → t₀ < t →
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioc t₀ t) → StrictAnti u →
      (∀ n, ∀ hn : 0 ≤ u n, r (B₀.e.symm (mkHalf t s₀ ht)) (B₀.e.symm (mkHalf (u n) s₀ hn))) →
      False := by
    intro t ht htJ hlt u hu_mem hu_anti hu_leaf
    let u_inf := ⨅ n, u n
    have hbdd : BddBelow (range u) := ⟨t₀, by rintro _ ⟨n, rfl⟩; exact (hu_mem n).1.le⟩
    have hu_ge : t₀ ≤ u_inf := le_ciInf (fun n => (hu_mem n).1.le)
    have hu_le : u_inf ≤ t := le_trans (ciInf_le hbdd 0) (hu_mem 0).2
    have hu_nn : 0 ≤ u_inf := le_trans ht₀ hu_ge
    have hu_J : |u_inf - t₀| < ε := by
      rw [abs_of_nonneg (by linarith)]
      have ht_d : t - t₀ < ε := by
        have := htJ.2; rwa [abs_of_pos (by linarith)] at this
      linarith
    have hu_ab : u_inf ∈ Ioo B₀.a B₀.b := hJ_tgt u_inf hu_nn hu_J
    have htend : Tendsto u atTop (𝓝 u_inf) := tendsto_atTop_ciInf hu_anti.antitone hbdd
    have hlim_leaf : r (B₀.e.symm (mkHalf t s₀ ht)) (B₀.e.symm (mkHalf u_inf s₀ hu_nn)) := by
      have hclosed := leaf_isClosed hcirc (B₀.e.symm (mkHalf t s₀ ht))
      have hcont_ray : ContinuousAt (fun x : ℝ => B₀.e.symm (mkHalf (max 0 x) s₀ (le_max_left 0 x))) u_inf := by
        have hmk_c : Continuous (fun x : ℝ => mkHalf (max 0 x) s₀ (le_max_left 0 x)) :=
          (continuous_mkE2.comp ((continuous_const.max continuous_id).prodMk continuous_const)).subtype_mk _
        have htgt : mkHalf (max 0 u_inf) s₀ (le_max_left 0 u_inf) ∈ B₀.e.target := by
          rw [boxChart_mem_target_iff]; exact ⟨by simpa [max_eq_right hu_nn] using hu_ab, by simpa using hs₀⟩
        exact (B₀.e.continuousOn_invFun.continuousAt (B₀.e.open_target.mem_nhds htgt)).comp hmk_c.continuousAt
      have htend_M := hcont_ray.tendsto.comp htend
      have hmem_seq : ∀ n, B₀.e.symm (mkHalf (max 0 (u n)) s₀ (le_max_left 0 (u n))) ∈
          {y : M | r (B₀.e.symm (mkHalf t s₀ ht)) y} := fun n => by
        have hun : 0 ≤ u n := le_trans ht₀ (hu_mem n).1.le
        have hmax : mkHalf (max 0 (u n)) s₀ (le_max_left 0 (u n)) = mkHalf (u n) s₀ hun := by
          apply Subtype.ext; simp [mkHalf, max_eq_right hun]
        rw [hmax]
        exact hu_leaf n hun
      have hlim := hclosed.mem_of_tendsto htend_M (Eventually.of_forall hmem_seq)
      have hmax : mkHalf (max 0 u_inf) s₀ (le_max_left 0 u_inf) = mkHalf u_inf s₀ hu_nn := by
        apply Subtype.ext; simp [mkHalf, max_eq_right hu_nn]
      rwa [hmax] at hlim
    rcases leaf_plaques_isolated hcirc B₀ (B₀.e.symm (mkHalf t s₀ ht))
      ⟨B₀.e.symm (mkHalf u_inf s₀ hu_nn), (hmk_src u_inf hu_nn hu_ab).1,
        (hmk_src u_inf hu_nn hu_ab).2, hlim_leaf⟩ with ⟨δ, hδ, hisol⟩
    rcases (Metric.tendsto_atTop.mp htend δ hδ) with ⟨N, hN⟩
    have hun_nn : 0 ≤ u N := le_trans ht₀ (hu_mem N).1.le
    have hun_ab : u N ∈ Ioo B₀.a B₀.b := hJ_tgt (u N) hun_nn (by
      rw [abs_of_pos (by linarith [(hu_mem N).1])]
      have := htJ.2; rw [abs_of_pos (by linarith)] at this; linarith [(hu_mem N).2])
    have heq : u N = u_inf := by
      have h1 := hisol (B₀.e.symm (mkHalf (u N) s₀ hun_nn)) (hmk_src (u N) hun_nn hun_ab).1
        (hu_leaf N hun_nn) (by rw [(hmk_src (u N) hun_nn hun_ab).2]; simpa [Real.dist_eq] using hN N le_rfl)
      rwa [(hmk_src (u N) hun_nn hun_ab).2] at h1
    have hlt_next : u (N + 1) < u N := hu_anti (Nat.lt_succ_self N)
    have hge_next : u_inf ≤ u (N + 1) := ciInf_le hbdd (N + 1)
    linarith
  have hno_inc : ∀ (t : ℝ), ∀ ht : 0 ≤ t, t ∈ J → t < t₀ →
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ico t t₀) → StrictMono u →
      (∀ n, ∀ hn : 0 ≤ u n, r (B₀.e.symm (mkHalf t s₀ ht)) (B₀.e.symm (mkHalf (u n) s₀ hn))) →
      False := by
    intro t ht htJ hlt u hu_mem hu_mono hu_leaf
    let u_sup := ⨆ n, u n
    have hbdd : BddAbove (range u) := ⟨t₀, by rintro _ ⟨n, rfl⟩; exact (hu_mem n).2.le⟩
    have hu_le : u_sup ≤ t₀ := ciSup_le (fun n => (hu_mem n).2.le)
    have hu_ge : t ≤ u_sup := le_trans (hu_mem 0).1 (le_ciSup hbdd 0)
    have hu_nn : 0 ≤ u_sup := le_trans ht hu_ge
    have hu_J : |u_sup - t₀| < ε := by
      rw [abs_of_nonpos (by linarith)]
      have ht_d : t₀ - t < ε := by
        have := htJ.2; rw [abs_of_neg (by linarith)] at this; linarith
      linarith
    have hu_ab : u_sup ∈ Ioo B₀.a B₀.b := hJ_tgt u_sup hu_nn hu_J
    have htend : Tendsto u atTop (𝓝 u_sup) := tendsto_atTop_ciSup hu_mono.monotone hbdd
    have hlim_leaf : r (B₀.e.symm (mkHalf t s₀ ht)) (B₀.e.symm (mkHalf u_sup s₀ hu_nn)) := by
      have hclosed := leaf_isClosed hcirc (B₀.e.symm (mkHalf t s₀ ht))
      have hcont_ray : ContinuousAt (fun x : ℝ => B₀.e.symm (mkHalf (max 0 x) s₀ (le_max_left 0 x))) u_sup := by
        have hmk_c : Continuous (fun x : ℝ => mkHalf (max 0 x) s₀ (le_max_left 0 x)) :=
          (continuous_mkE2.comp ((continuous_const.max continuous_id).prodMk continuous_const)).subtype_mk _
        have htgt : mkHalf (max 0 u_sup) s₀ (le_max_left 0 u_sup) ∈ B₀.e.target := by
          rw [boxChart_mem_target_iff]; exact ⟨by simpa [max_eq_right hu_nn] using hu_ab, by simpa using hs₀⟩
        exact (B₀.e.continuousOn_invFun.continuousAt (B₀.e.open_target.mem_nhds htgt)).comp hmk_c.continuousAt
      have htend_M := hcont_ray.tendsto.comp htend
      have hmem_seq : ∀ n, B₀.e.symm (mkHalf (max 0 (u n)) s₀ (le_max_left 0 (u n))) ∈
          {y : M | r (B₀.e.symm (mkHalf t s₀ ht)) y} := fun n => by
        have hun : 0 ≤ u n := le_trans ht (hu_mem n).1
        have hmax : mkHalf (max 0 (u n)) s₀ (le_max_left 0 (u n)) = mkHalf (u n) s₀ hun := by
          apply Subtype.ext; simp [mkHalf, max_eq_right hun]
        rw [hmax]; exact hu_leaf n hun
      have hlim := hclosed.mem_of_tendsto htend_M (Eventually.of_forall hmem_seq)
      have hmax : mkHalf (max 0 u_sup) s₀ (le_max_left 0 u_sup) = mkHalf u_sup s₀ hu_nn := by
        apply Subtype.ext; simp [mkHalf, max_eq_right hu_nn]
      rwa [hmax] at hlim
    rcases leaf_plaques_isolated hcirc B₀ (B₀.e.symm (mkHalf t s₀ ht))
      ⟨B₀.e.symm (mkHalf u_sup s₀ hu_nn), (hmk_src u_sup hu_nn hu_ab).1,
        (hmk_src u_sup hu_nn hu_ab).2, hlim_leaf⟩ with ⟨δ, hδ, hisol⟩
    rcases (Metric.tendsto_atTop.mp htend δ hδ) with ⟨N, hN⟩
    have hun_nn : 0 ≤ u N := le_trans ht (hu_mem N).1
    have hun_ab : u N ∈ Ioo B₀.a B₀.b := hJ_tgt (u N) hun_nn (by
      rw [abs_of_neg (by linarith [(hu_mem N).2])]
      have := htJ.2; rw [abs_of_neg (by linarith)] at this; linarith [(hu_mem N).1])
    have heq : u N = u_sup := by
      have h1 := hisol (B₀.e.symm (mkHalf (u N) s₀ hun_nn)) (hmk_src (u N) hun_nn hun_ab).1
        (hu_leaf N hun_nn) (by rw [(hmk_src (u N) hun_nn hun_ab).2]; simpa [Real.dist_eq] using hN N le_rfl)
      rwa [(hmk_src (u N) hun_nn hun_ab).2] at h1
    have hlt_next : u N < u (N + 1) := hu_mono (Nat.lt_succ_self N)
    have hle_next : u (N + 1) ≤ u_sup := le_ciSup hbdd (N + 1)
    linarith
  intro t ht htd
  have htJ : t ∈ J := ⟨ht, htd⟩
  have ht₀J : t₀ ∈ J := ⟨ht₀, by simp [hε]⟩
  by_contra hne
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · -- t < t₀
    have hIcc_J : Icc t t₀ ⊆ J := fun x hx =>
      ⟨le_trans ht hx.1, abs_lt.mpr ⟨by linarith [(abs_lt.mp htd).1, hx.1], by linarith [hx.2, hε]⟩⟩
    rcases lt_or_gt_of_ne hne with hHt_lt | hHt_gt
    · -- H t < t < t₀: build strictly increasing sequence v_n in [t, t₀) with H v_n = v_{n+1}?
      have hex : ∀ x ∈ Ico t t₀, H x < x → ∃ y ∈ Ico t t₀, x < y ∧ H y = x := by
        intro x hx hHx
        have hsub : Icc x t₀ ⊆ J := fun z hz => hIcc_J ⟨le_trans hx.1 hz.1, hz.2⟩
        have hmem : x ∈ Icc (H x) (H t₀) := ⟨hHx.le, by rw [hH_fix]; exact hx.2.le⟩
        rcases intermediate_value_Icc hx.2.le (hH_cont.mono hsub) hmem with ⟨y, hy, hHy⟩
        have hxy : x < y := lt_of_le_of_ne hy.1 (fun heq => by rw [← heq] at hHy; linarith)
        have hyt₀ : y < t₀ := lt_of_le_of_ne hy.2 (fun heq => by rw [heq, hH_fix] at hHy; linarith [hx.2])
        exact ⟨y, ⟨le_trans hx.1 hxy.le, hyt₀⟩, hxy, hHy⟩
      let seq : ℕ → {x : ℝ // x ∈ Ico t t₀ ∧ H x < x} :=
        Nat.rec ⟨t, ⟨le_rfl, hlt⟩, hHt_lt⟩ (fun _ prev =>
          let h := hex prev.1 prev.2.1 prev.2.2
          ⟨h.choose, h.choose_spec.1, by rw [h.choose_spec.2.2]; exact h.choose_spec.2.1⟩)
      have hstep : ∀ n, (seq n).1 < (seq (n + 1)).1 ∧ H (seq (n + 1)).1 = (seq n).1 := fun n =>
        ⟨(hex (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.2.1,
         (hex (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.2.2⟩
      apply hno_inc t ht htJ hlt (fun n => (seq n).1) (fun n => (seq n).2.1)
        (strictMono_nat_of_lt_succ (fun n => (hstep n).1))
      refine fun n hn => (?_ : r (B₀.e.symm (mkHalf t s₀ ht))
        (B₀.e.symm (mkHalf (seq n).1 s₀ (le_trans ht (seq n).2.1.1))))
      clear hn
      induction n with
      | zero => exact r.refl _
      | succ k ih =>
        have hk1_J : (seq (k + 1)).1 ∈ J := hIcc_J ⟨(seq (k + 1)).2.1.1, (seq (k + 1)).2.1.2.le⟩
        rcases hH_leaf (seq (k + 1)).1 hk1_J.1 hk1_J.2 with ⟨hHnn, _, hrel⟩
        have hmk : mkHalf (H (seq (k + 1)).1) s₀ hHnn = mkHalf (seq k).1 s₀ (le_trans ht (seq k).2.1.1) := by
          apply Subtype.ext; simp [mkHalf, (hstep k).2]
        rw [hmk] at hrel
        exact r.trans ih (r.symm hrel)
    · -- t < H t < t₀: iterate H!
      have hstep : ∀ x ∈ Ico t t₀, x < H x → H x ∈ Ico t t₀ ∧ H x < H (H x) := by
        intro x hx hxH
        have hxJ : x ∈ J := hIcc_J ⟨hx.1, hx.2.le⟩
        have hHlt : H x < t₀ := by rw [← hH_fix]; exact hH_mono hxJ ht₀J hx.2
        have hHxJ : H x ∈ J := hIcc_J ⟨le_trans hx.1 hxH.le, hHlt.le⟩
        exact ⟨⟨le_trans hx.1 hxH.le, hHlt⟩, hH_mono hxJ hHxJ hxH⟩
      let seq : ℕ → {x : ℝ // x ∈ Ico t t₀ ∧ x < H x} :=
        Nat.rec ⟨t, ⟨le_rfl, hlt⟩, hHt_gt⟩ (fun _ prev =>
          ⟨H prev.1, hstep prev.1 prev.2.1 prev.2.2⟩)
      apply hno_inc t ht htJ hlt (fun n => (seq n).1) (fun n => (seq n).2.1)
        (strictMono_nat_of_lt_succ (fun n => (seq n).2.2))
      refine fun n hn => (?_ : r (B₀.e.symm (mkHalf t s₀ ht))
        (B₀.e.symm (mkHalf (seq n).1 s₀ (le_trans ht (seq n).2.1.1))))
      clear hn
      induction n with
      | zero => exact r.refl _
      | succ k ih =>
        have hkJ : (seq k).1 ∈ J := hIcc_J ⟨(seq k).2.1.1, (seq k).2.1.2.le⟩
        rcases hH_leaf (seq k).1 hkJ.1 hkJ.2 with ⟨hHnn, _, hrel⟩
        have hmk : mkHalf (H (seq k).1) s₀ hHnn = mkHalf (seq (k + 1)).1 s₀ (le_trans ht (seq (k + 1)).2.1.1) := by
          apply Subtype.ext; rfl
        rw [hmk] at hrel
        exact r.trans ih hrel
  · exact hne hH_fix
  · -- t₀ < t
    have hIcc_J : Icc t₀ t ⊆ J := fun x hx =>
      ⟨le_trans ht₀ hx.1, abs_lt.mpr ⟨by linarith [hx.1, hε], by linarith [(abs_lt.mp htd).2, hx.2]⟩⟩
    rcases lt_or_gt_of_ne hne with hHt_lt | hHt_gt
    · -- t₀ < H t < t: iterate H!
      have hstep : ∀ x ∈ Ioc t₀ t, H x < x → H x ∈ Ioc t₀ t ∧ H (H x) < H x := by
        intro x hx hHx
        have hxJ : x ∈ J := hIcc_J ⟨hx.1.le, hx.2⟩
        have hHgt : t₀ < H x := by rw [← hH_fix]; exact hH_mono ht₀J hxJ hx.1
        have hHxJ : H x ∈ J := hIcc_J ⟨hHgt.le, le_trans hHx.le hx.2⟩
        exact ⟨⟨hHgt, le_trans hHx.le hx.2⟩, hH_mono hHxJ hxJ hHx⟩
      let seq : ℕ → {x : ℝ // x ∈ Ioc t₀ t ∧ H x < x} :=
        Nat.rec ⟨t, ⟨hgt, le_rfl⟩, hHt_lt⟩ (fun _ prev =>
          ⟨H prev.1, hstep prev.1 prev.2.1 prev.2.2⟩)
      apply hno_dec t ht htJ hgt (fun n => (seq n).1) (fun n => (seq n).2.1)
        (strictAnti_nat_of_succ_lt (fun n => (seq n).2.2))
      refine fun n hn => (?_ : r (B₀.e.symm (mkHalf t s₀ ht))
        (B₀.e.symm (mkHalf (seq n).1 s₀ (le_trans ht₀ (seq n).2.1.1.le))))
      clear hn
      induction n with
      | zero => exact r.refl _
      | succ k ih =>
        have hkJ : (seq k).1 ∈ J := hIcc_J ⟨(seq k).2.1.1.le, (seq k).2.1.2⟩
        rcases hH_leaf (seq k).1 hkJ.1 hkJ.2 with ⟨hHnn, _, hrel⟩
        have hmk : mkHalf (H (seq k).1) s₀ hHnn = mkHalf (seq (k + 1)).1 s₀ (le_trans ht₀ (seq (k + 1)).2.1.1.le) := by
          apply Subtype.ext; rfl
        rw [hmk] at hrel
        exact r.trans ih hrel
    · -- t₀ < t < H t: build strictly decreasing sequence by IVT!
      have hex : ∀ x ∈ Ioc t₀ t, x < H x → ∃ y ∈ Ioc t₀ t, y < x ∧ H y = x := by
        intro x hx hxH
        have hsub : Icc t₀ x ⊆ J := fun z hz => hIcc_J ⟨hz.1, le_trans hz.2 hx.2⟩
        have hmem : x ∈ Icc (H t₀) (H x) := ⟨by rw [hH_fix]; exact hx.1.le, hxH.le⟩
        rcases intermediate_value_Icc hx.1.le (hH_cont.mono hsub) hmem with ⟨y, hy, hHy⟩
        have hyx : y < x := lt_of_le_of_ne hy.2 (fun heq => by rw [heq] at hHy; linarith)
        have ht₀y : t₀ < y := lt_of_le_of_ne hy.1 (fun heq => by rw [← heq, hH_fix] at hHy; linarith [hx.1])
        exact ⟨y, ⟨ht₀y, le_trans hyx.le hx.2⟩, hyx, hHy⟩
      let seq : ℕ → {x : ℝ // x ∈ Ioc t₀ t ∧ x < H x} :=
        Nat.rec ⟨t, ⟨hgt, le_rfl⟩, hHt_gt⟩ (fun _ prev =>
          let h := hex prev.1 prev.2.1 prev.2.2
          ⟨h.choose, h.choose_spec.1, by rw [h.choose_spec.2.2]; exact h.choose_spec.2.1⟩)
      have hstep : ∀ n, (seq (n + 1)).1 < (seq n).1 ∧ H (seq (n + 1)).1 = (seq n).1 := fun n =>
        ⟨(hex (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.2.1,
         (hex (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.2.2⟩
      apply hno_dec t ht htJ hgt (fun n => (seq n).1) (fun n => (seq n).2.1)
        (strictAnti_nat_of_succ_lt (fun n => (hstep n).1))
      refine fun n hn => (?_ : r (B₀.e.symm (mkHalf t s₀ ht))
        (B₀.e.symm (mkHalf (seq n).1 s₀ (le_trans ht₀ (seq n).2.1.1.le))))
      clear hn
      induction n with
      | zero => exact r.refl _
      | succ k ih =>
        have hk1_J : (seq (k + 1)).1 ∈ J := hIcc_J ⟨(seq (k + 1)).2.1.1.le, (seq (k + 1)).2.1.2⟩
        rcases hH_leaf (seq (k + 1)).1 hk1_J.1 hk1_J.2 with ⟨hHnn, _, hrel⟩
        have hmk : mkHalf (H (seq (k + 1)).1) s₀ hHnn = mkHalf (seq k).1 s₀ (le_trans ht₀ (seq k).2.1.1.le) := by
          apply Subtype.ext; simp [mkHalf, (hstep k).2]
        rw [hmk] at hrel
        exact r.trans ih (r.symm hrel)

end LocalProduct

section LocalProductConstruction

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {r : Setoid M}

lemma injective_on_tube_of_local_injective {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [FirstCountableTopology Z]
    {t₀ ε : ℝ} (ht₀ : 0 ≤ t₀) (hε : 0 < ε)
    (Φ : {t : ℝ // 0 ≤ t ∧ |t - t₀| < ε} × Z → M)
    (hΦ_cont : Continuous Φ)
    (hΦ_inj0 : ∀ z₁ z₂, Φ (⟨t₀, ht₀, by simp [hε]⟩, z₁) = Φ (⟨t₀, ht₀, by simp [hε]⟩, z₂) → z₁ = z₂)
    (hΦ_loc : ∀ z : Z, ∃ U : Set ({t : ℝ // 0 ≤ t ∧ |t - t₀| < ε} × Z),
      IsOpen U ∧ (⟨t₀, ht₀, by simp [hε]⟩, z) ∈ U ∧ InjOn Φ U) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε / 2 ∧
      InjOn Φ {p | |p.1.1 - t₀| ≤ ε'} := by
  by_contra hno
  push_neg at hno
  have hbad : ∀ n : ℕ, ∃ p₁ p₂ : {t : ℝ // 0 ≤ t ∧ |t - t₀| < ε} × Z,
      |p₁.1.1 - t₀| ≤ ε / (3 * (n + 1)) ∧ |p₂.1.1 - t₀| ≤ ε / (3 * (n + 1)) ∧
      Φ p₁ = Φ p₂ ∧ p₁ ≠ p₂ := by
    intro n
    have hpos : 0 < ε / (3 * ((n : ℝ) + 1)) := by positivity
    have hlt : ε / (3 * ((n : ℝ) + 1)) < ε / 2 := by
      have : (2 : ℝ) < 3 * ((n : ℝ) + 1) := by linarith
      exact div_lt_div_of_pos_left hε (by norm_num) this
    have hnot := hno (ε / (3 * (n + 1))) hpos hlt
    rw [InjOn] at hnot
    push_neg at hnot
    obtain ⟨x₁, h₁, x₂, h₂, h₃, h₄⟩ := hnot
    exact ⟨x₁, x₂, h₁, h₂, h₃, h₄⟩
  choose p₁ p₂ hp₁ hp₂ hfeq hne using hbad
  have hcomp_prod : IsCompact (univ : Set (Z × Z)) := isCompact_univ
  rcases hcomp_prod.tendsto_subseq (x := fun n => ((p₁ n).2, (p₂ n).2)) (fun _ => mem_univ _) with
    ⟨⟨z₁, z₂⟩, _, φ, hφ_mono, hφ_tend⟩
  have hz₁_tend : Tendsto (fun n => (p₁ (φ n)).2) atTop (𝓝 z₁) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hz₂_tend : Tendsto (fun n => (p₂ (φ n)).2) atTop (𝓝 z₂) :=
    (continuous_snd.tendsto _).comp hφ_tend
  have ht_tend : ∀ (q : ℕ → {t : ℝ // 0 ≤ t ∧ |t - t₀| < ε} × Z),
      (∀ n, |(q n).1.1 - t₀| ≤ ε / (3 * (n + 1))) →
      Tendsto (fun n => (q (φ n)).1) atTop (𝓝 ⟨t₀, ht₀, by simp [hε]⟩) := by
    intro q hq
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro δ hδ
    rcases exists_nat_gt (ε / (3 * δ)) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hφn : N ≤ φ n := le_trans hn (hφ_mono.id_le n)
    have h1 := hq (φ n)
    have h2 : (N : ℝ) < 3 * ((φ n : ℝ) + 1) / 3 := by
      have : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφn
      linarith
    have h3 : ε / (3 * ((φ n : ℝ) + 1)) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : ε / (3 * δ) < (φ n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφn
        linarith
      have hN'' := (div_lt_iff₀ (show (0 : ℝ) < 3 * δ by positivity)).mp hN'
      linarith
    exact lt_of_le_of_lt h1 h3
  have hp₁_tend : Tendsto (fun n => p₁ (φ n)) atTop (𝓝 (⟨t₀, ht₀, by simp [hε]⟩, z₁)) :=
    (ht_tend p₁ hp₁).prodMk_nhds hz₁_tend
  have hp₂_tend : Tendsto (fun n => p₂ (φ n)) atTop (𝓝 (⟨t₀, ht₀, by simp [hε]⟩, z₂)) :=
    (ht_tend p₂ hp₂).prodMk_nhds hz₂_tend
  have hf₁_tend : Tendsto (fun n => Φ (p₁ (φ n))) atTop (𝓝 (Φ (⟨t₀, ht₀, by simp [hε]⟩, z₁))) :=
    (hΦ_cont.tendsto _).comp hp₁_tend
  have hf₂_tend : Tendsto (fun n => Φ (p₂ (φ n))) atTop (𝓝 (Φ (⟨t₀, ht₀, by simp [hε]⟩, z₂))) :=
    (hΦ_cont.tendsto _).comp hp₂_tend
  have hfeq_sub : (fun n => Φ (p₁ (φ n))) = (fun n => Φ (p₂ (φ n))) := by
    ext n; exact hfeq (φ n)
  rw [hfeq_sub] at hf₁_tend
  have hlim_eq : Φ (⟨t₀, ht₀, by simp [hε]⟩, z₁) = Φ (⟨t₀, ht₀, by simp [hε]⟩, z₂) :=
    tendsto_nhds_unique hf₁_tend hf₂_tend
  have hz_eq : z₁ = z₂ := hΦ_inj0 z₁ z₂ hlim_eq
  subst hz_eq
  rcases hΦ_loc z₁ with ⟨U, hU_open, hU_mem, hU_inj⟩
  have hev1 : ∀ᶠ n in atTop, p₁ (φ n) ∈ U := hp₁_tend.eventually (hU_open.mem_nhds hU_mem)
  have hev2 : ∀ᶠ n in atTop, p₂ (φ n) ∈ U := hp₂_tend.eventually (hU_open.mem_nhds hU_mem)
  rcases (hev1.and hev2).exists with ⟨n, hn1, hn2⟩
  exact hne (φ n) (hU_inj hn1 hn2 (hfeq (φ n)))
end LocalProductConstruction

section GlobalGluing

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {r : Setoid M}

lemma continuous_injective_addCircle_surjective (f : AC1 → AC1)
    (hcont : Continuous f) (hinj : Function.Injective f) : Function.Surjective f := by
  by_contra hnsurj
  rw [Function.Surjective] at hnsurj
  push_neg at hnsurj
  rcases hnsurj with ⟨z₀, hz₀⟩
  rcases QuotientAddGroup.mk_surjective z₀ with ⟨a₀, rfl⟩
  let g : AC1 → ℝ := fun z =>
    ((addCircleIooHomeo a₀).symm ⟨f z, fun h => hz₀ z h⟩).1
  have hg_cont : Continuous g :=
    continuous_subtype_val.comp ((addCircleIooHomeo a₀).symm.continuous.comp (hcont.subtype_mk _))
  have hg_inj : Function.Injective g := fun z₁ z₂ h =>
    hinj (congrArg Subtype.val ((addCircleIooHomeo a₀).symm.injective (Subtype.ext h)))
  let h : ℝ → ℝ := fun x => g (x : AC1)
  have hh_cont : Continuous h := hg_cont.comp QuotientAddGroup.continuous_mk
  have hh01 : h 0 = h 1 := congrArg g coe_one_zero.symm
  have key : ∀ a b : ℝ, a < b → b - a < 1 → StrictMonoOn h (Icc a b) ∨ StrictAntiOn h (Icc a b) := by
    intro a b hab hb
    refine ContinuousOn.strictMonoOn_of_injOn_Icc' hab.le hh_cont.continuousOn fun x hx y hy he => ?_
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) ⟨hx.1, by linarith [hx.2]⟩
      ⟨hy.1, by linarith [hy.2]⟩).mp (hg_inj he)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 4) := by constructor <;> norm_num
  have m1 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (3 / 4) := by constructor <;> norm_num
  have m2 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) (3 / 4) := by constructor <;> norm_num
  have n0 : (1 : ℝ) ∈ Icc (1 / 4 : ℝ) 1 := by constructor <;> norm_num
  have n1 : (1 / 4 : ℝ) ∈ Icc (1 / 4 : ℝ) 1 := by constructor <;> norm_num
  have n2 : (3 / 4 : ℝ) ∈ Icc (1 / 4 : ℝ) 1 := by constructor <;> norm_num
  rcases key 0 (3 / 4) (by norm_num) (by norm_num) with hp | hp <;>
    rcases key (1 / 4) 1 (by norm_num) (by norm_num) with hq | hq
  · linarith [hp m0 m1 (by norm_num), hp m1 m2 (by norm_num), hq n2 n0 (by norm_num)]
  · linarith [hp m1 m2 (by norm_num), hq n1 n2 (by norm_num)]
  · linarith [hp m1 m2 (by norm_num), hq n1 n2 (by norm_num)]
  · linarith [hp m0 m1 (by norm_num), hp m1 m2 (by norm_num), hq n2 n0 (by norm_num)]

lemma leaf_param (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x : M) (f : AC1 → M)
    (hf : Continuous f) (hinj : Function.Injective f) (hr : ∀ z, r x (f z)) :
    ∃ e : AC1 ≃ₜ {y : M | r x y}, ∀ z, (e z).1 = f z := by
  rcases hcirc x with ⟨hL⟩
  let f' : AC1 → {y : M | r x y} := fun z => ⟨f z, hr z⟩
  have hf' : Continuous f' := hf.subtype_mk _
  have hinj' : Function.Injective f' := fun a b h => hinj (congrArg Subtype.val h)
  have hsurj : Function.Surjective f' := by
    intro y
    rcases continuous_injective_addCircle_surjective
      (fun z => unitCircleHomeo.symm (hL (f' z)))
      (unitCircleHomeo.symm.continuous.comp (hL.continuous.comp hf'))
      (fun a b h => hinj' (hL.injective (unitCircleHomeo.symm.injective h)))
      (unitCircleHomeo.symm (hL y)) with ⟨z, hz⟩
    exact ⟨z, hL.injective (unitCircleHomeo.symm.injective hz)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f' ⟨hinj', hsurj⟩) hf',
    fun z => rfl⟩

lemma fiber_full (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) {f : AC1 → M}
    (hf : Continuous f) (hinj : Function.Injective f)
    (hr : ∀ z w, r (f z) (f w)) {z₀ : AC1} {y : M} (hy : r (f z₀) y) : ∃ z, f z = y := by
  obtain ⟨e, he⟩ := leaf_param hcirc (f z₀) f hf hinj (hr z₀)
  exact ⟨e.symm ⟨y, hy⟩, by rw [← he, e.apply_symm_apply]⟩

lemma fiber_homeo (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) {f₁ f₂ : AC1 → M}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (i₁ : Function.Injective f₁) (i₂ : Function.Injective f₂)
    (r₁ : ∀ z w, r (f₁ z) (f₁ w)) (r₂ : ∀ z w, r (f₂ z) (f₂ w)) (h12 : r (f₁ 0) (f₂ 0)) :
    ∃ g : AC1 ≃ₜ AC1, ∀ z, f₂ (g z) = f₁ z := by
  obtain ⟨e₁, he₁⟩ := leaf_param hcirc (f₁ 0) f₁ h₁ i₁ (r₁ 0)
  obtain ⟨e₂, he₂⟩ := leaf_param hcirc (f₁ 0) f₂ h₂ i₂ (fun z => r.trans h12 (r₂ 0 z))
  refine ⟨e₁.trans e₂.symm, fun z => ?_⟩
  exact (he₂ _).symm.trans ((congrArg Subtype.val (e₂.apply_symm_apply (e₁ z))).trans (he₁ z))

lemma mem_Ioo_abs {u t δ : ℝ} : u ∈ Ioo (t - δ) (t + δ) ↔ |u - t| < δ := by
  rw [abs_lt, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma exists_small {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) : ∃ δ > 0, δ ≤ a ∧ δ ≤ b ∧ δ ≤ c ∧ δ ≤ d ∧ δ ≤ e :=
  ⟨min a (min b (min c (min d e))), by simp [*], by simp, by simp, by simp, by simp, by simp⟩

lemma coord_contOn (B : BoxChart M r) (i : Fin 2) {f : ℝ → M} {J : Set ℝ}
    (hf : ContinuousOn f J) (hB : ∀ u ∈ J, f u ∈ B.e.source) :
    ContinuousOn (fun u => (B.e (f u)).1 i) J :=
  ((continuous_e2_coord i).comp continuous_subtype_val).comp_continuousOn
    (B.e.continuousOn.comp hf hB)

lemma arc_const (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (B : BoxChart M r)
    {f : ℝ → M} {a b : ℝ} (hf : ContinuousOn f (Ioo a b)) (hB : ∀ s ∈ Ioo a b, f s ∈ B.e.source)
    (hr : ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, r (f s) (f s'))
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) :
    (B.e (f s)).1 0 = (B.e (f s')).1 0 := by
  have key : ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, ¬ (B.e (f s)).1 0 < (B.e (f s')).1 0 := by
    intro s hs s' hs' hlt
    have hconn := isPreconnected_Ioo.image _ (coord_contOn B 0 hf hB)
    exact leaf_plaques_no_Ioo hcirc B (f s) (B.e _).2 hlt (fun u hu => by
      rcases preconnected_Ioo_subset hconn ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩ hu with ⟨w, hw, rfl⟩
      exact ⟨f w, hB w hw, rfl, hr s hs w hw⟩)
  exact le_antisymm (not_lt.mp (key s' hs' s hs)) (not_lt.mp (key s hs s' hs'))

structure LTube (r : Setoid M) (Φ : ℝ × AC1 → M) (p q η : ℝ) : Prop where
  pos : 0 < η
  cont : ContinuousOn Φ (Ioo p q ×ˢ univ)
  inj : ∀ t ∈ Ioo p q, ∀ z₁ z₂, Φ (t, z₁) = Φ (t, z₂) → z₁ = z₂
  leaf : ∀ t₁ ∈ Ioo p q, ∀ t₂ ∈ Ioo p q, |t₁ - t₂| < η → ∀ z₁ z₂,
    r (Φ (t₁, z₁)) (Φ (t₂, z₂)) ↔ t₁ = t₂

variable {Φ : ℝ × AC1 → M} {p q η : ℝ}

lemma LTube.cont_t (h : LTube r Φ p q η) (z : AC1) :
    ContinuousOn (fun t => Φ (t, z)) (Ioo p q) :=
  h.cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ _⟩)

lemma LTube.cont_s (h : LTube r Φ p q η) {t : ℝ} (ht : t ∈ Ioo p q) :
    Continuous (fun z => Φ (t, z)) :=
  h.cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)

lemma LTube.contAt (h : LTube r Φ p q η) {t : ℝ} (s : ℝ) (ht : t ∈ Ioo p q) :
    ContinuousAt (fun p : ℝ × ℝ => Φ (p.1, (p.2 : AC1))) (t, s) :=
  ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1, (p.2 : AC1))) (g := Φ)
    (h.cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩))
    (continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd)).continuousAt

lemma LTube.box (h : LTube r Φ p q η) {t s : ℝ} (ht : t ∈ Ioo p q)
    {U : Set M} (hU : IsOpen U) (hx : Φ (t, (s : AC1)) ∈ U) :
    ∃ δ > 0, δ ≤ η / 2 ∧ δ ≤ 1 / 4 ∧ δ ≤ t - p ∧ δ ≤ q - t ∧
      ∀ t' s' : ℝ, |t' - t| < δ → |s' - s| < δ → Φ (t', (s' : AC1)) ∈ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp ((h.contAt s ht).eventually (hU.mem_nhds hx))
  obtain ⟨δ, hδ, d1, d2, d3, d4, d5⟩ := exists_small hε (half_pos h.pos)
    (by norm_num : (0 : ℝ) < 1 / 4) (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  refine ⟨δ, hδ, d2, d3, d4, d5, fun t' s' h1 h2 => @hb (t', s') ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨h1.trans_le d1, h2.trans_le d1⟩

lemma LTube.isOpen_image (hfol : IsFoliation M r)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (h : LTube r Φ p q η) :
    IsOpen (Φ '' (Ioo p q ×ˢ univ)) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨⟨t, z⟩, ⟨ht, _⟩, rfl⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨B, hxB, -, -⟩ := single_plaque_boxChart hfol hcirc (Φ (t, (s : AC1)))
  obtain ⟨δ, hδ, hδη, -, hpδ, hqδ, hbox⟩ := h.box ht B.e.open_source hxB
  have hsub : ∀ u ∈ Ioo (t - δ) (t + δ), u ∈ Ioo p q := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hs0 : |s - s| < δ := by simpa using hδ
  have hB : ∀ u ∈ Ioo (t - δ) (t + δ), Φ (u, (s : AC1)) ∈ B.e.source := fun u hu =>
    hbox u s (mem_Ioo_abs.mp hu) hs0
  have hu_cont := coord_contOn B 0 ((h.cont_t s).mono hsub) hB
  have hu_inj : InjOn (fun u => (B.e (Φ (u, (s : AC1)))).1 0) (Ioo (t - δ) (t + δ)) :=
    fun u₁ h₁ u₂ h₂ he => (h.leaf u₁ (hsub _ h₁) u₂ (hsub _ h₂)
      (by rw [abs_lt]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]) _ _).mp
      (B.plaque _ (hB _ h₁) _ (hB _ h₂) he)
  have h1 : t - δ / 2 ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have h2 : t + δ / 2 ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have h0 : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨t₁, ht₁, t₂, ht₂, k1, k2⟩ : ∃ t₁ ∈ Ioo (t - δ) (t + δ), ∃ t₂ ∈ Ioo (t - δ) (t + δ),
      (B.e (Φ (t₁, (s : AC1)))).1 0 < (B.e (Φ (t, (s : AC1)))).1 0 ∧
      (B.e (Φ (t, (s : AC1)))).1 0 < (B.e (Φ (t₂, (s : AC1)))).1 0 := by
    rcases strictMonoOn_or_strictAntiOn_Ioo (by linarith) hu_cont hu_inj with hm | hm
    · exact ⟨_, h1, _, h2, hm h1 h0 (by linarith), hm h0 h2 (by linarith)⟩
    · exact ⟨_, h2, _, h1, hm h0 h2 (by linarith), hm h1 h0 (by linarith)⟩
  have hev : ∀ᶠ y in 𝓝 (Φ (t, (s : AC1))), (B.e y).1 0 ∈
      Ioo ((B.e (Φ (t₁, (s : AC1)))).1 0) ((B.e (Φ (t₂, (s : AC1)))).1 0) :=
    (((continuous_e2_coord 0).comp continuous_subtype_val).continuousAt.comp
      (B.e.continuousAt hxB)).eventually (isOpen_Ioo.mem_nhds ⟨k1, k2⟩)
  filter_upwards [hev, B.e.open_source.mem_nhds hxB] with y hy hyB
  rcases preconnected_Ioo_subset (isPreconnected_Ioo.image _ hu_cont)
    ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩ hy with ⟨t', ht', he⟩
  obtain ⟨z', hz'⟩ := fiber_full hcirc (h.cont_s (hsub _ ht')) (h.inj _ (hsub _ ht'))
    (fun z w => (h.leaf _ (hsub _ ht') _ (hsub _ ht') (by simpa using h.pos) z w).mpr rfl)
    (B.plaque _ (hB _ ht') y hyB he)
  exact ⟨(t', z'), ⟨hsub _ ht', mem_univ _⟩, hz'⟩

lemma trans_sign
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B B' : BoxChart M r) (hpos : PosOriented A B.e) (hpos' : PosOriented A B'.e)
    {x : M} (hx : x ∈ B.e.source ∩ B'.e.source) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ᶠ y in 𝓝 x,
      ((B.e x).1 0 < (B.e y).1 0 → 0 < τ * ((B'.e y).1 0 - (B'.e x).1 0)) ∧
      ((B.e y).1 0 < (B.e x).1 0 → 0 < τ * ((B'.e x).1 0 - (B'.e y).1 0)) ∧
      ((B.e y).1 0 = (B.e x).1 0 →
        ((B.e x).1 1 < (B.e y).1 1 → 0 < τ * ((B'.e y).1 1 - (B'.e x).1 1)) ∧
        ((B.e y).1 1 < (B.e x).1 1 → 0 < τ * ((B'.e x).1 1 - (B'.e y).1 1))) := by
  obtain ⟨δ, hδ, hov, -, -, -, -, hsame, -⟩ :=
    trans_local_structure hA_sub hA_cov hcirc B B' hpos hpos' hx
  have e0 : ∀ i : Fin 2, ∀ᶠ y in 𝓝 x, |(B.e y).1 i - (B.e x).1 i| < δ := fun i => by
    have hc : ContinuousAt (fun y => (B.e y).1 i) x :=
      ((continuous_e2_coord i).comp continuous_subtype_val).continuousAt.comp
        (B.e.continuousAt hx.1)
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hδ)] with y hy
    rwa [← Real.dist_eq]
  have hev := (B.e.open_source.eventually_mem hx.1).and ((e0 0).and (e0 1))
  have hJx : (B.e x).1 0 ∈ {t : ℝ | 0 ≤ t ∧ |t - (B.e x).1 0| < δ} :=
    ⟨(B.e x).2, by simpa using hδ⟩
  have hIx : (B.e x).1 1 ∈ Ioo ((B.e x).1 1 - δ) ((B.e x).1 1 + δ) :=
    ⟨by linarith, by linarith⟩
  let H : ℝ → ℝ := fun t => (transMap B.e B'.e (mkE2 t ((B.e x).1 1))) 0
  let G : ℝ → ℝ := fun s => (transMap B.e B'.e (mkE2 ((B.e x).1 0) s)) 1
  have hH : ∀ y, (y ∈ B.e.source ∧ |(B.e y).1 0 - (B.e x).1 0| < δ ∧
      |(B.e y).1 1 - (B.e x).1 1| < δ) → (B'.e y).1 0 = H ((B.e y).1 0) := fun y hy => by
    have h1 := (hov _ ⟨(B.e y).2, hy.2.1⟩ _ (mem_Ioo_abs.mpr hy.2.2) (B.e y).2).2
    rw [transMap_mkE2_src _ _ hy.1] at h1
    exact h1
  have hG : ∀ y ∈ B.e.source, (B.e y).1 0 = (B.e x).1 0 → (B'.e y).1 1 = G ((B.e y).1 1) :=
    fun y hy he => by
      change _ = (transMap B.e B'.e (mkE2 ((B.e x).1 0) ((B.e y).1 1))) 1
      rw [← he, transMap_mkE2_src _ _ hy]
  have hHx := hH x ⟨hx.1, by simpa using hδ, by simpa using hδ⟩
  have hGx := hG x hx.1 rfl
  rcases hsame with ⟨hh, hg⟩ | ⟨hh, hg⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [hev] with y hy
    have hJy : (B.e y).1 0 ∈ {t : ℝ | 0 ≤ t ∧ |t - (B.e x).1 0| < δ} := ⟨(B.e y).2, hy.2.1⟩
    have hIy := mem_Ioo_abs.mpr hy.2.2
    have hHy := hH y hy
    refine ⟨fun h => ?_, fun h => ?_, fun he => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have : H _ < H _ := hh hJx hJy h
      linarith
    · have : H _ < H _ := hh hJy hJx h
      linarith
    · have : G _ < G _ := hg hIx hIy h
      linarith [hG y hy.1 he]
    · have : G _ < G _ := hg hIy hIx h
      linarith [hG y hy.1 he]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [hev] with y hy
    have hJy : (B.e y).1 0 ∈ {t : ℝ | 0 ≤ t ∧ |t - (B.e x).1 0| < δ} := ⟨(B.e y).2, hy.2.1⟩
    have hIy := mem_Ioo_abs.mpr hy.2.2
    have hHy := hH y hy
    refine ⟨fun h => ?_, fun h => ?_, fun he => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have : H _ < H _ := hh hJx hJy h
      linarith
    · have : H _ < H _ := hh hJy hJx h
      linarith
    · have : G _ < G _ := hg hIx hIy h
      linarith [hG y hy.1 he]
    · have : G _ < G _ := hg hIy hIx h
      linarith [hG y hy.1 he]

def SgnBox (B : BoxChart M r) (Φ : ℝ × AC1 → M) (σ₁ σ₂ t s δ : ℝ) : Prop :=
  (∀ t' s' : ℝ, |t' - t| < δ → |s' - s| < δ → Φ (t', (s' : AC1)) ∈ B.e.source) ∧
  (∀ t₁ t₂ s' : ℝ, |t₁ - t| < δ → |t₂ - t| < δ → |s' - s| < δ → t₁ < t₂ →
    0 < σ₁ * ((B.e (Φ (t₂, (s' : AC1)))).1 0 - (B.e (Φ (t₁, (s' : AC1)))).1 0)) ∧
  (∀ t' s₁ s₂ : ℝ, |t' - t| < δ → |s₁ - s| < δ → |s₂ - s| < δ → s₁ < s₂ →
    (B.e (Φ (t', (s₁ : AC1)))).1 0 = (B.e (Φ (t', (s₂ : AC1)))).1 0 ∧
    0 < σ₂ * ((B.e (Φ (t', (s₂ : AC1)))).1 1 - (B.e (Φ (t', (s₁ : AC1)))).1 1))

lemma LTube.exists_sgnBox (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (h : LTube r Φ p q η) (B : BoxChart M r) {t s : ℝ} (ht : t ∈ Ioo p q)
    (hx : Φ (t, (s : AC1)) ∈ B.e.source) :
    ∃ δ > 0, ∃ σ₁ σ₂ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧
      SgnBox B Φ σ₁ σ₂ t s δ := by
  obtain ⟨δ, hδ, hδη, hδ4, hpδ, hqδ, hbox⟩ := h.box ht B.e.open_source hx
  have hsub : ∀ u, |u - t| < δ → u ∈ Ioo p q := fun u hu => by
    have := abs_lt.mp hu
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hc : ∀ t', |t' - t| < δ → ∀ s₁ s₂, |s₁ - s| < δ → |s₂ - s| < δ →
      (B.e (Φ (t', (s₁ : AC1)))).1 0 = (B.e (Φ (t', (s₂ : AC1)))).1 0 := fun t' ht' s₁ s₂ h₁ h₂ =>
    arc_const hcirc B (f := fun w : ℝ => Φ (t', (w : AC1))) (a := s - δ) (b := s + δ)
      ((h.cont_s (hsub t' ht')).comp QuotientAddGroup.continuous_mk).continuousOn
      (fun w hw => hbox t' w ht' (mem_Ioo_abs.mp hw))
      (fun w _ w' _ => (h.leaf t' (hsub t' ht') t' (hsub t' ht') (by simpa using h.pos) _ _).mpr rfl)
      (mem_Ioo_abs.mpr h₁) (mem_Ioo_abs.mpr h₂)
  have h0 : |s - s| < δ := by simpa using hδ
  have h0t : |t - t| < δ := by simpa using hδ
  have hS1 : ∃ σ₁ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) ∧ ∀ t₁ t₂ : ℝ, |t₁ - t| < δ → |t₂ - t| < δ → t₁ < t₂ →
      0 < σ₁ * ((B.e (Φ (t₂, (s : AC1)))).1 0 - (B.e (Φ (t₁, (s : AC1)))).1 0) := by
    rcases strictMonoOn_or_strictAntiOn_Ioo (a := t - δ) (b := t + δ) (by linarith)
      (coord_contOn B 0 ((h.cont_t s).mono fun u hu => hsub u (mem_Ioo_abs.mp hu))
        fun u hu => hbox u s (mem_Ioo_abs.mp hu) h0)
      (fun u₁ h₁ u₂ h₂ he => (h.leaf u₁ (hsub _ (mem_Ioo_abs.mp h₁)) u₂ (hsub _ (mem_Ioo_abs.mp h₂))
        (by rw [abs_lt]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]) _ _).mp
        (B.plaque _ (hbox _ _ (mem_Ioo_abs.mp h₁) h0) _ (hbox _ _ (mem_Ioo_abs.mp h₂) h0) he))
      with hm | hm
    · exact ⟨1, Or.inl rfl, fun t₁ t₂ h₁ h₂ hlt => by
        have := hm (mem_Ioo_abs.mpr h₁) (mem_Ioo_abs.mpr h₂) hlt
        dsimp only at this; linarith⟩
    · exact ⟨-1, Or.inr rfl, fun t₁ t₂ h₁ h₂ hlt => by
        have := hm (mem_Ioo_abs.mpr h₁) (mem_Ioo_abs.mpr h₂) hlt
        dsimp only at this; linarith⟩
  have hds : ∀ t', |t' - t| < δ →
      StrictMonoOn (fun w : ℝ => (B.e (Φ (t', (w : AC1)))).1 1) (Ioo (s - δ) (s + δ)) ∨
      StrictAntiOn (fun w : ℝ => (B.e (Φ (t', (w : AC1)))).1 1) (Ioo (s - δ) (s + δ)) := by
    intro t' ht'
    refine strictMonoOn_or_strictAntiOn_Ioo (by linarith)
      (coord_contOn B 1 ((h.cont_s (hsub t' ht')).comp QuotientAddGroup.continuous_mk).continuousOn
        fun w hw => hbox t' w ht' (mem_Ioo_abs.mp hw)) fun s₁ h₁ s₂ h₂ he => ?_
    have hBeq : B.e (Φ (t', (s₁ : AC1))) = B.e (Φ (t', (s₂ : AC1))) := by
      apply Subtype.ext; ext i; fin_cases i
      · exact hc t' ht' s₁ s₂ (mem_Ioo_abs.mp h₁) (mem_Ioo_abs.mp h₂)
      · exact he
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := s - δ) ⟨h₁.1.le, by linarith [h₁.2]⟩
      ⟨h₂.1.le, by linarith [h₂.2]⟩).mp (h.inj t' (hsub t' ht') _ _ (B.e.injOn
        (hbox t' s₁ ht' (mem_Ioo_abs.mp h₁)) (hbox t' s₂ ht' (mem_Ioo_abs.mp h₂)) hBeq))
  have q1 : s - δ / 2 ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have q2 : s + δ / 2 ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hDc : ContinuousOn (fun t' => (B.e (Φ (t', ((s + δ / 2 : ℝ) : AC1)))).1 1 -
      (B.e (Φ (t', ((s - δ / 2 : ℝ) : AC1)))).1 1) (Ioo (t - δ) (t + δ)) :=
    (coord_contOn B 1 ((h.cont_t _).mono fun u hu => hsub u (mem_Ioo_abs.mp hu))
      fun u hu => hbox u _ (mem_Ioo_abs.mp hu) (mem_Ioo_abs.mp q2)).sub
    (coord_contOn B 1 ((h.cont_t _).mono fun u hu => hsub u (mem_Ioo_abs.mp hu))
      fun u hu => hbox u _ (mem_Ioo_abs.mp hu) (mem_Ioo_abs.mp q1))
  have hconn := isPreconnected_Ioo.image _ hDc
  have hno0 : ∀ t', |t' - t| < δ → (B.e (Φ (t', ((s + δ / 2 : ℝ) : AC1)))).1 1 -
      (B.e (Φ (t', ((s - δ / 2 : ℝ) : AC1)))).1 1 ≠ 0 := fun t' ht' => by
    rcases hds t' ht' with hm | hm
    · have := hm q1 q2 (by linarith); dsimp only at this; intro; linarith
    · have := hm q1 q2 (by linarith); dsimp only at this; intro; linarith
  have hno : ∀ t₁ t₂, |t₁ - t| < δ → |t₂ - t| < δ →
      (B.e (Φ (t₁, ((s + δ / 2 : ℝ) : AC1)))).1 1 - (B.e (Φ (t₁, ((s - δ / 2 : ℝ) : AC1)))).1 1 < 0 →
      0 < (B.e (Φ (t₂, ((s + δ / 2 : ℝ) : AC1)))).1 1 - (B.e (Φ (t₂, ((s - δ / 2 : ℝ) : AC1)))).1 1 →
      False := fun t₁ t₂ h₁ h₂ hn hp => by
    rcases preconnected_Ioo_subset hconn ⟨t₁, mem_Ioo_abs.mpr h₁, rfl⟩ ⟨t₂, mem_Ioo_abs.mpr h₂, rfl⟩
      (⟨hn, hp⟩ : (0 : ℝ) ∈ Ioo _ _) with ⟨t', ht', he⟩
    exact hno0 t' (mem_Ioo_abs.mp ht') he
  have hS2 : ∃ σ₂ : ℝ, (σ₂ = 1 ∨ σ₂ = -1) ∧ ∀ t' s₁ s₂ : ℝ, |t' - t| < δ → |s₁ - s| < δ →
      |s₂ - s| < δ → s₁ < s₂ →
      0 < σ₂ * ((B.e (Φ (t', (s₂ : AC1)))).1 1 - (B.e (Φ (t', (s₁ : AC1)))).1 1) := by
    rcases (hno0 t h0t).lt_or_gt with hneg | hpos
    · refine ⟨-1, Or.inr rfl, fun t' s₁ s₂ ht' h₁ h₂ hlt => ?_⟩
      rcases hds t' ht' with hm | hm
      · have := hm q1 q2 (by linarith)
        dsimp only at this
        exact (hno t t' h0t ht' hneg (by linarith)).elim
      · have := hm (mem_Ioo_abs.mpr h₁) (mem_Ioo_abs.mpr h₂) hlt
        dsimp only at this; linarith
    · refine ⟨1, Or.inl rfl, fun t' s₁ s₂ ht' h₁ h₂ hlt => ?_⟩
      rcases hds t' ht' with hm | hm
      · have := hm (mem_Ioo_abs.mpr h₁) (mem_Ioo_abs.mpr h₂) hlt
        dsimp only at this; linarith
      · have := hm q1 q2 (by linarith)
        dsimp only at this
        exact (hno t' t ht' h0t (by linarith) hpos).elim
  obtain ⟨σ₁, p1, b1⟩ := hS1
  obtain ⟨σ₂, p2, b2⟩ := hS2
  refine ⟨δ, hδ, σ₁, σ₂, p1, p2, hbox, fun t₁ t₂ s' h₁ h₂ hs' hlt => ?_,
    fun t' s₁ s₂ ht' h₁ h₂ hlt => ⟨hc t' ht' s₁ s₂ h₁ h₂, b2 t' s₁ s₂ ht' h₁ h₂ hlt⟩⟩
  rw [hc t₂ h₂ s' s hs' h0, hc t₁ h₁ s' s hs' h0]
  exact b1 t₁ t₂ h₁ h₂ hlt

lemma sgn_unique
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {B B' : BoxChart M r} (hpos : PosOriented A B.e) (hpos' : PosOriented A B'.e)
    {t s δ δ' σ₁ σ₂ σ₁' σ₂' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₁' : σ₁' = 1 ∨ σ₁' = -1) (h₂' : σ₂' = 1 ∨ σ₂' = -1)
    (hb : SgnBox B Φ σ₁ σ₂ t s δ) (hb' : SgnBox B' Φ σ₁' σ₂' t s δ')
    (hcont : ContinuousAt (fun p : ℝ × ℝ => Φ (p.1, (p.2 : AC1))) (t, s)) :
    σ₁ * σ₂ = σ₁' * σ₂' := by
  have z1 : |t - t| < δ := by simpa using hδ
  have z2 : |s - s| < δ := by simpa using hδ
  have z1' : |t - t| < δ' := by simpa using hδ'
  have z2' : |s - s| < δ' := by simpa using hδ'
  obtain ⟨τ, hτ, hev⟩ := trans_sign hA_sub hA_cov hcirc B B' hpos hpos'
    (x := Φ (t, (s : AC1))) ⟨hb.1 t s z1 z2, hb'.1 t s z1' z2'⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually hev)
  obtain ⟨e, he, d1, d2, d3, -, -⟩ := exists_small (half_pos hε) (half_pos hδ) (half_pos hδ')
    one_pos one_pos
  have w : ∀ x : ℝ, |x + e - x| = e := fun x => by rw [add_sub_cancel_left, abs_of_pos he]
  have P := @hball (t + e, s) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨by rw [w]; linarith, by simpa using hε⟩)
  have Q := @hball (t, s + e) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨by simpa using hε, by rw [w]; linarith⟩)
  have a1 := hb.2.1 t (t + e) s z1 (by rw [w]; linarith) z2 (by linarith)
  have a1' := hb'.2.1 t (t + e) s z1' (by rw [w]; linarith) z2' (by linarith)
  have a2 := hb.2.2 t s (s + e) z1 z2 (by rw [w]; linarith) (by linarith)
  have a2' := (hb'.2.2 t s (s + e) z1' z2' (by rw [w]; linarith) (by linarith)).2
  have Q' := Q.2.2 a2.1.symm
  have a2 := a2.2
  dsimp only at P Q'
  have k1 : σ₁' = τ * σ₁ := by
    rcases h₁ with rfl | rfl
    · have := P.1 (by linarith)
      rcases hτ with rfl | rfl <;> rcases h₁' with rfl | rfl <;>
        first | (norm_num; done) | (exfalso; linarith)
    · have := P.2.1 (by linarith)
      rcases hτ with rfl | rfl <;> rcases h₁' with rfl | rfl <;>
        first | (norm_num; done) | (exfalso; linarith)
  have k2 : σ₂' = τ * σ₂ := by
    rcases h₂ with rfl | rfl
    · have := Q'.1 (by linarith)
      rcases hτ with rfl | rfl <;> rcases h₂' with rfl | rfl <;>
        first | (norm_num; done) | (exfalso; linarith)
    · have := Q'.2 (by linarith)
      rcases hτ with rfl | rfl <;> rcases h₂' with rfl | rfl <;>
        first | (norm_num; done) | (exfalso; linarith)
  have k3 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  rw [k1, k2]
  linear_combination (-(σ₁ * σ₂)) * k3

lemma LTube.sign_const
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hA_ori : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source, 0 < transDet a a' x)
    (hfol : IsFoliation M r) (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (h : LTube r Φ p q η) :
    ∃ σ : ℝ, ∀ t ∈ Ioo p q, ∀ s : ℝ, ∀ B : BoxChart M r, PosOriented A B.e →
      ∀ δ > 0, ∀ σ₁ σ₂ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
        SgnBox B Φ σ₁ σ₂ t s δ → σ₁ * σ₂ = σ := by
  let S : ℝ → Set (ℝ × ℝ) := fun τ => {x | x.1 ∈ Ioo p q ∧ ∃ B : BoxChart M r, PosOriented A B.e ∧
    ∃ δ > 0, ∃ σ₁ σ₂ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧ σ₁ * σ₂ = τ ∧
      SgnBox B Φ σ₁ σ₂ x.1 x.2 δ}
  have hopen : ∀ τ, IsOpen (S τ) := by
    intro τ
    rw [Metric.isOpen_iff]
    rintro ⟨t, s⟩ ⟨ht, B, hB, δ, hδ, σ₁, σ₂, h₁, h₂, hτ, hb⟩
    dsimp only at ht hb
    obtain ⟨δ', hδ', d1, d2, d3, -, -⟩ := exists_small (half_pos hδ) (sub_pos.mpr ht.1)
      (sub_pos.mpr ht.2) one_pos one_pos
    refine ⟨δ', hδ', ?_⟩
    rintro ⟨t', s'⟩ hd
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
    have ht' := abs_lt.mp hd.1
    have hs' := abs_lt.mp hd.2
    dsimp only at ht' hs'
    have tr : ∀ u, |u - t'| < δ / 2 → |u - t| < δ := fun u hu => by
      have := abs_lt.mp hu
      rw [abs_lt]; constructor <;> linarith [this.1, this.2, ht'.1, ht'.2]
    have trs : ∀ u, |u - s'| < δ / 2 → |u - s| < δ := fun u hu => by
      have := abs_lt.mp hu
      rw [abs_lt]; constructor <;> linarith [this.1, this.2, hs'.1, hs'.2]
    exact ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩, B, hB, δ / 2, half_pos hδ, σ₁, σ₂, h₁, h₂, hτ,
      fun a b ha hb' => hb.1 a b (tr a ha) (trs b hb'),
      fun a b c ha hb' hc => hb.2.1 a b c (tr a ha) (tr b hb') (trs c hc),
      fun a b c ha hb' hc => hb.2.2 a b c (tr a ha) (trs b hb') (trs c hc)⟩
  have huniq : ∀ τ, ∀ x ∈ S τ, ∀ B : BoxChart M r, PosOriented A B.e →
      ∀ δ > 0, ∀ σ₁ σ₂ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
        SgnBox B Φ σ₁ σ₂ x.1 x.2 δ → σ₁ * σ₂ = τ := by
    rintro τ ⟨t, s⟩ ⟨ht, B', hB', δ', hδ', σ₁', σ₂', h₁', h₂', hτ, hb'⟩ B hB δ hδ σ₁ σ₂ h₁ h₂ hb
    rw [← hτ]
    exact sgn_unique hA_sub hA_cov hcirc hB hB' hδ hδ' h₁ h₂ h₁' h₂' hb hb' (h.contAt s ht)
  have hdisj : Disjoint (S 1) (S (-1)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    obtain ⟨-, B, hB, δ, hδ, σ₁, σ₂, h₁, h₂, hτ, hb⟩ := id h1
    have := huniq (-1) x h2 B hB δ hδ σ₁ σ₂ h₁ h₂ hb
    linarith
  have hcov : Ioo p q ×ˢ (univ : Set ℝ) ⊆ S 1 ∪ S (-1) := by
    rintro ⟨t, s⟩ ⟨ht, -⟩
    obtain ⟨B, hxB, hB, -, -⟩ := exists_posOriented_single_plaque_boxChart hA_sub hA_cov hA_ori
      hfol hcirc (Φ (t, (s : AC1)))
    obtain ⟨δ, hδ, σ₁, σ₂, h₁, h₂, hb⟩ := h.exists_sgnBox hcirc B ht hxB
    have : σ₁ * σ₂ = 1 ∨ σ₁ * σ₂ = -1 := by
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> norm_num
    rcases this with h3 | h3
    · exact Or.inl ⟨ht, B, hB, δ, hδ, σ₁, σ₂, h₁, h₂, h3, hb⟩
    · exact Or.inr ⟨ht, B, hB, δ, hδ, σ₁, σ₂, h₁, h₂, h3, hb⟩
  rcases (isPreconnected_Ioo.prod isPreconnected_univ).subset_or_subset (hopen 1) (hopen (-1))
    hdisj hcov with hs | hs
  · exact ⟨1, fun t ht s => huniq 1 (t, s) (hs ⟨ht, mem_univ _⟩)⟩
  · exact ⟨-1, fun t ht s => huniq (-1) (t, s) (hs ⟨ht, mem_univ _⟩)⟩

lemma monodromy_orient
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hA_ori : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source, 0 < transDet a a' x)
    (hfol : IsFoliation M r) (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {a c : ℝ} (hac : a < c) (g : AC1 ≃ₜ AC1)
    (h : LTube r Φ a (2 * c - a) (c - a))
    (hper : ∀ t ∈ Ioo a c, ∀ z, Φ (t + (c - a), z) = Φ (t, g z)) : IsOrientPreserving g := by
  obtain ⟨σ, hσ⟩ := h.sign_const hA_sub hA_cov hA_ori hfol hcirc
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (g 0)
  have h00 : ((0 : ℝ) : AC1) = 0 := rfl
  obtain ⟨m, hm⟩ : ∃ m, m ∈ Ioo a c := ⟨(a + c) / 2, by constructor <;> linarith⟩
  have hm1 : m ∈ Ioo a (2 * c - a) := ⟨hm.1, by linarith [hm.2]⟩
  have hm2 : m + (c - a) ∈ Ioo a (2 * c - a) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  obtain ⟨B, hxB, hB, -, -⟩ := exists_posOriented_single_plaque_boxChart hA_sub hA_cov hA_ori
    hfol hcirc (Φ (m, (y₀ : AC1)))
  have hxB2 : Φ (m + (c - a), ((0 : ℝ) : AC1)) ∈ B.e.source := by
    rw [hper m hm, h00, ← hy₀]; exact hxB
  obtain ⟨δ₁, hδ₁, σ₁, σ₂, p1, p2, b1⟩ := h.exists_sgnBox hcirc B hm1 hxB
  obtain ⟨δ₂, hδ₂, σ₁', σ₂', p1', p2', b2⟩ := h.exists_sgnBox hcirc B hm2 hxB2
  have e1 := hσ m hm1 y₀ B hB δ₁ hδ₁ σ₁ σ₂ p1 p2 b1
  have e2 := hσ _ hm2 0 B hB δ₂ hδ₂ σ₁' σ₂' p1' p2' b2
  have hs1 : σ₁ = σ₁' := by
    obtain ⟨e, he, d1, d2, d3, -, -⟩ := exists_small (half_pos hδ₁) (half_pos hδ₂)
      (half_pos (sub_pos.mpr hm.2)) one_pos one_pos
    have a1 := b1.2.1 m (m + e) y₀ (by simpa using hδ₁)
      (by rw [add_sub_cancel_left, abs_of_pos he]; linarith) (by simpa using hδ₁) (by linarith)
    have a2 := b2.2.1 (m + (c - a)) (m + e + (c - a)) 0 (by simpa using hδ₂)
      (by rw [show m + e + (c - a) - (m + (c - a)) = e by ring, abs_of_pos he]; linarith)
      (by simpa using hδ₂) (by linarith)
    rw [hper m hm, hper (m + e) ⟨by linarith [hm.1], by linarith⟩, h00, ← hy₀] at a2
    rcases p1 with rfl | rfl <;> rcases p1' with rfl | rfl <;>
      first | rfl | (exfalso; linarith)
  have hs2 : σ₂ = σ₂' := by
    rw [← e2, ← hs1] at e1
    exact mul_left_cancel₀ (by rcases p1 with rfl | rfl <;> norm_num) e1
  subst hs2
  let φ : ℝ → ℝ := fun s => (AddCircle.equivIco (1 : ℝ) (y₀ - 1 / 2) (g (s : AC1))).1
  have hφe : ∀ s : ℝ, (φ s : AC1) = g (s : AC1) := fun s => equivIco_coe _ _
  have hφ0 : φ 0 = y₀ := by
    change (AddCircle.equivIco (1 : ℝ) (y₀ - 1 / 2) (g ((0 : ℝ) : AC1))).1 = y₀
    rw [h00, ← hy₀]
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := y₀ - 1 / 2)
      (x := y₀) ⟨by linarith, by linarith⟩)
  have hgc : Continuous fun s : ℝ => g (s : AC1) :=
    g.continuous.comp QuotientAddGroup.continuous_mk
  have hφc : ∀ s : ℝ, g (s : AC1) ≠ ((y₀ - 1 / 2 : ℝ) : AC1) → ContinuousAt φ s := fun s hs =>
    continuous_subtype_val.continuousAt.comp
      (ContinuousAt.comp (f := fun s : ℝ => g (s : AC1))
        (g := AddCircle.equivIco (1 : ℝ) (y₀ - 1 / 2))
        (AddCircle.continuousAt_equivIco (1 : ℝ) (y₀ - 1 / 2) hs) hgc.continuousAt)
  have hne0 : g ((0 : ℝ) : AC1) ≠ ((y₀ - 1 / 2 : ℝ) : AC1) := by
    rw [h00, ← hy₀]
    exact addCircle_coe_ne_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ev1 : ∀ᶠ s : ℝ in 𝓝 0, g (s : AC1) ≠ ((y₀ - 1 / 2 : ℝ) : AC1) :=
    hgc.continuousAt.eventually (isOpen_ne.mem_nhds hne0)
  have ev2 : ∀ᶠ s : ℝ in 𝓝 0, |φ s - y₀| < δ₁ := by
    have := (hφc 0 hne0).eventually (Metric.ball_mem_nhds _ hδ₁)
    filter_upwards [this] with s hs
    rwa [Real.dist_eq, hφ0] at hs
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (ev1.and ev2)
  obtain ⟨δ, hδ, d1, d2, -, -, -⟩ := exists_small hε hδ₂ one_pos one_pos one_pos
  have hin : ∀ s ∈ Ioo (0 - δ) (0 + δ), dist s 0 < ε := fun s hs => by
    rw [Real.dist_eq]; exact (mem_Ioo_abs.mp hs).trans_le d1
  refine isOrientPreserving_of_local_strictMono g hδ φ
    (fun s hs => (hφc s (hball (hin s hs)).1).continuousWithinAt) (fun s _ => hφe s) ?_
  intro s hs s' hs' hlt
  by_contra hle
  have hle := not_lt.mp hle
  have a2 := (b2.2.2 (m + (c - a)) s s' (by simpa using hδ₂)
    ((mem_Ioo_abs.mp hs).trans_le d2) ((mem_Ioo_abs.mp hs').trans_le d2) hlt).2
  rw [hper m hm, hper m hm, ← hφe s, ← hφe s'] at a2
  rcases hle.eq_or_lt with heq | hlt'
  · rw [heq] at a2; simp at a2
  · have a1 := (b1.2.2 m (φ s') (φ s) (by simpa using hδ₁) (hball (hin s' hs')).2
      (hball (hin s hs)).2 hlt').2
    linarith
end GlobalGluing

section L1

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {r : Setoid M}

def Jn (t₀ δ : ℝ) : Set ℝ := {t | 0 ≤ t ∧ |t - t₀| ≤ δ}

lemma Jn_mono {t₀ δ δ' : ℝ} (h : δ ≤ δ') : Jn t₀ δ ⊆ Jn t₀ δ' := fun _ ht => ⟨ht.1, ht.2.trans h⟩

lemma Jn_mem {t₀ δ : ℝ} (h0 : 0 ≤ t₀) (h : 0 ≤ δ) : t₀ ∈ Jn t₀ δ := ⟨h0, by simpa using h⟩

lemma Jn_closed (t₀ δ : ℝ) : IsClosed (Jn t₀ δ) :=
  (isClosed_le continuous_const continuous_id).inter
    (isClosed_le (continuous_id.sub continuous_const).abs continuous_const)

lemma Jn_ev {t₀ δ : ℝ} (hδ : 0 < δ) {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[Jn t₀ δ] t₀, P t) :
    ∃ η > 0, η ≤ δ ∧ ∀ t ∈ Jn t₀ η, P t := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨η, hη, d1, d2, -, -, -⟩ := exists_small (half_pos hε) hδ one_pos one_pos one_pos
  refine ⟨η, hη, d2, fun t ht => hb ⟨?_, Jn_mono d2 ht⟩⟩
  rw [Metric.mem_ball, Real.dist_eq]
  linarith [ht.2]

lemma Jn_box {t₀ δ : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ t₀) {F : ℝ × ℝ → M} {S : Set ℝ} {s₀ : ℝ}
    (hF : ContinuousOn F (Jn t₀ δ ×ˢ S)) (hs₀ : s₀ ∈ S) {U : Set M} (hU : IsOpen U)
    (hx : F (t₀, s₀) ∈ U) :
    ∃ η > 0, η ≤ δ ∧ ∀ t ∈ Jn t₀ η, ∀ s ∈ S, |s - s₀| < η → F (t, s) ∈ U := by
  have h := (hF (t₀, s₀) ⟨Jn_mem h0 hδ.le, hs₀⟩).eventually (hU.mem_nhds hx)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨η, hη, d1, d2, -, -, -⟩ := exists_small (half_pos hε) hδ one_pos one_pos one_pos
  refine ⟨η, hη, d2, fun t ht s hs hd => hb ⟨?_, Jn_mono d2 ht, hs⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by linarith [ht.2], by linarith⟩

noncomputable def BoxChart.pt (B : BoxChart M r) (t s : ℝ) : M :=
  B.e.symm (mkHalf (max t 0) s (le_max_right t 0))

lemma BoxChart.pt_spec (B : BoxChart M r) {t s : ℝ} (h0 : 0 ≤ t) (ht : t ∈ Ioo B.a B.b)
    (hs : s ∈ Ioo B.c B.d) :
    B.pt t s ∈ B.e.source ∧ (B.e (B.pt t s)).1 0 = t ∧ (B.e (B.pt t s)).1 1 = s := by
  have hm : mkHalf (max t 0) s (le_max_right t 0) ∈ B.e.target := by
    rw [boxChart_mem_target_iff, mkHalf_val_zero, mkHalf_val_one, max_eq_left h0]
    exact ⟨ht, hs⟩
  refine ⟨B.e.map_target hm, ?_, ?_⟩
  · rw [BoxChart.pt, B.e.right_inv hm, mkHalf_val_zero, max_eq_left h0]
  · rw [BoxChart.pt, B.e.right_inv hm, mkHalf_val_one]

lemma BoxChart.pt_self (B : BoxChart M r) {y : M} (hy : y ∈ B.e.source) :
    B.pt ((B.e y).1 0) ((B.e y).1 1) = y := by
  have h : mkHalf (max ((B.e y).1 0) 0) ((B.e y).1 1) (le_max_right _ _) = B.e y := by
    apply Subtype.ext
    change mkE2 (max ((B.e y).1 0) 0) ((B.e y).1 1) = _
    rw [max_eq_left (B.e y).2, mkE2_eta]
  rw [BoxChart.pt, h, B.e.left_inv hy]

lemma BoxChart.tgt (B : BoxChart M r) {y : M} (hy : y ∈ B.e.source) :
    (B.e y).1 0 ∈ Ioo B.a B.b ∧ (B.e y).1 1 ∈ Ioo B.c B.d :=
  (boxChart_mem_target_iff B _).mp (B.e.map_source hy)

lemma BoxChart.pt_cont (B : BoxChart M r) {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    {S : Set X} (hf : ContinuousOn f S) (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, 0 ≤ f x)
    (h1 : ∀ x ∈ S, f x ∈ Ioo B.a B.b) (h2 : ∀ x ∈ S, g x ∈ Ioo B.c B.d) :
    ContinuousOn (fun x => B.pt (f x) (g x)) S := by
  have hc : Continuous fun p : ℝ × ℝ => mkHalf (max p.1 0) p.2 (le_max_right _ _) :=
    Continuous.subtype_mk (continuous_mkE2.comp
      ((continuous_fst.max continuous_const).prodMk continuous_snd)) _
  refine B.e.continuousOn_symm.comp (hc.comp_continuousOn (hf.prodMk hg)) fun x hx => ?_
  change mkHalf (max (f x) 0) (g x) (le_max_right _ _) ∈ B.e.target
  rw [boxChart_mem_target_iff, mkHalf_val_zero, mkHalf_val_one, max_eq_left (h0 x hx)]
  exact ⟨h1 x hx, h2 x hx⟩

lemma BoxChart.ext_pt (B : BoxChart M r) {y z : M} (hy : y ∈ B.e.source) (hz : z ∈ B.e.source)
    (h0 : (B.e y).1 0 = (B.e z).1 0) (h1 : (B.e y).1 1 = (B.e z).1 1) : y = z := by
  rw [← B.pt_self hy, ← B.pt_self hz, h0, h1]

lemma half_mono {g : ℝ → ℝ} {u v σ : ℝ} (huv : u < v) (hg : ContinuousOn g (Icc u v))
    (hi : InjOn g (Icc u v)) (hσ : σ = 1 ∨ σ = -1) (hp : 0 < σ * (g v - g u)) :
    ∀ s ∈ Icc u v, ∀ s' ∈ Icc u v, s < s' → 0 < σ * (g s' - g s) := by
  intro s hs s' hs' hlt
  have hu : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have hv : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  rcases hg.strictMonoOn_of_injOn_Icc' huv.le hi with hm | hm
  · have h1 := hm hu hv huv
    have h2 := hm hs hs' hlt
    rcases hσ with rfl | rfl <;> linarith
  · have h1 := hm hu hv huv
    have h2 := hm hs hs' hlt
    rcases hσ with rfl | rfl <;> linarith

lemma joint (hfol : IsFoliation M r) (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {f : ℝ → ℝ → M} {t₀ δ a κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (h0 : 0 ≤ t₀)
    (hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Jn t₀ δ ×ˢ Icc (a - κ) (a + κ)))
    (hr : ∀ t ∈ Jn t₀ δ, ∀ s ∈ Icc (a - κ) (a + κ), r (f t a) (f t s))
    (hi0 : InjOn (f t₀) (Icc (a - κ) (a + κ)))
    (hil : ∀ t ∈ Jn t₀ δ, InjOn (f t) (Icc (a - κ) a))
    (hir : ∀ t ∈ Jn t₀ δ, InjOn (f t) (Icc a (a + κ))) :
    ∃ η > 0, ∀ t ∈ Jn t₀ η, InjOn (f t) (Ioo (a - η) (a + η)) := by
  obtain ⟨B, hxB, -, -⟩ := single_plaque_boxChart hfol hcirc (f t₀ a)
  obtain ⟨η₁, hη₁, hη₁δ, hbox⟩ := Jn_box hδ h0 hc (s₀ := a) ⟨by linarith, by linarith⟩
    B.e.open_source hxB
  obtain ⟨k, hk, k1, k2, -, -, -⟩ := exists_small (half_pos hη₁) (half_pos hκ) one_pos one_pos one_pos
  have hJ : ∀ t ∈ Jn t₀ k, t ∈ Jn t₀ δ := fun t ht => Jn_mono (by linarith) ht
  have hsub : ∀ s ∈ Ioo (a - 2 * k) (a + 2 * k), s ∈ Icc (a - κ) (a + κ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hB : ∀ t ∈ Jn t₀ k, ∀ s ∈ Ioo (a - 2 * k) (a + 2 * k), f t s ∈ B.e.source := fun t ht s hs =>
    hbox t (Jn_mono (by linarith) ht) s (hsub s hs)
      (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hin : ∀ s ∈ Icc (a - k) (a + k), s ∈ Ioo (a - 2 * k) (a + 2 * k) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfc : ∀ t ∈ Jn t₀ δ, ContinuousOn (f t) (Icc (a - κ) (a + κ)) := fun t ht =>
    hc.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨ht, hs⟩
  have hft : ∀ s ∈ Icc (a - κ) (a + κ), ContinuousOn (fun t => f t s) (Jn t₀ δ) := fun s hs =>
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht, hs⟩
  have hcc : ∀ t ∈ Jn t₀ k, ∀ s ∈ Ioo (a - 2 * k) (a + 2 * k), ∀ s' ∈ Ioo (a - 2 * k) (a + 2 * k),
      (B.e (f t s)).1 0 = (B.e (f t s')).1 0 := fun t ht s hs s' hs' =>
    arc_const hcirc B ((hfc t (hJ t ht)).mono hsub) (hB t ht)
      (fun w hw w' hw' => r.trans (r.symm (hr t (hJ t ht) w (hsub w hw))) (hr t (hJ t ht) w' (hsub w' hw')))
      hs hs'
  let d : ℝ → ℝ → ℝ := fun t s => (B.e (f t s)).1 1
  have hdinj : ∀ t ∈ Jn t₀ k, ∀ I ⊆ Icc (a - k) (a + k), InjOn (f t) I → InjOn (d t) I :=
    fun t ht I hI hfi s hs s' hs' he => hfi hs hs' (B.ext_pt (hB t ht s (hin s (hI hs)))
      (hB t ht s' (hin s' (hI hs'))) (hcc t ht s (hin s (hI hs)) s' (hin s' (hI hs'))) he)
  have hdc : ∀ t ∈ Jn t₀ k, ContinuousOn (d t) (Icc (a - k) (a + k)) := fun t ht =>
    coord_contOn B 1 ((hfc t (hJ t ht)).mono fun s hs => hsub s (hin s hs))
      fun s hs => hB t ht s (hin s hs)
  have hdt : ∀ s ∈ Icc (a - k) (a + k), ContinuousOn (fun t => d t s) (Jn t₀ k) := fun s hs =>
    coord_contOn B 1 ((hft s (hsub s (hin s hs))).mono hJ) fun t ht => hB t ht s (hin s hs)
  have m1 : a - k ∈ Icc (a - k) (a + k) := ⟨by linarith, by linarith⟩
  have m2 : a ∈ Icc (a - k) (a + k) := ⟨by linarith, by linarith⟩
  have m3 : a + k ∈ Icc (a - k) (a + k) := ⟨by linarith, by linarith⟩
  have ht₀ : t₀ ∈ Jn t₀ k := Jn_mem h0 hk.le
  obtain ⟨σ, hσ, hL, hR⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (d t₀ a - d t₀ (a - k)) ∧
      0 < σ * (d t₀ (a + k) - d t₀ a) := by
    rcases (hdc t₀ ht₀).strictMonoOn_of_injOn_Icc' (by linarith) (hdinj t₀ ht₀ _ Subset.rfl
      (hi0.mono fun s hs => hsub s (hin s hs))) with hm | hm
    · exact ⟨1, Or.inl rfl, by linarith [hm m1 m2 (by linarith)], by linarith [hm m2 m3 (by linarith)]⟩
    · exact ⟨-1, Or.inr rfl, by linarith [hm m1 m2 (by linarith)], by linarith [hm m2 m3 (by linarith)]⟩
  have ev1 : ∀ᶠ t in 𝓝[Jn t₀ k] t₀, 0 < σ * (d t a - d t (a - k)) :=
    ((continuousOn_const.mul ((hdt a m2).sub (hdt _ m1))) t₀ ht₀).eventually (lt_mem_nhds hL)
  have ev2 : ∀ᶠ t in 𝓝[Jn t₀ k] t₀, 0 < σ * (d t (a + k) - d t a) :=
    ((continuousOn_const.mul ((hdt _ m3).sub (hdt a m2))) t₀ ht₀).eventually (lt_mem_nhds hR)
  obtain ⟨η, hη, hηk, hev⟩ := Jn_ev hk (ev1.and ev2)
  refine ⟨η, hη, fun t ht => ?_⟩
  have htk := Jn_mono hηk ht
  have sL : Icc (a - k) a ⊆ Icc (a - k) (a + k) := Icc_subset_Icc_right (by linarith)
  have sR : Icc a (a + k) ⊆ Icc (a - k) (a + k) := Icc_subset_Icc_left (by linarith)
  have hmL := half_mono (by linarith) ((hdc t htk).mono sL) (hdinj t htk _ sL
    ((hil t (hJ t htk)).mono (Icc_subset_Icc_left (by linarith)))) hσ (hev t ht).1
  have hmR := half_mono (by linarith) ((hdc t htk).mono sR) (hdinj t htk _ sR
    ((hir t (hJ t htk)).mono (Icc_subset_Icc_right (by linarith)))) hσ (hev t ht).2
  have key : ∀ s ∈ Ioo (a - η) (a + η), ∀ s' ∈ Ioo (a - η) (a + η), s < s' → f t s ≠ f t s' := by
    intro s hs s' hs' hlt he
    have hd : d t s = d t s' := by change (B.e (f t s)).1 1 = (B.e (f t s')).1 1; rw [he]
    have p1 := hs.1
    have p2 := hs'.2
    have q1 : a ∈ Icc (a - k) a := ⟨by linarith, le_rfl⟩
    have q2 : a ∈ Icc a (a + k) := ⟨le_rfl, by linarith⟩
    rcases le_or_gt s' a with h1 | h1
    · have := hmL s ⟨by linarith, by linarith⟩ s' ⟨by linarith, h1⟩ hlt
      rw [hd] at this; simp at this
    · have w2 := hmR a q2 s' ⟨h1.le, by linarith⟩ h1
      rcases lt_or_ge s a with h2 | h2
      · have w1 := hmL s ⟨by linarith, h2.le⟩ a q1 h2
        rw [hd] at w1; linarith
      · have := hmR s ⟨h2, by linarith⟩ s' ⟨h1.le, by linarith⟩ hlt
        rw [hd] at this; simp at this
  intro s hs s' hs' he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key s hs s' hs' h he
  · exact key s' hs' s hs h he.symm

lemma chart_change
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B B' : BoxChart M r) (hpos : PosOriented A B.e) (hpos' : PosOriented A B'.e)
    {x : M} (hx : x ∈ B.e.source ∩ B'.e.source) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∃ V ∈ 𝓝 x,
      (∀ y ∈ V, ∀ z ∈ V, (B.e y).1 0 < (B.e z).1 0 → 0 < τ * ((B'.e z).1 0 - (B'.e y).1 0)) ∧
      (∀ y ∈ V, ∀ z ∈ V, (B.e y).1 0 = (B.e x).1 0 → (B.e z).1 0 = (B.e x).1 0 →
        (B.e y).1 1 < (B.e z).1 1 → 0 < τ * ((B'.e z).1 1 - (B'.e y).1 1)) := by
  obtain ⟨δ, hδ, hov, -, -, -, -, hsame, -⟩ :=
    trans_local_structure hA_sub hA_cov hcirc B B' hpos hpos' hx
  have e0 : ∀ i : Fin 2, ∀ᶠ y in 𝓝 x, |(B.e y).1 i - (B.e x).1 i| < δ := fun i => by
    have hc : ContinuousAt (fun y => (B.e y).1 i) x :=
      ((continuous_e2_coord i).comp continuous_subtype_val).continuousAt.comp
        (B.e.continuousAt hx.1)
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hδ)] with y hy
    rwa [← Real.dist_eq]
  have hev := (B.e.open_source.eventually_mem hx.1).and ((e0 0).and (e0 1))
  let H : ℝ → ℝ := fun t => (transMap B.e B'.e (mkE2 t ((B.e x).1 1))) 0
  let G : ℝ → ℝ := fun s => (transMap B.e B'.e (mkE2 ((B.e x).1 0) s)) 1
  have hH : ∀ y, (y ∈ B.e.source ∧ |(B.e y).1 0 - (B.e x).1 0| < δ ∧
      |(B.e y).1 1 - (B.e x).1 1| < δ) → (B'.e y).1 0 = H ((B.e y).1 0) := fun y hy => by
    have h1 := (hov _ ⟨(B.e y).2, hy.2.1⟩ _ (mem_Ioo_abs.mpr hy.2.2) (B.e y).2).2
    rw [transMap_mkE2_src _ _ hy.1] at h1
    exact h1
  have hG : ∀ y ∈ B.e.source, (B.e y).1 0 = (B.e x).1 0 → (B'.e y).1 1 = G ((B.e y).1 1) :=
    fun y hy he => by
      change _ = (transMap B.e B'.e (mkE2 ((B.e x).1 0) ((B.e y).1 1))) 1
      rw [← he, transMap_mkE2_src _ _ hy]
  rcases hsame with ⟨hh, hg⟩ | ⟨hh, hg⟩
  · refine ⟨1, Or.inl rfl, _, hev, fun y hy z hz h => ?_, fun y hy z hz h1 h2 h => ?_⟩
    · have : H _ < H _ := hh ⟨(B.e y).2, hy.2.1⟩ ⟨(B.e z).2, hz.2.1⟩ h
      linarith [hH y hy, hH z hz]
    · have : G _ < G _ := hg (mem_Ioo_abs.mpr hy.2.2) (mem_Ioo_abs.mpr hz.2.2) h
      linarith [hG y hy.1 h1, hG z hz.1 h2]
  · refine ⟨-1, Or.inr rfl, _, hev, fun y hy z hz h => ?_, fun y hy z hz h1 h2 h => ?_⟩
    · have : H _ < H _ := hh ⟨(B.e y).2, hy.2.1⟩ ⟨(B.e z).2, hz.2.1⟩ h
      linarith [hH y hy, hH z hz]
    · have : G _ < G _ := hg (mem_Ioo_abs.mpr hy.2.2) (mem_Ioo_abs.mpr hz.2.2) h
      linarith [hG y hy.1 h1, hG z hz.1 h2]

def DirG (γ : ℝ → M) (B : BoxChart M r) (s σ : ℝ) : Prop :=
  ∃ δ > 0, ∀ s₁ s₂ : ℝ, |s₁ - s| < δ → |s₂ - s| < δ → s₁ < s₂ →
    0 < σ * ((B.e (γ s₂)).1 1 - (B.e (γ s₁)).1 1)

def DirT (T : ℝ → M) (B : BoxChart M r) (t₀ σ : ℝ) : Prop :=
  ∃ δ > 0, ∀ t₁ ∈ Jn t₀ δ, ∀ t₂ ∈ Jn t₀ δ, t₁ < t₂ →
    0 < σ * ((B.e (T t₂)).1 0 - (B.e (T t₁)).1 0)

lemma DirG.unique {γ : ℝ → M} {B : BoxChart M r} {s σ σ' : ℝ} (h : DirG γ B s σ)
    (h' : DirG γ B s σ') (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) : σ = σ' := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  obtain ⟨e, he, d1, d2, -, -, -⟩ := exists_small (half_pos hδ) (half_pos hδ') one_pos one_pos one_pos
  have w : |s + e - s| = e := by rw [add_sub_cancel_left, abs_of_pos he]
  have a1 := h s (s + e) (by simpa using hδ) (by rw [w]; linarith) (by linarith)
  have a2 := h' s (s + e) (by simpa using hδ') (by rw [w]; linarith) (by linarith)
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | (exfalso; linarith)

structure Per (r : Setoid M) (γ : ℝ → M) : Prop where
  cont : Continuous γ
  rel : ∀ s s', r (γ s) (γ s')
  inj : ∀ a, InjOn γ (Ico a (a + 1))
  per : ∀ s, γ (s + 1) = γ s

lemma Per.dir (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) {γ : ℝ → M}
    (hγ : Per r γ) (B : BoxChart M r) {a b : ℝ} (hab : a < b) (hb : b - a ≤ 1)
    (hB : ∀ s ∈ Ioo a b, γ s ∈ B.e.source) :
    (∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, (B.e (γ s)).1 0 = (B.e (γ s')).1 0) ∧
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b, s₁ < s₂ →
      0 < σ * ((B.e (γ s₂)).1 1 - (B.e (γ s₁)).1 1) := by
  have hc : ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, (B.e (γ s)).1 0 = (B.e (γ s')).1 0 := fun s hs s' hs' =>
    arc_const hcirc B hγ.cont.continuousOn hB (fun w _ w' _ => hγ.rel w w') hs hs'
  refine ⟨hc, ?_⟩
  rcases strictMonoOn_or_strictAntiOn_Ioo hab (coord_contOn B 1 hγ.cont.continuousOn hB)
    (fun s hs s' hs' he => hγ.inj a ⟨hs.1.le, by linarith [hs.2]⟩ ⟨hs'.1.le, by linarith [hs'.2]⟩
      (B.ext_pt (hB s hs) (hB s' hs') (hc s hs s' hs') he)) with hm | hm
  · refine ⟨1, Or.inl rfl, fun s₁ h₁ s₂ h₂ hlt => ?_⟩
    have := hm h₁ h₂ hlt
    dsimp only at this; linarith
  · refine ⟨-1, Or.inr rfl, fun s₁ h₁ s₂ h₂ hlt => ?_⟩
    have := hm h₁ h₂ hlt
    dsimp only at this; linarith

lemma Per.near {γ : ℝ → M} (hγ : Per r γ) {U : Set M} (hU : IsOpen U) {s : ℝ} (hs : γ s ∈ U) :
    ∃ δ > 0, δ ≤ 1 / 4 ∧ ∀ s', |s' - s| < δ → γ s' ∈ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hU.preimage hγ.cont) s hs
  obtain ⟨δ, hδ, d1, d2, -, -, -⟩ := exists_small hε (by norm_num : (0 : ℝ) < 1 / 4) one_pos one_pos one_pos
  exact ⟨δ, hδ, d2, fun s' hs' => hb (by rw [Metric.mem_ball, Real.dist_eq]; linarith)⟩

lemma dir_transfer
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {γ : ℝ → M} (hγ : Per r γ)
    {B B' : BoxChart M r} (hpos : PosOriented A B.e) (hpos' : PosOriented A B'.e)
    {s t₀ δ₀ σ₁ σ₂ σ₂' : ℝ} {T : ℝ → M} (hδ₀ : 0 < δ₀)
    (hTc : ContinuousWithinAt T (Jn t₀ δ₀) t₀) (hT : T t₀ = γ s)
    (hs : γ s ∈ B.e.source ∩ B'.e.source) (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₂' : σ₂' = 1 ∨ σ₂' = -1) (hG : DirG γ B s σ₂) (hTB : DirT T B t₀ σ₁)
    (hG' : DirG γ B' s σ₂') : DirT T B' t₀ (σ₁ * σ₂ * σ₂') := by
  obtain ⟨τ, hτ, V, hV, v1, v2⟩ := chart_change hA_sub hA_cov hcirc B B' hpos hpos' hs
  obtain ⟨κ, hκ, hκ4, hκB⟩ := hγ.near B.e.open_source hs.1
  obtain ⟨hcc, -⟩ := hγ.dir hcirc B (a := s - κ) (b := s + κ) (by linarith) (by linarith)
    (fun w hw => hκB w (mem_Ioo_abs.mp hw))
  obtain ⟨κ', hκ', hb'⟩ := Metric.mem_nhds_iff.mp (hγ.cont.continuousAt.preimage_mem_nhds hV)
  have hVs : ∀ w, |w - s| < κ' → γ w ∈ V := fun w hw => hb' (by rwa [Metric.mem_ball, Real.dist_eq])
  have hGτ : DirG γ B' s (τ * σ₂) := by
    obtain ⟨δ, hδ, hG⟩ := hG
    obtain ⟨e, he, d1, d2, d3, -, -⟩ := exists_small hδ hκ hκ' one_pos one_pos
    refine ⟨e, he, fun s₁ s₂ w₁ w₂ hlt => ?_⟩
    have g1 := hG s₁ s₂ (by linarith) (by linarith) hlt
    have hs0 : s ∈ Ioo (s - κ) (s + κ) := ⟨by linarith, by linarith⟩
    have c1 := hcc s₁ (mem_Ioo_abs.mpr (by linarith)) s hs0
    have c2 := hcc s₂ (mem_Ioo_abs.mpr (by linarith)) s hs0
    rcases h₂ with rfl | rfl
    · linarith [v2 _ (hVs s₁ (by linarith)) _ (hVs s₂ (by linarith)) c1 c2 (by linarith)]
    · linarith [v2 _ (hVs s₂ (by linarith)) _ (hVs s₁ (by linarith)) c2 c1 (by linarith)]
  have hττ : τ * σ₂ = 1 ∨ τ * σ₂ = -1 := by
    rcases hτ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> norm_num
  have he := hG'.unique hGτ h₂' hττ
  have hσσ : σ₂ * σ₂ = 1 := by rcases h₂ with rfl | rfl <;> norm_num
  have he2 : σ₁ * σ₂ * σ₂' = τ * σ₁ := by rw [he]; linear_combination (σ₁ * τ) * hσσ
  rw [he2]
  obtain ⟨η, hη, -, hTV⟩ := Jn_ev hδ₀ (hTc.eventually (by rw [hT]; exact hV))
  obtain ⟨δ, hδ, hTB⟩ := hTB
  obtain ⟨e, he, d1, d2, -, -, -⟩ := exists_small hδ hη one_pos one_pos one_pos
  refine ⟨e, he, fun t₁ w₁ t₂ w₂ hlt => ?_⟩
  have g1 := hTB t₁ (Jn_mono d1 w₁) t₂ (Jn_mono d1 w₂) hlt
  rcases h₁ with rfl | rfl
  · linarith [v1 _ (hTV t₁ (Jn_mono d2 w₁)) _ (hTV t₂ (Jn_mono d2 w₂)) (by linarith)]
  · linarith [v1 _ (hTV t₂ (Jn_mono d2 w₂)) _ (hTV t₁ (Jn_mono d2 w₁)) (by linarith)]
end L1

section L2

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {r : Setoid M}

structure Strip (r : Setoid M) (A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2)))
    (γ : ℝ → M) (t₀ ε : ℝ) (T₀ : ℝ → M) (Ψ : ℝ → ℝ → M) (δ a : ℝ) : Prop where
  pos : 0 < δ
  cont : ContinuousOn (fun p : ℝ × ℝ => Ψ p.1 p.2) (Jn t₀ δ ×ˢ Icc 0 a)
  base : ∀ s ∈ Icc 0 a, Ψ t₀ s = γ s
  leaf : ∀ t ∈ Jn t₀ δ, ∀ s ∈ Icc 0 a, r (T₀ t) (Ψ t s)
  start : ∀ t ∈ Jn t₀ δ, Ψ t 0 = T₀ t
  inj : ∀ s ∈ Icc 0 a, ∃ η > 0, ∀ t ∈ Jn t₀ η, InjOn (Ψ t) (Icc 0 a ∩ Ioo (s - η) (s + η))
  dir : ∀ B : BoxChart M r, PosOriented A B.e → γ a ∈ B.e.source →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → DirG γ B a σ → DirT (fun t => Ψ t a) B t₀ (ε * σ)

lemma Icc_sub_open {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b) (h : Icc a b ⊆ U)
    {k : ℝ} (hk : 0 < k) : ∃ κ > 0, κ ≤ k ∧ Ioo (a - κ) (b + κ) ⊆ U := by
  obtain ⟨ε₁, h₁, b₁⟩ := Metric.isOpen_iff.mp hU a (h ⟨le_rfl, hab⟩)
  obtain ⟨ε₂, h₂, b₂⟩ := Metric.isOpen_iff.mp hU b (h ⟨hab, le_rfl⟩)
  obtain ⟨κ, hκ, d1, d2, d3, -, -⟩ := exists_small h₁ h₂ hk one_pos one_pos
  refine ⟨κ, hκ, d3, fun s hs => ?_⟩
  rcases lt_or_ge s a with h1 | h1
  · exact b₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1])
  · rcases lt_or_ge b s with h2 | h2
    · exact b₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2])
    · exact h ⟨h1, h2⟩

lemma Strip.step
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hfol : IsFoliation M r) (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {γ : ℝ → M} (hγ : Per r γ) {t₀ ε : ℝ} (h0 : 0 ≤ t₀) (hε : ε = 1 ∨ ε = -1)
    {T₀ : ℝ → M} {Ψ : ℝ → ℝ → M} {δ a b : ℝ} (S : Strip r A γ t₀ ε T₀ Ψ δ a)
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b - a < 1) (B : BoxChart M r) (hB : PosOriented A B.e)
    (hBs : ∀ s ∈ Icc a b, γ s ∈ B.e.source) :
    ∃ (Ψ' : ℝ → ℝ → M) (δ' : ℝ), Strip r A γ t₀ ε T₀ Ψ' δ' b ∧
      ∀ t ∈ Jn t₀ δ', (B.e (Ψ' t b)).1 0 ∈ Ioo B.a B.b ∧
        Ψ' t b = B.pt ((B.e (Ψ' t b)).1 0) ((B.e (γ b)).1 1) := by
  obtain ⟨κ, hκ, hκ1, hκB⟩ := Icc_sub_open (B.e.open_source.preimage hγ.cont) hab.le hBs
    (show 0 < (1 - (b - a)) / 2 by linarith)
  obtain ⟨hcc, σ, hσ, hdσ⟩ := hγ.dir hcirc B (a := a - κ) (b := b + κ) (by linarith) (by linarith)
    (fun s hs => hκB hs)
  have hI : ∀ s ∈ Icc a b, s ∈ Ioo (a - κ) (b + κ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have ha0 : a ∈ Icc 0 a := ⟨ha, le_rfl⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have ht₀ : t₀ ∈ Jn t₀ δ := Jn_mem h0 S.pos.le
  have hTa : ContinuousOn (fun t => Ψ t a) (Jn t₀ δ) :=
    S.cont.comp (f := fun t => (t, a)) (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => ⟨ht, ha0⟩
  have hTa0 : Ψ t₀ a = γ a := S.base a ha0
  let e : ℝ := (B.e (γ b)).1 1
  let c : ℝ → ℝ := fun t => (B.e (Ψ t a)).1 0
  let y : ℝ → ℝ := fun t => (B.e (Ψ t a)).1 1
  let d : ℝ → ℝ := fun s => (B.e (γ s)).1 1
  have hy0 : y t₀ = d a := by change (B.e (Ψ t₀ a)).1 1 = _; rw [hTa0]
  have hc0 : c t₀ = (B.e (γ a)).1 0 := by change (B.e (Ψ t₀ a)).1 0 = _; rw [hTa0]
  have hea : 0 < σ * (e - d a) := hdσ a (hI a haI) b (hI b hbI) hab
  obtain ⟨δ₁, hδ₁, hδ₁δ, hsrc⟩ := Jn_ev S.pos ((hTa t₀ ht₀).eventually
    (B.e.open_source.mem_nhds (show Ψ t₀ a ∈ B.e.source by rw [hTa0]; exact hBs a haI)))
  have hyc₁ : ContinuousOn y (Jn t₀ δ₁) := coord_contOn B 1 (hTa.mono (Jn_mono hδ₁δ)) hsrc
  obtain ⟨δ₂, hδ₂, hδ₂₁, hyne⟩ := Jn_ev hδ₁
    (((continuousOn_const.mul (continuousOn_const.sub hyc₁)) t₀ (Jn_mem h0 hδ₁.le)).eventually
      (lt_mem_nhds (show 0 < σ * (e - y t₀) by rw [hy0]; exact hea)))
  have hsrc : ∀ t ∈ Jn t₀ δ₂, Ψ t a ∈ B.e.source := fun t ht => hsrc t (Jn_mono hδ₂₁ ht)
  have hJδ : Jn t₀ δ₂ ⊆ Jn t₀ δ := Jn_mono (hδ₂₁.trans hδ₁δ)
  have hyc : ContinuousOn y (Jn t₀ δ₂) := hyc₁.mono (Jn_mono hδ₂₁)
  have hcc₂ : ContinuousOn c (Jn t₀ δ₂) := coord_contOn B 0 (hTa.mono hJδ) hsrc
  let l : ℝ → ℝ := fun s => (σ * (e - d s)) / (σ * (e - d a))
  have hl : ∀ s, l s * (e - d a) = e - d s := fun s => by
    have h1 : l s * (σ * (e - d a)) = σ * (e - d s) := div_mul_cancel₀ _ hea.ne'
    exact mul_left_cancel₀ hσ0 (by linear_combination h1)
  have hd_le : ∀ s ∈ Icc a b, 0 ≤ σ * (e - d s) ∧ 0 ≤ σ * (d s - d a) := fun s hs => by
    constructor
    · rcases hs.2.eq_or_lt with h | h
      · rw [h]; simp [e, d]
      · exact (hdσ s (hI s hs) b (hI b hbI) h).le
    · rcases hs.1.eq_or_lt with h | h
      · rw [← h]; simp
      · exact (hdσ a (hI a haI) s (hI s hs) h).le
  have hl0 : ∀ s ∈ Icc a b, 0 ≤ l s := fun s hs => div_nonneg (hd_le s hs).1 hea.le
  have hl1 : ∀ s ∈ Icc a b, l s ≤ 1 := fun s hs =>
    (div_le_one hea).mpr (by linarith [(hd_le s hs).2])
  have hla : l a = 1 := div_self hea.ne'
  have hlb : l b = 0 := by simp [l, e, d]
  let Y : ℝ → ℝ → ℝ := fun t s => e + l s * (y t - e)
  have hYmem : ∀ t ∈ Jn t₀ δ₂, ∀ s ∈ Icc a b, Y t s ∈ Ioo B.c B.d := fun t ht s hs => by
    have h1 := (convex_Ioo B.c B.d) (B.tgt (hBs b hbI)).2 (B.tgt (hsrc t ht)).2
      (show 0 ≤ 1 - l s by linarith [hl1 s hs]) (hl0 s hs) (by ring)
    simp only [smul_eq_mul] at h1
    have h2 : Y t s = (1 - l s) * (B.e (γ b)).1 1 + l s * (B.e (Ψ t a)).1 1 := by
      change e + l s * (y t - e) = (1 - l s) * e + l s * y t
      ring
    rw [h2]; exact h1
  let R : ℝ → ℝ → M := fun t s => B.pt (c t) (Y t s)
  have hR : ∀ t ∈ Jn t₀ δ₂, ∀ s ∈ Icc a b, R t s ∈ B.e.source ∧ (B.e (R t s)).1 0 = c t ∧
      (B.e (R t s)).1 1 = Y t s := fun t ht s hs =>
    B.pt_spec (B.e _).2 (B.tgt (hsrc t ht)).1 (hYmem t ht s hs)
  have hRa : ∀ t ∈ Jn t₀ δ₂, R t a = Ψ t a := fun t ht => by
    have h1 : Y t a = y t := by change e + l a * (y t - e) = y t; rw [hla]; ring
    change B.pt (c t) (Y t a) = _
    rw [h1]; exact B.pt_self (hsrc t ht)
  have hR0 : ∀ s ∈ Icc a b, R t₀ s = γ s := fun s hs => by
    have h1 : Y t₀ s = d s := by
      change e + l s * (y t₀ - e) = d s
      rw [hy0]; linear_combination -(hl s)
    change B.pt (c t₀) (Y t₀ s) = _
    rw [h1, hc0, hcc a (hI a haI) s (hI s hs)]; exact B.pt_self (hBs s hs)
  have hdi : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, d s = d s' → s = s' := fun s hs s' hs' he => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hdσ s (hI s hs) s' (hI s' hs') h
      change 0 < σ * (d s' - d s) at this
      rw [he] at this; simp at this
    · have := hdσ s' (hI s' hs') s (hI s hs) h
      change 0 < σ * (d s - d s') at this
      rw [he] at this; simp at this
  have hRi : ∀ t ∈ Jn t₀ δ₂, InjOn (R t) (Icc a b) := fun t ht s hs s' hs' he => by
    have h1 : Y t s = Y t s' := by rw [← (hR t ht s hs).2.2, ← (hR t ht s' hs').2.2, he]
    have h2 : e - y t ≠ 0 := fun h => by
      have := hyne t ht
      change 0 < σ * (e - y t) at this
      rw [h] at this; simp at this
    have h3 : l s = l s' := by
      have h4 : l s * (e - y t) = l s' * (e - y t) := by
        change e + l s * (y t - e) = e + l s' * (y t - e) at h1
        linear_combination -h1
      exact mul_right_cancel₀ h2 h4
    refine hdi s hs s' hs' ?_
    linear_combination (hl s) - (hl s') - (e - d a) * h3
  have hdc : ContinuousOn d (Icc a b) := coord_contOn B 1 hγ.cont.continuousOn hBs
  have hlc : ContinuousOn l (Icc a b) := (continuousOn_const.mul (continuousOn_const.sub hdc)).div_const _
  have hRc : ContinuousOn (fun p : ℝ × ℝ => R p.1 p.2) (Jn t₀ δ₂ ×ˢ Icc a b) := by
    have f1 : ContinuousOn (fun p : ℝ × ℝ => c p.1) (Jn t₀ δ₂ ×ˢ Icc a b) :=
      hcc₂.comp continuous_fst.continuousOn fun p hp => hp.1
    have f2 : ContinuousOn (fun p : ℝ × ℝ => y p.1) (Jn t₀ δ₂ ×ˢ Icc a b) :=
      hyc.comp continuous_fst.continuousOn fun p hp => hp.1
    have f3 : ContinuousOn (fun p : ℝ × ℝ => l p.2) (Jn t₀ δ₂ ×ˢ Icc a b) :=
      hlc.comp continuous_snd.continuousOn fun p hp => hp.2
    exact B.pt_cont f1 (continuousOn_const.add (f3.mul (f2.sub continuousOn_const)))
      (fun p _ => (B.e _).2) (fun p hp => (B.tgt (hsrc p.1 hp.1)).1)
      (fun p hp => hYmem p.1 hp.1 p.2 hp.2)
  let Ψ' : ℝ → ℝ → M := fun t s => if s ≤ a then Ψ t s else R t s
  have e1 : ∀ t, ∀ s ≤ a, Ψ' t s = Ψ t s := fun t s hs => if_pos hs
  have e2 : ∀ t ∈ Jn t₀ δ₂, ∀ s ∈ Icc a b, Ψ' t s = R t s := fun t ht s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, e1 t a le_rfl, hRa t ht]
    · exact if_neg (not_le.mpr h)
  have hc' : ContinuousOn (fun p : ℝ × ℝ => Ψ' p.1 p.2) (Jn t₀ δ₂ ×ˢ Icc 0 b) := by
    have hU : Jn t₀ δ₂ ×ˢ Icc 0 b = Jn t₀ δ₂ ×ˢ Icc 0 a ∪ Jn t₀ δ₂ ×ˢ Icc a b := by
      rw [← Set.prod_union, Icc_union_Icc_eq_Icc ha hab.le]
    rw [hU]
    exact ContinuousOn.union_of_isClosed
      ((S.cont.mono (Set.prod_mono hJδ Subset.rfl)).congr fun p hp => e1 p.1 p.2 hp.2.2)
      (hRc.congr fun p hp => e2 p.1 hp.1 p.2 hp.2)
      ((Jn_closed _ _).prod isClosed_Icc) ((Jn_closed _ _).prod isClosed_Icc)
  have hbase : ∀ s ∈ Icc 0 b, Ψ' t₀ s = γ s := fun s hs => by
    rcases le_total s a with h | h
    · rw [e1 _ s h, S.base s ⟨hs.1, h⟩]
    · rw [e2 t₀ (Jn_mem h0 hδ₂.le) s ⟨h, hs.2⟩, hR0 s ⟨h, hs.2⟩]
  have hleaf : ∀ t ∈ Jn t₀ δ₂, ∀ s ∈ Icc 0 b, r (T₀ t) (Ψ' t s) := fun t ht s hs => by
    rcases le_total s a with h | h
    · rw [e1 _ s h]; exact S.leaf t (hJδ ht) s ⟨hs.1, h⟩
    · rw [e2 t ht s ⟨h, hs.2⟩]
      exact r.trans (S.leaf t (hJδ ht) a ha0) (B.plaque _ (hsrc t ht) _ (hR t ht s ⟨h, hs.2⟩).1
        (hR t ht s ⟨h, hs.2⟩).2.1.symm)
  have hΨb : ∀ t ∈ Jn t₀ δ₂, Ψ' t b = B.pt (c t) e := fun t ht => by
    rw [e2 t ht b hbI]
    change B.pt (c t) (e + l b * (y t - e)) = _
    rw [hlb, zero_mul, add_zero]
  have hcb : ∀ t ∈ Jn t₀ δ₂, (B.e (Ψ' t b)).1 0 = c t := fun t ht => by
    rw [e2 t ht b hbI]; exact (hR t ht b hbI).2.1
  refine ⟨Ψ', δ₂, ⟨hδ₂, hc', hbase, hleaf, fun t ht => by rw [e1 t 0 ha, S.start t (hJδ ht)],
    fun s hs => ?_, ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
  · rcases lt_trichotomy s a with h | h | h
    · obtain ⟨η, hη, hi⟩ := S.inj s ⟨hs.1, h.le⟩
      obtain ⟨k, hk, d1, d2, -, -, -⟩ := exists_small hη (sub_pos.mpr h) one_pos one_pos one_pos
      refine ⟨k, hk, fun t ht s₁ h₁ s₂ h₂ he => ?_⟩
      have w1 : s₁ ≤ a := by linarith [h₁.2.2]
      have w2 : s₂ ≤ a := by linarith [h₂.2.2]
      rw [e1 t s₁ w1, e1 t s₂ w2] at he
      exact hi t (Jn_mono d1 ht) ⟨⟨h₁.1.1, w1⟩, by linarith [h₁.2.1], by linarith [h₁.2.2]⟩
        ⟨⟨h₂.1.1, w2⟩, by linarith [h₂.2.1], by linarith [h₂.2.2]⟩ he
    · rcases ha.eq_or_lt with h2 | h2
      · refine ⟨δ₂, hδ₂, fun t ht s₁ h₁ s₂ h₂ he => ?_⟩
        have w1 : s₁ ∈ Icc a b := by rw [← h2]; exact h₁.1
        have w2 : s₂ ∈ Icc a b := by rw [← h2]; exact h₂.1
        rw [e2 t ht s₁ w1, e2 t ht s₂ w2] at he
        exact hRi t ht w1 w2 he
      · obtain ⟨η, hη, hi⟩ := S.inj a ha0
        obtain ⟨k, hk, d1, d2, d3, d4, d5⟩ := exists_small (half_pos hη) h2 (sub_pos.mpr hab) hδ₂
          (by norm_num : (0 : ℝ) < 1 / 4)
        have hsubI : Icc (a - k) (a + k) ⊆ Icc 0 b := Icc_subset_Icc (by linarith) (by linarith)
        have hJk : Jn t₀ k ⊆ Jn t₀ δ₂ := Jn_mono d4
        obtain ⟨η', hη', hj⟩ := joint hfol hcirc (f := Ψ') hk hk h0
          (hc'.mono (Set.prod_mono hJk hsubI))
          (fun t ht w hw => r.trans (r.symm (hleaf t (hJk ht) a ⟨ha, hab.le⟩))
            (hleaf t (hJk ht) w (hsubI hw)))
          (fun s₁ h₁ s₂ h₂ he => by
            rw [hbase s₁ (hsubI h₁), hbase s₂ (hsubI h₂)] at he
            exact hγ.inj (a - k) ⟨h₁.1, by linarith [h₁.2]⟩ ⟨h₂.1, by linarith [h₂.2]⟩ he)
          (fun t ht s₁ h₁ s₂ h₂ he => by
            rw [e1 t s₁ h₁.2, e1 t s₂ h₂.2] at he
            exact hi t (Jn_mono (by linarith) ht)
              ⟨⟨by linarith [h₁.1], h₁.2⟩, by linarith [h₁.1], by linarith [h₁.2]⟩
              ⟨⟨by linarith [h₂.1], h₂.2⟩, by linarith [h₂.1], by linarith [h₂.2]⟩ he)
          (fun t ht => ((hRi t (hJk ht)).mono (Icc_subset_Icc_right (by linarith))).congr
            fun w hw => (e2 t (hJk ht) w ⟨hw.1, by linarith [hw.2]⟩).symm)
        rw [h]
        exact ⟨η', hη', fun t ht => (hj t ht).mono inter_subset_right⟩
    · obtain ⟨k, hk, d1, d2, -, -, -⟩ := exists_small hδ₂ (sub_pos.mpr h) one_pos one_pos one_pos
      refine ⟨k, hk, fun t ht s₁ h₁ s₂ h₂ he => ?_⟩
      have w1 : s₁ ∈ Icc a b := ⟨by linarith [h₁.2.1], h₁.1.2⟩
      have w2 : s₂ ∈ Icc a b := ⟨by linarith [h₂.2.1], h₂.1.2⟩
      rw [e2 t (Jn_mono d1 ht) s₁ w1, e2 t (Jn_mono d1 ht) s₂ w2] at he
      exact hRi t (Jn_mono d1 ht) w1 w2 he
  · intro B' hB' hbB' σ' hσ' hG'
    have hGa : DirG γ B a σ := ⟨κ, hκ, fun s₁ s₂ h₁ h₂ hlt => by
      have k1 := abs_lt.mp h₁
      have k2 := abs_lt.mp h₂
      exact hdσ s₁ ⟨by linarith, by linarith⟩ s₂ ⟨by linarith, by linarith⟩ hlt⟩
    have hGb : DirG γ B b σ := ⟨κ, hκ, fun s₁ s₂ h₁ h₂ hlt => by
      have k1 := abs_lt.mp h₁
      have k2 := abs_lt.mp h₂
      exact hdσ s₁ ⟨by linarith, by linarith⟩ s₂ ⟨by linarith, by linarith⟩ hlt⟩
    obtain ⟨k, hk, hD⟩ := S.dir B hB (hBs a haI) σ hσ hGa
    obtain ⟨k', hk', d1, d2, -, -, -⟩ := exists_small hk hδ₂ one_pos one_pos one_pos
    have hD' : DirT (fun t => Ψ' t b) B t₀ (ε * σ) := ⟨k', hk', fun t₁ h₁ t₂ h₂ hlt => by
      have := hD t₁ (Jn_mono d1 h₁) t₂ (Jn_mono d1 h₂) hlt
      dsimp only
      rw [hcb t₁ (Jn_mono d2 h₁), hcb t₂ (Jn_mono d2 h₂)]
      exact this⟩
    have hεσ : ε * σ = 1 ∨ ε * σ = -1 := by
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
    have hb0 : b ∈ Icc 0 b := ⟨by linarith, le_rfl⟩
    have := dir_transfer hA_sub hA_cov hcirc hγ hB hB' hδ₂ (T := fun t => Ψ' t b)
      ((hc'.comp (f := fun t => (t, b)) (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, hb0⟩) t₀ (Jn_mem h0 hδ₂.le)) (hbase b hb0) ⟨hBs b hbI, hbB'⟩ hεσ hσ hσ'
      hGb hD' hG'
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rwa [show ε * σ * σ * σ' = ε * σ' by linear_combination (ε * σ') * hσσ] at this
  · rw [hcb t ht]; exact (B.tgt (hsrc t ht)).1
  · rw [hcb t ht]; exact hΨb t ht
end L2

section G2

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {r : Setoid M}

variable {Φ : ℝ × AC1 → M} {p q η : ℝ}

def TorusC (r : Setoid M) : Prop :=
  ∃ ψ : M ≃ₜ (Circle × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1

lemma torus_of_loop
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hA_ori : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source, 0 < transDet a a' x)
    (hfol : IsFoliation M r) (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {a c : ℝ} (hac : a < c)
    (hcont : ContinuousOn Φ (Icc a c ×ˢ univ))
    (hinj : ∀ t ∈ Icc a c, ∀ z₁ z₂, Φ (t, z₁) = Φ (t, z₂) → z₁ = z₂)
    (hleaf : ∀ t₁ ∈ Ico a c, ∀ t₂ ∈ Ico a c, ∀ z₁ z₂, r (Φ (t₁, z₁)) (Φ (t₂, z₂)) ↔ t₁ = t₂)
    (hlc : ∀ z w, r (Φ (c, z)) (Φ (c, w))) (hend : r (Φ (c, 0)) (Φ (a, 0))) : TorusC r := by
  have ha : a ∈ Icc a c := ⟨le_rfl, hac.le⟩
  have hc : c ∈ Icc a c := ⟨hac.le, le_rfl⟩
  have hfc : ∀ t ∈ Icc a c, Continuous fun z => Φ (t, z) := fun t ht =>
    hcont.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨ht, mem_univ _⟩
  obtain ⟨g, hg⟩ := fiber_homeo hcirc (hfc c hc) (hfc a ha) (hinj c hc) (hinj a ha) hlc
    (fun z w => (hleaf a ⟨le_rfl, hac⟩ a ⟨le_rfl, hac⟩ z w).mpr rfl) hend
  let Ψ : ℝ × AC1 → M := fun p => if p.1 ≤ c then Φ p else Φ (p.1 - (c - a), g p.2)
  have e1 : ∀ t ≤ c, ∀ z, Ψ (t, z) = Φ (t, z) := fun t ht z => if_pos ht
  have e2 : ∀ t, c ≤ t → ∀ z, Ψ (t, z) = Φ (t - (c - a), g z) := by
    intro t ht z
    rcases ht.eq_or_lt with rfl | hlt
    · rw [e1 c le_rfl, show c - (c - a) = a by ring, hg]
    · exact if_neg (not_le.mpr hlt)
  have hL : LTube r Ψ a (2 * c - a) (c - a) := by
    refine ⟨sub_pos.mpr hac, ?_, ?_, ?_⟩
    · have hU : Ioo a (2 * c - a) ×ˢ (univ : Set AC1) ⊆
          Icc a c ×ˢ univ ∪ Icc c (2 * c - a) ×ˢ univ := by
        rintro ⟨t, z⟩ ⟨ht, -⟩
        rcases le_total t c with h | h
        · exact Or.inl ⟨⟨ht.1.le, h⟩, mem_univ _⟩
        · exact Or.inr ⟨⟨h, ht.2.le⟩, mem_univ _⟩
      refine (ContinuousOn.union_of_isClosed (hcont.congr fun p hp => e1 p.1 hp.1.2 p.2) ?_
        (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)).mono hU
      exact (hcont.comp (((continuous_fst.sub continuous_const).prodMk
        (g.continuous.comp continuous_snd)).continuousOn)
        (fun p hp => by
          have h1 : c ≤ p.1 := hp.1.1
          have h2 : p.1 ≤ 2 * c - a := hp.1.2
          exact ⟨(⟨by linarith, by linarith⟩ : p.1 - (c - a) ∈ Icc a c), mem_univ _⟩)).congr
        fun p hp => e2 p.1 hp.1.1 p.2
    · intro t ht z₁ z₂ h
      rcases le_total t c with hh | hh
      · rw [e1 t hh, e1 t hh] at h; exact hinj t ⟨ht.1.le, hh⟩ _ _ h
      · rw [e2 t hh, e2 t hh] at h
        exact g.injective (hinj _ ⟨by linarith, by linarith [ht.2]⟩ _ _ h)
    · intro t₁ h₁ t₂ h₂ hd z₁ z₂
      have hd := abs_lt.mp hd
      rcases lt_or_ge t₁ c with k₁ | k₁ <;> rcases lt_or_ge t₂ c with k₂ | k₂
      · rw [e1 _ k₁.le, e1 _ k₂.le]; exact hleaf _ ⟨h₁.1.le, k₁⟩ _ ⟨h₂.1.le, k₂⟩ _ _
      · rw [e1 _ k₁.le, e2 _ k₂, hleaf _ ⟨h₁.1.le, k₁⟩ _ ⟨by linarith, by linarith [h₂.2]⟩]
        constructor <;> intro h <;> linarith [hd.1, hd.2]
      · rw [e2 _ k₁, e1 _ k₂.le, hleaf _ ⟨by linarith, by linarith [h₁.2]⟩ _ ⟨h₂.1.le, k₂⟩]
        constructor <;> intro h <;> linarith [hd.1, hd.2]
      · rw [e2 _ k₁, e2 _ k₂, hleaf _ ⟨by linarith, by linarith [h₁.2]⟩ _
          ⟨by linarith, by linarith [h₂.2]⟩]
        constructor <;> intro h <;> linarith
  have hsurj : Φ '' (Icc a c ×ˢ univ) = univ := by
    have hcl : IsClosed (Φ '' (Icc a c ×ˢ univ)) :=
      ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn hcont).isClosed
    have heq : Φ '' (Icc a c ×ˢ univ) = Ψ '' (Ioo a (2 * c - a) ×ˢ univ) := by
      ext x; constructor
      · rintro ⟨⟨t, z⟩, ⟨ht, -⟩, rfl⟩
        rcases ht.1.eq_or_lt with h | hlt
        · have h : a = t := h
          subst h
          exact ⟨(c, g.symm z), ⟨⟨hac, by linarith⟩, mem_univ _⟩, by
            rw [e1 c le_rfl]
            have := hg (g.symm z)
            rw [g.apply_symm_apply] at this
            exact this.symm⟩
        · exact ⟨(t, z), ⟨⟨hlt, by linarith [ht.2]⟩, mem_univ _⟩, e1 t ht.2 z⟩
      · rintro ⟨⟨t, z⟩, ⟨ht, -⟩, rfl⟩
        have ht1 : a < t := ht.1
        have ht2 : t < 2 * c - a := ht.2
        rcases le_total t c with h | h
        · exact ⟨(t, z), ⟨⟨ht1.le, h⟩, mem_univ _⟩, (e1 t h z).symm⟩
        · exact ⟨(t - (c - a), g z), ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, (e2 t h z).symm⟩
    have hop := hL.isOpen_image hfol hcirc
    exact IsClopen.eq_univ ⟨hcl, by rw [heq]; exact hop⟩ ⟨_, (a, 0), ⟨ha, mem_univ _⟩, rfl⟩
  have hor := monodromy_orient hA_sub hA_cov hA_ori hfol hcirc hac g hL (fun t ht z => by
    rw [e2 (t + (c - a)) (by linarith [ht.1]), e1 t ht.2.le, add_sub_cancel_right])
  obtain ⟨H, hHc, hH0, hH1, hHb⟩ := orientation_preserving_isotopy g hor
  let ρ : I01 → I01 := fun u => ⟨1 - u.1, by linarith [u.2.2], by linarith [u.2.1]⟩
  have hρ : Continuous ρ := (continuous_const.sub continuous_subtype_val).subtype_mk _
  have hca : 0 < c - a := sub_pos.mpr hac
  have hpar : ∀ u : I01, a + (c - a) * u.1 ∈ Icc a c := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  let F : I01 × AC1 → M := fun p => Φ (a + (c - a) * p.1.1, H (ρ p.1, p.2))
  have hFc : Continuous F := hcont.comp_continuous
    ((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
      (hHc.comp ((hρ.comp continuous_fst).prodMk continuous_snd))) fun p => ⟨hpar p.1, mem_univ _⟩
  have F0 : ∀ z, F (I01_0, z) = Φ (c, z) := fun z => by
    have h1 : ρ I01_0 = I01_1 := Subtype.ext (show (1 : ℝ) - 0 = 1 by norm_num)
    change Φ (a + (c - a) * (0 : ℝ), H (ρ I01_0, z)) = _
    rw [h1, hH1, mul_zero, add_zero, hg]
  have F1 : ∀ z, F (I01_1, z) = Φ (c, z) := fun z => by
    have h1 : ρ I01_1 = I01_0 := Subtype.ext (show (1 : ℝ) - 1 = 0 by norm_num)
    change Φ (a + (c - a) * (1 : ℝ), H (ρ I01_1, z)) = _
    rw [h1, hH0, mul_one, add_sub_cancel]
  have hico : ∀ θ : AC1, (AddCircle.equivIco (1 : ℝ) 0 θ).1 ∈ Ico (0 : ℝ) 1 := fun θ => by
    have := (AddCircle.equivIco (1 : ℝ) 0 θ).2
    exact ⟨this.1, by linarith [this.2]⟩
  let ι : AC1 → I01 := fun θ => ⟨(AddCircle.equivIco (1 : ℝ) 0 θ).1, (hico θ).1, (hico θ).2.le⟩
  have hιc : ∀ θ, (((ι θ).1 : ℝ) : AC1) = θ := fun θ => equivIco_coe 0 θ
  have hι : ∀ u : I01, u.1 < 1 → ι (u.1 : AC1) = u := fun u hu =>
    Subtype.ext (show (AddCircle.equivIco (1 : ℝ) 0 (u.1 : AC1)).1 = u.1 by
      rw [AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := u.1) ⟨u.2.1, by linarith⟩])
  let π : I01 × AC1 → AC1 × AC1 := fun p => ((p.1.1 : AC1), p.2)
  have hπc : Continuous π := (QuotientAddGroup.continuous_mk.comp
    (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hπq : IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc
    fun q => ⟨(ι q.1, q.2), Prod.ext (hιc q.1) rfl⟩
  let G : AC1 × AC1 → M := fun q => F (ι q.1, q.2)
  have hGπ : ∀ p, G (π p) = F p := by
    rintro ⟨u, z⟩
    change F (ι (u.1 : AC1), z) = F (u, z)
    rcases u.2.2.lt_or_eq with hu | hu
    · rw [hι u hu]
    · have h1 : u = I01_1 := Subtype.ext hu
      have h2 : ι ((I01_1.1 : ℝ) : AC1) = I01_0 := by
        have h3 : ((I01_1.1 : ℝ) : AC1) = ((I01_0.1 : ℝ) : AC1) := coe_one_zero
        rw [h3]; exact hι I01_0 zero_lt_one
      rw [h1, h2, F0, F1]
  have hGc : Continuous G := by
    rw [hπq.continuous_iff]
    exact hFc.congr fun p => (hGπ p).symm
  have hparI : ∀ θ : AC1, a + (c - a) * (ι θ).1 ∈ Ico a c := fun θ =>
    ⟨(hpar _).1, by nlinarith [(hico θ).2, show (ι θ).1 = (AddCircle.equivIco (1 : ℝ) 0 θ).1 from rfl]⟩
  have hGr : ∀ p q, r (G p) (G q) ↔ p.1 = q.1 := fun p q => by
    refine (hleaf _ (hparI p.1) _ (hparI q.1) _ _).trans ⟨fun h => ?_, fun h => by rw [h]⟩
    have h1 : (ι p.1).1 = (ι q.1).1 := mul_left_cancel₀ hca.ne' (add_left_cancel h)
    rw [← hιc p.1, ← hιc q.1, h1]
  have hGb : Function.Bijective G := by
    constructor
    · rintro ⟨θ, z⟩ ⟨θ', z'⟩ h
      have h1 : θ = θ' := (hGr (θ, z) (θ', z')).mp (by rw [h])
      subst h1
      exact Prod.ext rfl ((hHb _).1 (hinj _ (hpar _) _ _ h))
    · intro x
      obtain ⟨t, ht, w, rfl⟩ : ∃ t ∈ Ico a c, ∃ w, Φ (t, w) = x := by
        have hx : x ∈ Φ '' (Icc a c ×ˢ univ) := by rw [hsurj]; exact mem_univ x
        obtain ⟨⟨t, w⟩, ⟨ht, -⟩, rfl⟩ := hx
        rcases ht.2.lt_or_eq with h | h
        · exact ⟨t, ⟨ht.1, h⟩, w, rfl⟩
        · have h : t = c := h
          exact ⟨a, ⟨le_rfl, hac⟩, g w, by rw [h]; exact hg w⟩
      have hu : (t - a) / (c - a) ∈ Ico (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.1]) hca.le, (div_lt_one hca).mpr (by linarith [ht.2])⟩
      let u : I01 := ⟨(t - a) / (c - a), hu.1, hu.2.le⟩
      obtain ⟨z, hz⟩ := (hHb (ρ u)).2 w
      refine ⟨π (u, z), ?_⟩
      rw [hGπ]
      change Φ (a + (c - a) * ((t - a) / (c - a)), H (ρ u, z)) = _
      dsimp only at hz
      rw [hz, mul_div_cancel₀ _ hca.ne', add_sub_cancel]
  let e : AC1 × AC1 ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hGb) hGc
  refine ⟨e.symm.trans (unitCircleHomeo.prodCongr unitCircleHomeo), fun x y => ?_⟩
  obtain ⟨p, rfl⟩ := e.surjective x
  obtain ⟨q, rfl⟩ := e.surjective y
  have hψ : ∀ p, (e.symm.trans (unitCircleHomeo.prodCongr unitCircleHomeo)) (e p) =
      (unitCircleHomeo p.1, unitCircleHomeo p.2) := fun p => by
    rw [Homeomorph.trans_apply, e.symm_apply_apply]; rfl
  rw [hψ, hψ]
  exact (hGr p q).trans unitCircleHomeo.injective.eq_iff.symm

lemma glue_exists (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {Φ₁ Φ₂ : ℝ × AC1 → M} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (c₁ : ContinuousOn Φ₁ (Icc a b ×ˢ univ)) (c₂ : ContinuousOn Φ₂ (Icc b c ×ˢ univ))
    (i₁ : ∀ t ∈ Icc a b, ∀ z₁ z₂, Φ₁ (t, z₁) = Φ₁ (t, z₂) → z₁ = z₂)
    (i₂ : ∀ t ∈ Icc b c, ∀ z₁ z₂, Φ₂ (t, z₁) = Φ₂ (t, z₂) → z₁ = z₂)
    (l₁ : ∀ z w, r (Φ₁ (b, z)) (Φ₁ (b, w))) (l₂ : ∀ z w, r (Φ₂ (b, z)) (Φ₂ (b, w)))
    (hj : r (Φ₁ (b, 0)) (Φ₂ (b, 0))) :
    ∃ Φ : ℝ × AC1 → M, ContinuousOn Φ (Icc a c ×ˢ univ) ∧
      (∀ t ∈ Icc a c, ∀ z₁ z₂, Φ (t, z₁) = Φ (t, z₂) → z₁ = z₂) ∧
      (∀ t ∈ Icc a b, ∀ z, Φ (t, z) = Φ₁ (t, z)) ∧
      ∃ g : AC1 ≃ₜ AC1, ∀ t ∈ Icc b c, ∀ z, Φ (t, z) = Φ₂ (t, g z) := by
  have hb1 : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hb2 : b ∈ Icc b c := ⟨le_rfl, hbc⟩
  obtain ⟨g, hg⟩ := fiber_homeo hcirc (f₁ := fun z => Φ₁ (b, z)) (f₂ := fun z => Φ₂ (b, z))
    (c₁.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨hb1, mem_univ _⟩)
    (c₂.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨hb2, mem_univ _⟩)
    (i₁ b hb1) (i₂ b hb2) l₁ l₂ hj
  let Φ : ℝ × AC1 → M := fun p => if p.1 ≤ b then Φ₁ p else Φ₂ (p.1, g p.2)
  have e1 : ∀ t ∈ Icc a b, ∀ z, Φ (t, z) = Φ₁ (t, z) := fun t ht z => if_pos ht.2
  have e2 : ∀ t ∈ Icc b c, ∀ z, Φ (t, z) = Φ₂ (t, g z) := fun t ht z => by
    rcases ht.1.eq_or_lt with h | hlt
    · rw [← h]
      exact (if_pos le_rfl).trans (hg z).symm
    · exact if_neg (not_le.mpr hlt)
  refine ⟨Φ, ?_, ?_, e1, g, e2⟩
  · have hU : Icc a c ×ˢ (univ : Set AC1) = Icc a b ×ˢ univ ∪ Icc b c ×ˢ univ := by
      rw [← Set.union_prod, Icc_union_Icc_eq_Icc hab hbc]
    rw [hU]
    refine ContinuousOn.union_of_isClosed (c₁.congr fun p hp => e1 p.1 hp.1 p.2) ?_
      (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
    exact (c₂.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)).congr fun p hp => e2 p.1 hp.1 p.2
  · intro t ht z₁ z₂ h
    rcases le_total t b with htb | htb
    · rw [e1 t ⟨ht.1, htb⟩, e1 t ⟨ht.1, htb⟩] at h; exact i₁ t ⟨ht.1, htb⟩ _ _ h
    · rw [e2 t ⟨htb, ht.2⟩, e2 t ⟨htb, ht.2⟩] at h
      exact g.injective (i₂ t ⟨htb, ht.2⟩ _ _ h)

structure Tube (r : Setoid M) (Φ : ℝ × AC1 → M) (a b : ℝ) : Prop where
  lt : a < b
  cont : ContinuousOn Φ (Icc a b ×ˢ univ)
  inj : ∀ t ∈ Icc a b, ∀ z₁ z₂, Φ (t, z₁) = Φ (t, z₂) → z₁ = z₂
  leaf : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ∀ z₁ z₂, r (Φ (t₁, z₁)) (Φ (t₂, z₂)) ↔ t₁ = t₂

variable {Φ' : ℝ × AC1 → M} {a b a' b' c c' : ℝ}

lemma Tube.toLTube (h : Tube r Φ a b) : LTube r Φ a b 1 :=
  ⟨one_pos, h.cont.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl),
    fun t ht => h.inj t (Ioo_subset_Icc_self ht),
    fun t₁ h₁ t₂ h₂ _ => h.leaf t₁ (Ioo_subset_Icc_self h₁) t₂ (Ioo_subset_Icc_self h₂)⟩

lemma Tube.sat (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (h : Tube r Φ a b)
    {x y : M} (hx : x ∈ Φ '' (Icc a b ×ˢ univ)) (hxy : r x y) : y ∈ Φ '' (Icc a b ×ˢ univ) := by
  rcases hx with ⟨⟨t, z⟩, ⟨ht, -⟩, rfl⟩
  obtain ⟨z', hz'⟩ := fiber_full hcirc (f := fun z => Φ (t, z))
    (h.cont.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨ht, mem_univ _⟩)
    (h.inj t ht) (fun z w => (h.leaf t ht t ht z w).mpr rfl) hxy
  exact ⟨(t, z'), ⟨ht, mem_univ _⟩, hz'⟩

lemma Tube.reparam (h : Tube r Φ a b) {θ : ℝ → ℝ} (hθ : Continuous θ) (hi : Function.Injective θ)
    (hab : a' < b') (hm : ∀ t ∈ Icc a' b', θ t ∈ Icc a b) :
    Tube r (fun p => Φ (θ p.1, p.2)) a' b' :=
  ⟨hab, h.cont.comp ((hθ.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun p hp => ⟨hm _ hp.1, mem_univ _⟩), fun t ht => h.inj _ (hm t ht),
    fun t₁ h₁ t₂ h₂ z₁ z₂ => (h.leaf _ (hm _ h₁) _ (hm _ h₂) z₁ z₂).trans hi.eq_iff⟩

lemma Tube.neg (h : Tube r Φ a b) : Tube r (fun p => Φ (-p.1, p.2)) (-b) (-a) :=
  h.reparam (θ := fun t => -t) continuous_neg neg_injective (neg_lt_neg h.lt)
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma ran_neg (Φ : ℝ × AC1 → M) (a b : ℝ) :
    (fun p : ℝ × AC1 => Φ (-p.1, p.2)) '' (Icc (-b) (-a) ×ˢ univ) = Φ '' (Icc a b ×ˢ univ) := by
  ext x; constructor
  · rintro ⟨⟨t, z⟩, ⟨ht, -⟩, rfl⟩
    have h1 : -b ≤ t := ht.1
    have h2 : t ≤ -a := ht.2
    exact ⟨(-t, z), ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩
  · rintro ⟨⟨t, z⟩, ⟨ht, -⟩, rfl⟩
    have h1 : a ≤ t := ht.1
    have h2 : t ≤ b := ht.2
    exact ⟨(-t, z), ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, by simp⟩

lemma glued_leaf {Φ : ℝ × AC1 → M} {I J : Set ℝ}
    (l1 : ∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ z₁ z₂, r (Φ (t₁, z₁)) (Φ (t₂, z₂)) ↔ t₁ = t₂)
    (l2 : ∀ t₁ ∈ J, ∀ t₂ ∈ J, ∀ z₁ z₂, r (Φ (t₁, z₁)) (Φ (t₂, z₂)) ↔ t₁ = t₂)
    (l3 : ∀ t₁ ∈ I, ∀ t₂ ∈ J, ∀ z₁ z₂, r (Φ (t₁, z₁)) (Φ (t₂, z₂)) → t₁ = t₂) :
    ∀ t₁ ∈ I ∪ J, ∀ t₂ ∈ I ∪ J, ∀ z₁ z₂, r (Φ (t₁, z₁)) (Φ (t₂, z₂)) ↔ t₁ = t₂ := by
  rintro t₁ (h₁ | h₁) t₂ (h₂ | h₂) z₁ z₂
  · exact l1 t₁ h₁ t₂ h₂ z₁ z₂
  · exact ⟨l3 t₁ h₁ t₂ h₂ z₁ z₂, fun h => by subst h; exact (l1 t₁ h₁ t₁ h₁ z₁ z₂).mpr rfl⟩
  · exact ⟨fun h => (l3 t₂ h₂ t₁ h₁ z₂ z₁ (r.symm h)).symm,
      fun h => by subst h; exact (l1 t₁ h₂ t₁ h₂ z₁ z₂).mpr rfl⟩
  · exact l2 t₁ h₁ t₂ h₂ z₁ z₂

lemma Tube.isClosed_ran (h : Tube r Φ a b) : IsClosed (Φ '' (Icc a b ×ˢ univ)) :=
  ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn h.cont).isClosed

lemma Tube.contOn0 (h : Tube r Φ a b) : ContinuousOn (fun t => Φ (t, 0)) (Icc a b) :=
  h.cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ht => ⟨ht, mem_univ _⟩

lemma end_of_frontier (hfol : IsFoliation M r)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (K : Tube r Φ a b) (K' : Tube r Φ' a' b') {τ : ℝ} (hτ : τ ∈ Icc a' b')
    (hin : Φ' (τ, 0) ∈ Φ '' (Icc a b ×ˢ univ))
    (hout : ∀ δ > 0, ∃ t ∈ Icc a' b', |t - τ| < δ ∧ Φ' (t, 0) ∉ Φ '' (Icc a b ×ˢ univ)) :
    r (Φ (a, 0)) (Φ' (τ, 0)) ∨ r (Φ (b, 0)) (Φ' (τ, 0)) := by
  obtain ⟨⟨u, z⟩, ⟨hu, -⟩, he⟩ := hin
  have hu1 : a ≤ u := hu.1
  have hu2 : u ≤ b := hu.2
  rcases hu1.eq_or_lt with h1 | h1
  · left; rw [← he, ← h1]; exact (K.leaf a ⟨le_rfl, K.lt.le⟩ a ⟨le_rfl, K.lt.le⟩ _ _).mpr rfl
  rcases hu2.eq_or_lt with h2 | h2
  · right; rw [← he, h2]; exact (K.leaf b ⟨K.lt.le, le_rfl⟩ b ⟨K.lt.le, le_rfl⟩ _ _).mpr rfl
  exfalso
  have hop := K.toLTube.isOpen_image hfol hcirc
  have hmem : Φ' (τ, 0) ∈ Φ '' (Ioo a b ×ˢ univ) := ⟨(u, z), ⟨⟨h1, h2⟩, mem_univ _⟩, he⟩
  have hev := (K'.contOn0 τ hτ).eventually (hop.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨t, ht, htd, hno⟩ := hout ε hε
  have : Φ' (t, 0) ∈ Φ '' (Ioo a b ×ˢ univ) := hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht⟩
  exact hno (image_mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl) this)

lemma step_aux
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hA_ori : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source, 0 < transDet a a' x)
    (hfol : IsFoliation M r) (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (K : Tube r Φ a b) (K' : Tube r Φ' a' b') {α : ℝ} (hα : α ∈ Icc a' b') (hc' : c' ∈ Icc a' b')
    (hαc : α < c') (hj : r (Φ (b, 0)) (Φ' (α, 0)))
    (hfree : ∀ t ∈ Ioc α c', Φ' (t, 0) ∉ Φ '' (Icc a b ×ˢ univ)) :
    TorusC r ∨ (Φ' (b', 0) ∉ Φ '' (Icc a b ×ˢ univ) ∧ ∃ (Φ'' : ℝ × AC1 → M) (a'' b'' : ℝ),
      Tube r Φ'' a'' b'' ∧ Φ '' (Icc a b ×ˢ univ) ⊆ Φ'' '' (Icc a'' b'' ×ˢ univ) ∧
      Φ' (b', 0) ∈ Φ'' '' (Icc a'' b'' ×ˢ univ)) := by
  have hab := K.lt
  have hbK : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have haK : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have main : ∀ d ∈ Icc a' b', α < d → (∀ t ∈ Ioo α d, Φ' (t, 0) ∉ Φ '' (Icc a b ×ˢ univ)) →
      ∃ Φ'' : ℝ × AC1 → M, ContinuousOn Φ'' (Icc a (b + (d - α)) ×ˢ univ) ∧
      (∀ t ∈ Icc a (b + (d - α)), ∀ z₁ z₂, Φ'' (t, z₁) = Φ'' (t, z₂) → z₁ = z₂) ∧
      (∀ t ∈ Icc a b, ∀ z, Φ'' (t, z) = Φ (t, z)) ∧
      (∃ g : AC1 ≃ₜ AC1, ∀ t ∈ Icc b (b + (d - α)), ∀ z, Φ'' (t, z) = Φ' (t + (α - b), g z)) ∧
      (∀ t₁ ∈ Ico a (b + (d - α)), ∀ t₂ ∈ Ico a (b + (d - α)), ∀ z₁ z₂,
        r (Φ'' (t₁, z₁)) (Φ'' (t₂, z₂)) ↔ t₁ = t₂) ∧
      (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Ioc b (b + (d - α)), ∀ z₁ z₂, r (Φ'' (t₁, z₁)) (Φ'' (t₂, z₂)) →
        Φ' (t₂ + (α - b), 0) ∈ Φ '' (Icc a b ×ˢ univ)) := by
    intro d hd hαd hfr
    have hbc : b < b + (d - α) := by linarith
    have hm : ∀ t ∈ Icc b (b + (d - α)), t + (α - b) ∈ Icc a' b' := fun t ht =>
      ⟨by linarith [ht.1, hα.1], by linarith [ht.2, hd.2]⟩
    have K₂ : Tube r (fun p => Φ' (p.1 + (α - b), p.2)) b (b + (d - α)) :=
      K'.reparam (θ := fun t => t + (α - b)) (continuous_id.add continuous_const)
        (add_left_injective _) hbc hm
    have hbI : b ∈ Icc b (b + (d - α)) := ⟨le_rfl, hbc.le⟩
    obtain ⟨Φ'', hc'', hi'', e1, g, e2⟩ := glue_exists hcirc hab.le hbc.le K.cont K₂.cont K.inj K₂.inj
      (fun z w => (K.leaf b hbK b hbK z w).mpr rfl) (fun z w => (K₂.leaf b hbI b hbI z w).mpr rfl)
      (by show r (Φ (b, 0)) (Φ' (b + (α - b), 0)); rw [add_sub_cancel]; exact hj)
    have hcross : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Ioc b (b + (d - α)), ∀ z₁ z₂,
        r (Φ'' (t₁, z₁)) (Φ'' (t₂, z₂)) → Φ' (t₂ + (α - b), 0) ∈ Φ '' (Icc a b ×ˢ univ) := by
      intro t₁ h₁ t₂ h₂ z₁ z₂ h
      rw [e1 t₁ h₁, e2 t₂ ⟨h₂.1.le, h₂.2⟩] at h
      refine K.sat hcirc ⟨(t₁, z₁), ⟨h₁, mem_univ _⟩, rfl⟩ (r.trans h ?_)
      exact (K'.leaf _ (hm t₂ ⟨h₂.1.le, h₂.2⟩) _ (hm t₂ ⟨h₂.1.le, h₂.2⟩) _ _).mpr rfl
    refine ⟨Φ'', hc'', hi'', e1, ⟨g, e2⟩, ?_, hcross⟩
    have hU : Ico a (b + (d - α)) = Icc a b ∪ Ico b (b + (d - α)) :=
      (Icc_union_Ico_eq_Ico hab.le hbc).symm
    rw [hU]
    refine glued_leaf (fun t₁ h₁ t₂ h₂ z₁ z₂ => ?_) (fun t₁ h₁ t₂ h₂ z₁ z₂ => ?_)
      (fun t₁ h₁ t₂ h₂ z₁ z₂ h => ?_)
    · rw [e1 t₁ h₁, e1 t₂ h₂]; exact K.leaf t₁ h₁ t₂ h₂ z₁ z₂
    · rw [e2 t₁ (Ico_subset_Icc_self h₁), e2 t₂ (Ico_subset_Icc_self h₂)]
      exact K₂.leaf t₁ (Ico_subset_Icc_self h₁) t₂ (Ico_subset_Icc_self h₂) _ _
    · rcases h₂.1.eq_or_lt with h3 | h3
      · rw [← h3, e1 t₁ h₁, e1 b hbK] at h
        rw [← h3]; exact (K.leaf t₁ h₁ b hbK z₁ z₂).mp h
      · exact absurd (hcross t₁ h₁ t₂ ⟨h3, h₂.2.le⟩ z₁ z₂ h)
          (hfr _ ⟨by linarith, by linarith [h₂.2]⟩)
  have hScl : IsClosed (Icc a' b' ∩ (fun t => Φ' (t, 0)) ⁻¹' (Φ '' (Icc a b ×ˢ univ))) :=
    K'.contOn0.preimage_isClosed_of_isClosed isClosed_Icc K.isClosed_ran
  have hTcomp : IsCompact ((Icc a' b' ∩ (fun t => Φ' (t, 0)) ⁻¹' (Φ '' (Icc a b ×ˢ univ))) ∩ Ici c') :=
    (isCompact_Icc.of_isClosed_subset hScl inter_subset_left).inter_right isClosed_Ici
  have hne' : Φ' (c', 0) ∉ Φ '' (Icc a b ×ˢ univ) := hfree c' ⟨hαc, le_rfl⟩
  by_cases hT : ((Icc a' b' ∩ (fun t => Φ' (t, 0)) ⁻¹' (Φ '' (Icc a b ×ˢ univ))) ∩ Ici c').Nonempty
  · left
    obtain ⟨d, ⟨⟨hd, hdR⟩, hcd⟩, hmin⟩ := hTcomp.exists_isLeast hT
    have hcd' : c' < d := lt_of_le_of_ne hcd fun h => hne' (by rw [h]; exact hdR)
    have hαd : α < d := hαc.trans hcd'
    have hfr : ∀ t ∈ Ioo α d, Φ' (t, 0) ∉ Φ '' (Icc a b ×ˢ univ) := fun t ht hR => by
      rcases le_total t c' with h | h
      · exact hfree t ⟨ht.1, h⟩ hR
      · exact absurd (hmin ⟨⟨⟨hα.1.trans ht.1.le, ht.2.le.trans hd.2⟩, hR⟩, h⟩) (not_le.mpr ht.2)
    have hend : r (Φ (a, 0)) (Φ' (d, 0)) := by
      rcases end_of_frontier hfol hcirc K K' hd hdR (fun δ hδ => by
        obtain ⟨e, he, d1, d2, -, -, -⟩ := exists_small (half_pos hδ) (half_pos (sub_pos.mpr hαd))
          one_pos one_pos one_pos
        refine ⟨d - e, ⟨by linarith [hα.1], by linarith [hd.2]⟩, ?_, hfr _ ⟨by linarith, by linarith⟩⟩
        rw [show d - e - d = -e by ring, abs_neg, abs_of_pos he]; linarith) with h | h
      · exact h
      · exact absurd ((K'.leaf α hα d hd 0 0).mp (r.trans (r.symm hj) h)) hαd.ne
    obtain ⟨Φ'', hc'', hi'', e1, ⟨g, e2⟩, hl, -⟩ := main d hd hαd hfr
    have hcI : b + (d - α) ∈ Icc b (b + (d - α)) := ⟨by linarith, le_rfl⟩
    refine torus_of_loop hA_sub hA_cov hA_ori hfol hcirc (by linarith) hc'' hi'' hl (fun z w => ?_) ?_
    · rw [e2 _ hcI, e2 _ hcI, show b + (d - α) + (α - b) = d by ring]
      exact (K'.leaf d hd d hd _ _).mpr rfl
    · rw [e2 _ hcI, e1 a haK, show b + (d - α) + (α - b) = d by ring]
      exact r.trans ((K'.leaf d hd d hd _ 0).mpr rfl) (r.symm hend)
  · right
    have hb'I : b' ∈ Icc a' b' := ⟨K'.lt.le, le_rfl⟩
    have hαb : α < b' := hαc.trans_le hc'.2
    have hfr : ∀ t ∈ Ioc α b', Φ' (t, 0) ∉ Φ '' (Icc a b ×ˢ univ) := fun t ht hR => by
      rcases le_total t c' with h | h
      · exact hfree t ⟨ht.1, h⟩ hR
      · exact hT ⟨t, ⟨⟨hα.1.trans ht.1.le, ht.2⟩, hR⟩, h⟩
    refine ⟨hfr b' ⟨hαb, le_rfl⟩, ?_⟩
    obtain ⟨Φ'', hc'', hi'', e1, ⟨g, e2⟩, hl, hcross⟩ := main b' hb'I hαb
      (fun t ht => hfr t (Ioo_subset_Ioc_self ht))
    have hcI : b + (b' - α) ∈ Icc b (b + (b' - α)) := ⟨by linarith, le_rfl⟩
    have hac : a < b + (b' - α) := by linarith
    refine ⟨Φ'', a, b + (b' - α), ⟨hac, hc'', hi'', ?_⟩, ?_, ?_⟩
    · rw [← Ico_union_right hac.le]
      refine glued_leaf hl (fun t₁ h₁ t₂ h₂ z₁ z₂ => ?_) (fun t₁ h₁ t₂ h₂ z₁ z₂ h => ?_)
      · rw [mem_singleton_iff] at h₁ h₂
        rw [h₁, h₂, e2 _ hcI, e2 _ hcI, show b + (b' - α) + (α - b) = b' by ring]
        exact iff_of_true ((K'.leaf b' hb'I b' hb'I _ _).mpr rfl) rfl
      · exfalso
        rw [mem_singleton_iff] at h₂
        subst h₂
        rcases le_total t₁ b with h3 | h3
        · have := hcross t₁ ⟨h₁.1, h3⟩ _ ⟨by linarith, le_rfl⟩ z₁ z₂ h
          rw [show b + (b' - α) + (α - b) = b' by ring] at this
          exact hfr b' ⟨hαb, le_rfl⟩ this
        · rw [e2 t₁ ⟨h3, h₁.2.le⟩, e2 _ hcI, show b + (b' - α) + (α - b) = b' by ring] at h
          have := (K'.leaf _ ⟨by linarith [hα.1], by linarith [h₁.2]⟩ b' hb'I _ _).mp h
          linarith [h₁.2]
    · rintro x ⟨⟨t, z⟩, ⟨ht, -⟩, rfl⟩
      exact ⟨(t, z), ⟨⟨ht.1, ht.2.trans (by linarith)⟩, mem_univ _⟩, e1 t ht z⟩
    · refine ⟨(b + (b' - α), g.symm 0), ⟨⟨hac.le, le_rfl⟩, mem_univ _⟩, ?_⟩
      rw [e2 _ hcI, g.apply_symm_apply, show b + (b' - α) + (α - b) = b' by ring]

lemma step
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hA_ori : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source, 0 < transDet a a' x)
    (hfol : IsFoliation M r) (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (K : Tube r Φ a b) (K' : Tube r Φ' a' b') (hc : c ∈ Icc a' b') (hc' : c' ∈ Icc a' b')
    (hcc : c < c') (h1 : Φ' (c, 0) ∈ Φ '' (Icc a b ×ˢ univ))
    (h2 : Φ' (c', 0) ∉ Φ '' (Icc a b ×ˢ univ)) :
    TorusC r ∨ (Φ' (b', 0) ∉ Φ '' (Icc a b ×ˢ univ) ∧ ∃ (Φ'' : ℝ × AC1 → M) (a'' b'' : ℝ),
      Tube r Φ'' a'' b'' ∧ Φ '' (Icc a b ×ˢ univ) ⊆ Φ'' '' (Icc a'' b'' ×ˢ univ) ∧
      Φ' (b', 0) ∈ Φ'' '' (Icc a'' b'' ×ˢ univ)) := by
  have hScl : IsClosed (Icc a' b' ∩ (fun t => Φ' (t, 0)) ⁻¹' (Φ '' (Icc a b ×ˢ univ))) :=
    K'.contOn0.preimage_isClosed_of_isClosed isClosed_Icc K.isClosed_ran
  have hTcomp : IsCompact ((Icc a' b' ∩ (fun t => Φ' (t, 0)) ⁻¹' (Φ '' (Icc a b ×ˢ univ))) ∩ Iic c') :=
    (isCompact_Icc.of_isClosed_subset hScl inter_subset_left).inter_right isClosed_Iic
  obtain ⟨α, ⟨⟨hα, hαR⟩, hαc⟩, hmax⟩ := hTcomp.exists_isGreatest ⟨c, ⟨hc, h1⟩, hcc.le⟩
  have hαc' : α < c' := lt_of_le_of_ne hαc fun h => h2 (by rw [← h]; exact hαR)
  have hfree : ∀ t ∈ Ioc α c', Φ' (t, 0) ∉ Φ '' (Icc a b ×ˢ univ) := fun t ht hR =>
    absurd (hmax ⟨⟨⟨hα.1.trans ht.1.le, ht.2.trans hc'.2⟩, hR⟩, ht.2⟩) (not_le.mpr ht.1)
  rcases end_of_frontier hfol hcirc K K' hα hαR (fun δ hδ => by
    obtain ⟨e, he, d1, d2, -, -, -⟩ := exists_small (half_pos hδ) (half_pos (sub_pos.mpr hαc'))
      one_pos one_pos one_pos
    refine ⟨α + e, ⟨by linarith [hα.1], by linarith [hc'.2]⟩, ?_, hfree _ ⟨by linarith, by linarith⟩⟩
    rw [add_sub_cancel_left, abs_of_pos he]; linarith) with h | h
  · have hs := step_aux hA_sub hA_cov hA_ori hfol hcirc K.neg K' hα hc' hαc'
      (by simpa using h) (by rw [ran_neg]; exact hfree)
    rwa [ran_neg] at hs
  · exact step_aux hA_sub hA_cov hA_ori hfol hcirc K K' hα hc' hαc' h hfree

lemma annulus_of_tube (K : Tube r Φ a b) (hall : Φ '' (Icc a b ×ˢ univ) = univ) :
    ∃ ψ : M ≃ₜ (I01 × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1 := by
  have hba : 0 < b - a := sub_pos.mpr K.lt
  have hpar : ∀ u : I01, a + (b - a) * u.1 ∈ Icc a b := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  let F : I01 × AC1 → M := fun p => Φ (a + (b - a) * p.1.1, p.2)
  have hFc : Continuous F := K.cont.comp_continuous
    ((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
      continuous_snd) fun p => ⟨hpar p.1, mem_univ _⟩
  have hFr : ∀ p q, r (F p) (F q) ↔ p.1 = q.1 := fun p q => by
    refine (K.leaf _ (hpar p.1) _ (hpar q.1) _ _).trans ⟨fun h => ?_, fun h => by rw [h]⟩
    exact Subtype.ext (mul_left_cancel₀ hba.ne' (add_left_cancel h))
  have hFb : Function.Bijective F := by
    constructor
    · rintro ⟨u, z⟩ ⟨u', z'⟩ h
      have h1 : u = u' := (hFr (u, z) (u', z')).mp (by rw [h])
      subst h1
      exact Prod.ext rfl (K.inj _ (hpar _) _ _ h)
    · intro x
      have hx : x ∈ Φ '' (Icc a b ×ˢ univ) := by rw [hall]; exact mem_univ x
      obtain ⟨⟨t, w⟩, ⟨ht, -⟩, rfl⟩ := hx
      have h1 : a ≤ t := ht.1
      have h2 : t ≤ b := ht.2
      refine ⟨(⟨(t - a) / (b - a), div_nonneg (by linarith) hba.le,
        (div_le_one hba).mpr (by linarith)⟩, w), ?_⟩
      change Φ (a + (b - a) * ((t - a) / (b - a)), w) = _
      rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]
  let e : I01 × AC1 ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb) hFc
  refine ⟨e.symm.trans ((Homeomorph.refl I01).prodCongr unitCircleHomeo), fun x y => ?_⟩
  obtain ⟨p, rfl⟩ := e.surjective x
  obtain ⟨q, rfl⟩ := e.surjective y
  have hψ : ∀ p, (e.symm.trans ((Homeomorph.refl I01).prodCongr unitCircleHomeo)) (e p) =
      (p.1, unitCircleHomeo p.2) := fun p => by
    rw [Homeomorph.trans_apply, e.symm_apply_apply]; rfl
  rw [hψ, hψ]
  exact hFr p q

lemma main_of_local
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hA_ori : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source, 0 < transDet a a' x)
    (hfol : IsFoliation M r) (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (hloc : ∀ x₀ : M, ∃ (Φ : ℝ × AC1 → M) (a b : ℝ), Tube r Φ a b ∧
      Φ '' (Icc a b ×ˢ univ) ∈ 𝓝 x₀) :
    (∃ ψ : M ≃ₜ (I01 × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) ∨ TorusC r := by
  classical
  choose P a b hT hN using hloc
  obtain ⟨T, -, hTc⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => interior (P x '' (Icc (a x) (b x) ×ˢ univ))) (fun x _ => interior_mem_nhds.mpr (hN x))
  let E : Finset M := T.image (fun x => P x (a x, 0)) ∪ T.image (fun x => P x (b x, 0))
  have hind : ∀ n : ℕ, ∀ (Ψ : ℝ × AC1 → M) (p q : ℝ), Tube r Ψ p q →
      (E.filter (fun e => e ∉ Ψ '' (Icc p q ×ˢ univ))).card = n →
      (∃ ψ : M ≃ₜ (I01 × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) ∨ TorusC r := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Ψ p q K hn
      by_cases hall : Ψ '' (Icc p q ×ˢ univ) = univ
      · exact Or.inl (annulus_of_tube K hall)
      have key : ∀ (Φ' : ℝ × AC1 → M) (a' b' c c' : ℝ), Tube r Φ' a' b' → Φ' (b', 0) ∈ E →
          c ∈ Icc a' b' → c' ∈ Icc a' b' → c < c' → Φ' (c, 0) ∈ Ψ '' (Icc p q ×ˢ univ) →
          Φ' (c', 0) ∉ Ψ '' (Icc p q ×ˢ univ) →
          (∃ ψ : M ≃ₜ (I01 × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) ∨ TorusC r := by
        intro Φ' a' b' c c' K' hE hc hc' hcc h1 h2
        rcases step hA_sub hA_cov hA_ori hfol hcirc K K' hc hc' hcc h1 h2 with
          h | ⟨hb, Φ'', a'', b'', K'', hsub, hin⟩
        · exact Or.inr h
        · refine ih _ ?_ Φ'' a'' b'' K'' rfl
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => ?_, fun hs => ?_⟩)
          · rw [Finset.mem_filter] at he ⊢
            exact ⟨he.1, fun h => he.2 (hsub h)⟩
          · have h3 : Φ' (b', 0) ∈ E.filter (fun e => e ∉ Ψ '' (Icc p q ×ˢ univ)) :=
              Finset.mem_filter.mpr ⟨hE, hb⟩
            rw [← hs, Finset.mem_filter] at h3
            exact h3.2 hin
      obtain ⟨x, hxR, hxN⟩ : ∃ x ∈ Ψ '' (Icc p q ×ˢ univ), Ψ '' (Icc p q ×ˢ univ) ∉ 𝓝 x := by
        by_contra hno
        push_neg at hno
        exact hall (IsClopen.eq_univ ⟨K.isClosed_ran, isOpen_iff_mem_nhds.mpr hno⟩
          ⟨_, (p, 0), ⟨⟨le_rfl, K.lt.le⟩, mem_univ _⟩, rfl⟩)
      have hx := hTc (mem_univ x)
      simp only [mem_iUnion] at hx
      obtain ⟨i, hiT, hxi⟩ := hx
      obtain ⟨y, hyi, hyR⟩ : ∃ y ∈ P i '' (Icc (a i) (b i) ×ˢ univ), y ∉ Ψ '' (Icc p q ×ˢ univ) := by
        by_contra hno
        push_neg at hno
        exact hxN (mem_of_superset (mem_interior_iff_mem_nhds.mp hxi) hno)
      obtain ⟨⟨c, z⟩, ⟨hc, -⟩, rfl⟩ := interior_subset hxi
      obtain ⟨⟨c', z'⟩, ⟨hc', -⟩, rfl⟩ := hyi
      have hc : c ∈ Icc (a i) (b i) := hc
      have hc' : c' ∈ Icc (a i) (b i) := hc'
      have h1 : P i (c, 0) ∈ Ψ '' (Icc p q ×ˢ univ) :=
        K.sat hcirc hxR (((hT i).leaf c hc c hc _ _).mpr rfl)
      have h2 : P i (c', 0) ∉ Ψ '' (Icc p q ×ˢ univ) := fun h =>
        hyR (K.sat hcirc h (((hT i).leaf c' hc' c' hc' _ _).mpr rfl))
      rcases lt_trichotomy c c' with hlt | heq | hgt
      · exact key (P i) (a i) (b i) c c' (hT i) (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun x => P x (b x, 0)) hiT)) hc hc' hlt h1 h2
      · subst heq; exact absurd h1 h2
      · refine key (fun p => P i (-p.1, p.2)) (-b i) (-a i) (-c) (-c') (hT i).neg ?_
          ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩ ⟨neg_le_neg hc'.2, neg_le_neg hc'.1⟩
          (neg_lt_neg hgt) (by simpa using h1) (by simpa using h2)
        simp only [neg_neg]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem (fun x => P x (a x, 0)) hiT)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  exact hind _ (P x₀) (a x₀) (b x₀) (hT x₀) rfl
end G2

section L3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {r : Setoid M}

lemma coe_ball_mem (s₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ((↑) : ℝ → AC1) '' Ioo (s₀ - η) (s₀ + η) ∈ 𝓝 (s₀ : AC1) :=
  (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).mem_nhds ⟨s₀, ⟨by linarith, by linarith⟩, rfl⟩

lemma tube_of_local (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {Φ : ℝ × AC1 → M} {t₀ δ : ℝ} (h0 : 0 ≤ t₀) (hδ : 0 < δ)
    (hc : ContinuousOn Φ (Jn t₀ δ ×ˢ univ))
    (hrel : ∀ t ∈ Jn t₀ δ, ∀ z, r (Φ (t, 0)) (Φ (t, z)))
    (hi0 : ∀ z w, Φ (t₀, z) = Φ (t₀, w) → z = w)
    (hli : ∀ z : AC1, ∃ s₀ : ℝ, (s₀ : AC1) = z ∧ ∃ η > 0, ∀ t ∈ Jn t₀ η,
      InjOn (fun s : ℝ => Φ (t, (s : AC1))) (Ioo (s₀ - η) (s₀ + η)))
    (B : BoxChart M r) (hB0 : ∀ t ∈ Jn t₀ δ, Φ (t, 0) ∈ B.e.source ∧ (B.e (Φ (t, 0))).1 0 = t) :
    ∃ a b, Tube r Φ a b ∧ Φ '' (Icc a b ×ˢ univ) ∈ 𝓝 (Φ (t₀, 0)) := by
  have ht₀ : t₀ ∈ Jn t₀ δ := Jn_mem h0 hδ.le
  have sep : ∀ z : AC1, ∀ U : Set M, IsOpen U → Φ (t₀, z) ∈ U →
      ∀ᶠ p in 𝓝 (t₀, z), p.1 ∈ Jn t₀ δ → Φ p ∈ U := fun z U hU hz => by
    have := eventually_nhdsWithin_iff.mp
      ((hc (t₀, z) ⟨ht₀, mem_univ _⟩).eventually (hU.mem_nhds hz))
    filter_upwards [this] with p hp h1
    exact hp ⟨h1, mem_univ _⟩
  have P1 : ∀ᶠ t in 𝓝 t₀, ∀ q ∈ (univ : Set (AC1 × AC1)), t ∈ Jn t₀ δ →
      Φ (t, q.1) = Φ (t, q.2) → q.1 = q.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    obtain ⟨z, w⟩ := q
    by_cases hzw : z = w
    · subst hzw
      obtain ⟨s₀, rfl, η, hη, hi⟩ := hli z
      have hN := prod_mem_nhds (Metric.ball_mem_nhds t₀ hη)
        (prod_mem_nhds (coe_ball_mem s₀ hη) (coe_ball_mem s₀ hη))
      filter_upwards [hN] with p hp hJ he
      obtain ⟨t, z', w'⟩ := p
      obtain ⟨ht, ⟨s, hs, rfl⟩, ⟨s', hs', rfl⟩⟩ := hp
      have ht : |t - t₀| < η := by rwa [Metric.mem_ball, Real.dist_eq] at ht
      exact congrArg _ (hi t ⟨hJ.1, ht.le⟩ hs hs' he)
    · obtain ⟨U, V, hU, hV, hzU, hwV, hd⟩ := t2_separation (fun h => hzw (hi0 z w h))
      have c1 : Continuous fun p : ℝ × (AC1 × AC1) => (p.1, p.2.1) :=
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have c2 : Continuous fun p : ℝ × (AC1 × AC1) => (p.1, p.2.2) :=
        continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      filter_upwards [(c1.tendsto (t₀, (z, w))).eventually (sep z U hU hzU),
        (c2.tendsto (t₀, (z, w))).eventually (sep w V hV hwV)] with p h1 h2 hJ he
      exact absurd he (hd.ne_of_mem (h1 hJ) (h2 hJ))
  have P2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀), ∀ z ∈ (univ : Set AC1), p.1 ∈ Jn t₀ δ → p.2 ∈ Jn t₀ δ →
      Φ (p.2, 0) = Φ (p.1, z) → p.1 = p.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    by_cases hz : z = 0
    · subst hz
      have hF : ContinuousOn (fun p : ℝ × ℝ => Φ (p.1, (p.2 : AC1))) (Jn t₀ δ ×ˢ univ) :=
        hc.comp (continuous_fst.prodMk
          (QuotientAddGroup.continuous_mk.comp continuous_snd)).continuousOn
          fun p hp => ⟨hp.1, mem_univ _⟩
      obtain ⟨η, hη, hηδ, hb⟩ := Jn_box hδ h0 hF (s₀ := 0) (mem_univ _) B.e.open_source (hB0 t₀ ht₀).1
      have hN : (Metric.ball t₀ η ×ˢ (univ : Set ℝ)) ×ˢ (((↑) : ℝ → AC1) '' Ioo (0 - η) (0 + η)) ∈
          𝓝 ((t₀, t₀), ((0 : ℝ) : AC1)) :=
        prod_mem_nhds (prod_mem_nhds (Metric.ball_mem_nhds t₀ hη) univ_mem) (coe_ball_mem 0 hη)
      filter_upwards [hN] with p hp h1 h2 he
      obtain ⟨⟨t, t'⟩, z'⟩ := p
      obtain ⟨⟨ht, -⟩, ⟨s, hs, rfl⟩⟩ := hp
      have ht : |t - t₀| < η := by rwa [Metric.mem_ball, Real.dist_eq] at ht
      have htη : t ∈ Jn t₀ η := ⟨h1.1, ht.le⟩
      have := arc_const hcirc B (f := fun w : ℝ => Φ (t, (w : AC1))) (a := 0 - η) (b := 0 + η)
        (hc.comp (continuous_const.prodMk QuotientAddGroup.continuous_mk).continuousOn
          fun w _ => ⟨h1, mem_univ _⟩)
        (fun w hw => hb t htη w (mem_univ _) (mem_Ioo_abs.mp hw))
        (fun w _ w' _ => r.trans (r.symm (hrel t h1 _)) (hrel t h1 _))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Ioo (0 - η) (0 + η)) hs
      have h3 : (B.e (Φ (t, 0))).1 0 = (B.e (Φ (t, (s : AC1)))).1 0 := this
      dsimp only at he h2 ⊢
      rw [← he, (hB0 t h1).2, (hB0 t' h2).2] at h3
      exact h3
    · obtain ⟨U, V, hU, hV, hzU, hwV, hd⟩ := t2_separation (fun h => hz (hi0 0 z h).symm)
      have c1 : Continuous fun p : (ℝ × ℝ) × AC1 => (p.1.2, (0 : AC1)) :=
        (continuous_snd.comp continuous_fst).prodMk continuous_const
      have c2 : Continuous fun p : (ℝ × ℝ) × AC1 => (p.1.1, p.2) :=
        (continuous_fst.comp continuous_fst).prodMk continuous_snd
      filter_upwards [(c1.tendsto ((t₀, t₀), z)).eventually (sep 0 U hU hzU),
        (c2.tendsto ((t₀, t₀), z)).eventually (sep z V hV hwV)] with p h1 h2 hJ hJ' he
      exact absurd he (hd.ne_of_mem (h1 hJ') (h2 hJ))
  obtain ⟨ε₁, hε₁, b₁⟩ := Metric.eventually_nhds_iff.mp P1
  obtain ⟨ε₂, hε₂, b₂⟩ := Metric.eventually_nhds_iff.mp P2
  obtain ⟨k, hk, d1, d2, d3, -, -⟩ := exists_small hδ (half_pos hε₁) (half_pos hε₂) one_pos one_pos
  have hI : ∀ t ∈ Icc (max 0 (t₀ - k)) (t₀ + k), t ∈ Jn t₀ k := fun t ht =>
    ⟨(le_max_left _ _).trans ht.1, abs_le.mpr
      ⟨by linarith [(le_max_right 0 (t₀ - k)).trans ht.1], by linarith [ht.2]⟩⟩
  have hJ : ∀ t ∈ Icc (max 0 (t₀ - k)) (t₀ + k), t ∈ Jn t₀ δ := fun t ht => Jn_mono d1 (hI t ht)
  have hinj : ∀ t ∈ Icc (max 0 (t₀ - k)) (t₀ + k), ∀ z w, Φ (t, z) = Φ (t, w) → z = w :=
    fun t ht z w he => @b₁ t (by rw [Real.dist_eq]; linarith [(hI t ht).2]) (z, w) (mem_univ _)
      (hJ t ht) he
  have hrr : ∀ t ∈ Jn t₀ δ, ∀ z w, r (Φ (t, z)) (Φ (t, w)) := fun t ht z w =>
    r.trans (r.symm (hrel t ht z)) (hrel t ht w)
  have hfull : ∀ t ∈ Icc (max 0 (t₀ - k)) (t₀ + k), ∀ y, r (Φ (t, 0)) y → ∃ z, Φ (t, z) = y :=
    fun t ht y hy => fiber_full hcirc (f := fun z => Φ (t, z))
      (hc.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨hJ t ht, mem_univ _⟩)
      (hinj t ht) (hrr t (hJ t ht)) hy
  refine ⟨max 0 (t₀ - k), t₀ + k, ⟨max_lt (by linarith) (by linarith),
    hc.mono (Set.prod_mono hJ Subset.rfl), hinj, fun t₁ h₁ t₂ h₂ z₁ z₂ => ⟨fun h => ?_, fun h => ?_⟩⟩, ?_⟩
  · obtain ⟨z', hz'⟩ := hfull t₁ h₁ (Φ (t₂, 0)) (r.trans (hrel t₁ (hJ _ h₁) z₁)
      (r.trans h (r.symm (hrel t₂ (hJ _ h₂) z₂))))
    refine @b₂ (t₁, t₂) ?_ z' (mem_univ _) (hJ _ h₁) (hJ _ h₂) hz'.symm
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨by linarith [(hI _ h₁).2], by linarith [(hI _ h₂).2]⟩
  · subst h; exact hrr t₁ (hJ _ h₁) _ _
  · have hx := (hB0 t₀ ht₀).1
    have hcB : ContinuousAt (fun y => (B.e y).1 0) (Φ (t₀, 0)) :=
      ((continuous_e2_coord 0).comp continuous_subtype_val).continuousAt.comp (B.e.continuousAt hx)
    have ev := hcB.eventually (Metric.ball_mem_nhds _ hk)
    filter_upwards [ev, B.e.open_source.mem_nhds hx] with y hy hyB
    rw [Real.dist_eq, (hB0 t₀ ht₀).2, abs_lt] at hy
    have ht : (B.e y).1 0 ∈ Icc (max 0 (t₀ - k)) (t₀ + k) :=
      ⟨max_le (B.e y).2 (by linarith [hy.1]), by linarith [hy.2]⟩
    obtain ⟨z, hz⟩ := hfull _ ht y (B.plaque _ (hB0 _ (hJ _ ht)).1 _ hyB (hB0 _ (hJ _ ht)).2)
    exact ⟨((B.e y).1 0, z), ⟨ht, mem_univ _⟩, hz⟩

lemma close_strip (hfol : IsFoliation M r)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    {γ : ℝ → M} (hγ : Per r γ) {t₀ ε δ : ℝ} (h0 : 0 ≤ t₀) {T₀ : ℝ → M} {Ψ : ℝ → ℝ → M}
    (S : Strip r A γ t₀ ε T₀ Ψ δ 1) (hcl : ∀ t ∈ Jn t₀ δ, Ψ t 1 = Ψ t 0)
    (B : BoxChart M r) (hB0 : ∀ t ∈ Jn t₀ δ, T₀ t ∈ B.e.source ∧ (B.e (T₀ t)).1 0 = t) :
    ∃ (Φ : ℝ × AC1 → M) (a b : ℝ), Tube r Φ a b ∧ Φ '' (Icc a b ×ˢ univ) ∈ 𝓝 (γ 0) := by
  have hδ := S.pos
  have ht₀ : t₀ ∈ Jn t₀ δ := Jn_mem h0 hδ.le
  let u : AC1 → ℝ := fun z => (AddCircle.equivIco (1 : ℝ) 0 z).1
  have hu : ∀ z, u z ∈ Ico (0 : ℝ) 1 := fun z => by
    have := (AddCircle.equivIco (1 : ℝ) 0 z).2
    exact ⟨this.1, by linarith [this.2]⟩
  have huc : ∀ z, ((u z : ℝ) : AC1) = z := fun z => equivIco_coe 0 z
  have hue : ∀ s ∈ Ico (0 : ℝ) 1, u (s : AC1) = s := fun s hs => by
    change (AddCircle.equivIco (1 : ℝ) 0 (s : AC1)).1 = s
    rw [AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := s) ⟨hs.1, by linarith [hs.2]⟩]
  let Φ : ℝ × AC1 → M := fun p => Ψ p.1 (u p.2)
  have hu0 : u 0 = 0 := hue 0 ⟨le_rfl, one_pos⟩
  have hΦ0 : ∀ t, Φ (t, 0) = Ψ t 0 := fun t => by change Ψ t (u 0) = _; rw [hu0]
  have hf : ∀ t ∈ Jn t₀ δ, ∀ s ∈ Icc (0 : ℝ) 1, Φ (t, (s : AC1)) = Ψ t s := fun t ht s hs => by
    rcases hs.2.lt_or_eq with h | h
    · change Ψ t (u (s : AC1)) = _
      rw [hue s ⟨hs.1, h⟩]
    · rw [h, hcl t ht, coe_one_zero, hΦ0]
  have hf' : ∀ t ∈ Jn t₀ δ, ∀ s ∈ Icc (-1 : ℝ) 0, Φ (t, (s : AC1)) = Ψ t (s + 1) := fun t ht s hs => by
    rw [← hf t ht (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩, QuotientAddGroup.mk_add,
      coe_one_zero, add_zero]
  have hΦc : ContinuousOn Φ (Jn t₀ δ ×ˢ univ) := by
    haveI : CompactSpace (Jn t₀ δ) := isCompact_iff_compactSpace.mp
      ((isCompact_Icc (a := t₀ - δ) (b := t₀ + δ)).of_isClosed_subset (Jn_closed _ _)
        fun t ht => ⟨by linarith [(abs_le.mp ht.2).1], by linarith [(abs_le.mp ht.2).2]⟩)
    let π : Jn t₀ δ × I01 → Jn t₀ δ × AC1 := fun p => (p.1, ((p.2.1 : ℝ) : AC1))
    have hπc : Continuous π := continuous_fst.prodMk
      (QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_snd))
    have hπq : IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc
      fun q => ⟨(q.1, ⟨u q.2, (hu _).1, (hu _).2.le⟩), Prod.ext rfl (huc q.2)⟩
    have h1 : Continuous fun q : Jn t₀ δ × AC1 => Φ (q.1.1, q.2) := by
      rw [hπq.continuous_iff]
      have h2 : Continuous fun p : Jn t₀ δ × I01 => Ψ p.1.1 p.2.1 :=
        S.cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) fun p => ⟨p.1.2, p.2.2⟩
      exact h2.congr fun p => (hf p.1.1 p.1.2 p.2.1 p.2.2).symm
    rw [continuousOn_iff_continuous_restrict]
    exact h1.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun p : (Jn t₀ δ ×ˢ (univ : Set AC1) : Set (ℝ × AC1)) => p.2.1)).prodMk
      (continuous_snd.comp continuous_subtype_val))
  have hrel : ∀ t ∈ Jn t₀ δ, ∀ z, r (Φ (t, 0)) (Φ (t, z)) := fun t ht z => by
    rw [hΦ0, S.start t ht]
    exact S.leaf t ht (u z) ⟨(hu z).1, (hu z).2.le⟩
  have hi0 : ∀ z w, Φ (t₀, z) = Φ (t₀, w) → z = w := fun z w h => by
    have h1 : γ (u z) = γ (u w) := by
      rw [← S.base (u z) ⟨(hu z).1, (hu z).2.le⟩, ← S.base (u w) ⟨(hu w).1, (hu w).2.le⟩]
      exact h
    rw [← huc z, ← huc w, hγ.inj 0 ⟨(hu z).1, by linarith [(hu z).2]⟩ ⟨(hu w).1, by linarith [(hu w).2]⟩ h1]
  have hx : Φ (t₀, 0) = γ 0 := by rw [hΦ0, S.base 0 ⟨le_rfl, zero_le_one⟩]
  suffices hli : ∀ z : AC1, ∃ s₀ : ℝ, (s₀ : AC1) = z ∧ ∃ η > 0, ∀ t ∈ Jn t₀ η,
      InjOn (fun s : ℝ => Φ (t, (s : AC1))) (Ioo (s₀ - η) (s₀ + η)) by
    obtain ⟨a, b, hT, hN⟩ := tube_of_local hcirc h0 hδ hΦc hrel hi0 hli B
      (fun t ht => by rw [hΦ0, S.start t ht]; exact hB0 t ht)
    exact ⟨Φ, a, b, hT, by rw [← hx]; exact hN⟩
  intro z
  refine ⟨u z, huc z, ?_⟩
  rcases (hu z).1.eq_or_lt with h | h
  · rw [← h]
    obtain ⟨η₀, hη₀, i₀⟩ := S.inj 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨η₁, hη₁, i₁⟩ := S.inj 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨k, hk, d1, d2, d3, d4, -⟩ := exists_small (half_pos hη₀) (half_pos hη₁)
      (by norm_num : (0 : ℝ) < 1 / 4) hδ one_pos
    have hJ : ∀ t ∈ Jn t₀ k, t ∈ Jn t₀ δ := fun t ht => Jn_mono d4 ht
    refine joint hfol hcirc (f := fun t s => Φ (t, (s : AC1))) (a := 0) hk hk h0
      ((hΦc.comp (continuous_fst.prodMk
        (QuotientAddGroup.continuous_mk.comp continuous_snd)).continuousOn
          fun p hp => ⟨hJ _ hp.1, mem_univ _⟩))
      (fun t ht s _ => hrel t (hJ t ht) _)
      (fun s hs s' hs' he => (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0 - k)
        ⟨hs.1, by linarith [hs.2]⟩ ⟨hs'.1, by linarith [hs'.2]⟩).mp (hi0 _ _ he))
      (fun t ht s hs s' hs' he => ?_) (fun t ht s hs s' hs' he => ?_)
    · dsimp only at he
      rw [hf' t (hJ t ht) s ⟨by linarith [hs.1], hs.2⟩,
        hf' t (hJ t ht) s' ⟨by linarith [hs'.1], hs'.2⟩] at he
      have := i₁ t (Jn_mono (by linarith) ht)
        ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1], by linarith [hs.2]⟩
        ⟨⟨by linarith [hs'.1], by linarith [hs'.2]⟩, by linarith [hs'.1], by linarith [hs'.2]⟩ he
      linarith
    · dsimp only at he
      rw [hf t (hJ t ht) s ⟨hs.1, by linarith [hs.2]⟩,
        hf t (hJ t ht) s' ⟨hs'.1, by linarith [hs'.2]⟩] at he
      exact i₀ t (Jn_mono (by linarith) ht)
        ⟨⟨hs.1, by linarith [hs.2]⟩, by linarith [hs.1], by linarith [hs.2]⟩
        ⟨⟨hs'.1, by linarith [hs'.2]⟩, by linarith [hs'.1], by linarith [hs'.2]⟩ he
  · obtain ⟨η₀, hη₀, i₀⟩ := S.inj (u z) ⟨h.le, (hu z).2.le⟩
    obtain ⟨k, hk, d1, d2, d3, d4, -⟩ := exists_small hη₀ h (sub_pos.mpr (hu z).2) hδ one_pos
    refine ⟨k, hk, fun t ht s hs s' hs' he => ?_⟩
    dsimp only at he
    have w1 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have w2 : s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    rw [hf t (Jn_mono d4 ht) s w1, hf t (Jn_mono d4 ht) s' w2] at he
    exact i₀ t (Jn_mono d1 ht) ⟨w1, by linarith [hs.1], by linarith [hs.2]⟩
      ⟨w2, by linarith [hs'.1], by linarith [hs'.2]⟩ he

lemma exists_per (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x₀ : M) :
    ∃ γ : ℝ → M, Per r γ ∧ γ 0 = x₀ := by
  obtain ⟨hL⟩ := hcirc x₀
  let γ₀ : AC1 ≃ₜ {y : M | r x₀ y} := unitCircleHomeo.trans hL.symm
  let z₀ : AC1 := γ₀.symm ⟨x₀, r.refl x₀⟩
  refine ⟨fun s => (γ₀ ((s : AC1) + z₀)).1, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have h1 : Continuous fun s : ℝ => (s : AC1) + z₀ :=
      Continuous.add (AddCircle.continuous_mk' (1 : ℝ)) continuous_const
    exact continuous_subtype_val.comp (γ₀.continuous.comp h1)
  · exact fun s s' => r.trans (r.symm (γ₀ _).2) (γ₀ _).2
  · intro a s hs s' hs' he
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) hs hs').mp
      (add_right_cancel (γ₀.injective (Subtype.ext he)))
  · intro s
    rw [QuotientAddGroup.mk_add, coe_one_zero, add_zero]
  · change (γ₀ (((0 : ℝ) : AC1) + z₀)).1 = x₀
    rw [show ((0 : ℝ) : AC1) + z₀ = z₀ from zero_add z₀, γ₀.apply_symm_apply]

lemma local_tube
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hA_ori : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source, 0 < transDet a a' x)
    (hfol : IsFoliation M r) (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x₀ : M) :
    ∃ (Φ : ℝ × AC1 → M) (a b : ℝ), Tube r Φ a b ∧ Φ '' (Icc a b ×ˢ univ) ∈ 𝓝 x₀ := by
  obtain ⟨γ, hγ, rfl⟩ := exists_per hcirc x₀
  have hch : ∀ s : ℝ, ∃ B : BoxChart M r, γ s ∈ B.e.source ∧ PosOriented A B.e := fun s => by
    obtain ⟨B, h1, h2, -, -⟩ := exists_posOriented_single_plaque_boxChart hA_sub hA_cov hA_ori
      hfol hcirc (γ s)
    exact ⟨B, h1, h2⟩
  choose C hCs hCp using hch
  let B := C 0
  have hB : PosOriented A B.e := hCp 0
  have hBs : γ 0 ∈ B.e.source := hCs 0
  obtain ⟨κ, hκ, hκ4, hκB⟩ := hγ.near B.e.open_source hBs
  obtain ⟨hcc, σ, hσ, hdσ⟩ := hγ.dir hcirc B (a := 0 - κ) (b := 0 + κ) (by linarith) (by linarith)
    (fun s hs => hκB s (mem_Ioo_abs.mp hs))
  have hG0 : DirG γ B 0 σ := ⟨κ, hκ, fun s₁ s₂ h₁ h₂ hlt =>
    hdσ s₁ (mem_Ioo_abs.mpr h₁) s₂ (mem_Ioo_abs.mpr h₂) hlt⟩
  have hper : ∀ s, γ s = γ (s - 1) := fun s => by rw [← hγ.per (s - 1), sub_add_cancel]
  have hG1 : DirG γ B 1 σ := ⟨κ, hκ, fun s₁ s₂ h₁ h₂ hlt => by
    rw [hper s₁, hper s₂]
    exact hdσ _ (mem_Ioo_abs.mpr (by simpa using h₁)) _ (mem_Ioo_abs.mpr (by simpa using h₂))
      (by linarith)⟩
  have hγ1 : γ 1 = γ 0 := by rw [hper 1, sub_self]
  let t₀ : ℝ := (B.e (γ 0)).1 0
  let d₀ : ℝ := (B.e (γ 0)).1 1
  have h0 : 0 ≤ t₀ := (B.e _).2
  have hd₀ : d₀ ∈ Ioo B.c B.d := (B.tgt hBs).2
  let T₀ : ℝ → M := fun t => B.pt t d₀
  obtain ⟨δa, hδa, -, hta⟩ := Jn_ev (t₀ := t₀) (P := fun t => t ∈ Ioo B.a B.b) one_pos
    (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (B.tgt hBs).1))
  have hT₀ : ∀ t ∈ Jn t₀ δa, T₀ t ∈ B.e.source ∧ (B.e (T₀ t)).1 0 = t := fun t ht =>
    ⟨(B.pt_spec ht.1 (hta t ht) hd₀).1, (B.pt_spec ht.1 (hta t ht) hd₀).2.1⟩
  have hT₀0 : T₀ t₀ = γ 0 := B.pt_self hBs
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hTc : ContinuousOn T₀ (Jn t₀ δa) := B.pt_cont continuousOn_id continuousOn_const
    (fun t ht => ht.1) hta (fun t _ => hd₀)
  have S0 : Strip r A γ t₀ σ T₀ (fun t _ => T₀ t) δa 0 := by
    refine ⟨hδa, hTc.comp continuous_fst.continuousOn fun p hp => hp.1, fun s hs => ?_,
      fun t _ s _ => r.refl _, fun t _ => rfl, fun s _ => ⟨1, one_pos, fun t _ s₁ h₁ s₂ h₂ _ => ?_⟩, ?_⟩
    · rw [le_antisymm hs.2 hs.1]; exact hT₀0
    · rw [le_antisymm h₁.1.2 h₁.1.1, le_antisymm h₂.1.2 h₂.1.1]
    · intro B' hB' hBs' σ' hσ' hG'
      have := dir_transfer hA_sub hA_cov hcirc hγ hB hB' hδa (T := T₀) (σ₁ := 1)
        (hTc t₀ (Jn_mem h0 hδa.le)) hT₀0 ⟨hBs, hBs'⟩ (Or.inl rfl) hσ hσ' hG0
        ⟨δa, hδa, fun t₁ h₁ t₂ h₂ hlt => by rw [(hT₀ t₁ h₁).2, (hT₀ t₂ h₂).2]; linarith⟩ hG'
      rwa [one_mul] at this
  obtain ⟨ρ, hρ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun s : ℝ => γ ⁻¹' (C s).e.source) (fun s => (C s).e.open_source.preimage hγ.cont)
    (fun s _ => mem_iUnion.mpr ⟨s, hCs s⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / min ρ κ)
  have hmin : 0 < min ρ κ := lt_min hρ hκ
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hmin).trans hN
  obtain ⟨q, hq, hq1, hqN⟩ : ∃ q : ℝ, 0 < q ∧ q < min ρ κ ∧ (N : ℝ) * q = 1 :=
    ⟨1 / N, one_div_pos.mpr hNpos, by
      rw [div_lt_iff₀ hNpos]
      rwa [div_lt_iff₀ hmin, mul_comm] at hN, mul_one_div_cancel hNpos.ne'⟩
  have hqρ : q < ρ := hq1.trans_le (min_le_left _ _)
  have hqκ : q < κ := hq1.trans_le (min_le_right _ _)
  have hind : ∀ n : ℕ, n < N → ∃ (Ψ : ℝ → ℝ → M) (δ : ℝ), Strip r A γ t₀ σ T₀ Ψ δ (n * q) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨_, δa, by rw [Nat.cast_zero, zero_mul]; exact S0⟩
    | succ n ih =>
      intro hn
      obtain ⟨Ψ, δ, S⟩ := ih (by omega)
      have hnq : 0 ≤ (n : ℝ) * q := by positivity
      have hn1 : ((n + 1 : ℕ) : ℝ) * q = n * q + q := by push_cast; ring
      have hn2 : ((n + 1 : ℕ) : ℝ) * q ≤ 1 := by
        rw [← hqN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hq.le
      obtain ⟨i, hi⟩ := hleb (n * q) ⟨hnq, by linarith⟩
      obtain ⟨Ψ', δ', S', -⟩ := S.step hA_sub hA_cov hfol hcirc hγ h0 hσ hnq
        (b := ((n + 1 : ℕ) : ℝ) * q) (by linarith) (by linarith) (C i) (hCp i) (fun s hs => hi (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1, hs.2]))
      exact ⟨Ψ', δ', S'⟩
  have hN1 : N - 1 < N := Nat.sub_lt (by exact_mod_cast hNpos) one_pos
  obtain ⟨Ψ, δ, S⟩ := hind (N - 1) hN1
  have haq : ((N - 1 : ℕ) : ℝ) * q = 1 - q := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, hqN, one_mul]
  rw [haq] at S
  obtain ⟨Ψ', δ', S', hend⟩ := S.step hA_sub hA_cov hfol hcirc hγ h0 hσ (by linarith) (b := 1)
    (by linarith) (by linarith) B hB (fun s hs => by
      rw [hper s]
      exact hκB _ (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]))
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let H : ℝ → ℝ := fun t => (B.e (Ψ' t 1)).1 0
  have hend' : ∀ t ∈ Jn t₀ δ', H t ∈ Ioo B.a B.b ∧ Ψ' t 1 = B.pt (H t) d₀ := fun t ht => by
    have := hend t ht
    rw [hγ1] at this
    exact this
  obtain ⟨δm, hδm, hmono⟩ := S'.dir B hB (by rw [hγ1]; exact hBs) σ hσ hG1
  rw [hσσ] at hmono
  obtain ⟨ε, hε, d1, d2, d3, -, -⟩ := exists_small S'.pos hδm hδa one_pos one_pos
  have hsub : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ |t - t₀| < ε}, t ∈ Jn t₀ ε := fun t ht => ⟨ht.1, ht.2.le⟩
  have hHs : ∀ t ∈ Jn t₀ δ', Ψ' t 1 ∈ B.e.source := fun t ht => by
    rw [(hend' t ht).2]; exact (B.pt_spec (B.e _).2 (hend' t ht).1 hd₀).1
  have hHc : ContinuousOn H (Jn t₀ δ') := coord_contOn B 0
    (S'.cont.comp (f := fun t => (t, (1 : ℝ))) (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => ⟨ht, h1I⟩) hHs
  have hpt : ∀ t s (ht : 0 ≤ t), B.pt t s = B.e.symm (mkHalf t s ht) := fun t s ht => by
    have : mkHalf (max t 0) s (le_max_right t 0) = mkHalf t s ht := by
      apply Subtype.ext
      change mkE2 (max t 0) s = mkE2 t s
      rw [max_eq_left ht]
    rw [BoxChart.pt, this]
  have hHid := holonomy_eq_id_of_same_leaf hcirc B h0 hε hd₀
    (fun t ht hd => hta t ⟨ht, hd.le.trans d3⟩) H
    (hHc.mono fun t ht => Jn_mono d1 (hsub t ht))
    (fun t₁ h₁ t₂ h₂ hlt => by
      have := hmono t₁ (Jn_mono d2 (hsub t₁ h₁)) t₂ (Jn_mono d2 (hsub t₂ h₂)) hlt
      change 0 < 1 * (H t₂ - H t₁) at this
      linarith)
    (by change (B.e (Ψ' t₀ 1)).1 0 = _; rw [S'.base 1 h1I, hγ1])
    (fun t ht hd => by
      have htJ : t ∈ Jn t₀ δ' := ⟨ht, hd.le.trans d1⟩
      refine ⟨(B.e _).2, (hend' t htJ).1, ?_⟩
      rw [← hpt t d₀ ht, ← hpt (H t) d₀ (B.e _).2, ← (hend' t htJ).2]
      exact S'.leaf t htJ 1 h1I)
  have hsub2 : Jn t₀ (ε / 2) ⊆ Jn t₀ δ' := Jn_mono (by linarith)
  have S'' : Strip r A γ t₀ σ T₀ Ψ' (ε / 2) 1 :=
    ⟨half_pos hε, S'.cont.mono (Set.prod_mono hsub2 Subset.rfl), S'.base,
      fun t ht => S'.leaf t (hsub2 ht), fun t ht => S'.start t (hsub2 ht), S'.inj, S'.dir⟩
  refine close_strip hfol hcirc hγ h0 S'' (fun t ht => ?_) B
    (fun t ht => hT₀ t (Jn_mono (by linarith) ht))
  rw [(hend' t (hsub2 ht)).2, hHid t ht.1 (by linarith [ht.2]), S'.start t (hsub2 ht)]

theorem main_proof
    {A : Set (OpenPartialHomeomorph M (EuclideanHalfSpace 2))}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ a ∈ A, x ∈ a.source)
    (hA_ori : ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ a.source ∩ a'.source, 0 < transDet a a' x)
    (hfol : IsFoliation M r)
    (hcirc : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) :
    (∃ ψ : M ≃ₜ (I01 × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) ∨
    (∃ ψ : M ≃ₜ (Circle × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) :=
  main_of_local hA_sub hA_cov hA_ori hfol hcirc
    (local_tube hA_sub hA_cov hA_ori hfol hcirc)

end L3

end OMA.P_mo_155201

theorem OMA.solution : type_of% @OMA.S_mo_155201.main := by
  intro M _ _ _ _ _ _ hOri r hfol hcirc
  rcases hOri with ⟨A, hA_sub, hA_cov, hA_ori⟩
  exact OMA.P_mo_155201.main_proof hA_sub hA_cov hA_ori hfol hcirc
