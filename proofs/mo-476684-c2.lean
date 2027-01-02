import OMAStatements.S_mo_476684_c2

open OMA.S_mo_476684_c2
open Set Topology Filter

namespace OMA.Mo476684

noncomputable section
abbrev F := RatFunc ℚ
abbrev E := F →+* ℝ

local instance : TopologicalSpace E := ⊥
local instance : DiscreteTopology E := ⟨rfl⟩

local instance : TopologicalSpace F := ⨅ e : E, TopologicalSpace.induced e inferInstance

theorem continuous_e (e : E) : Continuous e :=
  continuous_iff_le_induced.mpr (iInf_le _ e)

theorem continuous_into {X : Type} [TopologicalSpace X] {f : X → F}
    (h : ∀ e : E, Continuous (e ∘ f)) : Continuous f :=
  continuous_iInf_rng.mpr fun e => continuous_induced_rng.mpr (h e)

local instance : IsTopologicalDivisionRing F where
  continuous_add := continuous_into fun e => by
    simpa only [Function.comp_def, map_add, Pi.add_apply] using
      (continuous_add.comp (((continuous_e e).comp continuous_fst).prodMk
        ((continuous_e e).comp continuous_snd)))
  continuous_mul := continuous_into fun e => by
    simpa only [Function.comp_def, map_mul, Pi.mul_apply] using
      (continuous_mul.comp (((continuous_e e).comp continuous_fst).prodMk
        ((continuous_e e).comp continuous_snd)))
  continuous_neg := continuous_into fun e => by
    simpa only [Function.comp_def, map_neg, Pi.neg_apply] using (continuous_neg.comp (continuous_e e))
  continuousAt_inv₀ x hx := by
    change Tendsto (fun y : F => y⁻¹) (𝓝 x) (𝓝 x⁻¹)
    rw [show 𝓝 x⁻¹ = ⨅ e : E, (𝓝 (e x⁻¹)).comap e by
      simp only [instTopologicalSpaceF, nhds_iInf, nhds_induced]]
    apply tendsto_iInf.mpr
    intro e
    apply tendsto_comap_iff.mpr
    simpa only [Function.comp_def, map_inv₀] using
      ((continuousAt_inv₀ ((map_ne_zero e).2 hx)).comp (continuous_e e).continuousAt).tendsto

theorem embeddings_uncountable : ¬ (univ : Set E).Countable := by
  intro h
  have ht : ¬ {x : ℝ | Transcendental ℚ x}.Countable := by
    intro hc
    have ha : {x : ℝ | IsAlgebraic ℚ x}.Countable := Algebraic.countable ℚ ℝ
    have hu : (univ : Set ℝ).Countable := by
      convert ha.union hc using 1
      ext x
      simp [Transcendental, em]
    exact not_countable_univ hu
  apply ht
  refine (h.image (fun e => e RatFunc.X)).mono ?_
  intro r hr
  let e : E := (IntermediateField.adjoin ℚ {r}).subtype.comp
    (RatFunc.algEquivOfTranscendental r hr).toRingHom
  exact ⟨e, mem_univ _, RatFunc.algEquivOfTranscendental_X r hr⟩

theorem graph_forward {L : Type} [Field L] [TopologicalSpace L]
    [IsTopologicalDivisionRing L] [T2Space L] (h : StoneWeierstrass L) : CompactGraphTest L := by
  intro K hK hi
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply h K
  rintro x y hxy
  have hn : x.val.1 ≠ y.val.1 := fun he => hxy (Subtype.ext (hi x.property y.property he))
  obtain ⟨i, hi⟩ : ∃ i, x.val.1 i ≠ y.val.1 i := by
    by_contra! h
    exact hn (funext h)
  exact ⟨_, ⟨_, Algebra.subset_adjoin (mem_range_self i), rfl⟩, hi⟩


theorem graph_backward {L : Type} [Field L] [TopologicalSpace L]
    [IsTopologicalDivisionRing L] [T2Space L] (h : CompactGraphTest L) : StoneWeierstrass L := by
  classical
  intro X _ _ _ A hA f
  have select (U : Set L) : ∃ s : ℕ → A, 0 ∈ U → IsOpen U →
      ∀ x y : X, (∀ n, (s n : C(X, L)) x = (s n : C(X, L)) y) → f x - f y ∈ U := by
    by_cases hu : 0 ∈ U ∧ IsOpen U
    · let B := {p : X × X | f p.1 - f p.2 ∉ U}
      have hb : IsCompact B := (hu.2.preimage
        ((f.continuous.comp continuous_fst).sub (f.continuous.comp continuous_snd))).isClosed_compl.isCompact
      let W (a : A) := {p : X × X | (a : C(X, L)) p.1 ≠ (a : C(X, L)) p.2}
      have hw (a : A) : IsOpen (W a) := isOpen_ne_fun
        (a.val.continuous.comp continuous_fst) (a.val.continuous.comp continuous_snd)
      obtain ⟨t, ht⟩ := hb.elim_finite_subcover W hw (by
        intro p hp
        have hn : p.1 ≠ p.2 := by
          intro he
          exact hp (by simpa [he] using hu.1)
        obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := hA hn
        exact mem_iUnion.mpr ⟨⟨a, ha⟩, he⟩)
      obtain ⟨s, hs⟩ := (Set.countable_iff_exists_subset_range).mp t.finite_toSet.countable
      refine ⟨s, fun _ _ x y he => ?_⟩
      by_contra hn
      have q := ht (show (x, y) ∈ B from hn)
      simp only [mem_iUnion, exists_prop] at q
      obtain ⟨a, ha, hn'⟩ := q
      obtain ⟨n, rfl⟩ := hs ha
      exact hn' (he n)
    · exact ⟨fun _ => 0, fun h0 ho => False.elim (hu ⟨h0, ho⟩)⟩
  choose s hs using select
  let v (i : Index L) : C(X, L) := (s i.1 i.2).val
  let p (x : X) : (Index L → L) × L := (fun i => v i x, f x)
  have hp : Continuous p := (continuous_pi fun i => (v i).continuous).prodMk f.continuous
  let K := range p
  have hi : InjOn Prod.fst K := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
    have hz : f x - f y = 0 := by
      by_contra hn
      exact (hs ({f x - f y}ᶜ) (by simpa using Ne.symm hn) isOpen_compl_singleton x y
        fun n => congrFun he (_, n)) (mem_singleton _)
    exact Prod.ext he (sub_eq_zero.mp hz)
  let w : C(X, K) := ⟨fun x => ⟨p x, mem_range_self x⟩, hp.subtype_mk _⟩
  let φ := ContinuousMap.compRightAlgHom L L w
  have hd := mem_closure_image
    (ContinuousMap.compRightAlgHom_continuous L L w).continuousAt (h K (isCompact_range hp) hi)
  refine closure_mono ?_ hd
  rintro _ ⟨g, hg, rfl⟩
  have hle : Algebra.adjoin L (range (fun i : Index L =>
      (⟨fun z : K => z.val.1 i, (continuous_apply i).comp continuous_subtype_val.fst⟩ : C(K, L)))) ≤
      A.comap φ := Algebra.adjoin_le (by
        rintro _ ⟨i, rfl⟩
        exact (s i.1 i.2).property)
  exact hle hg

theorem nhds_basis_F (x : F) :
    (𝓝 x).HasBasis
      (fun p : Set E × (E → ℝ) => p.1.Finite ∧ ∀ e ∈ p.1, 0 < p.2 e)
      (fun p => ⋂ e ∈ p.1, e ⁻¹' Metric.ball (e x) (p.2 e)) := by
  rw [show 𝓝 x = ⨅ e : E, (𝓝 (e x)).comap e by
    simp only [instTopologicalSpaceF, nhds_iInf, nhds_induced]]
  exact Filter.HasBasis.iInf' fun (e : E) => (Metric.nhds_basis_ball (x := e x)).comap (e : F → ℝ)

theorem dense_real_ring {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (B : Subring C(Y, ℝ)) (hq : ∀ q : ℚ, ContinuousMap.const Y (q : ℝ) ∈ B)
    (hs : ∀ x y : Y, x ≠ y → ∃ g ∈ B, (g : C(Y, ℝ)) x ≠ g y) :
    Dense (B : Set C(Y, ℝ)) := by
  let S : Subalgebra ℝ C(Y, ℝ) :=
    { B.topologicalClosure with
      algebraMap_mem' := fun r => by
        change ContinuousMap.const Y r ∈ closure (B : Set C(Y, ℝ))
        apply closure_mono _ (mem_closure_image ContinuousMap.continuous_const'.continuousAt
          (Rat.denseRange_cast r))
        rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        exact hq q }
  have hS : S.SeparatesPoints := by
    intro x y hxy
    obtain ⟨g, hg, hn⟩ := hs x y hxy
    exact ⟨g, ⟨g, subset_closure hg, rfl⟩, hn⟩
  intro f
  have hf := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints S hS f
  change f ∈ closure (closure (B : Set C(Y, ℝ))) at hf
  rwa [closure_closure] at hf

theorem near_family {X : Type} [TopologicalSpace X] [CompactSpace X]
    (A : Subalgebra F C(X, F)) (hA : A.SeparatesPoints)
    (s : Set E) (hs : s.Finite) (g : C(s × X, ℝ)) (ε : ℝ) (he : 0 < ε) :
    ∃ a : A, ∀ (e : s) (x : X), dist ((e : E) (a.val x)) (g (e, x)) < ε := by
  letI := hs.fintype
  let φ : C(X, F) →+* C(s × X, ℝ) :=
    { toFun := fun a => ⟨fun p => p.1.val (a p.2), by
        apply continuous_prod_of_discrete_left.mpr
        intro e
        exact (continuous_e e.val).comp a.continuous⟩
      map_zero' := by ext p; simp
      map_one' := by ext p; simp
      map_add' := by intro a b; ext p; simp
      map_mul' := by intro a b; ext p; simp }
  let B := A.toSubring.map φ
  have hq (q : ℚ) : ContinuousMap.const (s × X) (q : ℝ) ∈ B := by
    refine ⟨algebraMap F C(X, F) (q : F), A.algebraMap_mem _, ?_⟩
    ext p
    change p.1.val (q : F) = (q : ℝ)
    exact map_ratCast _ _
  have hsep (p q : s × X) (hn : p ≠ q) : ∃ b ∈ B, b p ≠ b q := by
    by_cases heq : p.1 = q.1
    · obtain ⟨_, ⟨a, ha, rfl⟩, hne⟩ := hA (fun h => hn (Prod.ext heq h))
      refine ⟨φ a, ⟨a, ha, rfl⟩, fun h => hne (p.1.val.injective ?_)⟩
      change p.1.val (a p.2) = q.1.val (a q.2) at h
      rwa [← heq] at h
    · have hne : p.1.val ≠ q.1.val := fun h => heq (Subtype.ext h)
      obtain ⟨a, ha⟩ : ∃ a : F, p.1.val a ≠ q.1.val a := by
        by_contra! h
        exact hne (RingHom.ext h)
      exact ⟨φ (algebraMap F C(X, F) a), ⟨_, A.algebraMap_mem _, rfl⟩, ha⟩
  obtain ⟨b, hb, hdist⟩ := (Metric.mem_closure_iff.mp (dense_real_ring B hq hsep g)) ε he
  obtain ⟨a, ha, rfl⟩ := hb
  refine ⟨⟨a, ha⟩, fun e x => lt_of_le_of_lt ?_ hdist⟩
  rw [dist_comm, dist_eq_norm, dist_eq_norm]
  exact ContinuousMap.norm_coe_le_norm (g - φ a) (e, x)

theorem small_radius {s : Set E} (hs : s.Finite) (r : E → ℝ) (hr : ∀ e ∈ s, 0 < r e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ e ∈ s, 4 * δ ≤ r e := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1 / 4, by norm_num, le_rfl, by simp⟩
  | @insert i s he hs ih =>
    obtain ⟨δ, hδ, hδ', h⟩ := ih fun e he => hr e (mem_insert_of_mem _ he)
    refine ⟨min δ (r _ / 4), lt_min hδ (by have := hr _ (mem_insert _ _); positivity),
      (min_le_left _ _).trans hδ', ?_⟩
    intro e he
    rcases mem_insert_iff.mp he with rfl | he
    · linarith [min_le_right δ (r e / 4)]
    · linarith [min_le_left δ (r i / 4), h e he]

theorem field_near (s : Set E) (hs : s.Finite) (g : s → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ x : F, ∀ e : s, dist (e.val x) (g e) < ε := by
  let G : C(s × PUnit, ℝ) :=
    ⟨g ∘ Prod.fst, continuous_of_discreteTopology.comp continuous_fst⟩
  have hsep : (⊤ : Subalgebra F C(PUnit, F)).SeparatesPoints := by
    intro x y h
    exact (h (Subsingleton.elim x y)).elim
  obtain ⟨a, ha⟩ := near_family ⊤ hsep s hs G ε he
  exact ⟨a.val PUnit.unit, fun e => ha e PUnit.unit⟩

theorem outside_countable {s : Set E} (hs : s.Countable) : ∃ e : E, e ∉ s := by
  by_contra! h
  exact embeddings_uncountable (hs.mono (fun e _ => h e))

theorem field_nonmetrizable : ¬ TopologicalSpace.MetrizableSpace F := by
  classical
  intro hm
  letI := hm
  obtain ⟨u, hu⟩ := Filter.exists_antitone_basis (𝓝 (0 : F))
  have h (n : ℕ) := (nhds_basis_F 0).mem_iff.mp (hu.toHasBasis.mem_of_mem (trivial : True) :
    u n ∈ 𝓝 (0 : F))
  choose p hp hpu using h
  obtain ⟨e, he⟩ := outside_countable (countable_iUnion fun n => (hp n).1.countable)
  have hU : e ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : F) := by
    apply (continuous_e e).continuousAt
    simpa using (Metric.ball_mem_nhds (0 : ℝ) (show 0 < 1 by norm_num))
  obtain ⟨n, _, hn⟩ := hu.toHasBasis.mem_iff.mp hU
  have he' : e ∉ (p n).1 := fun h => he (mem_iUnion.mpr ⟨n, h⟩)
  obtain ⟨δ, hδ, hδ', hδr⟩ := small_radius (hp n).1 (p n).2 (hp n).2
  have hs := (hp n).1.insert e
  obtain ⟨x, hx⟩ := field_near _ hs (fun i => if i.val = e then 2 else 0) δ hδ
  have hxu : x ∈ u n := hpu n (mem_iInter₂.mpr fun i hi => by
    have hh := hx ⟨i, mem_insert_of_mem _ hi⟩
    simp only [if_neg (ne_of_mem_of_not_mem hi he')] at hh
    change dist (i x) (i 0) < (p n).2 i
    rw [map_zero]
    linarith [hδr i hi])
  have hxe : dist (e x) 0 < 1 := hn hxu
  have hh := hx ⟨e, mem_insert _ _⟩
  simp only [if_pos rfl, if_true, Real.dist_eq] at hh
  rw [Real.dist_eq] at hxe
  linarith [(abs_lt.mp hh).1, (abs_lt.mp hxe).2]

theorem field_notTypeV : ¬ TypeV F := by
  classical
  obtain ⟨i, _⟩ := outside_countable (countable_empty : (∅ : Set E).Countable)
  obtain ⟨j, hj⟩ := outside_countable (countable_singleton i)
  let U := i ⁻¹' Metric.ball 0 1 ∩ j ⁻¹' Metric.ball 0 1
  have ball_ne (e : E) : e ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : F) := by
    apply (continuous_e e).continuousAt
    simpa using (Metric.ball_mem_nhds (0 : ℝ) (show 0 < 1 by norm_num))
  intro h
  obtain ⟨V, hV, hxy⟩ := h U (inter_mem (ball_ne i) (ball_ne j))
  obtain ⟨⟨s, r⟩, ⟨hs, hr⟩, hsub⟩ := (nhds_basis_F 0).mem_iff.mp hV
  obtain ⟨δ, hδ, hδ', hδr⟩ := small_radius hs r hr
  let t := insert i (insert j s)
  have ht : t.Finite := (hs.insert j).insert i
  obtain ⟨x, hx⟩ := field_near t ht (fun e => if e.val = i then 2 else 0) δ hδ
  obtain ⟨y, hy⟩ := field_near t ht (fun e => if e.val = j then 2 else 0) δ hδ
  have hne : j ≠ i := fun h => hj (mem_singleton_iff.mpr h)
  have hmul : x * y ∈ V := hsub (mem_iInter₂.mpr fun e he => by
    have het : e ∈ t := mem_insert_of_mem _ (mem_insert_of_mem _ he)
    have hxe := hx ⟨e, het⟩
    have hye := hy ⟨e, het⟩
    simp only [Real.dist_eq] at hxe hye
    change dist (e (x * y)) (e 0) < r e
    simp only [map_mul, map_zero, Real.dist_eq, sub_zero, abs_mul]
    have small : |e x| < δ ∨ |e y| < δ := by
      by_cases hei : e = i
      · exact Or.inr (by simpa [hei, hne.symm] using hye)
      · exact Or.inl (by simpa [hei] using hxe)
    have bound (z w : ℝ) (hw : w = 0 ∨ w = 2) (hz : |z - w| < δ) : |z| ≤ 3 := by
      rcases hw with rfl | rfl <;>
        have h' := abs_lt.mp hz <;> apply abs_le.mpr <;> constructor <;> linarith
    have bx := bound _ _ (by split_ifs <;> simp) hxe
    have by' := bound _ _ (by split_ifs <;> simp) hye
    rcases small with hh | hh
    · have hh' := mul_le_mul_of_nonneg_left by' (abs_nonneg (e x))
      linarith [hδr e he]
    · have hh' := mul_le_mul_of_nonneg_right bx (abs_nonneg (e y))
      linarith [hδr e he])
  have outside (e : t) (z : F) (hz : dist (e.val z) 2 < δ) :
      z ∉ e.val ⁻¹' Metric.ball 0 1 := by
    intro hh
    have hh' : dist (e.val z) 0 < 1 := hh
    rw [Real.dist_eq] at hh' hz
    linarith [(abs_lt.mp hh').2, (abs_lt.mp hz).1]
  have hxi := outside ⟨i, mem_insert _ _⟩ x (by simpa using hx ⟨i, mem_insert _ _⟩)
  have hyj := outside ⟨j, mem_insert_of_mem _ (mem_insert _ _)⟩ y
    (by simpa using hy ⟨j, mem_insert_of_mem _ (mem_insert _ _)⟩)
  exact (hxy x y hmul).elim (fun hx => hxi hx.1) (fun hy => hyj hy.2)

theorem field_SW : StoneWeierstrass F := by
  intro X _ _ _ A hA f
  letI : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  letI : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  apply (mem_closure_iff_nhds_basis (nhds_basis_uniformity'
    (nhds_basis_F 0).uniformity_of_nhds_zero.compactConvergenceUniformity)).mpr
  rintro ⟨K, s, r⟩ ⟨hK, hs, hr⟩
  obtain ⟨δ, hδ, _, hh⟩ := small_radius hs r hr
  let g : C(s × X, ℝ) := ⟨fun p => p.1.val (f p.2), by
    apply continuous_prod_of_discrete_left.mpr
    intro e
    exact (continuous_e e.val).comp f.continuous⟩
  obtain ⟨a, ha⟩ := near_family A hA s hs g δ hδ
  refine ⟨a.val, a.property, fun x _ => mem_iInter₂.mpr fun e he => ?_⟩
  have h := ha ⟨e, he⟩ x
  change dist (e (a.val x - f x)) (e 0) < r e
  simp only [map_sub, map_zero, Real.dist_eq, sub_zero]
  change dist (e (a.val x)) (e (f x)) < δ at h
  rw [Real.dist_eq] at h
  linarith [hh e he]

theorem example_field :
    ∃ (L : Type) (_ : Field L) (_ : TopologicalSpace L) (_ : IsTopologicalDivisionRing L),
      T2Space L ∧ ¬ TopologicalSpace.MetrizableSpace L ∧ ¬ TypeV L ∧ StoneWeierstrass L := by
  obtain ⟨e, _⟩ := outside_countable (countable_empty : (∅ : Set E).Countable)
  exact ⟨F, inferInstance, inferInstance, inferInstance,
    T2Space.of_injective_continuous e.injective (continuous_e e),
    field_nonmetrizable, field_notTypeV, field_SW⟩

end
end OMA.Mo476684

theorem OMA.solution : type_of% @OMA.S_mo_476684_c2.main := by
  constructor
  · exact OMA.Mo476684.example_field
  · intro L _ _ _ _
    exact ⟨OMA.Mo476684.graph_forward, OMA.Mo476684.graph_backward⟩
