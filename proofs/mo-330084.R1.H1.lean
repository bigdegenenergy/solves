import OMAReductions.R_mo_330084_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Idea: a failure gives an omega_1 sequence x i in V i, with x j outside closure (F ∩ V i)
-- for i < j. Perfectness gives countable spread, so an uncountable part of the sequence has a
-- countable dense part. Martin's Axiom gives a pseudo-intersection inside that countable part,
-- and an accumulation point of it is in no V i.

namespace OMA.P_mo_330084_R1_H1

open OMA.S_mo_330084 Set Filter Topology Cardinal

/-- Conditions of the Mathias-type order for a family of sets. -/
structure Cond (N I : Type) (O : I → Set N) where
  s : Finset N
  b : Finset I

instance (N I : Type) (O : I → Set N) : PartialOrder (Cond N I O) where
  le p q := q.s ⊆ p.s ∧ q.b ⊆ p.b ∧ ∀ y ∈ p.s, y ∉ q.s → ∀ i ∈ q.b, y ∈ O i
  le_refl p := ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun y h h' => absurd h h'⟩
  le_trans p q r h1 h2 := by
    refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun y hy hn i hi => ?_⟩
    by_cases hq : y ∈ q.s
    · exact h2.2.2 y hq hn i hi
    · exact h1.2.2 y hy hq i (h2.2.1 hi)
  le_antisymm p q h1 h2 := by
    cases p; cases q
    have a := Finset.Subset.antisymm h2.1 h1.1
    have b := Finset.Subset.antisymm h2.2.1 h1.2.1
    simp only at a b
    subst a; subst b; rfl

theorem pseudo (ma : MartinsAxiom) (ch : (ℵ₁ : Cardinal.{0}) < 𝔠)
    (N I : Type) [Countable N] (hI : #I ≤ ℵ₁) (O : I → Set N)
    (hO : ∀ B : Finset I, {n | ∀ i ∈ B, n ∈ O i}.Infinite) :
    ∃ E : Set N, E.Infinite ∧ ∀ i, (E \ O i).Finite := by
  classical
  have : Nonempty (Cond N I O) := ⟨⟨∅, ∅⟩⟩
  have ccc : CCC (Cond N I O) := by
    intro A hA
    have hinj : InjOn (fun p : Cond N I O => p.s) A := by
      intro p hp q hq he
      by_contra hne
      apply hA p hp q hq hne
      have he' : p.s = q.s := he
      refine ⟨⟨p.s, p.b ∪ q.b⟩, ⟨Finset.Subset.refl _, Finset.subset_union_left,
        fun y h h' => absurd h h'⟩, ⟨he' ▸ Finset.Subset.refl _, Finset.subset_union_right,
        fun y h h' => absurd (he' ▸ h) h'⟩⟩
    exact countable_of_injective_of_countable_image hinj (to_countable _)
  let D : I ⊕ Finset N → Set (Cond N I O) := fun a => match a with
    | Sum.inl i => {p | i ∈ p.b}
    | Sum.inr t => {p | ∃ y ∈ p.s, y ∉ t}
  have hcard : #(range D) < 𝔠 := by
    refine lt_of_le_of_lt mk_range_le ?_
    rw [mk_sum, lift_id, lift_id]
    have h1 : #(Finset N) ≤ ℵ₁ := (mk_le_aleph0).trans aleph0_lt_aleph_one.le
    exact add_lt_of_lt aleph0_le_continuum (hI.trans_lt ch) (h1.trans_lt ch)
  obtain ⟨G, ⟨_, _, hG⟩, hGD⟩ := ma (Cond N I O) ccc (range D) hcard (by
    rintro _ ⟨a, rfl⟩ p
    rcases a with i | t
    · exact ⟨⟨p.s, insert i p.b⟩, Finset.mem_insert_self _ _, Finset.Subset.refl _,
        Finset.subset_insert _ _, fun y h h' => absurd h h'⟩
    · obtain ⟨y, hy, hyt⟩ := (hO p.b).exists_notMem_finset t
      refine ⟨⟨insert y p.s, p.b⟩, ⟨y, Finset.mem_insert_self _ _, hyt⟩,
        Finset.subset_insert _ _, Finset.Subset.refl _, fun z hz hz' i hi => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact hy i hi
      · exact absurd h hz')
  refine ⟨{y | ∃ p ∈ G, y ∈ p.s}, fun hfin => ?_, fun i => ?_⟩
  · obtain ⟨p, hp, y, hy, hyt⟩ := hGD _ ⟨Sum.inr hfin.toFinset, rfl⟩
    exact hyt (hfin.mem_toFinset.mpr ⟨p, hp, hy⟩)
  · obtain ⟨p, hp, hi⟩ := hGD _ ⟨Sum.inl i, rfl⟩
    refine p.s.finite_toSet.subset ?_
    rintro y ⟨⟨q, hq, hy⟩, hn⟩
    by_contra hyp
    obtain ⟨r, _, hrp, hrq⟩ := hG p hp q hq
    exact hn (hrp.2.2 y (hrq.1 hy) hyp i hi)

section
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

theorem acc_avoid {A U T : Set Y} {z : Y} (h : AccPt z (𝓟 A)) (hU : IsOpen U) (hz : z ∈ U)
    (hT : T.Finite) : ∃ y ∈ A, y ∈ U ∧ y ≠ z ∧ y ∉ T := by
  have ho : IsOpen (U ∩ (T \ {z})ᶜ) := hU.inter (hT.sdiff.isClosed.isOpen_compl)
  obtain ⟨y, ⟨⟨hy, hy'⟩, hA⟩, hne⟩ := accPt_iff_nhds.mp h _
    (ho.mem_nhds ⟨hz, fun h => h.2 rfl⟩)
  exact ⟨y, hA, hy, hne, fun ht => hy' ⟨ht, hne⟩⟩

theorem acc_closed {A C : Set Y} {z : Y} (h : AccPt z (𝓟 A)) (hC : IsClosed C)
    (hA : A ⊆ C) : z ∈ C := by
  by_contra hz
  obtain ⟨y, hy, hy', _⟩ := acc_avoid h hC.isOpen_compl hz finite_empty
  exact hy' (hA hy)

/-- An uncountable indexed family in an open set has an uncountable part in a closed subset. -/
theorem closed_part (hp : OMA.S_mo_330084.Perfect Y) {I : Type} {S : Set I} (hS : ¬ S.Countable)
    (x : I → Y) {W : Set Y} (hW : IsOpen W) (hx : ∀ i ∈ S, x i ∈ W) :
    ∃ C : Set Y, IsClosed C ∧ C ⊆ W ∧ ¬ {i ∈ S | x i ∈ C}.Countable := by
  obtain ⟨f, hf, he⟩ := isGδ_iff_eq_iInter_nat.mp (hp Wᶜ hW.isClosed_compl)
  by_contra! h
  apply hS
  refine (countable_iUnion fun n => h (f n)ᶜ (hf n).isClosed_compl ?_).mono ?_
  · rw [compl_subset_comm, he]
    exact iInter_subset _ _
  · intro i hi
    have : x i ∉ ⋂ n, f n := he ▸ (fun h => h (hx i hi))
    obtain ⟨n, hn⟩ := not_forall.mp (fun h => this (mem_iInter.mpr h))
    exact mem_iUnion.mpr ⟨n, hi, hn⟩

theorem spread (hc : CountablyCompact Y) (hp : OMA.S_mo_330084.Perfect Y) {I : Type} {L : Set I}
    (x : I → Y) (hinj : Function.Injective x) (U : I → Set Y) (hU : ∀ i ∈ L, IsOpen (U i))
    (hx : ∀ i ∈ L, x i ∈ U i) (hd : ∀ i ∈ L, ∀ j ∈ L, x j ∈ U i → j = i) : L.Countable := by
  by_contra hL
  obtain ⟨C, hC, hCW, hunc⟩ := closed_part hp hL x (isOpen_biUnion hU)
    (fun i hi => mem_biUnion hi (hx i hi))
  have hinf : {i ∈ L | x i ∈ C}.Infinite := fun h => hunc h.countable
  obtain ⟨z, hz⟩ := hc _ (hinf.image hinj.injOn)
  have hzC := acc_closed hz hC (by rintro _ ⟨i, hi, rfl⟩; exact hi.2)
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hCW hzC)
  obtain ⟨_, ⟨j, hj, rfl⟩, hjU, _, hjT⟩ := acc_avoid hz (hU i hi) hzi (finite_singleton (x i))
  exact hjT (congrArg x (hd i hi j hj.1 hjU))

theorem core (ma : MartinsAxiom) (ch : (ℵ₁ : Cardinal.{0}) < 𝔠)
    (hc : CountablyCompact Y) (hp : OMA.S_mo_330084.Perfect Y) (F : Set Y)
    (I : Type) [LinearOrder I] [WellFoundedLT I] (hI : #I = ℵ₁)
    (hcI : ∀ i : I, (Iio i).Countable) (x : I → Y) (V : I → Set Y)
    (hV : ∀ i, IsOpen (V i)) (hF : ∀ i, x i ∈ F) (hx : ∀ i, x i ∈ V i)
    (hsep : ∀ i j, i < j → x j ∉ closure (F ∩ V i)) : False := by
  classical
  have hsep' : ∀ i j, i < j → x j ∉ V i := fun i j h hv => hsep i j h (subset_closure ⟨hF j, hv⟩)
  have hne : ∀ i j, i < j → x i ≠ x j := fun i j h he => hsep' i j h (he ▸ hx i)
  have hinj : Function.Injective x := by
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (hne _ _ h')
    · exact h'
    · exact absurd h.symm (hne _ _ h')
  have hcI' : ∀ i : I, (Iic i).Countable := fun i => by
    rw [← Iio_insert]; exact (hcI i).insert i
  have hIunc : ¬ (univ : Set I).Countable := by
    intro h
    have h1 : #I ≤ ℵ₀ := by rw [← mk_univ]; exact h.le_aleph0
    rw [hI] at h1
    exact absurd h1 (not_le.mpr aleph0_lt_aleph_one)
  have unb : ∀ S : Set I, ¬ S.Countable → ∀ i, ∃ j ∈ S, i < j := by
    intro S hS i
    by_contra! h
    exact hS ((hcI' i).mono h)
  obtain ⟨C, hC, hCW, hS⟩ := closed_part hp hIunc x (isOpen_iUnion hV)
    (fun i _ => mem_iUnion.mpr ⟨i, hx i⟩)
  set S := {i ∈ (univ : Set I) | x i ∈ C} with hSdef
  -- A countable initial part of the sequence is dense in the sequence.
  have hdense : ∃ g : I, ∀ i ∈ S, x i ∈ closure (x '' {j | j ∈ S ∧ j < g}) := by
    by_contra! hno
    let L := {i | i ∈ S ∧ x i ∉ closure (x '' {j | j ∈ S ∧ j < i})}
    have hL : L.Countable := by
      refine spread hc hp x hinj (fun i => V i ∩ (closure (x '' {j | j ∈ S ∧ j < i}))ᶜ)
        (fun i _ => (hV i).inter isClosed_closure.isOpen_compl) (fun i hi => ⟨hx i, hi.2⟩) ?_
      rintro i hi j hj ⟨h1, h2⟩
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h1 (hsep' i j h')
      · exact h'.symm
      · exact (h2 (subset_closure ⟨j, ⟨hj.1, h'⟩, rfl⟩)).elim
    apply hIunc
    refine (hL.biUnion fun i _ => hcI' i).mono ?_
    intro g _
    obtain ⟨i, ⟨hiS, hi⟩, hmin⟩ := wellFounded_lt.has_min
      {i | i ∈ S ∧ x i ∉ closure (x '' {j | j ∈ S ∧ j < g})} (hno g)
    have hgi : g ≤ i := by
      by_contra h
      exact hi (subset_closure (mem_image_of_mem x ⟨hiS, not_le.mp h⟩))
    refine mem_iUnion₂.mpr ⟨i, ⟨hiS, fun h => hi ?_⟩, hgi⟩
    refine closure_minimal ?_ isClosed_closure h
    rintro _ ⟨j, ⟨hjS, hji⟩, rfl⟩
    by_contra hj
    exact hmin j ⟨hjS, hj⟩ hji
  obtain ⟨g, hg⟩ := hdense
  have : Nonempty I := ⟨g⟩
  have : Countable {j | j ∈ S ∧ j < g} := ((hcI g).mono fun j hj => hj.2).to_subtype
  obtain ⟨E, hE, hEO⟩ := pseudo ma ch {j | j ∈ S ∧ j < g} I hI.le
    (fun i => {j | x j.1 ∉ closure (F ∩ V i)}) (by
      intro B hfin
      obtain ⟨b, hb⟩ : ∃ b : I, ∀ i ∈ insert g B, i ≤ b := (insert g B).exists_le
      obtain ⟨k, hkS, hk⟩ := unb S hS b
      have ho : IsOpen ((⋂ i ∈ B, (closure (F ∩ V i))ᶜ) ∩
          ((fun j : {j | j ∈ S ∧ j < g} => x j.1) ''
            {n | ∀ i ∈ B, n ∈ {j : {j | j ∈ S ∧ j < g} | x j.1 ∉ closure (F ∩ V i)}})ᶜ) :=
        (isOpen_biInter_finset fun i _ => isClosed_closure.isOpen_compl).inter
          (hfin.image _).isClosed.isOpen_compl
      obtain ⟨_, ⟨h1, h2⟩, ⟨j, hj, rfl⟩⟩ := mem_closure_iff.mp (hg k hkS) _ ho (by
        refine ⟨mem_iInter₂.mpr fun i hi =>
          hsep i k ((hb i (Finset.mem_insert_of_mem hi)).trans_lt hk), ?_⟩
        rintro ⟨j, _, hj⟩
        exact hne j.1 k (j.2.2.trans_le ((hb g (Finset.mem_insert_self _ _)).trans hk.le)) hj)
      exact h2 ⟨⟨j, hj⟩, fun i hi => mem_iInter₂.mp h1 i hi, rfl⟩)
  obtain ⟨z, hz⟩ := hc _ (hE.image (f := fun j => x j.1)
    (fun a _ b _ h => Subtype.ext (hinj h)))
  have hzC := acc_closed hz hC (by rintro _ ⟨j, _, rfl⟩; exact j.2.1.2)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hCW hzC)
  obtain ⟨_, ⟨j, hj, rfl⟩, hjV, _, hjT⟩ := acc_avoid hz (hV i) hi
    ((hEO i).image (fun j => x j.1))
  exact hjT ⟨j, ⟨hj, fun h => h (subset_closure ⟨hF _, hjV⟩)⟩, rfl⟩

end

end OMA.P_mo_330084_R1_H1

open OMA.S_mo_330084 Set Filter Topology Cardinal in
theorem OMA.solution : OMA.R_mo_330084_R1.H1 := by
  classical
  intro ma ch Y _ _ hc hp F _ A hA hcov
  by_contra! hno
  have step : ∀ B : Set (Set Y), ∃ q : Y × Set Y, B ⊆ A → B.Countable →
      q.1 ∈ F ∧ q.2 ∈ A ∧ q.1 ∈ q.2 ∧ ∀ W ∈ B, q.1 ∉ closure (F ∩ W) := by
    intro B
    by_cases h : B ⊆ A ∧ B.Countable
    · obtain ⟨y, hy, hn⟩ := not_subset.mp (hno B h.1 h.2)
      obtain ⟨V, hV, hyV⟩ := hcov hy
      exact ⟨(y, V), fun _ _ => ⟨hy, hV, hyV, fun W hW hc => hn (mem_biUnion hW hc)⟩⟩
    · have hne : Nonempty Y := by
        obtain ⟨y, _⟩ := not_subset.mp (hno ∅ (empty_subset _) countable_empty)
        exact ⟨y⟩
      exact ⟨(hne.some, ∅), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose q hq using step
  let I := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hcI : ∀ i : I, (Iio i).Countable := fun i => by
    rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
    apply lt_of_lt_of_eq _ (show #I = ℵ₁ from mk_ord_toType _)
    apply mk_Iio_lt
    simp [I]
  let f : I → Y × Set Y := wellFounded_lt.fix
    (fun i r => q {W | ∃ j, ∃ h : j < i, W = (r j h).2})
  have hf : ∀ i, f i = q {W | ∃ j, ∃ _ : j < i, W = (f j).2} := fun i =>
    wellFounded_lt.fix_eq _ i
  have hcount : ∀ i, {W | ∃ j, ∃ _ : j < i, W = (f j).2}.Countable := fun i =>
    ((hcI i).image (fun j => (f j).2)).mono (by
      rintro _ ⟨j, h, rfl⟩; exact ⟨j, h, rfl⟩)
  have hmem : ∀ i, (f i).2 ∈ A := by
    intro i
    refine wellFounded_lt.induction (C := fun i => (f i).2 ∈ A) i ?_
    intro i ih
    rw [hf i]
    exact (hq _ (by rintro _ ⟨j, h, rfl⟩; exact ih j h) (hcount i)).2.1
  have key : ∀ i, (f i).1 ∈ F ∧ (f i).2 ∈ A ∧ (f i).1 ∈ (f i).2 ∧
      ∀ W ∈ {W | ∃ j, ∃ _ : j < i, W = (f j).2}, (f i).1 ∉ closure (F ∩ W) := by
    intro i
    have h := hq _ (by rintro _ ⟨j, _, rfl⟩; exact hmem j) (hcount i)
    rw [← hf i] at h
    exact h
  exact OMA.P_mo_330084_R1_H1.core ma ch hc hp F I (by simp [I]) hcI
    (fun i => (f i).1) (fun i => (f i).2) (fun i => hA _ (hmem i)) (fun i => (key i).1)
    (fun i => (key i).2.2.1) (fun i j h => (key j).2.2.2 _ ⟨i, h, rfl⟩)
