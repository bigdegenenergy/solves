import OMAStatements.S_mo_140312_c3

/-!
Proof of `OMA.S_mo_140312_c3.main`.

Construction:
- For any strictly increasing sequence `s : ℕ → Cardinal.{u}` of uncountable regular cardinals,
  we form the Tychonoff Miscenko subspace `Miscenko s` of `∀ n : ℕ, ((s n).ord + 1).ToType`
  consisting of tuples eventually strictly below the top element. We show `Miscenko s` is
  `T35Space`, linearly Lindelof (via Tychonoff compactness of initial-segment boxes), and has
  Lindelof degree `⨆ n, s n`.
- For any limit cardinal `κ` of uncountable cofinality, we form the one-point extension
  `OnePointSum` of a disjoint family of Miscenko spaces with Lindelof degrees cofinal below `κ`.
  We show it is `T35Space`, linearly Lindelof, and has Lindelof degree `κ`.
- Combined with `PUnit` for `ℵ₀` and the general necessity proof that any linearly Lindelof
  topological space has limit Lindelof degree, this settles all four conjuncts of `main`.
-/

open Cardinal Ordinal Set

namespace OMA.P_mo_140312_c3

universe u

open OMA.S_mo_140312_c3

/-! ### Basic Lindelof degree lemmas -/

def HasSubcoverBound (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
    ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ κ

theorem hasSubcoverBound_mono {X : Type u} [TopologicalSpace X] {κ μ : Cardinal.{u}}
    (hκ : HasSubcoverBound X κ) (h : κ ≤ μ) : HasSubcoverBound X μ := by
  intro C hopen hcov
  obtain ⟨S, hSC, hScov, hS⟩ := hκ C hopen hcov
  exact ⟨S, hSC, hScov, hS.trans h⟩

theorem hasSubcoverBound_max_mk (X : Type u) [TopologicalSpace X] :
    HasSubcoverBound X (max ℵ₀ (Cardinal.mk X)) := by
  intro C _ hcov
  have hx : ∀ x : X, ∃ U ∈ C, x ∈ U := by
    intro x
    have : x ∈ ⋃₀ C := by rw [hcov]; trivial
    exact Set.mem_sUnion.mp this
  choose f hfC hxf using hx
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hfC x
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨f x, ⟨x, rfl⟩, hxf x⟩
  · exact Cardinal.mk_range_le.trans (le_max_right _ _)

theorem lindelofDegree_mem (X : Type u) [TopologicalSpace X] :
    ℵ₀ ≤ lindelofDegree X ∧ HasSubcoverBound X (lindelofDegree X) := by
  let B : Set Cardinal.{u} := {κ | ℵ₀ ≤ κ ∧ HasSubcoverBound X κ}
  have hne : B.Nonempty := ⟨max ℵ₀ (Cardinal.mk X), le_max_left _ _, hasSubcoverBound_max_mk X⟩
  exact csInf_mem hne

theorem lindelofDegree_le {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}}
    (hinf : ℵ₀ ≤ κ) (hκ : HasSubcoverBound X κ) : lindelofDegree X ≤ κ :=
  csInf_le (OrderBot.bddBelow _) ⟨hinf, hκ⟩

theorem le_lindelofDegree {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}}
    (h : ∀ μ < κ, ¬ HasSubcoverBound X μ) : κ ≤ lindelofDegree X := by
  by_contra hlt
  push Not at hlt
  exact h (lindelofDegree X) hlt (lindelofDegree_mem X).2

theorem hasSubcoverBound_of_basis {X : Type u} [TopologicalSpace X]
    {B : Set (Set X)} (hB : TopologicalSpace.IsTopologicalBasis B)
    {κ : Cardinal.{u}} (hκ : Cardinal.mk B ≤ κ) : HasSubcoverBound X κ := by
  intro C hopen hcov
  let G : Set (Set X) := {V ∈ B | ∃ U ∈ C, V ⊆ U}
  have hex : ∀ V : G, ∃ U ∈ C, V.val ⊆ U := fun V => V.property.2
  choose f hfC hVf using hex
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · rintro _ ⟨V, rfl⟩
    exact hfC V
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃₀ C := by rw [hcov]; trivial
    obtain ⟨U, hUC, hxU⟩ := Set.mem_sUnion.mp hx
    obtain ⟨V, hVB, hxV, hVU⟩ := hB.exists_subset_of_mem_open hxU (hopen U hUC)
    let v : G := ⟨V, hVB, U, hUC, hVU⟩
    exact ⟨f v, ⟨v, rfl⟩, hVf v hxV⟩
  · calc
      Cardinal.mk (Set.range f) ≤ Cardinal.mk G := Cardinal.mk_range_le
      _ ≤ Cardinal.mk B := Cardinal.mk_le_mk_of_subset (fun _ h => h.1)
      _ ≤ κ := hκ

theorem mk_union_cof {Y : Type u} {S T : Set Y}
    (hS : (Cardinal.mk S).ord.cof ≤ ℵ₀) (hT : (Cardinal.mk T).ord.cof ≤ ℵ₀) :
    (Cardinal.mk (S ∪ T : Set Y)).ord.cof ≤ ℵ₀ := by
  by_cases h : ℵ₀ ≤ max (Cardinal.mk S) (Cardinal.mk T)
  · have hadd : Cardinal.mk S + Cardinal.mk T = max (Cardinal.mk S) (Cardinal.mk T) := by
      rcases le_total (Cardinal.mk S) (Cardinal.mk T) with hs | ht
      · rw [max_eq_right hs] at h
        exact Cardinal.add_eq_max' h
      · rw [max_eq_left ht] at h
        exact Cardinal.add_eq_max h
    have heq : Cardinal.mk (S ∪ T : Set Y) = max (Cardinal.mk S) (Cardinal.mk T) :=
      ((Cardinal.mk_union_le S T).trans_eq hadd).antisymm
        (max_le (Cardinal.mk_le_mk_of_subset Set.subset_union_left)
          (Cardinal.mk_le_mk_of_subset Set.subset_union_right))
    rw [heq]
    rcases le_total (Cardinal.mk S) (Cardinal.mk T) with hs | ht
    · simpa only [max_eq_right hs] using hT
    · simpa only [max_eq_left ht] using hS
  · apply (Ordinal.cof_ord_le _).trans
    apply (Cardinal.mk_union_le S T).trans
    have hh := (not_le.mp h).le
    simpa only [Cardinal.add_eq_self (le_refl ℵ₀)] using
      add_le_add ((le_max_left _ _).trans hh) ((le_max_right _ _).trans hh)

theorem mk_union_bound {Y : Type u} {S T : Set Y} {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hS : Cardinal.mk S ≤ a) (hT : Cardinal.mk T ≤ a) :
    Cardinal.mk (S ∪ T : Set Y) ≤ a :=
  (Cardinal.mk_union_le S T).trans ((add_le_add hS hT).trans_eq (Cardinal.add_eq_self ha))

/-! ### Part 4: Necessity (every linearly Lindelof space has limit Lindelof degree) -/

theorem isSuccLimit_lindelofDegree (X : Type u) [TopologicalSpace X]
    (hLL : IsLinearlyLindelof X) : Order.IsSuccLimit (lindelofDegree X) := by
  have hmem := lindelofDegree_mem X
  have hne : lindelofDegree X ≠ 0 := by
    intro h0
    rw [h0] at hmem
    exact (not_le_of_gt Cardinal.aleph0_pos) hmem.1
  rw [Cardinal.isSuccLimit_iff]
  refine ⟨hne, ?_⟩
  rw [Order.isSuccPrelimit_iff_succ_lt]
  intro a ha
  by_contra hns
  have hle : lindelofDegree X ≤ Order.succ a := not_lt.mp hns
  have hge : Order.succ a ≤ lindelofDegree X := Order.succ_le_of_lt ha
  have heq : lindelofDegree X = Order.succ a := le_antisymm hle hge
  have ha_inf : ℵ₀ ≤ a := by
    by_contra hfin
    push Not at hfin
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hfin
    have hsucc_lt : Order.succ (n : Cardinal.{u}) < ℵ₀ := by
      have : Order.succ (n : Cardinal.{u}) = ((n + 1 : ℕ) : Cardinal.{u}) := by
        rw [Cardinal.succ_natCast, Nat.cast_add, Nat.cast_one]
      rw [this]
      exact Cardinal.natCast_lt_aleph0
    exact (not_lt_of_ge (heq ▸ hmem.1)) hsucc_lt
  have hnot : ¬ HasSubcoverBound X a := by
    intro hba
    exact (not_le_of_gt ha) (lindelofDegree_le ha_inf hba)
  unfold HasSubcoverBound at hnot
  push Not at hnot
  obtain ⟨C, hCopen, hCcov, hCno⟩ := hnot
  obtain ⟨S₀, hS₀C, hS₀cov, hS₀card⟩ := hmem.2 C hCopen hCcov
  obtain ⟨S, hSS₀, hScov, hScof⟩ :=
    hLL S₀ (fun U hU => hCopen U (hS₀C hU)) hS₀cov
  have hSC : S ⊆ C := hSS₀.trans hS₀C
  have hSgt : a < Cardinal.mk S := hCno S hSC hScov
  have hSge : Order.succ a ≤ Cardinal.mk S := Order.succ_le_of_lt hSgt
  have hSle : Cardinal.mk S ≤ Order.succ a :=
    (Cardinal.mk_le_mk_of_subset hSS₀).trans (hS₀card.trans heq.le)
  have hSeq : Cardinal.mk S = Order.succ a := le_antisymm hSle hSge
  have hreg : (Order.succ a).IsRegular := Cardinal.isRegular_succ ha_inf
  have hcof_eq : (Cardinal.mk S).ord.cof = Order.succ a := by
    rw [hSeq, hreg.cof_ord]
  have hlt_succ : ℵ₀ < Order.succ a := lt_of_le_of_lt ha_inf (Order.lt_succ a)
  exact (not_lt_of_ge hScof) (hcof_eq ▸ hlt_succ)

/-! ### Ordinal helper lemmas -/

theorem mk_finset_le_of_infinite_bound {α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hα : Cardinal.mk α ≤ κ) : Cardinal.mk (Finset α) ≤ κ := by
  by_cases hinf : Infinite α
  · rw [Cardinal.mk_finset_of_infinite]
    exact hα
  · rw [not_infinite_iff_finite] at hinf
    have : Finite α := hinf
    exact (Cardinal.lt_aleph0_of_finite (Finset α)).le.trans hκ

theorem ord_isSuccLimit_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Order.IsSuccLimit κ.ord := by
  obtain ⟨o, rfl⟩ := Cardinal.mem_range_aleph_iff.mpr hκ
  rw [Cardinal.ord_aleph]
  exact Cardinal.isSuccLimit_omega o

theorem toType_le_iff {o : Ordinal.{u}} {x y : o.ToType} :
    x ≤ y ↔ x.toOrd.val ≤ y.toOrd.val :=
  (Ordinal.ToType.mk.symm.le_iff_le).symm

theorem toType_lt_iff {o : Ordinal.{u}} {x y : o.ToType} :
    x < y ↔ x.toOrd.val < y.toOrd.val :=
  (Ordinal.ToType.mk.symm.lt_iff_lt).symm

theorem iSup_nat_lt_of_lt_cof_card {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ.ord.cof) (f : ℕ → Cardinal.{u}) (hf : ∀ n, f n < κ) :
    ⨆ n : ℕ, f n < κ := by
  have hord : ⨆ n : ℕ, (f n).ord < κ.ord := by
    apply Ordinal.lift_iSup_lt_of_lt_cof
    · simpa using hκ
    · exact fun n => Cardinal.ord_lt_ord.mpr (hf n)
  have hle : ⨆ n : ℕ, f n ≤ (⨆ n : ℕ, (f n).ord).card := by
    apply ciSup_le'
    intro n
    calc
      f n = (f n).ord.card := (Cardinal.card_ord (f n)).symm
      _ ≤ (⨆ m : ℕ, (f m).ord).card :=
        Ordinal.card_le_card (le_ciSup Ordinal.bddAbove_of_small n)
  exact lt_of_le_of_lt hle (Cardinal.lt_ord.mp hord)

/-! ### Miscenko space for a strictly increasing sequence of uncountable regular cardinals -/

structure Factor (s : ℕ → Cardinal.{u}) (n : ℕ) where
  val : ((s n).ord + 1).ToType

namespace Factor

variable {s : ℕ → Cardinal.{u}} {n : ℕ}

def equiv (s : ℕ → Cardinal.{u}) (n : ℕ) : Factor s n ≃ ((s n).ord + 1).ToType where
  toFun := Factor.val
  invFun := Factor.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : LinearOrder (Factor s n) :=
  LinearOrder.lift' Factor.val (fun x y h => by cases x; cases y; cases h; rfl)

instance : WellFoundedLT (Factor s n) :=
  ⟨InvImage.wf Factor.val (wellFoundedLT_toType ((s n).ord + 1)).wf⟩

noncomputable instance instTopologicalSpace : TopologicalSpace (Factor s n) :=
  Preorder.topology (Factor s n)

instance : OrderTopology (Factor s n) := ⟨rfl⟩

noncomputable def toOrd (x : Factor s n) : Ordinal.{u} := x.val.toOrd.val

theorem toOrd_lt (x : Factor s n) : x.toOrd < (s n).ord + 1 := x.val.toOrd.property

theorem lt_iff_toOrd_lt {x y : Factor s n} : x < y ↔ x.toOrd < y.toOrd :=
  toType_lt_iff

theorem le_iff_toOrd_le {x y : Factor s n} : x ≤ y ↔ x.toOrd ≤ y.toOrd :=
  toType_le_iff

theorem toOrd_strictMono : StrictMono (toOrd (s := s) (n := n)) :=
  fun _ _ h => lt_iff_toOrd_lt.mp h

noncomputable def ofOrd (o : Ordinal.{u}) (ho : o < (s n).ord + 1) : Factor s n :=
  ⟨Ordinal.ToType.mk ⟨o, ho⟩⟩

theorem toOrd_ofOrd (o : Ordinal.{u}) (ho : o < (s n).ord + 1) :
    (ofOrd (s := s) (n := n) o ho).toOrd = o := by
  simp [ofOrd, toOrd]

noncomputable def topPt (s : ℕ → Cardinal.{u}) (n : ℕ) : Factor s n :=
  ofOrd (s n).ord (Order.lt_succ (s n).ord)

theorem toOrd_topPt : (topPt s n).toOrd = (s n).ord :=
  toOrd_ofOrd (s n).ord (Order.lt_succ (s n).ord)

theorem le_topPt (x : Factor s n) : x ≤ topPt s n := by
  rw [le_iff_toOrd_le, toOrd_topPt]
  have hlt : x.toOrd < Order.succ (s n).ord := by
    rw [Order.succ_eq_add_one]
    exact x.toOrd_lt
  exact Order.lt_succ_iff.mp hlt

theorem lt_topPt_iff {x : Factor s n} : x < topPt s n ↔ x.toOrd < (s n).ord := by
  rw [lt_iff_toOrd_lt, toOrd_topPt]

theorem mk_eq (hgt : ℵ₀ ≤ s n) : Cardinal.mk (Factor s n) = s n := by
  rw [Cardinal.mk_congr (equiv s n), Cardinal.mk_toType, Ordinal.card_add, Ordinal.card_one,
    Cardinal.card_ord]
  exact Cardinal.add_one_eq hgt

noncomputable instance : OrderBot (Factor s n) where
  bot := ofOrd 0 (by
    rw [← Order.succ_eq_add_one]
    exact lt_of_le_of_lt zero_le (Order.lt_succ (s n).ord))
  bot_le x := by
    rw [le_iff_toOrd_le, toOrd_ofOrd]
    exact zero_le

theorem isCompact_Iic (b : Factor s n) : IsCompact (Set.Iic b) := by
  let : ConditionallyCompleteLinearOrderBot (Factor s n) :=
    WellFoundedLT.conditionallyCompleteLinearOrderBot (Factor s n)
  rw [← Set.Icc_bot]
  exact ConditionallyCompleteLinearOrder.isCompact_Icc ⊥ b

instance t35Space : T35Space (Factor s n) := by
  have : T5Space (Factor s n) := OrderTopology.t5Space
  infer_instance

theorem isOpen_Iic_of_lt_topPt {a : Factor s n} (ha : a < topPt s n) :
    IsOpen (Set.Iic a) := by
  have hsucc : a.toOrd + 1 < (s n).ord + 1 := by
    simpa only [← Order.succ_eq_add_one] using Order.succ_lt_succ (lt_topPt_iff.mp ha)
  let b : Factor s n := ofOrd (a.toOrd + 1) hsucc
  have heq : Set.Iic a = Set.Iio b := by
    ext x
    simp only [Set.mem_Iic, Set.mem_Iio, le_iff_toOrd_le, lt_iff_toOrd_lt, b, toOrd_ofOrd]
    simpa only [← Order.succ_eq_add_one] using (Order.lt_succ_iff (a := x.toOrd) (b := a.toOrd)).symm
  rw [heq]
  exact isOpen_Iio

end Factor

abbrev Miscenko (s : ℕ → Cardinal.{u}) : Type u :=
  { x : ∀ n : ℕ, Factor s n // ∃ m : ℕ, ∀ n ≥ m, x n < Factor.topPt s n }

theorem t35Space_miscenko (s : ℕ → Cardinal.{u}) : T35Space (Miscenko s) :=
  inferInstance

noncomputable def seqSup (s : ℕ → Cardinal.{u}) : Cardinal.{u} := ⨆ n : ℕ, s n

theorem le_seqSup (s : ℕ → Cardinal.{u}) (n : ℕ) : s n ≤ seqSup s :=
  le_ciSup Cardinal.bddAbove_of_small n

theorem lt_seqSup_iff {s : ℕ → Cardinal.{u}} {μ : Cardinal.{u}} :
    μ < seqSup s ↔ ∃ n : ℕ, μ < s n :=
  lt_ciSup_iff Cardinal.bddAbove_of_small

theorem seqSup_cof_le (s : ℕ → Cardinal.{u}) (hmono : StrictMono s) :
    (seqSup s).ord.cof ≤ ℵ₀ := by
  have hlt : ∀ n : ℕ, s n < seqSup s := fun n =>
    lt_of_lt_of_le (hmono (Nat.lt_succ_self n)) (le_seqSup s (n + 1))
  by_contra hgt
  push Not at hgt
  exact (lt_irrefl (seqSup s)) (iSup_nat_lt_of_lt_cof_card hgt s hlt)

theorem factor_basis_mk (s : ℕ → Cardinal.{u}) (hgt : ∀ n, ℵ₀ < s n) (n : ℕ) :
    ∃ T : Set (Set (Factor s n)),
      TopologicalSpace.IsTopologicalBasis T ∧ Cardinal.mk T ≤ s n := by
  let S : Set (Set (Factor s n)) := { U | ∃ a : Factor s n, U = Set.Ioi a ∨ U = Set.Iio a }
  let T : Set (Set (Factor s n)) := (fun f => ⋂₀ f) '' { f : Set (Set (Factor s n)) | f.Finite ∧ f ⊆ S }
  have hT : TopologicalSpace.IsTopologicalBasis T :=
    TopologicalSpace.isTopologicalBasis_of_subbasis OrderTopology.topology_eq_generate_intervals
  refine ⟨T, hT, ?_⟩
  let g : Factor s n ⊕ Factor s n → Set (Factor s n) :=
    Sum.elim Set.Ioi Set.Iio
  have hSsub : S ⊆ Set.range g := by
    rintro U ⟨a, rfl | rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr a, rfl⟩
  let eval : Finset (Factor s n ⊕ Factor s n) → Set (Factor s n) :=
    fun E => ⋂ e ∈ E, g e
  have hTsub : T ⊆ Set.range eval := by
    rintro _ ⟨f, ⟨hf_fin, hfS⟩, rfl⟩
    classical
    have hex : ∀ U : f, ∃ e : Factor s n ⊕ Factor s n, g e = U.val :=
      fun U => hSsub (hfS U.property)
    choose e he using hex
    have : Fintype f := hf_fin.fintype
    refine ⟨Finset.univ.image e, ?_⟩
    ext x
    simp only [eval, Set.mem_iInter, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_sInter]
    constructor
    · intro hx U hUf
      have hUeq : g (e ⟨U, hUf⟩) = U := he ⟨U, hUf⟩
      rw [← hUeq]
      exact hx (e ⟨U, hUf⟩) ⟨⟨U, hUf⟩, rfl⟩
    · rintro hx _ ⟨U, rfl⟩
      rw [he U]
      exact hx U.val U.property
  have hsn : ℵ₀ ≤ s n := (hgt n).le
  have hmk_sum : Cardinal.mk (Factor s n ⊕ Factor s n) ≤ s n := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Factor.mk_eq hsn, Cardinal.add_eq_self hsn]
  calc
    Cardinal.mk T ≤ Cardinal.mk (Set.range eval) := Cardinal.mk_le_mk_of_subset hTsub
    _ ≤ Cardinal.mk (Finset (Factor s n ⊕ Factor s n)) := Cardinal.mk_range_le
    _ ≤ s n := mk_finset_le_of_infinite_bound hsn hmk_sum

theorem hasSubcoverBound_miscenko (s : ℕ → Cardinal.{u}) (hgt : ∀ n, ℵ₀ < s n) :
    HasSubcoverBound (Miscenko s) (seqSup s) := by
  choose T hTbasis hTmk using factor_basis_mk s hgt
  let Bpi : Set (Set (∀ n : ℕ, Factor s n)) :=
    { W | ∃ (U : ∀ n, Set (Factor s n)) (G : Finset ℕ),
      (∀ n, n ∈ G → U n ∈ T n) ∧ W = (G : Set ℕ).pi U }
  have hBpi : TopologicalSpace.IsTopologicalBasis Bpi := isTopologicalBasis_pi hTbasis
  let BM : Set (Set (Miscenko s)) := Set.preimage (Subtype.val (p := fun x : ∀ n, Factor s n =>
    ∃ m : ℕ, ∀ n ≥ m, x n < Factor.topPt s n)) '' Bpi
  have hBM : TopologicalSpace.IsTopologicalBasis BM := isTopologicalBasis_subtype hBpi _
  apply hasSubcoverBound_of_basis hBM
  let eval : Finset (Σ n : ℕ, T n) → Set (∀ n : ℕ, Factor s n) :=
    fun E => ⋂ p ∈ E, (fun x : ∀ n, Factor s n => x p.1) ⁻¹' p.2.val
  have hBpi_sub : Bpi ⊆ Set.range eval := by
    rintro W ⟨U, G, hUG, rfl⟩
    classical
    let E : Finset (Σ n : ℕ, T n) :=
      G.attach.image (fun n => ⟨n.val, ⟨U n.val, hUG n.val n.property⟩⟩)
    refine ⟨E, ?_⟩
    ext x
    simp only [eval, E, Set.mem_iInter, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro hx n hn
      exact hx ⟨n, ⟨U n, hUG n hn⟩⟩ ⟨n, hn, rfl⟩
    · rintro hx _ ⟨n, hn, rfl⟩
      exact hx n hn
  have hlam : ℵ₀ ≤ seqSup s := (hgt 0).le.trans (le_seqSup s 0)
  have hmk_sig : Cardinal.mk (Σ n : ℕ, T n) ≤ seqSup s := by
    rw [Cardinal.mk_sigma]
    calc
      Cardinal.sum (fun n : ℕ => Cardinal.mk (T n))
          ≤ Cardinal.sum (fun _ : ℕ => seqSup s) :=
        Cardinal.sum_le_sum _ _ (fun n => (hTmk n).trans (le_seqSup s n))
      _ = Cardinal.lift.{u} (Cardinal.mk ℕ) * Cardinal.lift.{0} (seqSup s) := Cardinal.sum_const _ _
      _ = ℵ₀ * seqSup s := by simp
      _ = seqSup s := Cardinal.mul_eq_right hlam hlam (Cardinal.aleph0_ne_zero)
  calc
    Cardinal.mk BM ≤ Cardinal.mk Bpi := Cardinal.mk_image_le
    _ ≤ Cardinal.mk (Set.range eval) := Cardinal.mk_le_mk_of_subset hBpi_sub
    _ ≤ Cardinal.mk (Finset (Σ n : ℕ, T n)) := Cardinal.mk_range_le
    _ ≤ seqSup s := mk_finset_le_of_infinite_bound hlam hmk_sig

theorem not_hasSubcoverBound_miscenko (s : ℕ → Cardinal.{u})
    (hgt : ∀ n, ℵ₀ < s n) (hreg : ∀ n, (s n).IsRegular) (hmono : StrictMono s)
    {μ : Cardinal.{u}} (hμ : μ < seqSup s) :
    ¬ HasSubcoverBound (Miscenko s) μ := by
  intro hbound
  let V : (n : ℕ) → (a : Factor s n) → Set (Miscenko s) :=
    fun n a => { x | x.val n ≤ a }
  let C : Set (Set (Miscenko s)) :=
    { W | ∃ (n : ℕ) (a : Factor s n), a < Factor.topPt s n ∧ W = V n a }
  have hCopen : ∀ W ∈ C, IsOpen W := by
    rintro W ⟨n, a, ha, rfl⟩
    have hcont : Continuous (fun x : Miscenko s => x.val n) :=
      (continuous_apply n).comp continuous_subtype_val
    exact (Factor.isOpen_Iic_of_lt_topPt ha).preimage hcont
  have hCcov : ⋃₀ C = Set.univ := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := x.property
    exact ⟨V m (x.val m), ⟨m, x.val m, hm m le_rfl, rfl⟩, show x.val m ≤ x.val m from le_rfl⟩
  obtain ⟨S, hSC, hScov, hScard⟩ := hbound C hCopen hCcov
  have hSlt : Cardinal.mk S < seqSup s := lt_of_le_of_lt hScard hμ
  obtain ⟨m, hm⟩ := lt_seqSup_iff.mp hSlt
  have hex : ∀ W : S, ∃ (n : ℕ) (a : Factor s n), a < Factor.topPt s n ∧ W.val = V n a :=
    fun W => hSC W.property
  choose nW aW haW hWeq using hex
  have hlim : ∀ n, Order.IsSuccLimit (s n).ord :=
    fun n => ord_isSuccLimit_of_aleph0_le (hgt n).le
  have hγ_lt : ∀ n ≥ m, (⨆ W : S, if h : nW W = n then (aW W).toOrd + 1 else 0) < (s n).ord := by
    intro n hn
    apply Ordinal.iSup_lt_of_lt_cof
    · rw [(hreg n).cof_ord]
      exact lt_of_lt_of_le hm (hmono.monotone hn)
    · intro W
      split_ifs with h
      · subst h
        exact (hlim (nW W)).add_one_lt (Factor.lt_topPt_iff.mp (haW W))
      · exact (hlim n).bot_lt
  let x : ∀ n : ℕ, Factor s n := fun n =>
    if hn : m ≤ n then
      Factor.ofOrd (⨆ W : S, if h : nW W = n then (aW W).toOrd + 1 else 0)
        ((hγ_lt n hn).trans (Order.lt_succ (s n).ord))
    else
      Factor.topPt s n
  have hxM : ∃ k : ℕ, ∀ n ≥ k, x n < Factor.topPt s n := by
    refine ⟨m, fun n hn => ?_⟩
    simp only [x, dif_pos hn, Factor.lt_topPt_iff, Factor.toOrd_ofOrd]
    exact hγ_lt n hn
  let pt : Miscenko s := ⟨x, hxM⟩
  have hpt : pt ∈ ⋃₀ S := by rw [hScov]; trivial
  obtain ⟨W, hWS, hptW⟩ := Set.mem_sUnion.mp hpt
  let w : S := ⟨W, hWS⟩
  have hptV : pt ∈ V (nW w) (aW w) := by
    have := hWeq w
    exact this ▸ hptW
  have hle : x (nW w) ≤ aW w := hptV
  by_cases hn : m ≤ nW w
  · simp only [x, dif_pos hn, Factor.le_iff_toOrd_le, Factor.toOrd_ofOrd] at hle
    have hlt1 : (aW w).toOrd < (aW w).toOrd + 1 := Order.lt_succ _
    have hle2 : (aW w).toOrd + 1 ≤
        ⨆ u : S, if h : nW u = nW w then (aW u).toOrd + 1 else 0 := by
      have hterm : (if h : nW w = nW w then (aW w).toOrd + 1 else 0) = (aW w).toOrd + 1 := by
        simp
      rw [← hterm]
      exact le_ciSup Ordinal.bddAbove_of_small w
    exact (not_lt_of_ge hle) (lt_of_lt_of_le hlt1 hle2)
  · simp only [x, dif_neg hn] at hle
    exact (not_lt_of_ge hle) (haW w)

theorem lindelofDegree_miscenko (s : ℕ → Cardinal.{u})
    (hgt : ∀ n, ℵ₀ < s n) (hreg : ∀ n, (s n).IsRegular) (hmono : StrictMono s) :
    lindelofDegree (Miscenko s) = seqSup s :=
  le_antisymm
    (lindelofDegree_le ((hgt 0).le.trans (le_seqSup s 0)) (hasSubcoverBound_miscenko s hgt))
    (le_lindelofDegree (fun _ hμ => not_hasSubcoverBound_miscenko s hgt hreg hmono hμ))

theorem isLinearlyLindelof_miscenko (s : ℕ → Cardinal.{u})
    (hgt : ∀ n, ℵ₀ < s n) (hreg : ∀ n, (s n).IsRegular) (hmono : StrictMono s) :
    IsLinearlyLindelof (Miscenko s) := by
  intro C hCopen hCcov
  let A : Set Cardinal.{u} := { c | ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S = c }
  have hAne : A.Nonempty := ⟨Cardinal.mk C, C, Subset.rfl, hCcov, rfl⟩
  let θ : Cardinal.{u} := sInf A
  obtain ⟨S, hSC, hScov, hScard⟩ := csInf_mem hAne
  refine ⟨S, hSC, hScov, ?_⟩
  rw [hScard]
  by_contra hcof_gt
  push Not at hcof_gt
  let μ : Cardinal.{u} := θ.ord.cof
  have hμ_gt : ℵ₀ < μ := hcof_gt
  have hθ_ge : ℵ₀ < θ := lt_of_lt_of_le hμ_gt (Ordinal.cof_ord_le θ)
  have hθ_lim : Order.IsSuccLimit θ.ord := ord_isSuccLimit_of_aleph0_le hθ_ge.le
  have hμ_reg : μ.IsRegular := Cardinal.isRegular_cof hθ_lim
  have hθ_le_lam : θ ≤ seqSup s := by
    obtain ⟨S₀, hS₀C, hS₀cov, hS₀card⟩ := hasSubcoverBound_miscenko s hgt C hCopen hCcov
    exact (csInf_le (OrderBot.bddBelow A) ⟨S₀, hS₀C, hS₀cov, rfl⟩).trans hS₀card
  have hμ_le_lam : μ ≤ seqSup s := (Ordinal.cof_ord_le θ).trans hθ_le_lam
  have hμ_ne_lam : μ ≠ seqSup s := by
    intro heq
    have hc1 : (seqSup s).ord.cof ≤ ℵ₀ := seqSup_cof_le s hmono
    have hc2 : (seqSup s).ord.cof = μ := by rw [← heq, hμ_reg.cof_ord]
    exact (not_lt_of_ge hc1) (hc2 ▸ hμ_gt)
  have hμ_lt_lam : μ < seqSup s := lt_of_le_of_ne hμ_le_lam hμ_ne_lam
  obtain ⟨m₀, hm₀⟩ := lt_seqSup_iff.mp hμ_lt_lam
  have hS_equiv : Nonempty (θ.ord.ToType ≃ S) := by
    rw [← Cardinal.eq, Cardinal.mk_ord_toType, hScard]
  obtain ⟨e⟩ := hS_equiv
  obtain ⟨T, hTcof, hTmk⟩ := Order.exists_cof_eq θ.ord.ToType
  rw [Ordinal.cof_toType] at hTmk
  have hT_equiv : Nonempty (μ.ord.ToType ≃ T) := by
    rw [← Cardinal.eq, Cardinal.mk_ord_toType, hTmk]
  obtain ⟨eT⟩ := hT_equiv
  let g : μ.ord.ToType → Ordinal.{u} := fun α => (eT α).val.toOrd.val
  have hg_lt : ∀ α, g α < θ.ord := fun α => (eT α).val.toOrd.property
  let G : μ.ord.ToType → Ordinal.{u} := fun α => ⨆ β : Set.Iic α, g β.val
  have hG_mono : Monotone G := by
    intro α₁ α₂ hle
    apply ciSup_le'
    rintro ⟨β, hβ⟩
    exact le_ciSup Ordinal.bddAbove_of_small (⟨β, hβ.trans hle⟩ : Set.Iic α₂)
  have hG_lt : ∀ α, G α < θ.ord := by
    intro α
    apply Ordinal.iSup_lt_of_lt_cof
    · have hIio : Cardinal.mk (Set.Iio α) < μ := by
        simpa [Cardinal.mk_ord_toType] using
          Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      have hIic : Set.Iic α = insert α (Set.Iio α) := by
        ext β
        simp [le_iff_eq_or_lt]
      rw [hIic]
      have hle1 : Cardinal.mk (insert α (Set.Iio α) : Set μ.ord.ToType) ≤ Cardinal.mk (Set.Iio α) + 1 := by
        calc
          Cardinal.mk (insert α (Set.Iio α) : Set μ.ord.ToType)
              = Cardinal.mk (({α} ∪ Set.Iio α : Set μ.ord.ToType)) := by rw [Set.singleton_union]
          _ ≤ Cardinal.mk ({α} : Set μ.ord.ToType) + Cardinal.mk (Set.Iio α) := Cardinal.mk_union_le _ _
          _ = 1 + Cardinal.mk (Set.Iio α) := by rw [Cardinal.mk_singleton]
          _ = Cardinal.mk (Set.Iio α) + 1 := add_comm _ _
      exact lt_of_le_of_lt hle1 (Cardinal.add_lt_of_lt hμ_gt.le hIio (Cardinal.one_lt_aleph0.trans hμ_gt))
    · intro β
      exact hg_lt β.val
  have hG_cof : ∀ o < θ.ord, ∃ α : μ.ord.ToType, o ≤ G α := by
    intro o ho
    obtain ⟨t, htT, hle⟩ := hTcof (Ordinal.ToType.mk ⟨o, ho⟩)
    let α : μ.ord.ToType := eT.symm ⟨t, htT⟩
    refine ⟨α, ?_⟩
    have h1 : o ≤ g α := by
      have h2 := toType_le_iff.mp hle
      simpa [g, α] using h2
    exact h1.trans (le_ciSup Ordinal.bddAbove_of_small (⟨α, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic α))
  let Ssub : μ.ord.ToType → Set (Set (Miscenko s)) :=
    fun α => { U | ∃ i : θ.ord.ToType, i.toOrd.val ≤ G α ∧ (e i).val = U }
  have hSsub_sub : ∀ α, Ssub α ⊆ S := by
    rintro α _ ⟨i, _, rfl⟩
    exact (e i).property
  have hSsub_mono : Monotone Ssub := by
    rintro α₁ α₂ hle _ ⟨i, hi, rfl⟩
    exact ⟨i, hi.trans (hG_mono hle), rfl⟩
  have hSsub_card : ∀ α, Cardinal.mk (Ssub α) < θ := by
    intro α
    let f : Set.Iic (Ordinal.ToType.mk ⟨G α, hG_lt α⟩) → Set (Miscenko s) :=
      fun i => (e i.val).val
    have hsub : Ssub α ⊆ Set.range f := by
      rintro U ⟨i, hi, rfl⟩
      have hi' : i ≤ Ordinal.ToType.mk ⟨G α, hG_lt α⟩ := by
        rw [toType_le_iff]
        simpa using hi
      exact ⟨⟨i, hi'⟩, rfl⟩
    have hIio : Cardinal.mk (Set.Iio (Ordinal.ToType.mk ⟨G α, hG_lt α⟩)) < θ := by
      simpa [Cardinal.mk_ord_toType] using
        Cardinal.mk_Iio_lt (Ordinal.ToType.mk ⟨G α, hG_lt α⟩)
          (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    have hIic_lt : Cardinal.mk (Set.Iic (Ordinal.ToType.mk ⟨G α, hG_lt α⟩)) < θ := by
      have hIic : Set.Iic (Ordinal.ToType.mk ⟨G α, hG_lt α⟩) =
          insert (Ordinal.ToType.mk ⟨G α, hG_lt α⟩)
            (Set.Iio (Ordinal.ToType.mk ⟨G α, hG_lt α⟩)) := by
        ext β; simp [le_iff_eq_or_lt]
      rw [hIic]
      have hle1 : Cardinal.mk (insert (Ordinal.ToType.mk ⟨G α, hG_lt α⟩)
          (Set.Iio (Ordinal.ToType.mk ⟨G α, hG_lt α⟩)) : Set θ.ord.ToType) ≤
          Cardinal.mk (Set.Iio (Ordinal.ToType.mk ⟨G α, hG_lt α⟩)) + 1 := by
        rw [← Set.singleton_union]
        calc
          Cardinal.mk (({Ordinal.ToType.mk ⟨G α, hG_lt α⟩} ∪
              Set.Iio (Ordinal.ToType.mk ⟨G α, hG_lt α⟩) : Set θ.ord.ToType))
              ≤ 1 + Cardinal.mk (Set.Iio (Ordinal.ToType.mk ⟨G α, hG_lt α⟩)) := by
            simpa [Cardinal.mk_singleton] using Cardinal.mk_union_le
              ({Ordinal.ToType.mk ⟨G α, hG_lt α⟩} : Set θ.ord.ToType)
              (Set.Iio (Ordinal.ToType.mk ⟨G α, hG_lt α⟩))
          _ = Cardinal.mk (Set.Iio (Ordinal.ToType.mk ⟨G α, hG_lt α⟩)) + 1 := add_comm _ _
      exact lt_of_le_of_lt hle1
        (Cardinal.add_lt_of_lt hθ_ge.le hIio (Cardinal.one_lt_aleph0.trans hθ_ge))
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_range_le.trans_lt hIic_lt)
  have hx_ex : ∀ α : μ.ord.ToType, ∃ x : Miscenko s, ∀ U ∈ Ssub α, x ∉ U := by
    intro α
    by_contra hcov_α
    push Not at hcov_α
    have hcov' : ⋃₀ Ssub α = Set.univ := by
      ext x
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      exact hcov_α x
    have hmemA : Cardinal.mk (Ssub α) ∈ A := ⟨Ssub α, (hSsub_sub α).trans hSC, hcov', rfl⟩
    exact (not_le_of_gt (hSsub_card α)) (csInf_le (OrderBot.bddBelow A) hmemA)
  choose x hx using hx_ex
  have hk_ex : ∀ α : μ.ord.ToType, ∃ k : ℕ, m₀ ≤ k ∧ ∀ n ≥ k, (x α).val n < Factor.topPt s n := by
    intro α
    obtain ⟨k, hk⟩ := (x α).property
    exact ⟨max m₀ k, le_max_left _ _, fun n hn => hk n ((le_max_right m₀ k).trans hn)⟩
  choose k hkm₀ hk using hk_ex
  have hcof_k : ∃ k₀ : ℕ, m₀ ≤ k₀ ∧ ∀ α : μ.ord.ToType, ∃ β : μ.ord.ToType, α ≤ β ∧ k β = k₀ := by
    by_contra hno
    push Not at hno
    have hb : ∀ r : ℕ, ∃ α : μ.ord.ToType, ∀ β : μ.ord.ToType, α ≤ β → k β ≠ r := by
      intro r
      by_cases hr : m₀ ≤ r
      · exact hno r hr
      · refine ⟨Ordinal.ToType.mk ⟨0, (ord_isSuccLimit_of_aleph0_le hμ_gt.le).bot_lt⟩,
          fun β _ hkr => hr (hkr ▸ hkm₀ β)⟩
    choose b hb using hb
    have hsup : (⨆ r : ℕ, (b r).toOrd.val) < μ.ord := by
      apply Ordinal.lift_iSup_lt_of_lt_cof
      · simpa [hμ_reg.cof_ord] using hμ_gt
      · intro r
        exact (b r).toOrd.property
    let γ : μ.ord.ToType := Ordinal.ToType.mk ⟨⨆ r : ℕ, (b r).toOrd.val, hsup⟩
    have hle : b (k γ) ≤ γ := by
      rw [toType_le_iff]
      simpa [γ] using le_ciSup (f := fun r : ℕ => (b r).toOrd.val) Ordinal.bddAbove_of_small (k γ)
    exact hb (k γ) γ hle rfl
  obtain ⟨k₀, hk₀m₀, hI_cof⟩ := hcof_k
  let I : Set μ.ord.ToType := { α | k α = k₀ }
  have hI_card : Cardinal.mk I ≤ μ := by
    calc
      Cardinal.mk I ≤ Cardinal.mk μ.ord.ToType :=
        Cardinal.mk_le_of_injective Subtype.val_injective
      _ = μ := Cardinal.mk_ord_toType μ
  have hβ_lt : ∀ n ≥ k₀, (⨆ α : I, ((x α.val).val n).toOrd) < (s n).ord := by
    intro n hn
    apply Ordinal.iSup_lt_of_lt_cof
    · rw [(hreg n).cof_ord]
      exact lt_of_le_of_lt hI_card (lt_of_lt_of_le hm₀ (hmono.monotone (hk₀m₀.trans hn)))
    · intro α
      have hkx : k α.val = k₀ := α.property
      exact Factor.lt_topPt_iff.mp (hk α.val n (hkx.symm ▸ hn))
  let bound : ∀ n : ℕ, Factor s n := fun n =>
    if hn : k₀ ≤ n then
      Factor.ofOrd (⨆ α : I, ((x α.val).val n).toOrd)
        ((hβ_lt n hn).trans (Order.lt_succ (s n).ord))
    else
      Factor.topPt s n
  let KP : Set (∀ n : ℕ, Factor s n) := Set.univ.pi (fun n => Set.Iic (bound n))
  have hKP_compact : IsCompact KP := isCompact_univ_pi (fun n => Factor.isCompact_Iic (bound n))
  have hKP_sub : KP ⊆ Set.range (Subtype.val : Miscenko s → ∀ n : ℕ, Factor s n) := by
    intro y hy
    refine ⟨⟨y, ⟨k₀, fun n hn => ?_⟩⟩, rfl⟩
    have hyn : y n ≤ bound n := hy n (Set.mem_univ n)
    have hbt : bound n < Factor.topPt s n := by
      simp only [bound, dif_pos hn, Factor.lt_topPt_iff, Factor.toOrd_ofOrd]
      exact hβ_lt n hn
    exact lt_of_le_of_lt hyn hbt
  let KM : Set (Miscenko s) := Subtype.val ⁻¹' KP
  have hKM_compact : IsCompact KM :=
    (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff hKP_sub).mpr hKP_compact
  let V : μ.ord.ToType → Set (Miscenko s) := fun α => ⋃₀ Ssub α
  have hV_open : ∀ α, IsOpen (V α) := fun α =>
    isOpen_sUnion (fun U hU => hCopen U (hSC (hSsub_sub α hU)))
  have hV_cov : KM ⊆ ⋃ α : μ.ord.ToType, V α := by
    intro y _
    have hy : y ∈ ⋃₀ S := by rw [hScov]; trivial
    obtain ⟨U, hUS, hyU⟩ := Set.mem_sUnion.mp hy
    let i : θ.ord.ToType := e.symm ⟨U, hUS⟩
    obtain ⟨α, hα⟩ := hG_cof i.toOrd.val i.toOrd.property
    refine Set.mem_iUnion.mpr ⟨α, Set.mem_sUnion.mpr ⟨U, ?_, hyU⟩⟩
    exact ⟨i, hα, by simp [i]⟩
  obtain ⟨E, hE⟩ := hKM_compact.elim_finite_subcover V hV_open hV_cov
  have hα0_ex : ∃ α₀ : μ.ord.ToType, ∀ α ∈ E, α ≤ α₀ := by
    by_cases hEne : E.Nonempty
    · exact ⟨E.max' hEne, fun α hα => E.le_max' α hα⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hEne
      subst hEne
      exact ⟨Ordinal.ToType.mk ⟨0, (ord_isSuccLimit_of_aleph0_le hμ_gt.le).bot_lt⟩, by simp⟩
  obtain ⟨α₀, hα₀⟩ := hα0_ex
  obtain ⟨αs, hαs_ge, hαs_k⟩ := hI_cof α₀
  have hxKM : x αs ∈ KM := by
    intro n _
    change (x αs).val n ≤ bound n
    by_cases hn : k₀ ≤ n
    · simp only [bound, dif_pos hn, Factor.le_iff_toOrd_le, Factor.toOrd_ofOrd]
      exact le_ciSup Ordinal.bddAbove_of_small (⟨αs, hαs_k⟩ : I)
    · simp only [bound, dif_neg hn]
      exact Factor.le_topPt _
  have hxE : x αs ∈ ⋃ α ∈ E, V α := hE hxKM
  simp only [Set.mem_iUnion] at hxE
  obtain ⟨α, hαE, hxV⟩ := hxE
  obtain ⟨U, hUα, hxU⟩ := Set.mem_sUnion.mp hxV
  have hUαs : U ∈ Ssub αs := hSsub_mono ((hα₀ α hαE).trans hαs_ge) hUα
  exact hx αs U hUαs hxU

/-! ### One-point extension of a disjoint family of spaces -/

inductive OnePointSum {I : Type u} (X : I → Type u) : Type u
  | infty : OnePointSum X
  | pt (i : I) (x : X i) : OnePointSum X

namespace OnePointSum

variable {I : Type u} {X : I → Type u}

theorem pt_injective (i : I) : Function.Injective (pt (X := X) i) := by
  intro x y h
  cases h
  rfl

theorem index_eq_of_pt_eq {i j : I} {x : X i} {y : X j}
    (h : pt i x = pt j y) : i = j := by
  cases h
  rfl

instance instTopologicalSpace [∀ i, TopologicalSpace (X i)] : TopologicalSpace (OnePointSum X) where
  IsOpen U := (∀ i : I, IsOpen (pt i ⁻¹' U)) ∧
    (infty ∈ U → ∃ F : Finset I, ∀ i ∉ F, ∀ x : X i, pt i x ∈ U)
  isOpen_univ := ⟨fun _ => isOpen_univ, fun _ => ⟨∅, fun _ _ _ => Set.mem_univ _⟩⟩
  isOpen_inter U V hU hV := by
    classical
    refine ⟨fun i => (hU.1 i).inter (hV.1 i), fun h => ?_⟩
    obtain ⟨F, hF⟩ := hU.2 h.1
    obtain ⟨G, hG⟩ := hV.2 h.2
    refine ⟨F ∪ G, fun i hi x => ⟨?_, ?_⟩⟩
    · exact hF i (fun h => hi (Finset.mem_union_left _ h)) x
    · exact hG i (fun h => hi (Finset.mem_union_right _ h)) x
  isOpen_sUnion C hC := by
    refine ⟨fun i => ?_, fun h => ?_⟩
    · rw [Set.preimage_sUnion]
      exact isOpen_biUnion (fun U hU => (hC U hU).1 i)
    · obtain ⟨U, hUC, hnU⟩ := Set.mem_sUnion.mp h
      obtain ⟨F, hF⟩ := (hC U hUC).2 hnU
      exact ⟨F, fun i hi x => Set.mem_sUnion.mpr ⟨U, hUC, hF i hi x⟩⟩

theorem continuous_pt [∀ i, TopologicalSpace (X i)] (i : I) :
    Continuous (pt (X := X) i) :=
  continuous_def.mpr (fun _ hU => hU.1 i)

theorem isOpen_image_pt [∀ i, TopologicalSpace (X i)] {i : I} {V : Set (X i)} (hV : IsOpen V) :
    IsOpen (pt i '' V) := by
  refine ⟨fun j => ?_, fun h => ?_⟩
  · by_cases hij : j = i
    · subst hij
      have heq : pt j ⁻¹' (pt j '' V) = V := Set.preimage_image_eq V (pt_injective j)
      rw [heq]
      exact hV
    · have heq : pt j ⁻¹' (pt i '' V) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro y _ hy
        exact hij (index_eq_of_pt_eq hy.symm)
      rw [heq]
      exact isOpen_empty
  · rcases h with ⟨_, _, h⟩
    cases h

theorem isOpen_compl_range_pt [∀ i, TopologicalSpace (X i)] (i : I) :
    IsOpen ((Set.range (pt (X := X) i))ᶜ) := by
  classical
  refine ⟨fun j => ?_, fun _ => ⟨{i}, fun j hj x => ?_⟩⟩
  · by_cases hij : j = i
    · subst hij
      have heq : pt (X := X) j ⁻¹' (Set.range (pt (X := X) j))ᶜ = ∅ := by
        ext x; simp
      rw [heq]
      exact isOpen_empty
    · have heq : pt (X := X) j ⁻¹' (Set.range (pt (X := X) i))ᶜ = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_range, Set.mem_univ, iff_true,
          not_exists]
        intro y hy
        exact hij (index_eq_of_pt_eq hy.symm)
      rw [heq]
      exact isOpen_univ
  · rintro ⟨y, hy⟩
    exact hj (Finset.mem_singleton.mpr (index_eq_of_pt_eq hy.symm))

theorem t0Space [∀ i, TopologicalSpace (X i)] [∀ i, T0Space (X i)] :
    T0Space (OnePointSum X) := by
  rw [t0Space_iff_inseparable]
  intro p q hpq
  cases p with
  | infty =>
    cases q with
    | infty => rfl
    | pt j y =>
      exfalso
      have hmem : pt j y ∈ pt j '' Set.univ := ⟨y, Set.mem_univ _, rfl⟩
      have hnone : (infty : OnePointSum X) ∈ pt j '' Set.univ :=
        (hpq.mem_open_iff (isOpen_image_pt isOpen_univ)).mpr hmem
      rcases hnone with ⟨_, _, h⟩
      cases h
  | pt i x =>
    cases q with
    | infty =>
      exfalso
      have hmem : pt i x ∈ pt i '' Set.univ := ⟨x, Set.mem_univ _, rfl⟩
      have hnone : (infty : OnePointSum X) ∈ pt i '' Set.univ :=
        (hpq.mem_open_iff (isOpen_image_pt isOpen_univ)).mp hmem
      rcases hnone with ⟨_, _, h⟩
      cases h
    | pt j y =>
      have hij : i = j := by
        by_contra hne
        have hmem : pt i x ∈ pt i '' Set.univ := ⟨x, Set.mem_univ _, rfl⟩
        have hmem' : pt j y ∈ pt i '' Set.univ :=
          (hpq.mem_open_iff (isOpen_image_pt isOpen_univ)).mp hmem
        rcases hmem' with ⟨z, _, hz⟩
        exact hne (index_eq_of_pt_eq hz)
      subst hij
      have hxy : Inseparable x y := by
        rw [inseparable_iff_forall_isOpen]
        intro V hV
        have hiff := hpq.mem_open_iff (isOpen_image_pt hV)
        simpa [Set.mem_image, (pt_injective i).eq_iff] using hiff
      rw [hxy.eq]

theorem completelyRegularSpace [∀ i, TopologicalSpace (X i)]
    [∀ i, CompletelyRegularSpace (X i)] :
    CompletelyRegularSpace (OnePointSum X) := by
  classical
  refine ⟨fun p K hK hpK => ?_⟩
  cases p with
  | infty =>
    have hopen : IsOpen Kᶜ := hK.isOpen_compl
    obtain ⟨F, hF⟩ := hopen.2 hpK
    let f : OnePointSum X → unitInterval := fun q =>
      match q with
      | infty => 0
      | pt i _ => if i ∈ F then 1 else 0
    refine ⟨f, ?_, rfl, ?_⟩
    · rw [continuous_def]
      intro W _
      refine ⟨fun i => ?_, fun hn => ?_⟩
      · by_cases hi : i ∈ F
        · have heq : pt i ⁻¹' (f ⁻¹' W) = if (1 : unitInterval) ∈ W then Set.univ else ∅ := by
            ext x
            change (if i ∈ F then (1 : unitInterval) else 0) ∈ W ↔ _
            rw [if_pos hi]
            split_ifs with h1 <;> simp [h1]
          rw [heq]
          split_ifs <;> [exact isOpen_univ; exact isOpen_empty]
        · have heq : pt i ⁻¹' (f ⁻¹' W) = if (0 : unitInterval) ∈ W then Set.univ else ∅ := by
            ext x
            change (if i ∈ F then (1 : unitInterval) else 0) ∈ W ↔ _
            rw [if_neg hi]
            split_ifs with h0 <;> simp [h0]
          rw [heq]
          split_ifs <;> [exact isOpen_univ; exact isOpen_empty]
      · refine ⟨F, fun i hi x => ?_⟩
        change (if i ∈ F then (1 : unitInterval) else 0) ∈ W
        rw [if_neg hi]
        exact hn
    · intro q hqK
      cases q with
      | infty => exact (hpK hqK).elim
      | pt i x =>
        have hiF : i ∈ F := by
          by_contra hi
          exact hF i hi x hqK
        change (if i ∈ F then (1 : unitInterval) else 0) = 1
        rw [if_pos hiF]
  | pt i₀ x₀ =>
    let K₀ : Set (X i₀) := pt i₀ ⁻¹' K
    have hK₀ : IsClosed K₀ := hK.preimage (continuous_pt i₀)
    have hx₀ : x₀ ∉ K₀ := hpK
    obtain ⟨g, hgcont, hgx₀, hgK₀⟩ :=
      CompletelyRegularSpace.completely_regular x₀ K₀ hK₀ hx₀
    let f : OnePointSum X → unitInterval := fun q =>
      match q with
      | infty => 1
      | pt i x => if h : i = i₀ then g (h ▸ x) else 1
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [continuous_def]
      intro W hW
      refine ⟨fun i => ?_, fun hn => ?_⟩
      · by_cases hi : i = i₀
        · subst hi
          have heq : pt i ⁻¹' (f ⁻¹' W) = g ⁻¹' W := by
            ext x
            change (if h : i = i then g (h ▸ x) else 1) ∈ W ↔ g x ∈ W
            simp
          rw [heq]
          exact hW.preimage hgcont
        · have heq : pt i ⁻¹' (f ⁻¹' W) = if (1 : unitInterval) ∈ W then Set.univ else ∅ := by
            ext x
            change (if h : i = i₀ then g (h ▸ x) else 1) ∈ W ↔ _
            rw [dif_neg hi]
            split_ifs with h1 <;> simp [h1]
          rw [heq]
          split_ifs <;> [exact isOpen_univ; exact isOpen_empty]
      · refine ⟨{i₀}, fun i hi x => ?_⟩
        have hne : i ≠ i₀ := by simpa using hi
        change (if h : i = i₀ then g (h ▸ x) else 1) ∈ W
        rw [dif_neg hne]
        exact hn
    · change (if h : i₀ = i₀ then g (h ▸ x₀) else 1) = 0
      simpa using hgx₀
    · intro q hqK
      cases q with
      | infty => rfl
      | pt i x =>
        by_cases hi : i = i₀
        · subst hi
          have hxK₀ : x ∈ K₀ := hqK
          change (if h : i = i then g (h ▸ x) else 1) = 1
          simpa using hgK₀ hxK₀
        · change (if h : i = i₀ then g (h ▸ x) else 1) = 1
          rw [dif_neg hi]

theorem t35Space [∀ i, TopologicalSpace (X i)] [∀ i, T35Space (X i)] :
    T35Space (OnePointSum X) :=
  let := t0Space (X := X)
  let := completelyRegularSpace (X := X)
  ⟨⟩

theorem cover_and_bound [∀ i, TopologicalSpace (X i)]
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {lam : I → Cardinal.{u}}
    (hlam : ∀ i, lam i < κ)
    (hLL : ∀ i, IsLinearlyLindelof (X i))
    (hB : ∀ i, HasSubcoverBound (X i) (lam i)) :
    IsLinearlyLindelof (OnePointSum X) ∧ HasSubcoverBound (OnePointSum X) κ := by
  have hmain : ∀ C : Set (Set (OnePointSum X)), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ (Cardinal.mk S).ord.cof ≤ ℵ₀ ∧ Cardinal.mk S ≤ κ := by
    intro C hCopen hCcov
    classical
    have hnone : (infty : OnePointSum X) ∈ ⋃₀ C := by rw [hCcov]; trivial
    obtain ⟨U₀, hU₀C, hnoneU₀⟩ := Set.mem_sUnion.mp hnone
    obtain ⟨F, hF⟩ := (hCopen U₀ hU₀C).2 hnoneU₀
    have hcomp : ∀ i : I, ∃ S ⊆ C,
        (∀ x : X i, ∃ U ∈ S, pt i x ∈ U) ∧
        (Cardinal.mk S).ord.cof ≤ ℵ₀ ∧ Cardinal.mk S ≤ κ := by
      intro i
      let Ci : Set (Set (X i)) := (fun U => pt i ⁻¹' U) '' C
      have hCi_open : ∀ V ∈ Ci, IsOpen V := by
        rintro _ ⟨U, hUC, rfl⟩
        exact (hCopen U hUC).1 i
      have hCi_cov : ⋃₀ Ci = Set.univ := by
        ext x
        simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
        have hx : pt i x ∈ ⋃₀ C := by rw [hCcov]; trivial
        obtain ⟨U, hUC, hxU⟩ := Set.mem_sUnion.mp hx
        exact ⟨pt i ⁻¹' U, ⟨U, hUC, rfl⟩, hxU⟩
      obtain ⟨T₁, hT₁Ci, hT₁cov, hT₁card⟩ := hB i Ci hCi_open hCi_cov
      obtain ⟨T₂, hT₂T₁, hT₂cov, hT₂cof⟩ :=
        hLL i T₁ (fun V hV => hCi_open V (hT₁Ci hV)) hT₁cov
      have hT₂Ci : T₂ ⊆ Ci := hT₂T₁.trans hT₁Ci
      have hex : ∀ V : T₂, ∃ U ∈ C, pt i ⁻¹' U = V.val := fun V => hT₂Ci V.property
      choose f hfC hfeq using hex
      have hfinj : Function.Injective f := by
        intro V₁ V₂ h
        apply Subtype.ext
        rw [← hfeq V₁, ← hfeq V₂, h]
      refine ⟨Set.range f, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨V, rfl⟩
        exact hfC V
      · intro x
        have hx : x ∈ ⋃₀ T₂ := by rw [hT₂cov]; trivial
        obtain ⟨V, hVT₂, hxV⟩ := Set.mem_sUnion.mp hx
        refine ⟨f ⟨V, hVT₂⟩, ⟨⟨V, hVT₂⟩, rfl⟩, ?_⟩
        change x ∈ pt i ⁻¹' f ⟨V, hVT₂⟩
        rw [hfeq ⟨V, hVT₂⟩]
        exact hxV
      · have hmk : Cardinal.mk (Set.range f) = Cardinal.mk T₂ :=
          Cardinal.mk_range_eq f hfinj
        rw [hmk]
        exact hT₂cof
      · have hmk : Cardinal.mk (Set.range f) = Cardinal.mk T₂ :=
          Cardinal.mk_range_eq f hfinj
        rw [hmk]
        exact (Cardinal.mk_le_mk_of_subset hT₂T₁).trans (hT₁card.trans (hlam i).le)
    have hfin : ∀ G : Finset I, ∃ S ⊆ C,
        (∀ i ∈ G, ∀ x : X i, ∃ U ∈ S, pt i x ∈ U) ∧
        (Cardinal.mk S).ord.cof ≤ ℵ₀ ∧ Cardinal.mk S ≤ κ := by
      intro G
      induction G using Finset.induction_on with
      | empty =>
        refine ⟨∅, Set.empty_subset _, by simp, ?_, by simp⟩
        exact (Ordinal.cof_ord_le _).trans (by simp)
      | @insert i G _ ih =>
        obtain ⟨S, hSC, hSG, hScof, hScard⟩ := ih
        obtain ⟨T, hTC, hTi, hTcof, hTcard⟩ := hcomp i
        refine ⟨S ∪ T, Set.union_subset hSC hTC, ?_,
          mk_union_cof hScof hTcof, mk_union_bound hκ.le hScard hTcard⟩
        intro j hj x
        rcases Finset.mem_insert.mp hj with rfl | hjG
        · obtain ⟨U, hUT, hxU⟩ := hTi x
          exact ⟨U, Or.inr hUT, hxU⟩
        · obtain ⟨U, hUS, hxU⟩ := hSG j hjG x
          exact ⟨U, Or.inl hUS, hxU⟩
    obtain ⟨S, hSC, hSF, hScof, hScard⟩ := hfin F
    have hsingle : Cardinal.mk ({U₀} : Set (Set (OnePointSum X))) ≤ ℵ₀ := by
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_le_aleph0
    refine ⟨S ∪ {U₀}, Set.union_subset hSC (Set.singleton_subset_iff.mpr hU₀C), ?_,
      mk_union_cof hScof ((Ordinal.cof_ord_le _).trans hsingle),
      mk_union_bound hκ.le hScard (hsingle.trans hκ.le)⟩
    ext p
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    cases p with
    | infty => exact ⟨U₀, Or.inr rfl, hnoneU₀⟩
    | pt i x =>
      by_cases hi : i ∈ F
      · obtain ⟨U, hUS, hxU⟩ := hSF i hi x
        exact ⟨U, Or.inl hUS, hxU⟩
      · exact ⟨U₀, Or.inr rfl, hF i hi x⟩
  exact ⟨fun C h1 h2 => by obtain ⟨S, hS1, hS2, hS3, _⟩ := hmain C h1 h2; exact ⟨S, hS1, hS2, hS3⟩,
    fun C h1 h2 => by obtain ⟨S, hS1, hS2, _, hS4⟩ := hmain C h1 h2; exact ⟨S, hS1, hS2, hS4⟩⟩

theorem not_hasSubcoverBound_of_component [∀ i, TopologicalSpace (X i)]
    (i : I) {μ : Cardinal.{u}} (hnot : ¬ HasSubcoverBound (X i) μ) :
    ¬ HasSubcoverBound (OnePointSum X) μ := by
  intro hbound
  apply hnot
  intro Ci hCi_open hCi_cov
  let C : Set (Set (OnePointSum X)) :=
    insert ((Set.range (pt i))ᶜ) ((fun V => pt i '' V) '' Ci)
  have hCopen : ∀ U ∈ C, IsOpen U := by
    intro U hU
    rcases Set.mem_insert_iff.mp hU with rfl | ⟨V, hVCi, rfl⟩
    · exact isOpen_compl_range_pt i
    · exact isOpen_image_pt (hCi_open V hVCi)
  have hCcov : ⋃₀ C = Set.univ := by
    ext p
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    by_cases hp : p ∈ Set.range (pt i)
    · obtain ⟨x, rfl⟩ := hp
      have hx : x ∈ ⋃₀ Ci := by rw [hCi_cov]; trivial
      obtain ⟨V, hVCi, hxV⟩ := Set.mem_sUnion.mp hx
      exact ⟨pt i '' V, Set.mem_insert_of_mem _ ⟨V, hVCi, rfl⟩, ⟨x, hxV, rfl⟩⟩
    · exact ⟨(Set.range (pt i))ᶜ, Set.mem_insert _ _, hp⟩
  obtain ⟨S, hSC, hScov, hScard⟩ := hbound C hCopen hCcov
  let S' : Set (Set (OnePointSum X)) := { U ∈ S | U ≠ (Set.range (pt i))ᶜ }
  let Si : Set (Set (X i)) := (fun U => pt i ⁻¹' U) '' S'
  refine ⟨Si, ?_, ?_, ?_⟩
  · rintro _ ⟨U, ⟨hUS, hUne⟩, rfl⟩
    rcases Set.mem_insert_iff.mp (hSC hUS) with hEq | ⟨V, hVCi, rfl⟩
    · exact (hUne hEq).elim
    · dsimp only
      rw [Set.preimage_image_eq V (pt_injective i)]
      exact hVCi
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    have hx : pt i x ∈ ⋃₀ S := by rw [hScov]; trivial
    obtain ⟨U, hUS, hxU⟩ := Set.mem_sUnion.mp hx
    have hUne : U ≠ (Set.range (pt i))ᶜ := by
      intro hEq
      rw [hEq] at hxU
      exact hxU ⟨x, rfl⟩
    exact ⟨pt i ⁻¹' U, ⟨U, ⟨hUS, hUne⟩, rfl⟩, hxU⟩
  · calc
      Cardinal.mk Si ≤ Cardinal.mk S' := Cardinal.mk_image_le
      _ ≤ Cardinal.mk S := Cardinal.mk_le_mk_of_subset (fun _ h => h.1)
      _ ≤ μ := hScard

end OnePointSum

/-! ### Realizing every limit cardinal -/

theorem exists_space_of_isSuccLimit (κ : Cardinal.{u}) (hκ : Order.IsSuccLimit κ) :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      T35Space X ∧ IsLinearlyLindelof X ∧ lindelofDegree X = κ := by
  have hκ_ge : ℵ₀ ≤ κ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hlt
    exact Cardinal.not_isSuccLimit_natCast n hκ
  rcases eq_or_lt_of_le hκ_ge with rfl | hκ_gt
  · refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, ?_, ?_⟩
    · intro C _ hcov
      have hmem : PUnit.unit ∈ ⋃₀ C := by rw [hcov]; trivial
      obtain ⟨U, hUC, hU⟩ := Set.mem_sUnion.mp hmem
      refine ⟨{U}, Set.singleton_subset_iff.mpr hUC, ?_, ?_⟩
      · ext x
        cases x
        simp [hU]
      · exact (Ordinal.cof_ord_le _).trans (by simp)
    · refine le_antisymm ?_ (lindelofDegree_mem PUnit.{u + 1}).1
      apply lindelofDegree_le le_rfl
      intro C _ hcov
      have hmem : PUnit.unit ∈ ⋃₀ C := by rw [hcov]; trivial
      obtain ⟨U, hUC, hU⟩ := Set.mem_sUnion.mp hmem
      refine ⟨{U}, Set.singleton_subset_iff.mpr hUC, ?_, by simp⟩
      ext x
      cases x
      simp [hU]
  · by_cases hcof : κ.ord.cof ≤ ℵ₀
    · obtain ⟨T, hTcof, hTmk⟩ := Order.exists_cof_eq κ.ord.ToType
      rw [Ordinal.cof_toType] at hTmk
      have hT_ctbl : Countable T := by
        rw [← Cardinal.mk_le_aleph0_iff, hTmk]
        exact hcof
      have hT_ne : Nonempty T := by
        obtain ⟨t, ht, _⟩ := hTcof (Ordinal.ToType.mk ⟨0, (ord_isSuccLimit_of_aleph0_le hκ_ge).bot_lt⟩)
        exact ⟨⟨t, ht⟩⟩
      obtain ⟨f, hf⟩ := exists_surjective_nat T
      let a : ℕ → Cardinal.{u} := fun n => (f n).val.toOrd.val.card
      have ha_lt : ∀ n, a n < κ := fun n => Cardinal.lt_ord.mp (f n).val.toOrd.property
      let s : ℕ → Cardinal.{u} := Nat.rec
        (Order.succ (max ℵ₀ (a 0)))
        (fun n prev => Order.succ (max prev (a (n + 1))))
      have hs_gt : ∀ n, ℵ₀ < s n := by
        intro n
        cases n with
        | zero => exact lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
        | succ n =>
          have h1 : ℵ₀ < s n := by
            induction n with
            | zero => exact lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
            | succ k ih => exact lt_of_lt_of_le ih ((le_max_left _ _).trans (Order.le_succ _))
          exact lt_of_lt_of_le h1 ((le_max_left _ _).trans (Order.le_succ _))
      have hs_reg : ∀ n, (s n).IsRegular := by
        intro n
        cases n with
        | zero => exact Cardinal.isRegular_succ (le_max_left _ _)
        | succ n => exact Cardinal.isRegular_succ ((hs_gt n).le.trans (le_max_left _ _))
      have hs_mono : StrictMono s := by
        apply strictMono_nat_of_lt_succ
        intro n
        exact lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
      have hs_lt : ∀ n, s n < κ := by
        intro n
        induction n with
        | zero => exact hκ.succ_lt (max_lt hκ_gt (ha_lt 0))
        | succ n ih => exact hκ.succ_lt (max_lt ih (ha_lt (n + 1)))
      have hsup : seqSup s = κ := by
        apply le_antisymm
        · exact ciSup_le' (fun n => (hs_lt n).le)
        · by_contra hlt
          push Not at hlt
          obtain ⟨t, htT, hle⟩ := hTcof (Ordinal.ToType.mk ⟨(seqSup s).ord, Cardinal.ord_lt_ord.mpr hlt⟩)
          obtain ⟨n, hn⟩ := hf ⟨t, htT⟩
          have h1 : seqSup s ≤ a n := by
            have hord : (seqSup s).ord ≤ (f n).val.toOrd.val := by
              have hle' := toType_le_iff.mp hle
              simpa [hn] using hle'
            calc
              seqSup s = (seqSup s).ord.card := (Cardinal.card_ord _).symm
              _ ≤ a n := Ordinal.card_le_card hord
          have h2 : a n < s n := by
            cases n with
            | zero => exact lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
            | succ k => exact lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
          exact (not_lt_of_ge (le_seqSup s n)) (lt_of_le_of_lt h1 h2)
      exact ⟨Miscenko s, _, t35Space_miscenko s,
        isLinearlyLindelof_miscenko s hs_gt hs_reg hs_mono,
        (lindelofDegree_miscenko s hs_gt hs_reg hs_mono).trans hsup⟩
    · push Not at hcof
      let I : Type u := κ.ord.ToType
      let seq : I → ℕ → Cardinal.{u} := fun i =>
        Nat.rec (Order.succ (max ℵ₀ i.toOrd.val.card)) (fun _ prev => Order.succ prev)
      have hseq_gt : ∀ i n, ℵ₀ < seq i n := by
        intro i n
        induction n with
        | zero => exact lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
        | succ n ih => exact ih.trans (Order.lt_succ _)
      have hseq_reg : ∀ i n, (seq i n).IsRegular := by
        intro i n
        cases n with
        | zero => exact Cardinal.isRegular_succ (le_max_left _ _)
        | succ n => exact Cardinal.isRegular_succ (hseq_gt i n).le
      have hseq_mono : ∀ i, StrictMono (seq i) := by
        intro i
        apply strictMono_nat_of_lt_succ
        intro n
        exact Order.lt_succ _
      have hseq_lt : ∀ i n, seq i n < κ := by
        intro i n
        induction n with
        | zero => exact hκ.succ_lt (max_lt hκ_gt (Cardinal.lt_ord.mp i.toOrd.property))
        | succ n ih => exact hκ.succ_lt ih
      have hlam_lt : ∀ i, seqSup (seq i) < κ := fun i =>
        iSup_nat_lt_of_lt_cof_card hcof (seq i) (hseq_lt i)
      let tFam : ∀ i : I, TopologicalSpace (Miscenko (seq i)) := fun i =>
        @instTopologicalSpaceSubtype (∀ n : ℕ, Factor (seq i) n) _
          (@Pi.topologicalSpace ℕ (fun n => Factor (seq i) n)
            (fun n => Factor.instTopologicalSpace))
      have hcov := @OnePointSum.cover_and_bound I (fun i => Miscenko (seq i)) tFam κ hκ_gt
        (fun i => seqSup (seq i)) hlam_lt
        (fun i => isLinearlyLindelof_miscenko (seq i) (hseq_gt i) (hseq_reg i) (hseq_mono i))
        (fun i => hasSubcoverBound_miscenko (seq i) (hseq_gt i))
      have hT35_fam : ∀ i : I, @T35Space (Miscenko (seq i)) (tFam i) :=
        fun i => t35Space_miscenko (seq i)
      refine ⟨OnePointSum (fun i : I => Miscenko (seq i)),
        @OnePointSum.instTopologicalSpace I (fun i : I => Miscenko (seq i)) tFam,
        @OnePointSum.t35Space I (fun i : I => Miscenko (seq i)) tFam hT35_fam, hcov.1, ?_⟩
      refine le_antisymm (lindelofDegree_le hκ_ge hcov.2) (le_lindelofDegree ?_)
      intro μ hμ
      let i : I := Ordinal.ToType.mk ⟨μ.ord, Cardinal.ord_lt_ord.mpr hμ⟩
      have hμ_lt_lam : μ < seqSup (seq i) := by
        have h1 : μ ≤ max ℵ₀ i.toOrd.val.card := by
          have : i.toOrd.val.card = μ := by
            simp [i]
          rw [this]
          exact le_max_right _ _
        exact lt_of_le_of_lt h1 ((Order.lt_succ _).trans_le (le_seqSup (seq i) 0))
      exact @OnePointSum.not_hasSubcoverBound_of_component I (fun i : I => Miscenko (seq i)) tFam i μ
        (not_hasSubcoverBound_miscenko (seq i) (hseq_gt i) (hseq_reg i) (hseq_mono i) hμ_lt_lam)

theorem isSuccLimit_aleph_omega_one : Order.IsSuccLimit (Cardinal.aleph (ω₁ : Ordinal.{u})) := by
  rw [Cardinal.isSuccLimit_iff]
  refine ⟨(Cardinal.aleph_pos _).ne', ?_⟩
  rw [Order.isSuccPrelimit_iff_succ_lt]
  intro a ha
  rcases le_or_gt ℵ₀ a with h | h
  · obtain ⟨o, rfl⟩ := Cardinal.mem_range_aleph_iff.mpr h
    have ho : o < (ω₁ : Ordinal.{u}) := Cardinal.aleph_lt_aleph.mp ha
    rw [Cardinal.succ_aleph]
    exact Cardinal.aleph_lt_aleph.mpr ((Cardinal.isSuccLimit_omega 1).add_one_lt ho)
  · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp h
    have hsucc : Order.succ (n : Cardinal.{u}) = ((n + 1 : ℕ) : Cardinal.{u}) := by
      rw [Cardinal.succ_natCast, Nat.cast_add, Nat.cast_one]
    rw [hsucc]
    exact Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph _)

theorem aleph_omega_one_cof : ℵ₀ < (Cardinal.aleph (ω₁ : Ordinal.{u})).ord.cof := by
  rw [Cardinal.ord_aleph, Ordinal.cof_omega (Cardinal.isSuccLimit_omega 1), Cardinal.cof_omega_one]
  exact Cardinal.aleph0_lt_aleph_one

end OMA.P_mo_140312_c3

theorem OMA.solution : type_of% @OMA.S_mo_140312_c3.main := by
  refine ⟨?_, ?_, OMA.P_mo_140312_c3.exists_space_of_isSuccLimit,
    OMA.P_mo_140312_c3.isSuccLimit_lindelofDegree⟩
  · obtain ⟨X, tX, hT35, hLL, hdeg⟩ :=
      OMA.P_mo_140312_c3.exists_space_of_isSuccLimit
        (Cardinal.aleph (Ordinal.omega 1)) OMA.P_mo_140312_c3.isSuccLimit_aleph_omega_one
    exact ⟨X, tX, hT35, hLL, hdeg.symm ▸ OMA.P_mo_140312_c3.aleph_omega_one_cof⟩
  · intro κ hκ
    exact OMA.P_mo_140312_c3.exists_space_of_isSuccLimit κ hκ.2.2
