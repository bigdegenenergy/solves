import OMAStatements.S_arxiv_1808_07923_c2

open Filter Set Topology OMA.S_arxiv_1808_07923_c2
open scoped unitInterval
universe u

private theorem leb {Y : Type u} [MetricSpace Y] (B : Set Y) (U : Set (Set Y))
    (hB : IsCompact B) (hU : ∀ V ∈ U, IsOpen V) (hc : B ⊆ ⋃₀ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ B, ∃ V ∈ U, Metric.ball z δ ⊆ V := by
  exact lebesgue_number_lemma_of_metric_sUnion hB hU hc

private theorem small_cover {G X Y : Type u} [Group G] [MulAction G X]
    [TopologicalSpace X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (e : X → Y)
    (h : ∀ C : Set X, IsCompact C → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ g : G in cofinite, Metric.diam (translated e C g) < ε) :
    ∀ C : Set X, IsCompact C → ∀ U : Set (Set Y), (∀ V ∈ U, IsOpen V) →
      ⋃₀ U = univ → ∀ᶠ g : G in cofinite, ∃ V ∈ U, translated e C g ⊆ V := by
  intro C hC U hU hu
  obtain ⟨δ, hd, hδ⟩ := leb univ U isCompact_univ hU (by rw [hu])
  filter_upwards [h C hC δ hd] with g hg
  let S := translated e C g
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨V, hV, hv⟩ := hδ x (mem_univ _)
    exact ⟨V, hV, fun y hy => hv (lt_of_le_of_lt
      (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hy hx) hg)⟩
  · obtain ⟨V, hV, _⟩ := hδ (Classical.choice ‹Nonempty Y›) (mem_univ _)
    exact ⟨V, hV, fun x hx => (hs ⟨x, hx⟩).elim⟩

private theorem finite_cover {G X : Type u} [Group G] [MetricSpace X] [MulAction G X]
    (C K : Set X)
    (hp : ∀ L : Set X, IsCompact L →
      {g : G | ((fun x : X => g • x) '' L ∩ L).Nonempty}.Finite)
    (hC : IsCompact C) (hK : IsCompact K)
    (hc : (⋃ g : G, (fun x : X => g • x) '' C) = univ) :
    ∃ s : Finset G, K ⊆ ⋃ g ∈ s, (fun x : X => g • x) '' C := by
  let F := hp (C ∪ K) (hC.union hK)
  refine ⟨F.toFinset, ?_⟩
  intro x hx
  have h : x ∈ (⋃ g : G, (fun y : X => g • y) '' C) := by rw [hc]; trivial
  obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨g, mem_iUnion.mpr
    ⟨F.mem_toFinset.mpr ⟨g • y, ⟨y, Or.inl hy, rfl⟩, Or.inr hx⟩, ⟨y, hy, rfl⟩⟩⟩

private theorem mono_metric {G X Y : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    (m₁ m₂ : MetricSpace Y) (e : X → Y)
    (ht : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hc : @CompactSpace Y m₁.toUniformSpace.toTopologicalSpace)
    (h : ∀ C : Set X, IsCompact C → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ g : G in cofinite, @Metric.diam Y m₁.toPseudoMetricSpace (translated e C g) < ε) :
    ∀ C : Set X, IsCompact C → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ g : G in cofinite, @Metric.diam Y m₂.toPseudoMetricSpace (translated e C g) < ε := by
  have hcont : @Continuous Y Y m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace id :=
    Eq.mp (congrArg (fun t => @Continuous Y Y m₁.toUniformSpace.toTopologicalSpace t id) ht)
      (@continuous_id Y m₁.toUniformSpace.toTopologicalSpace)
  have hu : @UniformContinuous Y Y m₁.toUniformSpace m₂.toUniformSpace id :=
    @CompactSpace.uniformContinuous_of_continuous Y Y m₁.toUniformSpace m₂.toUniformSpace hc id hcont
  intro C hC ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨δ, hd, hδ⟩ := (@Metric.uniformContinuous_iff Y Y m₁.toPseudoMetricSpace m₂.toPseudoMetricSpace id).mp hu _ hhalf
  filter_upwards [h C hC δ hd] with g hg
  refine lt_of_le_of_lt (@Metric.diam_le_of_forall_dist_le Y _ m₂.toPseudoMetricSpace _ hhalf.le ?_) (by linarith)
  intro x hx y hy
  have hb : @Bornology.IsBounded Y m₁.toPseudoMetricSpace.toBornology (translated e C g) := by
    letI := m₁
    exact Metric.isBounded_of_compactSpace
  exact (hδ (lt_of_le_of_lt (@Metric.dist_le_diam_of_mem Y _ _ _ m₁.toPseudoMetricSpace hb hx hy) hg)).le

private theorem compact_connected_hull {X : Type u} [MetricSpace X] [ProperSpace X]
    [ConnectedSpace X] [LocallyConnectedSpace X] (K : Set X) (hK : IsCompact K) :
    ∃ T : Set X, IsCompact T ∧ IsPreconnected T ∧ K ⊆ T := by
  let x₀ : X := Classical.choice inferInstance
  let B := {U : Set X // IsOpen U ∧ IsPreconnected U ∧ Bornology.IsBounded U ∧ x₀ ∈ U}
  have loc (x : X) : ∃ V : Set X, IsOpen V ∧ IsPreconnected V ∧
      Bornology.IsBounded V ∧ x ∈ V := by
    obtain ⟨V, ⟨hvo, hx, hvp⟩, hv⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
      (Metric.ball_mem_nhds x zero_lt_one)
    exact ⟨V, hvo, hvp.2, Metric.isBounded_ball.subset hv, hx⟩
  obtain ⟨U, huo, hup, hub, hux⟩ := loc x₀
  letI : Nonempty B := ⟨⟨U, huo, hup, hub, hux⟩⟩
  let W := ⋃ U : B, U.val
  have hw : IsOpen W := isOpen_iUnion fun U => U.prop.1
  have hwc : IsOpen Wᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨V, hvo, hvp, hvb, hxv⟩ := loc x
    refine mem_of_superset (hvo.mem_nhds hxv) ?_
    intro y hyv hyw
    obtain ⟨A, hya⟩ := mem_iUnion.mp hyw
    let Q : B := ⟨A.val ∪ V, A.prop.1.union hvo,
      A.prop.2.1.union y hya hyv hvp, A.prop.2.2.1.union hvb, Or.inl A.prop.2.2.2⟩
    exact hx (mem_iUnion.mpr ⟨Q, Or.inr hxv⟩)
  have hwu : W = univ := (show IsClopen W from ⟨isOpen_compl_iff.mp hwc, hw⟩).eq_univ
    ⟨x₀, mem_iUnion.mpr ⟨⟨U, huo, hup, hub, hux⟩, hux⟩⟩
  obtain ⟨A, hA⟩ := hK.elim_directed_cover (fun U : B => U.val) (fun U => U.prop.1)
    (by rw [show (⋃ U : B, U.val) = univ from hwu]; exact subset_univ _) (fun A D =>
      ⟨⟨A.val ∪ D.val, A.prop.1.union D.prop.1,
        A.prop.2.1.union x₀ A.prop.2.2.2 D.prop.2.2.2 D.prop.2.1,
        A.prop.2.2.1.union D.prop.2.2.1, Or.inl A.prop.2.2.2⟩, subset_union_left, subset_union_right⟩)
  exact ⟨closure A.val, Metric.isCompact_of_isClosed_isBounded isClosed_closure
    A.prop.2.2.1.closure, A.prop.2.1.closure, hA.trans subset_closure⟩

open MeasureTheory in
private theorem connected_bound {G Y : Type u} [MetricSpace Y]
    (s : Finset G) (A : G → Set Y) (T : Set Y) (d : ℝ)
    (hd : 0 ≤ d) (hm : ∀ i ∈ s, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ d)
    (hT : IsPreconnected T) (ht : T ⊆ ⋃ i ∈ s, A i) :
    ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ s.card * d := by
  intro x hx y hy
  let f := fun z : Y => dist z x
  have ho := (hT.image f (continuous_id.dist continuous_const).continuousOn).ordConnected
  have hi : Icc 0 (dist x y) ⊆ f '' T :=
    ho.out (by simpa [f] using (mem_image_of_mem f hx))
      (by simpa [f, dist_comm] using (mem_image_of_mem f hy))
  have hcover : Icc 0 (dist x y) ⊆ ⋃ i ∈ s, f '' A i := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hi hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hw)
    obtain ⟨his, hwA⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨his, mem_image_of_mem f hwA⟩⟩
  have hv := calc
    ENNReal.ofReal (dist x y) = volume (Icc 0 (dist x y)) := by rw [Real.volume_Icc, sub_zero]
    _ ≤ volume (⋃ i ∈ s, f '' A i) := measure_mono hcover
    _ ≤ ∑ i ∈ s, volume (f '' A i) := measure_biUnion_finset_le s _
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal d := Finset.sum_le_sum fun i hi =>
      (Real.volume_le_diam _).trans (Metric.ediam_le_of_forall_dist_le (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact (abs_dist_sub_le a b x).trans (hm i hi a ha b hb)))
    _ = ENNReal.ofReal (s.card * d) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv

private theorem counter :
    ∃ (Y : Set ℝ) (e : ℤ → Y) (Z : Set Y) (C K : Set ℤ),
      IsCompact (univ : Set Y) ∧ IsClosed Z ∧ IsEmbedding e ∧ range e = Zᶜ ∧
      (∀ g : Multiplicative ℤ, Isometry (fun x : ℤ => Multiplicative.toAdd g + x)) ∧
      (∀ L : Set ℤ, IsCompact L →
        {g : Multiplicative ℤ |
          ((fun x : ℤ => Multiplicative.toAdd g + x) '' L ∩ L).Nonempty}.Finite) ∧
      IsCompact C ∧ (⋃ g : Multiplicative ℤ,
        (fun x : ℤ => Multiplicative.toAdd g + x) '' C = univ) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ g : Multiplicative ℤ in cofinite,
        Metric.diam ((fun x : ℤ => e (Multiplicative.toAdd g + x)) '' C) < ε) ∧
      IsCompact K ∧
      ∀ g : Multiplicative ℤ,
        (10 : ℝ) ≤ Metric.diam ((fun x : ℤ => e (Multiplicative.toAdd g + x)) '' K) := by
  let a (n : ℤ) := Real.arctan (n : ℝ)
  let b (n : ℤ) : ℝ := if n % 2 = 0 then 0 else 20
  let f (n : ℤ) := a n + b n
  have ha (n : ℤ) : -2 < a n ∧ a n < 2 := by
    have hp := Real.pi_lt_four
    have hl := Real.neg_pi_div_two_lt_arctan (n : ℝ)
    have hu := Real.arctan_lt_pi_div_two (n : ℝ)
    change -2 < Real.arctan (n : ℝ) ∧ Real.arctan (n : ℝ) < 2
    constructor <;> linarith
  have ham : StrictMono a := fun _ _ h => Real.arctan_strictMono (by exact_mod_cast h)
  have hb (n : ℤ) : b n = 0 ∨ b n = 20 := by dsimp [b]; split <;> simp
  have hsep (m n : ℤ) (h : b m ≠ b n) : 10 ≤ dist (f m) (f n) := by
    rw [Real.dist_eq]
    change 10 ≤ |a m + b m - (a n + b n)|
    obtain ⟨hm₁, hm₂⟩ := ha m
    obtain ⟨hn₁, hn₂⟩ := ha n
    rcases hb m with hm | hm <;> rcases hb n with hn | hn
    · exact (h (hm.trans hn.symm)).elim
    · rw [hm, hn, abs_of_nonpos (by linarith)]
      linarith
    · rw [hm, hn, abs_of_nonneg (by linarith)]
      linarith
    · exact (h (hm.trans hn.symm)).elim
  have hiso (n : ℤ) : ∃ r : ℝ, 0 < r ∧ ∀ m : ℤ, dist (f m) (f n) < r → m = n := by
    let r := min 1 (min (a n - a (n - 1)) (a (n + 1) - a n))
    have hr : 0 < r := lt_min zero_lt_one (lt_min
      (sub_pos.mpr (ham (by omega))) (sub_pos.mpr (ham (by omega))))
    refine ⟨r, hr, fun m hm => ?_⟩
    have heq : b m = b n := by
      by_contra hn
      exact (not_lt_of_ge (hsep m n hn)) (hm.trans_le ((min_le_left _ _).trans (by norm_num)))
    have hab : |a m - a n| < r := by
      rw [Real.dist_eq, show f m - f n = a m - a n by dsimp [f]; rw [heq]; ring] at hm
      exact hm
    have h₁ : r ≤ a n - a (n - 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : r ≤ a (n + 1) - a n := (min_le_right _ _).trans (min_le_right _ _)
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : a m ≤ a (n - 1) := ham.monotone (by omega)
      have := neg_abs_le (a m - a n)
      linarith
    · have h' : a (n + 1) ≤ a m := ham.monotone (by omega)
      have := le_abs_self (a m - a n)
      linarith
  let Y := closure (range f)
  let e (n : ℤ) : Y := ⟨f n, subset_closure (mem_range_self n)⟩
  have hY : IsCompact Y := isCompact_Icc.of_isClosed_subset isClosed_closure <|
    closure_minimal (by
      rintro _ ⟨n, rfl⟩
      obtain ⟨hl, hu⟩ := ha n
      rcases hb n with h | h <;> change -2 ≤ a n + b n ∧ a n + b n ≤ 22 <;>
        rw [h] <;> constructor <;> linarith) isClosed_Icc
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  have heinj : Function.Injective e := by
    intro m n h
    obtain ⟨r, hr, hs⟩ := hiso n
    have hf : f m = f n := congrArg Subtype.val h
    exact hs m (by rw [hf, dist_self]; exact hr)
  have heo (n : ℤ) : IsOpen ({e n} : Set Y) := by
    obtain ⟨r, hr, hs⟩ := hiso n
    have hsub : Metric.ball (f n) r ∩ range f ⊆ {f n} := by
      rintro _ ⟨hm, m, rfl⟩
      simp [hs m hm]
    have heq : Metric.ball (e n) r = {e n} := by
      apply Subset.antisymm
      · intro z hz
        have hz' : (z : ℝ) ∈ Metric.ball (f n) r ∩ closure (range f) := ⟨hz, z.prop⟩
        have hz'' := (closure_minimal hsub isClosed_singleton) (Metric.isOpen_ball.inter_closure hz')
        exact Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hz''))
      · exact singleton_subset_iff.mpr (Metric.mem_ball_self hr)
    rw [← heq]
    exact Metric.isOpen_ball
  have hemap : IsOpenMap e := by
    intro S _
    rw [show e '' S = ⋃ n : S, ({e n.val} : Set Y) by ext z; simp]
    exact isOpen_iUnion (fun n => heo n.val)
  refine ⟨Y, e, (range e)ᶜ, {0}, {0, 1}, isCompact_univ, ?_, ?_, by simp, ?_, ?_,
    isCompact_singleton, ?_, ?_, isCompact_singleton.insert 0, ?_⟩
  · simpa using (hemap univ isOpen_univ).isClosed_compl
  · exact (isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨continuous_of_discreteTopology, heinj, hemap⟩).isEmbedding
  · intro g
    refine Isometry.of_dist_eq fun m n => ?_
    simp only [Int.dist_eq, Int.cast_add]
    congr 1
    ring
  · intro L hL
    refine ((hL.finite_of_discrete.prod hL.finite_of_discrete).image
      (fun p : ℤ × ℤ => Multiplicative.ofAdd (p.1 - p.2))).subset ?_
    rintro g ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨(g.toAdd + x, x), ⟨hy, hx⟩, ?_⟩
    simp
  · apply eq_univ_of_forall
    intro n
    exact mem_iUnion.mpr ⟨Multiplicative.ofAdd n, 0, by simp, by simp⟩
  · intro ε hε
    exact Eventually.of_forall (by simpa using fun _ : Multiplicative ℤ => hε)
  · intro g
    let n := g.toAdd
    have hdiff : b n ≠ b (n + 1) := by
      dsimp [b]
      split <;> split <;> norm_num at * <;> omega
    have hd : 10 ≤ dist (e n) (e (n + 1)) := hsep n (n + 1) hdiff
    refine hd.trans (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace ?_ ?_)
    · exact ⟨0, by simp, by simp [n]⟩
    · exact ⟨1, by simp, rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_07923_c2.main := by
  refine ⟨?_, ?_, ?_, finite_cover, ?_, counter, leb, ?_⟩
  · intro G X Y _ _ _ _ _ _ _ Z e he hr ha hz hg
    refine ⟨?_, small_cover e⟩
    intro h C hC ε hε
    let U : Set (Set Y) := range fun y : Y => Metric.ball y (ε / 4)
    have hp : 0 < ε / 4 := by positivity
    have hu : ⋃₀ U = univ := eq_univ_of_forall fun y =>
      mem_sUnion.mpr ⟨_, ⟨y, rfl⟩, Metric.mem_ball_self hp⟩
    filter_upwards [h C hC U (by rintro _ ⟨y, rfl⟩; exact Metric.isOpen_ball) hu] with g hg
    obtain ⟨V, ⟨y, rfl⟩, hv⟩ := hg
    exact lt_of_le_of_lt ((Metric.diam_mono hv (Metric.isBounded_ball)).trans
      (Metric.diam_ball hp.le)) (by linarith)
  · intro G X Y _ _ _ m₁ m₂ e ht hc
    exact ⟨mono_metric m₁ m₂ e ht hc, mono_metric m₂ m₁ e ht.symm (ht ▸ hc)⟩
  · intro Y _ Z hZ y
    obtain ⟨_, H, hc, h0, ha⟩ := hZ
    rw [mem_closure_iff]
    intro U hU hy
    have hh : Continuous (fun t : I => H (y, t)) := hc.comp (continuous_const.prodMk continuous_id)
    have ho : IsOpen ((fun t : I => H (y, t)) ⁻¹' U) := hU.preimage hh
    obtain ⟨δ, hd, hδ⟩ := Metric.isOpen_iff.mp ho 0 (by change H (y, 0) ∈ U; rwa [h0])
    let t : I := ⟨min (δ / 2) 1, ⟨by positivity, min_le_right _ _⟩⟩
    have ht : (0 : ℝ) < t := lt_min (by positivity) zero_lt_one
    have htb : t ∈ Metric.ball 0 δ := by
      change dist (min (δ / 2) 1) 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      exact (min_le_left _ _).trans_lt (by linarith)
    exact ⟨H (y, t), hδ htb, ha y t ht⟩
  · intro G X Y _ _ _ _ _ _ _ _ _ e C he hg hC hu hs
    suffices h : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ g : G in cofinite, Metric.diam (translated e K g) < ε from ⟨h, small_cover e h⟩
    intro K hK ε hε
    obtain ⟨T, hT, hcT, hKT⟩ := compact_connected_hull K hK
    obtain ⟨s, hcover⟩ := finite_cover C T hg.2.1 hC hT hu
    let d := ε / (2 * (s.card + 1))
    have hd : 0 < d := by dsimp [d]; positivity
    have hprod : (s.card : ℝ) * d < ε := by
      dsimp [d]
      have hp : 0 < 2 * ((s.card : ℝ) + 1) := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hp]
      nlinarith
    have hsmall : ∀ᶠ g : G in cofinite, ∀ i ∈ s, Metric.diam (translated e C (g * i)) < d := by
      rw [Filter.eventually_all_finset]
      intro i hi
      exact (show Function.Injective (fun g : G => g * i) from
        fun _ _ h => mul_right_cancel h).tendsto_cofinite.eventually (hs d hd)
    filter_upwards [hsmall] with g hg'
    let f := fun x : X => e (g • x)
    let A := fun i : G => translated e C (g * i)
    have hc : IsPreconnected (f '' T) := hcT.image f
      (he.comp (hg.1 g).continuous).continuousOn
    have hcov : f '' T ⊆ ⋃ i ∈ s, A i := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
      obtain ⟨his, z, hz, rfl⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨his, z, hz, by simp [f, A, mul_smul]⟩⟩
    refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (by positivity) ?_) hprod
    exact fun x hx y hy => connected_bound s A (f '' T) d hd.le
      (fun i hi a ha b hb => (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace ha hb).trans
        (hg' i hi).le) hc hcov x (image_mono hKT hx) y (image_mono hKT hy)
  · intro G X _ _ _ _ _ x0
    refine ⟨fun h r _ => h _ (isCompact_closedBall _ _), ?_⟩
    intro h K hK
    obtain ⟨r, hKr⟩ := hK.isBounded.subset_closedBall x0
    exact (h (max r 1) (by positivity)).subset fun g hg => by
      obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := hg
      have hs := hKr.trans (Metric.closedBall_subset_closedBall (le_max_left r 1))
      exact ⟨g • y, ⟨y, hs hy, rfl⟩, hs hz⟩
