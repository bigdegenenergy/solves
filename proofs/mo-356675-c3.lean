import OMAStatements.S_mo_356675_c3

/-!
Proof of `OMA.S_mo_356675_c3.main` settling both parts of MathOverflow 356675
(Taras Banakh, https://mathoverflow.net/questions/356675, CC BY-SA 4.0):

1. General case (negative): we build on the counterexample space and continuous-fiber
   argument from `mo-356675`, proving `Cometrizable` directly with respect to the fine
   topology neighbourhoods `@nhds Space fine` and proving `¬ ZeroCometrizable` directly
   for bases of `fine`-open, `τ`-closed sets via `IsClosed.csSup_mem` on a continuous fiber.
2. Countable-network case (positive): adapted from `mo-356675-c2` and generalized to an
   arbitrary universe `Type u`.
-/

section

open Set Filter TopologicalSpace OMA.S_mo_356675_c3

namespace OMA.P_mo_356675_c3

universe u

section Counterexample

abbrev Core := List Bool × ℚ
abbrev Profile := Core → Core → ℝ

noncomputable def code : Profile ↪ (ℕ → Bool) :=
  Classical.choice ((Cardinal.le_def _ _).mp (by simp [Cardinal.mk_real]))

inductive Space : Type u
  | inl (d : Core)
  | inr (f : Profile) (x : ℝ)

noncomputable def stream : Space → ℕ → Option Bool
  | .inl d, k => d.1[k]?
  | .inr f _, k => some (code f k)

def height : Space → ℝ
  | .inl d => d.2
  | .inr _ x => x

noncomputable abbrev weak : TopologicalSpace Space :=
  .induced (fun z => (fun k => Encodable.encode (stream z k), height z)) inferInstance

lemma weak_metrizable : @MetrizableSpace Space weak := by
  let := weak
  refine Topology.IsEmbedding.metrizableSpace ⟨⟨rfl⟩, fun a b h => ?_⟩
  obtain ⟨h, hr⟩ := Prod.ext_iff.mp h
  replace h k : stream a k = stream b k := Encodable.encode_injective (congrFun h k)
  rcases a with d | ⟨f, x⟩ <;> rcases b with e | ⟨g, y⟩
  · rw [show d = e from Prod.ext (List.ext_getElem? h) (Rat.cast_injective hr)]
  · simpa [stream] using h d.1.length
  · simpa [stream] using h e.1.length
  · rw [code.injective (funext fun k => Option.some.inj (h k)), show x = y from hr]

def strip (f : Profile) (n : ℕ) (a b : ℝ) : Set Space :=
  {z | (∀ k, stream z k = some (code f k) ∨ n ≤ k ∧ stream z k = none) ∧ height z ∈ Ico a b}

lemma mem_strip (f n a b x) (h : x ∈ Ico a b) : Space.inr f x ∈ strip f n a b :=
  ⟨fun _ => .inl rfl, h⟩

lemma strip_mono (f) {n m : ℕ} (h : n ≤ m) {a b c d : ℝ} (hI : Ico c d ⊆ Ico a b) :
    strip f m c d ⊆ strip f n a b :=
  fun _ hz => ⟨fun k => (hz.1 k).imp_right (And.imp_left h.trans), hI hz.2⟩

lemma eq_of_mem_strip {f g y n a b} (h : Space.inr g y ∈ strip f n a b) : g = f :=
  code.injective (funext fun k => Option.some.inj ((h.1 k).resolve_right (nomatch ·.2)))

noncomputable def approach (f : Profile) (x : ℝ) (n : ℕ) : Core :=
  ((List.range n).map (code f), (Real.exists_seq_rat_strictAnti_tendsto x).choose n)

noncomputable def limitDist (f : Profile) (d : Core) (x : ℝ) : ℝ :=
  atTop.limUnder fun n => f (approach f x n) d

def badHeights (f : Profile) : Set ℝ := {x | ∃ d, ¬ ContinuousAt (limitDist f d) x}

def allowed (f : Profile) : Set ℝ := {x | (badHeights f).Countable → x ∉ badHeights f}

lemma allowed_dense (f : Profile) : Dense (allowed f) := by
  by_cases h : (badHeights f).Countable
  · exact (h.dense_compl ℝ).mono fun _ hx _ => hx
  · exact dense_univ.mono fun _ _ h' => (h h').elim

lemma endpoints (f : Profile) {l x u : ℝ} (hl : l < x) (hu : x < u) :
    ∃ a ∈ allowed f, ∃ b ∈ allowed f, x ∈ Ico a b ∧ Ico a b ⊆ Ioo l u := by
  obtain ⟨a, ha, hla, hax⟩ := (allowed_dense f).exists_between hl
  obtain ⟨b, hb, hxb, hbu⟩ := (allowed_dense f).exists_between hu
  exact ⟨a, ha, b, hb, ⟨hax.le, hxb⟩, fun _ hy => ⟨hla.trans_le hy.1, hy.2.trans hbu⟩⟩

abbrev fine : TopologicalSpace Space where
  IsOpen U := ∀ f x, .inr f x ∈ U →
    ∃ n, ∃ a ∈ allowed f, ∃ b ∈ allowed f, x ∈ Ico a b ∧ strip f n a b ⊆ U
  isOpen_univ f x _ := by
    obtain ⟨a, ha, b, hb, h, -⟩ := endpoints f (sub_one_lt x) (lt_add_one x)
    exact ⟨0, a, ha, b, hb, h, subset_univ _⟩
  isOpen_inter U V hU hV f x hx := by
    obtain ⟨n, a, ha, b, hb, h, hs⟩ := hU f x hx.1
    obtain ⟨m, c, hc, d, hd, h', hs'⟩ := hV f x hx.2
    exact ⟨max n m, max a c, max_rec' (· ∈ allowed f) ha hc, min b d, min_rec' (· ∈ allowed f) hb hd,
      ⟨max_le h.1 h'.1, lt_min h.2 h'.2⟩, subset_inter
        ((strip_mono f (le_max_left ..) (Ico_subset_Ico (le_max_left ..) (min_le_left ..))).trans hs)
        ((strip_mono f (le_max_right ..) (Ico_subset_Ico (le_max_right ..) (min_le_right ..))).trans hs')⟩
  isOpen_sUnion S hS f x := fun ⟨U, hU, hx⟩ => by
    obtain ⟨n, a, ha, b, hb, h, hs⟩ := hS U hU f x hx
    exact ⟨n, a, ha, b, hb, h, hs.trans (subset_sUnion_of_mem hU)⟩

lemma isOpen_strip {f : Profile} {n : ℕ} {a b : ℝ} (ha : a ∈ allowed f) (hb : b ∈ allowed f) :
    @IsOpen Space fine (strip f n a b) := fun _ _ hy => by
  obtain rfl := eq_of_mem_strip hy
  exact ⟨n, a, ha, b, hb, hy.2, subset_rfl⟩

lemma tendsto_point {α} {l : Filter α} {g : α → Space} {f : Profile} {x : ℝ}
    (H : ∀ n, ∀ a ∈ allowed f, ∀ b, x ∈ Ico a b → g ⁻¹' strip f n a b ∈ l) :
    Tendsto g l (@nhds Space fine (.inr f x)) := by
  let := fine
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨n, a, ha, b, -, h, hs⟩ := hV f x hx
  exact mem_of_superset (H n a ha b h) (preimage_mono (hs.trans hVU))

lemma approach_tendsto (f : Profile) (x : ℝ) :
    Tendsto (fun n => Space.inl (approach f x n)) atTop (@nhds Space fine (.inr f x)) := by
  obtain ⟨-, hgt, ht⟩ := (Real.exists_seq_rat_strictAnti_tendsto x).choose_spec
  refine tendsto_point fun n a _ b h => ?_
  filter_upwards [eventually_ge_atTop n, ht.eventually_lt_const h.2] with m hm hmb
  refine ⟨fun k => ?_, h.1.trans (hgt m).le, hmb⟩
  rcases lt_or_ge k m with hk | hk <;> simp [stream, approach, hk, hm.trans]

lemma fine_le_weak : fine ≤ weak := by
  let := fine
  refine continuous_iff_le_induced.mp (.prodMk (continuous_pi fun k => ?_) ?_)
  · refine continuous_discrete_rng.mpr fun j f x hz => ?_
    obtain ⟨a, ha, b, hb, h, -⟩ := endpoints f (sub_one_lt x) (lt_add_one x)
    exact ⟨k + 1, a, ha, b, hb, h, fun z hz' =>
      (congrArg Encodable.encode ((hz'.1 k).resolve_right (Nat.not_succ_le_self k ·.1))).trans hz⟩
  · refine continuous_def.mpr fun U hU f x hz => ?_
    obtain ⟨l, u, hx, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hz)
    obtain ⟨a, ha, b, hb, h, h'⟩ := endpoints f hx.1 hx.2
    exact ⟨0, a, ha, b, hb, h, fun z hz => hs (h' hz.2)⟩

lemma isClosed_strip {f n a b} (ha : a ∈ allowed f) (hb : b ∈ allowed f) :
    @IsClosed Space fine (strip f n a b) := by
  let := fine
  refine ⟨fun g y hz => ?_⟩
  by_cases hg : g = f
  · subst g
    rcases lt_or_ge y a with h | h
    · obtain ⟨c, hc, -, hcy⟩ := (allowed_dense f).exists_between (sub_one_lt y)
      exact ⟨n, c, hc, a, ha, ⟨hcy.le, h⟩, fun z hz h' => h'.2.1.not_gt hz.2.2⟩
    · have hby : b ≤ y := le_of_not_gt fun h' => hz (mem_strip _ _ _ _ _ ⟨h, h'⟩)
      obtain ⟨d, hd, hyd, -⟩ := (allowed_dense f).exists_between (lt_add_one y)
      exact ⟨n, b, hb, d, hd, ⟨hby, hyd⟩, fun z hz h' => hz.2.1.not_gt h'.2.2⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp (code.injective.ne hg)
    obtain ⟨c, hc, d, hd, h, -⟩ := endpoints g (sub_one_lt y) (lt_add_one y)
    refine ⟨k + 1, c, hc, d, hd, h, fun z hz h' => hk ?_⟩
    have h1 := (hz.1 k).resolve_right (Nat.not_succ_le_self k ·.1)
    rcases h'.1 k with h2 | h2 <;> simp_all

lemma fine_zeroDimensional : @ZeroDimensional Space fine := by
  let := fine
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.2) ?_
  rintro (d | ⟨f, x⟩) U hx hU
  · have := weak_metrizable
    exact ⟨{.inl d}, ⟨IsClosed.mono (@isClosed_singleton _ weak _ _) fine_le_weak, fun _ _ h => nomatch h⟩,
      rfl, singleton_subset_iff.mpr hx⟩
  · obtain ⟨n, a, ha, b, hb, h, hs⟩ := hU f x hx
    exact ⟨_, ⟨isClosed_strip ha hb, isOpen_strip ha hb⟩, mem_strip f n a b x h, hs⟩

lemma isClosed_weak_stripIcc (f : Profile) (n : ℕ) (a b : ℝ) :
    @IsClosed Space weak
      {z | (∀ k, stream z k = some (code f k) ∨ n ≤ k ∧ stream z k = none) ∧ height z ∈ Icc a b} := by
  let := weak
  have hcont : Continuous (fun z : Space => (fun k => Encodable.encode (stream z k), height z)) :=
    continuous_induced_dom
  have h1 : IsClosed (⋂ k : ℕ, {z : Space | stream z k = some (code f k) ∨ n ≤ k ∧ stream z k = none}) := by
    refine isClosed_iInter fun k => ?_
    let S : Set ℕ :=
      {m | m = Encodable.encode (some (code f k)) ∨ n ≤ k ∧ m = Encodable.encode (none : Option Bool)}
    have hpre : {z : Space | stream z k = some (code f k) ∨ n ≤ k ∧ stream z k = none} =
        (fun z : Space => Encodable.encode (stream z k)) ⁻¹' S := by
      ext z
      change (stream z k = some (code f k) ∨ n ≤ k ∧ stream z k = none) ↔
        (Encodable.encode (stream z k) = Encodable.encode (some (code f k)) ∨
          n ≤ k ∧ Encodable.encode (stream z k) = Encodable.encode (none : Option Bool))
      simp only [Encodable.encode_injective.eq_iff]
    rw [hpre]
    exact (isClosed_discrete S).preimage ((continuous_apply k).comp (continuous_fst.comp hcont))
  have h2 : IsClosed (height ⁻¹' Icc a b) :=
    isClosed_Icc.preimage (continuous_snd.comp hcont)
  have heq : {z : Space | (∀ k, stream z k = some (code f k) ∨ n ≤ k ∧ stream z k = none) ∧ height z ∈ Icc a b} =
      (⋂ k : ℕ, {z : Space | stream z k = some (code f k) ∨ n ≤ k ∧ stream z k = none}) ∩ (height ⁻¹' Icc a b) := by
    ext z
    simp
  rw [heq]
  exact h1.inter h2

lemma fine_cometrizable : @Cometrizable Space fine := by
  refine ⟨weak, fine_le_weak, weak_metrizable, fun z U hU => ?_⟩
  rcases z with d | ⟨f, x⟩
  · let := weak
    have := weak_metrizable
    have hopen : @IsOpen Space fine {.inl d} := fun _ _ h => nomatch h
    have hclosed : IsClosed ({Space.inl d} : Set Space) := isClosed_singleton
    have hmem : Space.inl d ∈ U := @mem_of_mem_nhds Space fine _ _ hU
    refine ⟨{.inl d}, @IsOpen.mem_nhds Space fine _ _ hopen rfl,
      singleton_subset_iff.mpr hmem, ?_⟩
    rw [hclosed.closure_eq]
    exact singleton_subset_iff.mpr hmem
  · obtain ⟨W, hWU, hW, hx⟩ := (@mem_nhds_iff Space fine _ _).mp hU
    obtain ⟨n, a, ha, c, hc, hxc, hstrip⟩ := hW f x hx
    obtain ⟨b, hb, hxb, hbc⟩ := (allowed_dense f).exists_between hxc.2
    refine ⟨strip f n a b,
      @IsOpen.mem_nhds Space fine _ _ (isOpen_strip ha hb) (mem_strip f n a b x ⟨hxc.1, hxb⟩),
      (strip_mono f le_rfl (Ico_subset_Ico_right hbc.le)).trans (hstrip.trans hWU), ?_⟩
    let K : Set Space :=
      {w | (∀ k, stream w k = some (code f k) ∨ n ≤ k ∧ stream w k = none) ∧ height w ∈ Icc a b}
    have hsubK : strip f n a b ⊆ K := fun w hw => ⟨hw.1, Ico_subset_Icc_self hw.2⟩
    have hKsub : K ⊆ strip f n a c := fun w hw => ⟨hw.1, hw.2.1, hw.2.2.trans_lt hbc⟩
    exact ((@closure_minimal Space weak _ _ hsubK (isClosed_weak_stripIcc f n a b)).trans hKsub).trans
      (hstrip.trans hWU)

lemma countable_not_continuousAt {f : ℝ → ℝ} (h : ∀ x, ContinuousWithinAt f (Ici x) x) :
    {x | ¬ ContinuousAt f x}.Countable := by
  have H : ∀ U ∈ countableBasis ℝ, (f ⁻¹' U \ interior (f ⁻¹' U)).Countable := fun U hU => by
    refine (countable_setOfPred_isolated_right_within (s := f ⁻¹' U \ interior (f ⁻¹' U))).mono
      fun x hx => And.intro hx ?_
    obtain ⟨b, hb, hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      (h x ((isOpen_of_mem_countableBasis hU).mem_nhds hx.1))
    exact empty_mem_iff_bot.mp (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hb, fun y hy =>
      hy.2.1.2 (interior_maximal (Ioo_subset_Ico_self.trans hs) isOpen_Ioo ⟨hy.2.2, hy.1⟩)⟩)
  refine ((countable_countableBasis ℝ).biUnion H).mono fun x hx => ?_
  by_contra h'
  exact hx ((isBasis_countableBasis ℝ).nhds_hasBasis.tendsto_right_iff.mpr fun U hU =>
    mem_interior_iff_mem_nhds.mp (by_contra fun hn => h' (mem_biUnion hU.1 ⟨hU.2, hn⟩)))

lemma exists_continuous_fiber [m : MetricSpace Space] (hle : fine ≤ m.toUniformSpace.toTopologicalSpace) :
    ∃ f, Continuous (Space.inr f) := by
  let f : Profile := fun d e => dist (Space.inl d) (Space.inl e)
  have htail (x : ℝ) := (approach_tendsto f x).mono_right (nhds_mono hle)
  have hc (d : Core) : limitDist f d = fun x => dist (Space.inr f x) (.inl d) :=
    funext fun x => ((htail x).dist tendsto_const_nhds).limUnder_eq
  have hcnt : (badHeights f).Countable := by
    simp only [badHeights, ofPred_exists]
    refine countable_iUnion fun d => countable_not_continuousAt fun x => ?_
    rw [hc]
    exact ((tendsto_point (g := Space.inr f) fun n a _ b h => mem_of_superset (Ico_mem_nhdsGE_of_mem h)
      (mem_strip f n a b)).mono_right (nhds_mono hle)).dist tendsto_const_nhds
  have hall (d x) : ContinuousAt (limitDist f d) x := by
    by_contra h
    have hx : x ∉ allowed f := fun ha => ha hcnt ⟨d, h⟩
    apply h
    rw [hc]
    exact ((tendsto_point (g := Space.inr f) fun n a ha b h => mem_of_superset
      (Ico_mem_nhds (h.1.lt_of_ne (ne_of_mem_of_not_mem ha hx)) h.2) (mem_strip f n a b)).mono_right
        (nhds_mono hle)).dist tendsto_const_nhds
  refine ⟨f, continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (htail x) _ (half_pos hε)).exists
  rw [dist_comm] at hn
  have hd := hall (approach f x n) x
  rw [hc] at hd
  filter_upwards [hd.eventually_lt_const hn] with y hy
  linarith [dist_triangle_right (Space.inr f y) (.inr f x) (.inl (approach f x n))]

lemma not_fine_zeroCometrizable : ¬ @ZeroCometrizable Space fine := by
  rintro ⟨τ, hle, hmet, B, hb, hB⟩
  let := τ
  have := hmet
  let := metrizableSpaceMetric Space
  obtain ⟨f, hf⟩ := exists_continuous_fiber hle
  obtain ⟨a, ha, b, hb', h0, -⟩ := endpoints f (sub_one_lt (0 : ℝ)) (lt_add_one (0 : ℝ))
  obtain ⟨W, hW, haW, hWsub⟩ := @IsTopologicalBasis.exists_subset_of_mem_open Space fine B hb _ _
    (mem_strip f 0 a b a ⟨le_rfl, h0.1.trans_lt h0.2⟩) (isOpen_strip ha hb')
  let A : Set ℝ := Space.inr f ⁻¹' W
  have hA_ne : A.Nonempty := ⟨a, haW⟩
  have hA_bdd : BddAbove A := ⟨b, fun y hy => (hWsub hy).2.2.le⟩
  have hA_closed : IsClosed A := (hB W hW).2.preimage hf
  have hs_mem : sSup A ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  obtain ⟨n, c, hc, d, hd, hsd, hstrip⟩ := (hB W hW).1 f (sSup A) hs_mem
  let z : ℝ := (sSup A + d) / 2
  have hsz : sSup A < z := by dsimp [z]; linarith [hsd.2]
  have hzd : z < d := by dsimp [z]; linarith [hsd.2]
  have hz_mem : z ∈ A := hstrip (mem_strip f n c d z ⟨hsd.1.trans hsz.le, hzd⟩)
  exact hsz.not_ge (le_csSup hA_bdd hz_mem)

lemma not_general :
    ¬ ∀ (X : Type u) [TopologicalSpace X],
      ZeroDimensional X → Cometrizable X → ZeroCometrizable X :=
  fun h => not_fine_zeroCometrizable (@h Space fine fine_zeroDimensional fine_cometrizable)

end Counterexample

section CosmicProof

variable {X : Type u} (t : TopologicalSpace X) [τ : TopologicalSpace X]

lemma closed_union (D : ℕ → Set X) (hd : ∀ n, IsClosed (D n))
    (tail : ∀ x ∉ ⋃ n, D n, ∃ k : ℕ, ∃ H : Set X,
      IsClosed H ∧ x ∉ H ∧ ∀ n ≥ k, D n ⊆ H) :
    IsClosed (⋃ n, D n) := by
  refine isClosed_of_closure_subset fun x hx => by_contra fun h => ?_
  obtain ⟨k, H, hc, hxo, hs⟩ := tail x h
  have hl := (finite_lt_nat k).isClosed_biUnion fun n _ => hd n
  refine (closure_minimal (iUnion_subset fun n => ?_) (hl.union hc) hx).elim
    (fun a => h (iUnion₂_subset (fun n _ => subset_iUnion D n) a)) hxo
  exact (lt_or_ge n k).elim (fun a => subset_union_of_subset_left (subset_biUnion_of_mem (u := D) (s := {i | i < k}) a) _)
    fun a => (hs n a).trans subset_union_right

def Covers : Prop :=
  ∀ U : Set X, @IsOpen X t U → ∃ D : ℕ → Set X,
    (∀ n, IsClosed (D n) ∧ D n ⊆ U) ∧ ∀ x ∈ U, ∃ n, D n ∈ @nhds X t x

lemma covers_of_network (hn : @HasCountableNetwork X t)
    (hc : ∀ x : X, ∀ U ∈ @nhds X t x, ∃ C : Set X, IsClosed C ∧ C ∈ @nhds X t x ∧ C ⊆ U) :
    Covers t := by
  intro U hu
  obtain ⟨N, hN, hnet⟩ := hn
  obtain ⟨s, hs⟩ := (hN.insert ∅).exists_eq_range (insert_nonempty _ _)
  have aux (n : ℕ) : ∃ D : Set X, (IsClosed D ∧ D ⊆ U) ∧
      ((∃ C : Set X, (IsClosed C ∧ C ⊆ U) ∧ s n ⊆ @interior X t C) → s n ⊆ @interior X t D) := by
    by_cases h : ∃ C : Set X, (IsClosed C ∧ C ⊆ U) ∧ s n ⊆ @interior X t C
    exacts [h.imp fun _ a => ⟨a.1, fun _ => a.2⟩, ⟨∅, ⟨isClosed_empty, empty_subset _⟩, h.elim⟩]
  choose D hd hD using aux
  refine ⟨D, hd, fun x hx => ?_⟩
  obtain ⟨C, h1, h2, h3⟩ := hc x U (@IsOpen.mem_nhds X t _ _ hu hx)
  obtain ⟨S, hS, hxs, hsi⟩ := hnet _ (@isOpen_interior X t _) x
    ((@mem_interior_iff_mem_nhds X t _ _).2 h2)
  obtain ⟨n, rfl⟩ := show S ∈ range s from hs ▸ mem_insert_of_mem _ hS
  exact ⟨n, (@mem_interior_iff_mem_nhds X t _ _).1 (hD n ⟨C, ⟨h1, h3⟩, hsi⟩ hxs)⟩

lemma separate [SecondCountableTopology X] (hz : ZeroDimensional X)
    {F U : Set X} (hf : IsClosed F) (hu : IsOpen U) (hs : F ⊆ U) :
    ∃ W : Set X, IsClopen W ∧ F ⊆ W ∧ W ⊆ U := by
  classical
  obtain ⟨b, hb, cb, bas⟩ := IsTopologicalBasis.exists_countable hz
  let c := {V ∈ b | V ⊆ U ∨ V ⊆ Fᶜ}
  have cc : c.Countable := cb.mono (sep_subset _ _)
  obtain ⟨V, hv⟩ := (cc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have prop n : IsClopen (V n) ∧ (V n ⊆ U ∨ V n ⊆ Fᶜ) := by
    obtain h | h : V n ∈ insert ∅ c := hv ▸ mem_range_self n
    exacts [h ▸ ⟨isClopen_empty, .inl (empty_subset _)⟩, ⟨hb h.1, h.2⟩]
  have cov x : ∃ n, x ∈ V n := by
    obtain ⟨O, hO, hx, h⟩ : ∃ O, IsOpen O ∧ x ∈ O ∧ (O ⊆ U ∨ O ⊆ Fᶜ) := by
      by_cases a : x ∈ F
      exacts [⟨U, hu, hs a, .inl subset_rfl⟩, ⟨_, hf.isOpen_compl, a, .inr subset_rfl⟩]
    obtain ⟨S, hS, a, d⟩ := bas.exists_subset_of_mem_open hx hO
    obtain ⟨n, rfl⟩ := show S ∈ range V from hv ▸ mem_insert_of_mem _ ⟨hS, h.imp d.trans d.trans⟩
    exact ⟨n, a⟩
  have lc : Continuous fun x => Nat.find (cov x) := continuous_discrete_rng.2 fun n =>
    preimage_find_eq_disjointed V cov n ▸
      (disjointedRec (fun _ i h => h.diff (prop i).1) (prop n).1).isOpen
  exact ⟨_, (isClopen_discrete {n | V n ⊆ U}).preimage lc,
    fun x hx => (prop _).2.resolve_right fun h => h (Nat.find_spec (cov x)) hx,
    fun x h => h (Nat.find_spec (cov x))⟩

variable [NormalSpace X]

lemma expand (hle : t ≤ τ) (cov : Covers t)
    {F U : Set X} (hf : IsClosed F) (hu : @IsOpen X t U) (hfu : F ⊆ U) :
    ∃ G : Set X, IsClosed G ∧ G ⊆ U ∧ ∀ x ∈ F, G ∈ @nhds X t x := by
  obtain ⟨D, hd, hD⟩ := cov U hu
  obtain ⟨E, he, hE⟩ := cov Fᶜ (hle _ hf.isOpen_compl)
  choose W ho hw hcl using fun i => normal_exists_closure_subset hf (he i).1.isOpen_compl
    (subset_compl_comm.1 (he i).2)
  let G n := D n ∩ closure (⋂ i ≤ n, W i)
  have hi : ∀ x ∈ F, (⋃ n, G n) ∈ @nhds X t x := fun x hx => by
    obtain ⟨n, hn⟩ := hD x (hfu hx)
    have hp := (finite_le_nat n).isOpen_biInter fun i _ => ho i
    exact Filter.mem_of_superset (Filter.inter_mem hn (nhds_mono hle (hp.mem_nhds
      (mem_iInter₂.2 fun i _ => hw i hx)))) fun y h => mem_iUnion.2 ⟨n, h.1, subset_closure h.2⟩
  refine ⟨_, closed_union G (fun n => (hd n).1.inter isClosed_closure) fun x hx => ?_,
    iUnion_subset fun n => inter_subset_left.trans (hd n).2, hi⟩
  obtain ⟨i, hxi⟩ := hE x fun a => hx (@mem_of_mem_nhds X t _ _ (hi x a))
  exact ⟨i, _, isClosed_closure, fun a => hcl i a (@mem_of_mem_nhds X t _ _ hxi), fun n hin =>
    inter_subset_right.trans (closure_mono (iInter₂_subset i hin))⟩

lemma refine_clopen (hz : ZeroDimensional X) [SecondCountableTopology X] (hle : t ≤ τ) (cov : Covers t)
    {U : Set X} (hu : @IsClopen X t U) {x : X} (hx : x ∈ U) (hpt : IsClosed {x}) :
    ∃ S : Set X, @IsOpen X t S ∧ IsClosed S ∧ x ∈ S ∧ S ⊆ U := by
  obtain ⟨K, hk, hK⟩ := cov Uᶜ hu.1.isOpen_compl
  obtain ⟨D, hd, hD⟩ := cov U hu.2
  let State := {p : Set X × Set X // IsClosed p.1 ∧ IsClopen p.2 ∧ p.1 ⊆ U ∩ p.2}
  have step (n : ℕ) (p : State) : ∃ q : State,
      (∀ y ∈ p.1.1, q.1.1 ∈ @nhds X t y) ∧ q.1.2 ⊆ p.1.2 ∩ (K n)ᶜ ∧ D n ∩ q.1.2 ⊆ q.1.1 := by
    obtain ⟨⟨a, b⟩, ha, hb, hab⟩ := p
    obtain ⟨W, hw, haw, hwc⟩ := separate hz ha (hb.2.inter (hk n).1.isOpen_compl)
      fun y h => ⟨(hab h).2, fun c => (hk n).2 c (hab h).1⟩
    obtain ⟨G, hg, hgu, hag⟩ := expand t hle cov ha (@IsOpen.inter X t _ _ hu.2 (hle _ hw.2))
      (subset_inter (hab.trans inter_subset_left) haw)
    exact ⟨⟨(G ∪ D n ∩ W, W), hg.union ((hd n).1.inter hw.1), hw,
        union_subset hgu (inter_subset_inter_left _ (hd n).2)⟩,
      fun y h => Filter.mem_of_superset (hag y h) subset_union_left, hwc, subset_union_right⟩
  choose next ha hb hc using step
  let p : ℕ → State := Nat.rec ⟨({x}, univ), hpt, isClopen_univ, singleton_subset_iff.2 ⟨hx, trivial⟩⟩ next
  have anti : Antitone fun n => (p n).1.2 :=
    antitone_nat_of_succ_le fun n => (hb n (p n)).trans inter_subset_left
  refine ⟨⋃ n, (p n).1.1, (@isOpen_iff_mem_nhds X t _).2 fun y hy => ?_,
    closed_union _ (fun n => (p n).2.1) fun y hy => ?_, mem_iUnion.2 ⟨0, rfl⟩,
    iUnion_subset fun n => (p n).2.2.2.trans inter_subset_left⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    exact Filter.mem_of_superset (ha n (p n) y hn) (subset_iUnion (fun j => (p j).1.1) (n + 1))
  · obtain ⟨i, hi⟩ : ∃ i, y ∉ (p (i + 1)).1.2 := by
      by_cases h : y ∈ U
      · obtain ⟨i, hi⟩ := hD y h
        exact ⟨i, fun a => hy (mem_iUnion.2 ⟨i + 1, hc i (p i) ⟨@mem_of_mem_nhds X t _ _ hi, a⟩⟩)⟩
      · obtain ⟨i, hi⟩ := hK y h
        exact ⟨i, fun a => (hb i (p i) a).2 (@mem_of_mem_nhds X t _ _ hi)⟩
    exact ⟨i + 1, _, (p (i + 1)).2.2.1.1, hi, fun n hn => ((p n).2.2.2.trans inter_subset_right).trans (anti hn)⟩

lemma cosmic_zeroCometrizable :
    ∀ (X : Type u) [TopologicalSpace X],
      HasCountableNetwork X → ZeroDimensional X → Cometrizable X → ZeroCometrizable X := by
  intro X t ⟨N, cn, net⟩ hz ⟨τ, hle, hm, hcl⟩
  have : Countable {S ∈ N | S.Nonempty} := (cn.mono (sep_subset _ _)).to_subtype
  have : SeparableSpace X := ⟨range fun S : {S ∈ N | S.Nonempty} => S.2.2.some, countable_range _,
    dense_iff_inter_open.2 fun U hu ⟨x, hx⟩ => by
      obtain ⟨S, hs, a, b⟩ := net U (hle _ hu) x hx
      let i : {S ∈ N | S.Nonempty} := ⟨S, hs, x, a⟩
      exact ⟨_, b i.2.2.some_mem, i, rfl⟩⟩
  let := metrizableSpaceMetric X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have ht : T2Space X := inferInstance
  have e := (isBasis_countableBasis X).eq_generateFrom
  have ob := fun U (hu : U ∈ countableBasis X) => hle _ ((isBasis_countableBasis X).isOpen hu)
  let I := {p ∈ N ×ˢ countableBasis X | ∃ V, @IsClopen X t V ∧ p.1 ⊆ V ∧ V ⊆ p.2}
  have : Countable I := ((cn.prod (countable_countableBasis X)).mono (sep_subset _ _)).to_subtype
  choose f hf h1 h2 using fun i : I => i.2.2
  let G := range f ∪ compl '' range f
  let := t
  have hts : t ≤ generateFrom G := le_generateFrom <| by
    rintro _ (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    exacts [(hf i).2, (hf i).1.isOpen_compl]
  have hst : generateFrom G ≤ τ := (le_generateFrom fun U hu =>
      (@isOpen_iff_forall_mem_open X (generateFrom G) U).2 fun x hx => by
    obtain ⟨V, hv, a, d⟩ := IsTopologicalBasis.exists_subset_of_mem_open hz hx (ob U hu)
    obtain ⟨S, hs, m, l⟩ := net V hv.2 x a
    let i : I := ⟨(S, U), ⟨hs, hu⟩, V, hv, l, d⟩
    exact ⟨_, h2 i, isOpen_generateFrom_of_mem (.inl (mem_range_self i)), h1 i m⟩).trans_eq
      e.symm
  let σ := generateFrom G
  have := t2Space_antitone hst ht
  have : SecondCountableTopology X := ⟨G, (countable_range f).union ((countable_range f).image _), rfl⟩
  have base i : IsClopen (f i) :=
    ⟨⟨isOpen_generateFrom_of_mem (.inr (mem_image_of_mem _ (mem_range_self i)))⟩,
      isOpen_generateFrom_of_mem (.inl (mem_range_self i))⟩
  have hz' : ZeroDimensional X := by
    apply (isTopologicalBasis_of_subbasis (s := G) rfl).of_isOpen_of_subset fun _ h => IsClopen.isOpen h
    rintro _ ⟨F, ⟨hF, hs⟩, rfl⟩
    have c : ∀ s ∈ F, IsClopen s := fun s h => by
      obtain ⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩ := hs h
      exacts [base i, (base i).compl]
    exact ⟨isClosed_sInter fun s h => (c s h).1, hF.isOpen_sInter fun s h => (c s h).2⟩
  have : RegularSpace X := .of_hasBasis (fun _ => hz'.nhds_hasBasis) fun _ _ h => h.1.1
  have cov := covers_of_network t ⟨N, cn, net⟩ fun x U h =>
    let ⟨V, hv, _, k⟩ := hcl x U h
    ⟨@closure X τ V, IsClosed.mono (@isClosed_closure X τ V) hst,
      Filter.mem_of_superset hv (@subset_closure X τ V), k⟩
  let := t
  refine ⟨σ, hts, inferInstance, {S | IsOpen S ∧ @IsClosed X σ S}, ?_, fun _ h => h⟩
  apply isTopologicalBasis_of_isOpen_of_nhds fun _ h => h.1
  intro x U hx hu
  obtain ⟨V, hv, a, d⟩ := IsTopologicalBasis.exists_subset_of_mem_open hz hx hu
  let := σ
  obtain ⟨S, ho, hc, m, l⟩ := refine_clopen t hz' hts cov hv a isClosed_singleton
  exact ⟨S, ⟨ho, hc⟩, m, l.trans d⟩

end CosmicProof

end OMA.P_mo_356675_c3

theorem OMA.solution : type_of% @OMA.S_mo_356675_c3.main :=
  ⟨OMA.P_mo_356675_c3.not_general, OMA.P_mo_356675_c3.cosmic_zeroCometrizable⟩

end
