import OMAStatements.S_mo_195174_c2

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology Pointwise

private abbrev C := AddCircle (1 : ℝ)
private noncomputable abbrev μ : Measure C := volume

private theorem circle_mul_preserving (n : ℕ) (hn : n ≠ 0) :
    MeasurePreserving (fun x : C => n • x) μ μ := by
  have h : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  simpa only [natCast_zsmul] using (measurePreserving_zsmul μ h)

private def arc (a : ℝ≥0∞) : Set C := closedBall 0 (a.toReal / 2)

private theorem measure_arc {a : ℝ≥0∞} (ha : a ≤ 1) : μ (arc a) = a := by
  have ht : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have hr : a.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa)
  rw [arc, AddCircle.volume_closedBall, show 2 * (a.toReal / 2) = a.toReal by ring,
    min_eq_right hr, ENNReal.ofReal_toReal ht]

private theorem arc_mono {a b : ℝ≥0∞} (h : a ≤ b) (hb : b ≤ 1) : arc a ⊆ arc b :=
  closedBall_subset_closedBall (div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hb) h) (by norm_num))

private theorem small_targets (ψ : ℕ → ℝ≥0∞) (hψ : ∀ n, ψ n ≤ 1)
    (h : Tendsto ψ atTop (𝓝 0)) :
    ∃ A : ℕ → Set C, (∀ n, MeasurableSet (A n)) ∧ (∀ n, μ (A n) = ψ n) ∧
      ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (n + 1 : ℕ) • x ∉ A n := by
  classical
  let d : ℕ → ℝ≥0∞ := fun k => (2⁻¹ : ℝ≥0∞) ^ k
  have hd (k : ℕ) : d k ≤ 1 := pow_le_one₀ (zero_le : 0 ≤ (2⁻¹ : ℝ≥0∞)) (by simp)
  choose N hN using fun k => eventually_atTop.1
    (ENNReal.tendsto_nhds_zero.1 h (d (k + 1)) (pos_iff_ne_zero.2 (pow_ne_zero _ (by simp))))
  let D : ℕ → ℕ := fun k => N k + k + 1
  have hex (n : ℕ) : ∃ k, n < D k := ⟨n, by dsimp [D]; omega⟩
  let k : ℕ → ℕ := fun n => Nat.find (hex n)
  have hk (n : ℕ) : n < D (k n) := Nat.find_spec (hex n)
  have hm (n : ℕ) : ψ n ≤ d (k n) := by
    rcases hkn : k n with _ | j
    · simpa [d, hkn] using hψ n
    · have hj : j < Nat.find (hex n) := by change j < k n; omega
      have hj' := Nat.find_min (hex n) hj
      exact hN j n (by dsimp [D] at hj'; omega)
  have hkl : Tendsto k atTop atTop := by
    refine tendsto_atTop_atTop.2 fun j => ⟨(Finset.range j).sup D, fun n hn => ?_⟩
    by_contra! hj
    exact (not_lt_of_ge ((Finset.le_sup (f := D) (Finset.mem_range.2 hj)).trans hn)) (hk n)
  let M : ℕ → ℕ := fun j => ∏ i ∈ Finset.range (D j), (i + 1)
  have hM (j : ℕ) : M j ≠ 0 := Finset.prod_ne_zero_iff.2 (by simp)
  have hdiv (n : ℕ) : n + 1 ∣ M (k n) :=
    Finset.dvd_prod_of_mem (fun i => i + 1) (Finset.mem_range.2 (hk n))
  choose q hq using hdiv
  have hq₀ (n : ℕ) : q n ≠ 0 := by
    intro hz
    exact hM (k n) (by simp [hq n, hz])
  let A : ℕ → Set C := fun n => (fun x => q n • x) ⁻¹' arc (ψ n)
  let B : ℕ → Set C := fun j => (fun x => M j • x) ⁻¹' arc (d j)
  have hB (j : ℕ) : μ (B j) = d j :=
    ((circle_mul_preserving _ (hM j)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet).trans (measure_arc (hd j))
  refine ⟨A, fun n => (circle_mul_preserving _ (hq₀ n)).measurable measurableSet_closedBall,
    fun n => ((circle_mul_preserving _ (hq₀ n)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet).trans (measure_arc (hψ n)), ?_⟩
  have hb : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∉ B j := by
    apply ae_eventually_notMem
    simpa only [hB, d, ENNReal.tsum_geometric_two] using (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤)
  filter_upwards [hb] with x hx
  filter_upwards [hkl.eventually hx] with n hn
  intro ha
  apply hn
  change M (k n) • x ∈ arc (d (k n))
  rw [hq n, mul_comm, mul_smul]
  exact arc_mono (hm n) (hd _) ha

private theorem preimage_ratio (A : Set C) (m : ℕ) (hm : 0 < m) (x : C) :
    μ (((fun y : C => m • y) ⁻¹' A) ∩ closedBall x (1 / (2 * (m : ℝ)))) /
      μ (closedBall x (1 / (2 * (m : ℝ)))) = μ ((fun y : C => m • y) ⁻¹' A) := by
  let u : C := ((1 / (m : ℝ) * 1 : ℝ) : C)
  have hu : addOrderOf u = m := by
    convert AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) (m := 1) hm
      (Nat.gcd_one_left m) using 1
    norm_num [u]
  have huz : m • u = 0 := by
    rw [← hu]
    exact addOrderOf_nsmul_eq_zero u
  let s : Set C := (fun y : C => m • y) ⁻¹' A
  let I : Set C := closedBall x (1 / (2 * (m : ℝ)))
  have hs : (u +ᵥ s : Set C) =ᵐ[μ] s := by
    apply Filter.EventuallyEq.of_eq
    ext y
    change y ∈ (u +ᵥ s : Set C) ↔ y ∈ s
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change m • (-u + y) ∈ A ↔ m • y ∈ A
    rw [nsmul_add, neg_nsmul, huz, neg_zero, zero_add]
  have hvol := AddCircle.volume_of_add_preimage_eq s I u x (addOrderOf_pos_iff.mp (hu ▸ hm))
    hs (by rw [hu]; exact AddCircle.closedBall_ae_eq_ball)
  rw [hu, nsmul_eq_mul] at hvol
  have hI : μ I * m = 1 := by
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp only [I]
    rw [AddCircle.volume_closedBall,
      show 2 * (1 / (2 * (m : ℝ))) = 1 / m by ring,
      min_eq_right (div_le_self zero_le_one hm'), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_one]
  have hI₀ : μ I ≠ 0 := by
    intro hz
    simp [hz] at hI
  change μ (s ∩ I) / μ I = μ s
  rw [← div_one (μ s), ENNReal.div_eq_div_iff one_ne_zero ENNReal.one_ne_top hI₀ (measure_ne_top _ _), one_mul, hvol, ← mul_assoc, hI, one_mul]

private theorem large_targets (ψ : ℕ → ℝ≥0∞)
    (h : ¬ Tendsto ψ atTop (𝓝 0)) (A : ℕ → Set C)
    (hm : ∀ n, NullMeasurableSet (A n) μ) (hv : ∀ n, μ (A n) = ψ n) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, (n + 1 : ℕ) • x ∈ A n := by
  rw [ENNReal.tendsto_nhds_zero] at h
  push Not at h
  obtain ⟨ε, hε, hf⟩ := h
  let S : ℕ → Set C := fun n => (fun x => (n + 1) • x) ⁻¹' A n
  have hS (n : ℕ) : NullMeasurableSet (S n) μ :=
    (hm n).preimage (circle_mul_preserving _ (Nat.succ_ne_zero n)).quasiMeasurePreserving
  have hSv (n : ℕ) : μ (S n) = ψ n :=
    ((circle_mul_preserving _ (Nat.succ_ne_zero n)).measure_preimage (hm n)).trans (hv n)
  suffices htail : ∀ k : ℕ, μ {x | ∀ n ≥ k, x ∉ S n} = 0 by
    have he (k : ℕ) : ∀ᵐ x ∂μ, ¬ (∀ n ≥ k, x ∉ S n) :=
      ae_iff.2 (by simpa only [not_not] using htail k)
    filter_upwards [ae_all_iff.2 he] with x hx
    refine frequently_atTop.2 fun k => ?_
    by_contra! hk
    exact hx k hk
  intro k
  let W : Set C := {x | ∀ n ≥ k, x ∉ S n}
  by_contra hW
  change μ W ≠ 0 at hW
  obtain ⟨x, -, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hW
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ W 1)
  let r : ℕ → ℝ := fun n => 1 / (2 * ((n + 1 : ℕ) : ℝ))
  have hr : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by change 0 < r n; dsimp [r]; positivity⟩
    have hn : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    refine (tendsto_inv_atTop_zero.comp (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).congr ?_
    intro n
    change (2 * ((n + 1 : ℕ) : ℝ))⁻¹ = 1 / (2 * ((n + 1 : ℕ) : ℝ))
    rw [one_div]
  have hlim := hx (fun _ : ℕ => x) r hr
    (Eventually.of_forall fun n => by simp [r, Metric.mem_closedBall]; positivity)
  have hle : ∃ᶠ n in atTop,
      μ (W ∩ closedBall x (r n)) / μ (closedBall x (r n)) + ε ≤ 1 := by
    refine (hf.and_eventually (eventually_ge_atTop k)).mono fun n hn => ?_
    let I := closedBall x (r n)
    have hp : μ (S n ∩ I) / μ I = ψ n :=
      (preimage_ratio (A n) (n + 1) (Nat.succ_pos n) x).trans (hSv n)
    have hdis : Disjoint (W ∩ I) (S n ∩ I) := disjoint_left.2
      fun z hz hz' => hz.1 n hn.2 hz'.1
    have hsum : μ (W ∩ I) + μ (S n ∩ I) ≤ μ I := by
      rw [← measure_union₀ ((hS n).inter measurableSet_closedBall.nullMeasurableSet) hdis.aedisjoint]
      exact measure_mono (union_subset inter_subset_right inter_subset_right)
    calc
      _ ≤ μ (W ∩ I) / μ I + ψ n := add_le_add_right hn.1.le _
      _ = (μ (W ∩ I) + μ (S n ∩ I)) / μ I := by rw [ENNReal.add_div, hp]
      _ ≤ 1 := (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inr one_ne_zero)).2
        (by simpa using hsum)
  have hlim' : Tendsto (fun n => μ (W ∩ closedBall x (r n)) / μ (closedBall x (r n)) + ε)
      atTop (𝓝 (1 + ε)) := hlim.add tendsto_const_nhds
  have hc : 1 + ε ≤ 1 := le_of_tendsto_of_frequently hlim' hle
  have hlt : (1 : ℝ≥0∞) < 1 + ε := by
    simpa only [add_zero] using ENNReal.add_lt_add_left ENNReal.one_ne_top hε
  exact hlt.not_ge hc

theorem OMA.solution : type_of% @OMA.S_mo_195174_c2.main := by
  intro ψ hψ
  constructor
  · intro h ht
    obtain ⟨A, hm, hv, ha⟩ := small_targets ψ hψ ht
    have hb := h A (fun n => (hm n).nullMeasurableSet) hv
    have hc : ∀ᵐ x ∂μ, False := by
      filter_upwards [ha, hb] with x hx hy
      exact hy hx
    simpa [ae_iff, AddCircle.measure_univ] using hc
  · exact fun h => large_targets ψ h
