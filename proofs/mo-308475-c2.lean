import OMAStatements.S_mo_308475_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_308475_c2
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OMA.P_mo_308475_c2

private lemma zero_ne_one_fin (d : ℕ) : (0 : Fin (d + 2)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma measurableSet_exposed (d n : ℕ) : MeasurableSet (exposed d n) := by
  have heq : exposed d n = ⋃ s : Fin (d + 2) → Bool, ⋂ i : Fin n,
      (⋂ j : Fin (d + 2), {z : Point d × (Fin n → Point d) |
        if s j then z.1 j < z.2 i j else z.2 i j < z.1 j})ᶜ := by
    ext z
    simp [exposed]
  rw [heq]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iInter fun i => MeasurableSet.compl ?_
  refine MeasurableSet.iInter fun j => ?_
  have h1 : Continuous fun z : Point d × (Fin n → Point d) => z.1 j :=
    (continuous_apply j).comp continuous_fst
  have h2 : Continuous fun z : Point d × (Fin n → Point d) => z.2 i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  cases s j
  · simpa using (isOpen_lt h2 h1).measurableSet
  · simpa using (isOpen_lt h1 h2).measurableSet

private lemma measurableSet_exposedAt {d n : ℕ} (i : Fin (n + 1)) :
    MeasurableSet (exposedAt (d := d) i) := by
  have hc : Continuous (fun x : Fin (n + 1) → Point d => (x i, fun j => x (i.succAbove j))) :=
    (continuous_apply i).prodMk (continuous_pi fun j => continuous_apply (i.succAbove j))
  exact (measurableSet_exposed d n).preimage hc.measurable

private lemma extremeCount_eq_sum {d n : ℕ} (x : Fin (n + 1) → Point d) :
    (extremeCount x : ℝ) =
      ∑ i : Fin (n + 1), (exposedAt (d := d) i).indicator (fun _ => (1 : ℝ)) x := by
  classical
  simp only [extremeCount, Set.indicator, Finset.sum_boole]

private lemma extremeCount_le {d n : ℕ} (x : Fin (n + 1) → Point d) :
    extremeCount x ≤ n + 1 := by
  classical
  unfold extremeCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma isProb_cond {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (h0 : 0 < μ s) (h1 : μ s < ∞) : IsProbabilityMeasure (ProbabilityTheory.cond μ s) := by
  constructor
  rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel h0.ne' h1.ne

private lemma integrable_extremeCount {d n : ℕ} {μ : Measure (Point d)}
    [IsProbabilityMeasure μ] :
    Integrable (fun x : Fin (n + 1) → Point d => (extremeCount x : ℝ))
      (Measure.pi (fun _ => μ)) := by
  have hmeas : Measurable (fun x : Fin (n + 1) → Point d => (extremeCount x : ℝ)) := by
    have heq : (fun x : Fin (n + 1) → Point d => (extremeCount x : ℝ)) =
        fun x => ∑ i : Fin (n + 1), (exposedAt (d := d) i).indicator (fun _ => (1 : ℝ)) x :=
      funext extremeCount_eq_sum
    rw [heq]
    exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (measurableSet_exposedAt i)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (n + 1 : ℝ) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast extremeCount_le x

private lemma expected_eq_sum {d n : ℕ} {W : Set (Point d)}
    (h0 : 0 < volume W) (h1 : volume W < ∞) :
    expected W n = ∑ i : Fin (n + 1),
      ((Measure.pi (fun _ : Fin (n + 1) => cond volume W)) (exposedAt i)).toReal := by
  have : IsProbabilityMeasure (cond volume W) := isProb_cond h0 h1
  let μ : Measure (Fin (n + 1) → Point d) := Measure.pi (fun _ => cond volume W)
  have heq : (fun x : Fin (n + 1) → Point d => (extremeCount x : ℝ)) =
      fun x => ∑ i : Fin (n + 1), (exposedAt (d := d) i).indicator (fun _ => (1 : ℝ)) x :=
    funext extremeCount_eq_sum
  change ∫ x, (extremeCount x : ℝ) ∂μ = ∑ i, (μ (exposedAt i)).toReal
  rw [heq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun _ : Fin (n + 1) → Point d => (1 : ℝ)) = 1 from rfl,
      integral_indicator_one (measurableSet_exposedAt i)]
    rfl
  · intro i _
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_exposedAt i)

private lemma expected_le {d n : ℕ} {W : Set (Point d)}
    (h0 : 0 < volume W) (h1 : volume W < ∞) :
    expected W n ≤ (n + 1 : ℝ) := by
  have : IsProbabilityMeasure (cond volume W) := isProb_cond h0 h1
  have hle : (fun x : Fin (n + 1) → Point d => (extremeCount x : ℝ)) ≤ fun _ => (n + 1 : ℝ) :=
    fun x => by dsimp; exact_mod_cast extremeCount_le x
  calc expected W n
      ≤ ∫ _ : Fin (n + 1) → Point d, (n + 1 : ℝ) ∂Measure.pi (fun _ => cond volume W) :=
        integral_mono integrable_extremeCount (integrable_const _) hle
    _ = (n + 1 : ℝ) := by simp

private lemma expected_nonneg {d n : ℕ} (W : Set (Point d)) : 0 ≤ expected W n := by
  unfold expected
  exact integral_nonneg fun x => Nat.cast_nonneg _

private lemma volume_halfSpace_eq_top (d : ℕ) : volume (halfSpace d) = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  let B : Set (Point d) :=
    Set.univ.pi fun j : Fin (d + 2) => if j = 0 then Icc (0 : ℝ) r else Icc (0 : ℝ) 1
  have hsub : B ⊆ halfSpace d := by
    intro x hx
    have h0 := hx 0 (mem_univ 0)
    simp only [↓reduceIte] at h0
    exact h0.1
  have hvol : volume B = (r : ℝ≥0∞) := by
    rw [volume_pi_pi]
    have hterm : ∀ j : Fin (d + 2),
        volume (if j = 0 then Icc (0 : ℝ) r else Icc (0 : ℝ) 1) =
          if j = 0 then (r : ℝ≥0∞) else 1 := by
      intro j
      split_ifs
      · simp [Real.volume_Icc, ENNReal.ofReal_coe_nnreal]
      · simp [Real.volume_Icc]
    simp_rw [hterm]
    simp [Finset.prod_ite_eq']
  rw [← hvol]
  exact measure_mono hsub

private lemma part1 (d : ℕ) (c : ℝ≥0∞) :
    ¬ IsProbabilityMeasure (c • volume.restrict (halfSpace d)) := by
  intro h
  have h1 := h.measure_univ
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, volume_halfSpace_eq_top] at h1
  by_cases hc : c = 0
  · simp [hc] at h1
  · simp [ENNReal.mul_top hc] at h1

private lemma part2 (d n : ℕ) (hn : n < 2 ^ (d + 2)) (W : Set (Point d))
    (h0 : 0 < volume W) (h1 : volume W < ∞) :
    expected W n = (n + 1 : ℝ) := by
  have : IsProbabilityMeasure (cond volume W) := isProb_cond h0 h1
  have hall : ∀ (x : Fin (n + 1) → Point d), extremeCount x = n + 1 := by
    intro x
    have hmem : ∀ i : Fin (n + 1), x ∈ exposedAt i := by
      intro i
      by_contra hnot
      have hcov : ∀ s : Fin (d + 2) → Bool, ∃ k : Fin n,
          ∀ j, if s j then x i j < x (i.succAbove k) j else x (i.succAbove k) j < x i j := by
        simpa [exposedAt, exposed] using hnot
      choose f hf using hcov
      have hinj : Function.Injective f := by
        intro s₁ s₂ heq
        funext j
        have h1' := hf s₁ j
        have h2' := hf s₂ j
        rw [heq] at h1'
        cases hs1 : s₁ j <;> cases hs2 : s₂ j <;> simp [hs1, hs2] at h1' h2'
        · rfl
        · exact (lt_asymm h1' h2').elim
        · exact (lt_asymm h2' h1').elim
        · rfl
      have hcard := Fintype.card_le_of_injective f hinj
      simp at hcard
      omega
    classical
    simp [extremeCount, hmem]
  unfold expected
  simp_rw [hall]
  simp

private def unitCube (d : ℕ) : Set (Point d) :=
  Set.univ.pi fun _ : Fin (d + 2) => Icc (0 : ℝ) 1

private def boxA (d k : ℕ) : Set (Point d) :=
  Set.univ.pi fun j : Fin (d + 2) =>
    if j = 0 then Icc (0 : ℝ) (k + 1 : ℝ) else Icc (-(k + 1 : ℝ)) (k + 1 : ℝ)

private def stepBox (d m : ℕ) : Set (Point d) :=
  Set.univ.pi fun j : Fin (d + 2) =>
    if j = 0 then Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 1)
    else if j = 1 then Icc (-(2 * (m : ℝ) + 1)) (-(2 * (m : ℝ)))
    else Icc (0 : ℝ) 1

private def stepCount (d k : ℕ) : ℕ := (k + 1) ^ (d + 3)

private def boxB (d k : ℕ) : Set (Point d) :=
  boxA d k ∪ ⋃ m ∈ Finset.range (stepCount d k), stepBox d m

private lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube, volume_pi_pi]
  simp

private lemma volume_boxA (d k : ℕ) :
    volume (boxA d k) = ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2)) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  rw [boxA, volume_pi_pi]
  have hterm : ∀ j : Fin (d + 2),
      volume (if j = 0 then Icc (0 : ℝ) (k + 1 : ℝ) else Icc (-(k + 1 : ℝ)) (k + 1 : ℝ)) =
        ENNReal.ofReal (if j = 0 then (k : ℝ) + 1 else 2 * ((k : ℝ) + 1)) := by
    intro j
    split_ifs
    · simp [Real.volume_Icc]
    · rw [Real.volume_Icc]
      congr 1
      ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    rw [Finset.prod_ite, Finset.filter_eq', Finset.filter_ne']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (d + 2))), Finset.card_univ,
      Fintype.card_fin]
    have hd : d + 2 - 1 = d + 1 := by omega
    rw [hd, mul_pow]
    ring
  · intro j _
    split_ifs <;> positivity

private lemma volume_stepBox (d m : ℕ) : volume (stepBox d m) = 1 := by
  rw [stepBox, volume_pi_pi]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> rw [Real.volume_Icc] <;> norm_num

private lemma isCompact_boxA (d k : ℕ) : IsCompact (boxA d k) := by
  refine isCompact_univ_pi fun j => ?_
  split_ifs <;> exact isCompact_Icc

private lemma isCompact_stepBox (d m : ℕ) : IsCompact (stepBox d m) := by
  refine isCompact_univ_pi fun j => ?_
  split_ifs <;> exact isCompact_Icc

private lemma boxA_pos_vol (d k : ℕ) : 0 < volume (boxA d k) := by
  rw [volume_boxA]
  exact ENNReal.ofReal_pos.mpr (by positivity)

private lemma boxA_lt_top (d k : ℕ) : volume (boxA d k) < ∞ := by
  rw [volume_boxA]
  exact ENNReal.ofReal_lt_top

private lemma exhausts_boxA (d : ℕ) : exhausts (boxA d) := by
  refine ⟨?_, ?_, fun k => ⟨isCompact_boxA d k, boxA_pos_vol d k, boxA_lt_top d k⟩⟩
  · intro k₁ k₂ hle x hx j hj
    have hxj := hx j hj
    have hkr : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
    by_cases h0 : j = 0
    · subst h0
      simp only [↓reduceIte] at hxj ⊢
      exact ⟨hxj.1, hxj.2.trans hkr⟩
    · simp only [h0, ↓reduceIte] at hxj ⊢
      exact ⟨(neg_le_neg hkr).trans hxj.1, hxj.2.trans hkr⟩
  · ext x
    simp only [mem_iUnion, halfSpace, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      have h0 := hk 0 (mem_univ 0)
      simp only [↓reduceIte] at h0
      exact h0.1
    · intro hx0
      obtain ⟨k, hk⟩ := exists_nat_gt (Finset.univ.sup' Finset.univ_nonempty (fun j => |x j|))
      refine ⟨k, fun j _ => ?_⟩
      have hj_le : |x j| ≤ (k : ℝ) + 1 :=
        ((Finset.le_sup' (fun j => |x j|) (Finset.mem_univ j)).trans hk.le).trans (by linarith)
      by_cases h0 : j = 0
      · subst h0
        simp only [↓reduceIte]
        exact ⟨hx0, (le_abs_self _).trans hj_le⟩
      · simp only [h0, ↓reduceIte]
        exact abs_le.mp hj_le

private lemma exhausts_boxB (d : ℕ) : exhausts (boxB d) := by
  refine ⟨?_, ?_, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro k₁ k₂ hle
    refine union_subset_union ((exhausts_boxA d).1 hle) ?_
    refine iUnion₂_mono' fun m hm => ⟨m, ?_, Subset.rfl⟩
    have hm' : m < stepCount d k₁ := Finset.mem_range.mp hm
    refine Finset.mem_range.mpr (hm'.trans_le ?_)
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) _
  · ext x
    simp only [mem_iUnion, boxB, mem_union]
    constructor
    · rintro ⟨k, hk | ⟨m, hm⟩⟩
      · have h0 := hk 0 (mem_univ 0)
        simp only [↓reduceIte] at h0
        exact h0.1
      · have h0 := hm.2 0 (mem_univ 0)
        simp only [↓reduceIte] at h0
        have : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
        exact this.trans h0.1
    · intro hx0
      have hmem : x ∈ ⋃ k, boxA d k := by rw [(exhausts_boxA d).2.1]; exact hx0
      obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      exact ⟨k, Or.inl hk⟩
  · refine (isCompact_boxA d k).union ?_
    exact (Finset.finite_toSet (Finset.range (stepCount d k))).isCompact_biUnion fun m _ =>
      isCompact_stepBox d m
  · exact (boxA_pos_vol d k).trans_le (measure_mono subset_union_left)
  · refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨boxA_lt_top d k, ?_⟩)
    have hle : volume (⋃ m ∈ Finset.range (stepCount d k), stepBox d m) ≤
        ∑ m ∈ Finset.range (stepCount d k), volume (stepBox d m) :=
      measure_biUnion_finset_le _ _
    refine hle.trans_lt ?_
    simp_rw [volume_stepBox]
    simp

private lemma volume_boxB_le (d k : ℕ) :
    (volume (boxB d k)).toReal ≤
      (2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3) := by
  have h1 : volume (boxB d k) ≤
      volume (boxA d k) + ∑ m ∈ Finset.range (stepCount d k), volume (stepBox d m) :=
    (measure_union_le _ _).trans (by gcongr; exact measure_biUnion_finset_le _ _)
  have h2 : volume (boxB d k) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2)) +
        (stepCount d k : ℝ≥0∞) := by
    refine h1.trans ?_
    rw [volume_boxA]
    simp_rw [volume_stepBox]
    simp
  have h3 : (stepCount d k : ℝ≥0∞) = ENNReal.ofReal (((k : ℝ) + 1) ^ (d + 3)) := by
    rw [stepCount, ← ENNReal.ofReal_natCast]
    congr 1
    push_cast
    rfl
  rw [h3, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h2
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rwa [ENNReal.toReal_ofReal (by positivity)] at h4

private lemma map_cond_Icc_affine {a b : ℝ} (ha : 0 < a) :
    Measure.map (fun x : ℝ => a * x + b) (cond volume (Icc (0 : ℝ) 1)) =
      cond volume (Icc b (a + b)) := by
  have hvol_map : Measure.map (fun x : ℝ => a * x + b) volume =
      ENNReal.ofReal a⁻¹ • volume := by
    have hcomp : (fun x : ℝ => a * x + b) = (fun y => y + b) ∘ (fun x => a * x) := rfl
    rw [hcomp, ← Measure.map_map (measurable_add_const b) (measurable_const_mul a)]
    rw [Real.map_volume_mul_left ha.ne', Measure.map_smul, map_add_right_eq_self]
    rw [abs_of_pos (inv_pos.mpr ha)]
  have hmeas : Measurable (fun x : ℝ => a * x + b) :=
    (measurable_const_mul a).add_const b
  ext s hs
  rw [Measure.map_apply hmeas hs, cond_apply' (by measurability), cond_apply' hs]
  have hpre : Icc (0 : ℝ) 1 ∩ (fun x => a * x + b) ⁻¹' s =
      (fun x => a * x + b) ⁻¹' (Icc b (a + b) ∩ s) := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_preimage]
    constructor
    · rintro ⟨⟨h0, h1⟩, hsx⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, hsx⟩
    · rintro ⟨⟨h0, h1⟩, hsx⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, hsx⟩
  have hvol0 : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hvol1 : volume (Icc b (a + b)) = ENNReal.ofReal a := by
    rw [Real.volume_Icc]; congr 1; ring
  rw [hvol0, hvol1, inv_one, one_mul, hpre]
  have ht : MeasurableSet (Icc b (a + b) ∩ s) := measurableSet_Icc.inter hs
  rw [← Measure.map_apply hmeas ht, hvol_map, Measure.smul_apply, smul_eq_mul,
    ENNReal.ofReal_inv_of_pos ha]

private lemma cond_volume_pi_eq_pi {d : ℕ} (I : Fin (d + 2) → Set ℝ)
    (hpos : ∀ j, 0 < volume (I j)) (hfin : ∀ j, volume (I j) < ∞) :
    cond volume (Set.univ.pi I) = Measure.pi (fun j => cond volume (I j)) := by
  have : ∀ j, IsProbabilityMeasure (cond volume (I j)) :=
    fun j => isProb_cond (hpos j) (hfin j)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [cond_apply' (MeasurableSet.univ_pi hs)]
  have hinter : Set.univ.pi I ∩ Set.univ.pi s = Set.univ.pi (fun j => I j ∩ s j) := by
    ext x; simp [forall_and]
  rw [hinter, volume_pi_pi, volume_pi_pi]
  have hinv_prod : (∏ j : Fin (d + 2), volume (I j))⁻¹ = ∏ j : Fin (d + 2), (volume (I j))⁻¹ := by
    have haux : ∀ t : Finset (Fin (d + 2)),
        (∏ j ∈ t, volume (I j))⁻¹ = ∏ j ∈ t, (volume (I j))⁻¹ := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          ENNReal.mul_inv (Or.inl (hpos a).ne') (Or.inl (hfin a).ne), ih]
    exact haux Finset.univ
  rw [hinv_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [cond_apply' (hs j)]

private lemma expected_boxA_eq_unitCube (d k n : ℕ) :
    expected (boxA d k) n = expected (unitCube d) n := by
  let I : Fin (d + 2) → Set ℝ := fun j =>
    if j = 0 then Icc (0 : ℝ) (k + 1 : ℝ) else Icc (-(k + 1 : ℝ)) (k + 1 : ℝ)
  let a : Fin (d + 2) → ℝ := fun j => if j = 0 then (k : ℝ) + 1 else 2 * ((k : ℝ) + 1)
  let b : Fin (d + 2) → ℝ := fun j => if j = 0 then 0 else -((k : ℝ) + 1)
  let t : Fin (d + 2) → ℝ → ℝ := fun j y => a j * y + b j
  have ha_pos : ∀ j, 0 < a j := fun j => by dsimp [a]; split_ifs <;> positivity
  have hI_eq : ∀ j, I j = Icc (b j) (a j + b j) := fun j => by
    dsimp [I, a, b]; split_ifs <;> congr 1 <;> ring
  have ht_mono : ∀ j, StrictMono (t j) := fun j x y hxy => by
    dsimp [t]; nlinarith [ha_pos j]
  have ht_meas : ∀ j, Measurable (t j) := fun j => (measurable_const_mul (a j)).add_const (b j)
  let T : Point d → Point d := fun x j => t j (x j)
  have hT_meas : Measurable T := measurable_pi_lambda _ fun j => (ht_meas j).comp (measurable_pi_apply j)
  have hμQ : cond volume (unitCube d) =
      Measure.pi (fun _ : Fin (d + 2) => cond volume (Icc (0 : ℝ) 1)) :=
    cond_volume_pi_eq_pi _ (fun _ => by simp [Real.volume_Icc]) (fun _ => by simp [Real.volume_Icc])
  have hμA : cond volume (boxA d k) = Measure.pi (fun j => cond volume (I j)) :=
    cond_volume_pi_eq_pi I
      (fun j => by rw [hI_eq j, Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith [ha_pos j]))
      (fun j => by rw [hI_eq j, Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have : IsProbabilityMeasure (cond volume (Icc (0 : ℝ) 1)) :=
    isProb_cond (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  have : IsProbabilityMeasure (cond volume (unitCube d)) :=
    isProb_cond (by simp [volume_unitCube]) (by simp [volume_unitCube])
  have hmap_T : Measure.map T (cond volume (unitCube d)) = cond volume (boxA d k) := by
    rw [hμQ, hμA]
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin (d + 2) => cond volume (Icc (0 : ℝ) 1))
      (f := t) (fun j => (ht_meas j).aemeasurable)
    change Measure.map (fun (x : Point d) j => t j (x j)) _ = _
    rw [h1]
    congr 1
    funext j
    rw [hI_eq j]
    exact map_cond_Icc_affine (ha_pos j)
  let Tpow : (Fin (n + 1) → Point d) → (Fin (n + 1) → Point d) := fun x i => T (x i)
  have hTpow_meas : Measurable Tpow :=
    measurable_pi_lambda _ fun i => hT_meas.comp (measurable_pi_apply i)
  have hmap_pow : Measure.map Tpow (Measure.pi fun _ : Fin (n + 1) => cond volume (unitCube d)) =
      Measure.pi fun _ : Fin (n + 1) => cond volume (boxA d k) := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin (n + 1) => cond volume (unitCube d))
      (f := fun _ : Fin (n + 1) => T) (fun _ => hT_meas.aemeasurable)
    change Measure.map (fun (x : Fin (n + 1) → Point d) i => T (x i)) _ = _
    rw [h1]
    congr 1
    funext _
    exact hmap_T
  have heq_cnt : ∀ x : Fin (n + 1) → Point d, extremeCount (Tpow x) = extremeCount x := by
    intro x
    classical
    unfold extremeCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, exposedAt, exposed, Set.mem_ofPred_eq, Tpow, T]
    refine exists_congr fun s => forall_congr' fun l => not_congr (forall_congr' fun j => ?_)
    cases s j <;> simp [(ht_mono j).lt_iff_lt]
  have hmeas_cnt : Measurable (fun x : Fin (n + 1) → Point d => (extremeCount x : ℝ)) := by
    have heq : (fun x : Fin (n + 1) → Point d => (extremeCount x : ℝ)) =
        fun x => ∑ i : Fin (n + 1), (exposedAt (d := d) i).indicator (fun _ => (1 : ℝ)) x :=
      funext extremeCount_eq_sum
    rw [heq]
    exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (measurableSet_exposedAt i)
  unfold expected
  rw [← hmap_pow, integral_map hTpow_meas.aemeasurable hmeas_cnt.aestronglyMeasurable]
  simp_rw [heq_cnt]

private lemma part3d (d n : ℕ) (hn : 2 ^ (d + 2) ≤ n) :
    expected (unitCube d) n < (n + 1 : ℝ) := by
  have : IsProbabilityMeasure (cond volume (unitCube d)) :=
    isProb_cond (by simp [volume_unitCube]) (by simp [volume_unitCube])
  let μ₀ : Measure (Point d) := cond volume (unitCube d)
  let μ : Measure (Fin (n + 1) → Point d) := Measure.pi (fun _ => μ₀)
  let e : Fin (2 ^ (d + 2)) ≃ (Fin (d + 2) → Bool) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let B : Fin (n + 1) → Set (Point d) := fun i =>
    if i.val = 0 then Set.univ.pi (fun _ => Ioo (1 / 3 : ℝ) (2 / 3))
    else if h : i.val - 1 < 2 ^ (d + 2) then
      Set.univ.pi (fun j =>
        if e ⟨i.val - 1, h⟩ j then Ioo (2 / 3 : ℝ) 1 else Ioo (0 : ℝ) (1 / 3))
    else Set.univ.pi (fun _ => Ioo (0 : ℝ) 1)
  let E : Set (Fin (n + 1) → Point d) := Set.univ.pi B
  have hB_sub : ∀ i, B i ⊆ unitCube d := by
    intro i x hx j hj
    dsimp [B] at hx
    split_ifs at hx with h0 h1
    · have hxj := hx j hj; exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
    · have hxj : x j ∈ if e ⟨i.val - 1, h1⟩ j then Ioo (2 / 3 : ℝ) 1 else Ioo (0 : ℝ) (1 / 3) :=
        hx j hj
      split_ifs at hxj <;> exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
    · have hxj := hx j hj; exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
  have hB_meas : ∀ i, MeasurableSet (B i) := by
    intro i
    dsimp [B]
    split_ifs
    · exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    · exact MeasurableSet.univ_pi fun j => by split_ifs <;> exact measurableSet_Ioo
    · exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hB_pos : ∀ i, 0 < μ₀ (B i) := by
    intro i
    change 0 < (cond volume (unitCube d)) (B i)
    rw [cond_apply' (hB_meas i), volume_unitCube, inv_one, one_mul,
      inter_eq_self_of_subset_right (hB_sub i)]
    dsimp [B]
    split_ifs
    · rw [volume_pi_pi]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    · rw [volume_pi_pi]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => by
        split_ifs <;> (rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'))
    · rw [volume_pi_pi]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
  have hE_meas : MeasurableSet E := MeasurableSet.univ_pi hB_meas
  have hE_pos : 0 < μ E := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hB_pos i).ne')
  have hE_not_exp : ∀ x ∈ E, x ∉ exposedAt (d := d) 0 := by
    intro x hx hexp
    obtain ⟨s, hs⟩ := hexp
    let m : Fin (2 ^ (d + 2)) := e.symm s
    have hidx_lt : m.val + 1 < n + 1 := by omega
    let idx : Fin (n + 1) := ⟨m.val + 1, hidx_lt⟩
    have hidx_ne : idx ≠ 0 := by intro h; have := congrArg Fin.val h; simp [idx] at this
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hidx_ne
    refine hs k fun j => ?_
    have hx0 : x 0 ∈ B 0 := hx 0 (mem_univ 0)
    have hxk : x idx ∈ B idx := hx idx (mem_univ idx)
    simp only [B, Fin.val_zero, ↓reduceIte] at hx0
    have hx0j := hx0 j (mem_univ j)
    have hne : idx.val ≠ 0 := by simp [idx]
    have hm_lt : idx.val - 1 < 2 ^ (d + 2) := by simp [idx]
    have he_eq : e ⟨idx.val - 1, hm_lt⟩ = s := by
      have : (⟨idx.val - 1, hm_lt⟩ : Fin (2 ^ (d + 2))) = m := by ext; simp [idx]
      rw [this, Equiv.apply_symm_apply]
    simp only [B, hne, ↓reduceDIte, ↓reduceIte, hm_lt, he_eq] at hxk
    have hxkj := hxk j (mem_univ j)
    dsimp only
    rw [hk]
    cases hsj : s j <;> simp [hsj] at hxkj ⊢ <;> linarith [hx0j.1, hx0j.2, hxkj.1, hxkj.2]
  have hE_le : ∀ x ∈ E, (extremeCount x : ℝ) ≤ (n : ℝ) := by
    intro x hx
    have hcard : extremeCount x ≤ n := by
      classical
      unfold extremeCount
      have hsub : (Finset.univ.filter fun i : Fin (n + 1) => x ∈ exposedAt i) ⊆
          Finset.univ.erase 0 := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
        rintro rfl
        exact hE_not_exp x hx hi
      calc (Finset.univ.filter fun i => x ∈ exposedAt i).card
          ≤ (Finset.univ.erase (0 : Fin (n + 1))).card := Finset.card_le_card hsub
        _ = n := by simp
    exact_mod_cast hcard
  have hdiff_ge : ∀ x : Fin (n + 1) → Point d,
      E.indicator (fun _ => (1 : ℝ)) x ≤ (n + 1 : ℝ) - (extremeCount x : ℝ) := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      linarith [hE_le x hx]
    · rw [Set.indicator_of_notMem hx]
      have : (extremeCount x : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast extremeCount_le x
      linarith
  have hint_pos : 0 < (μ E).toReal :=
    ENNReal.toReal_pos hE_pos.ne' (measure_ne_top μ E)
  have hbound : (μ E).toReal ≤ (n + 1 : ℝ) - expected (unitCube d) n := by
    calc (μ E).toReal
        = ∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂μ := by
          rw [show (fun _ : Fin (n + 1) → Point d => (1 : ℝ)) = 1 from rfl,
            integral_indicator_one hE_meas]; rfl
      _ ≤ ∫ x, ((n + 1 : ℝ) - (extremeCount x : ℝ)) ∂μ :=
          integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas)
            ((integrable_const _).sub integrable_extremeCount) hdiff_ge
      _ = (n + 1 : ℝ) - expected (unitCube d) n := by
          rw [integral_sub (integrable_const _) integrable_extremeCount]
          simp [expected, μ₀]
  linarith

private lemma part3e (d : ℕ) :
    Tendsto (fun n : ℕ => expected (unitCube d) n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (cond volume (unitCube d)) :=
    isProb_cond (by simp [volume_unitCube]) (by simp [volume_unitCube])
  let μ₀ : Measure (Point d) := cond volume (unitCube d)
  have hprob_bound : ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ n : ℕ,
      expected (unitCube d) n / ((n : ℝ) + 1) ≤
        (2 : ℝ) ^ (d + 2) * ((1 - (1 - δ) ^ (d + 2)) + (1 - δ ^ (d + 2)) ^ n) := by
    intro δ hδ0 hδ1 n
    let μ : Measure (Fin (n + 1) → Point d) := Measure.pi (fun _ => μ₀)
    have hμ₀_I : ∀ s : Fin (d + 2) → Bool,
        μ₀ (Set.univ.pi fun j => if s j then Ioo (1 - δ) 1 else Ioo 0 δ) =
          ENNReal.ofReal (δ ^ (d + 2)) := by
      intro s
      have hmeas : MeasurableSet (Set.univ.pi fun j =>
          if s j then Ioo (1 - δ) 1 else Ioo 0 δ) :=
        MeasurableSet.univ_pi fun j => by split_ifs <;> exact measurableSet_Ioo
      have hsub : (Set.univ.pi fun j => if s j then Ioo (1 - δ) 1 else Ioo 0 δ) ⊆ unitCube d := by
        intro y hy j hj
        have hyj : y j ∈ if s j then Ioo (1 - δ) 1 else Ioo 0 δ := hy j hj
        split_ifs at hyj <;> exact ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
      change (cond volume (unitCube d)) _ = _
      rw [cond_apply' hmeas, volume_unitCube, inv_one, one_mul,
        inter_eq_self_of_subset_right hsub, volume_pi_pi]
      have hterm : ∀ j : Fin (d + 2),
          volume (if s j then Ioo (1 - δ) 1 else Ioo 0 δ) = ENNReal.ofReal δ := by
        intro j; split_ifs <;> (rw [Real.volume_Ioo]; congr 1; ring)
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hδ0.le]
    have hμ₀_G : ∀ s : Fin (d + 2) → Bool,
        μ₀ {y : Point d | ¬ ∀ j, if s j then y j < 1 - δ else δ < y j} =
          ENNReal.ofReal (1 - (1 - δ) ^ (d + 2)) := by
      intro s
      let G : Set (Point d) :=
        Set.univ.pi fun j => if s j then Ico (0 : ℝ) (1 - δ) else Ioc δ 1
      have hG_meas : MeasurableSet G :=
        MeasurableSet.univ_pi fun j => by split_ifs <;> simp [measurableSet_Ico, measurableSet_Ioc]
      have hG_sub : G ⊆ unitCube d := by
        intro y hy j hj
        have hyj : y j ∈ if s j then Ico (0 : ℝ) (1 - δ) else Ioc δ 1 := hy j hj
        split_ifs at hyj <;> exact ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
      have hG_vol : μ₀ G = ENNReal.ofReal ((1 - δ) ^ (d + 2)) := by
        change (cond volume (unitCube d)) G = _
        rw [cond_apply' hG_meas, volume_unitCube, inv_one, one_mul,
          inter_eq_self_of_subset_right hG_sub, volume_pi_pi]
        have hterm : ∀ j : Fin (d + 2),
            volume (if s j then Ico (0 : ℝ) (1 - δ) else Ioc δ 1) = ENNReal.ofReal (1 - δ) := by
          intro j
          split_ifs
          · rw [Real.volume_Ico]; congr 1; ring
          · rw [Real.volume_Ioc]
        simp_rw [hterm]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by linarith)]
      have hcompl_eq : unitCube d ∩ {y : Point d | ¬ ∀ j, if s j then y j < 1 - δ else δ < y j} =
          unitCube d ∩ Gᶜ := by
        ext y
        simp only [mem_inter_iff, mem_compl_iff, Set.mem_ofPred_eq, G, Set.mem_pi, mem_univ,
          true_implies]
        constructor
        · rintro ⟨hy, hnot⟩
          refine ⟨hy, fun hG => hnot fun j => ?_⟩
          have hyj := hG j
          cases hsj : s j <;> simp [hsj] at hyj ⊢
          · exact hyj.1
          · exact hyj.2
        · rintro ⟨hy, hnot⟩
          refine ⟨hy, fun hgood => hnot fun j => ?_⟩
          have h1 := hy j (mem_univ j)
          have h2 := hgood j
          cases hsj : s j <;> simp [hsj] at h2 ⊢
          · exact ⟨h2, h1.2⟩
          · exact ⟨h1.1, h2⟩
      have hbad_meas : MeasurableSet {y : Point d | ¬ ∀ j, if s j then y j < 1 - δ else δ < y j} := by
        have heq : {y : Point d | ∀ j, if s j then y j < 1 - δ else δ < y j} =
            ⋂ j : Fin (d + 2), {y : Point d | if s j then y j < 1 - δ else δ < y j} := by
          ext y; simp
        change MeasurableSet ({y : Point d | ∀ j, if s j then y j < 1 - δ else δ < y j}ᶜ)
        refine MeasurableSet.compl ?_
        rw [heq]
        refine MeasurableSet.iInter fun j => ?_
        cases s j
        · simpa using (isOpen_lt continuous_const (continuous_apply j)).measurableSet
        · simpa using (isOpen_lt (continuous_apply j) continuous_const).measurableSet
      change (cond volume (unitCube d)) _ = _
      rw [cond_apply' hbad_meas, hcompl_eq, ← cond_apply' hG_meas.compl]
      change μ₀ Gᶜ = _
      rw [prob_compl_eq_one_sub hG_meas, hG_vol]
      have hpow_le : (1 - δ) ^ (d + 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    have hi_bound : ∀ i : Fin (n + 1),
        (μ (exposedAt i)).toReal ≤
          (2 : ℝ) ^ (d + 2) * ((1 - (1 - δ) ^ (d + 2)) + (1 - δ ^ (d + 2)) ^ n) := by
      intro i
      let bad : (Fin (d + 2) → Bool) → Set (Point d) := fun s =>
        {y | ¬ ∀ j, if s j then y j < 1 - δ else δ < y j}
      let corner : (Fin (d + 2) → Bool) → Set (Point d) := fun s =>
        Set.univ.pi fun j => if s j then Ioo (1 - δ) 1 else Ioo 0 δ
      let E₀ : (Fin (d + 2) → Bool) → Set (Fin (n + 1) → Point d) := fun s =>
        Set.univ.pi fun k => if k = i then bad s else univ
      let E₁ : (Fin (d + 2) → Bool) → Set (Fin (n + 1) → Point d) := fun s =>
        Set.univ.pi fun k => if k = i then univ else (corner s)ᶜ
      have hsub : exposedAt (d := d) i ⊆ ⋃ s : Fin (d + 2) → Bool, (E₀ s ∪ E₁ s) := by
        intro x hx
        obtain ⟨s, hs⟩ := hx
        refine mem_iUnion.mpr ⟨s, ?_⟩
        by_cases hb : x i ∈ bad s
        · left
          intro k _
          dsimp
          split_ifs with hki
          · subst hki; exact hb
          · trivial
        · right
          intro k _
          dsimp
          split_ifs with hki
          · trivial
          · intro hkc
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hki
            refine hs j fun l => ?_
            have hgood : ∀ l', if s l' then x i l' < 1 - δ else δ < x i l' := by
              by_contra h; exact hb h
            have hl1 := hgood l
            have hl2 := hkc l (mem_univ l)
            dsimp only
            rw [hj]
            cases hsj : s l <;> simp [hsj] at hl1 hl2 ⊢ <;> linarith
      have hmeas_union : μ (exposedAt i) ≤ ∑ s : Fin (d + 2) → Bool, (μ (E₀ s) + μ (E₁ s)) := by
        calc μ (exposedAt i)
            ≤ μ (⋃ s : Fin (d + 2) → Bool, (E₀ s ∪ E₁ s)) := measure_mono hsub
          _ ≤ ∑ s : Fin (d + 2) → Bool, μ (E₀ s ∪ E₁ s) := measure_iUnion_fintype_le μ _
          _ ≤ ∑ s : Fin (d + 2) → Bool, (μ (E₀ s) + μ (E₁ s)) :=
              Finset.sum_le_sum fun s _ => measure_union_le _ _
      have hE₀_vol : ∀ s, μ (E₀ s) = ENNReal.ofReal (1 - (1 - δ) ^ (d + 2)) := by
        intro s
        rw [Measure.pi_pi]
        have hterm : ∀ k : Fin (n + 1),
            μ₀ (if k = i then bad s else univ) =
              if k = i then ENNReal.ofReal (1 - (1 - δ) ^ (d + 2)) else 1 := by
          intro k
          split_ifs
          · exact hμ₀_G s
          · exact measure_univ
        simp_rw [hterm]
        simp [Finset.prod_ite_eq']
      have hE₁_vol : ∀ s, μ (E₁ s) = ENNReal.ofReal ((1 - δ ^ (d + 2)) ^ n) := by
        intro s
        have hmeas_c : MeasurableSet (corner s) :=
          MeasurableSet.univ_pi fun j => by split_ifs <;> exact measurableSet_Ioo
        have hc_compl : μ₀ (corner s)ᶜ = ENNReal.ofReal (1 - δ ^ (d + 2)) := by
          rw [prob_compl_eq_one_sub hmeas_c, hμ₀_I s]
          have : δ ^ (d + 2) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
        rw [Measure.pi_pi]
        have hterm : ∀ k : Fin (n + 1),
            μ₀ (if k = i then univ else (corner s)ᶜ) =
              if k = i then 1 else ENNReal.ofReal (1 - δ ^ (d + 2)) := by
          intro k; split_ifs <;> simp [hc_compl]
        simp_rw [hterm]
        rw [Finset.prod_ite, Finset.filter_eq', Finset.filter_ne']
        simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          one_pow, one_mul]
        have : n + 1 - 1 = n := by omega
        rw [this, ← ENNReal.ofReal_pow (by linarith [pow_le_one₀ hδ0.le hδ1.le (n := d + 2)])]
      have hpow_le1 : (1 - δ) ^ (d + 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hpow_le2 : δ ^ (d + 2) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
      simp_rw [hE₀_vol, hE₁_vol] at hmeas_union
      rw [← ENNReal.ofReal_add (by linarith) (by positivity)] at hmeas_union
      rw [Finset.sum_const, Finset.card_univ] at hmeas_union
      have hcard : Fintype.card (Fin (d + 2) → Bool) = 2 ^ (d + 2) := by simp
      rw [hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        at hmeas_union
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_union
      rw [ENNReal.toReal_ofReal (by positivity)] at htr
      simpa using htr
    rw [expected_eq_sum (by simp [volume_unitCube]) (by simp [volume_unitCube])]
    have hsum_le : ∑ i : Fin (n + 1), (μ (exposedAt i)).toReal ≤
        ((n : ℝ) + 1) * ((2 : ℝ) ^ (d + 2) * ((1 - (1 - δ) ^ (d + 2)) + (1 - δ ^ (d + 2)) ^ n)) := by
      calc ∑ i : Fin (n + 1), (μ (exposedAt i)).toReal
          ≤ ∑ _i : Fin (n + 1),
              (2 : ℝ) ^ (d + 2) * ((1 - (1 - δ) ^ (d + 2)) + (1 - δ ^ (d + 2)) ^ n) :=
            Finset.sum_le_sum fun i _ => hi_bound i
        _ = ((n : ℝ) + 1) *
              ((2 : ℝ) ^ (d + 2) * ((1 - (1 - δ) ^ (d + 2)) + (1 - δ ^ (d + 2)) ^ n)) := by
            simp [nsmul_eq_mul]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht_cont : Tendsto (fun δ : ℝ => (2 : ℝ) ^ (d + 2) * (1 - (1 - δ) ^ (d + 2)))
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => (2 : ℝ) ^ (d + 2) * (1 - (1 - δ) ^ (d + 2))) := by
      fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hmem : ∀ᶠ δ : ℝ in 𝓝 0, (2 : ℝ) ^ (d + 2) * (1 - (1 - δ) ^ (d + 2)) < ε / 2 :=
    ht_cont.eventually (gt_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hmem
  obtain ⟨r, hr_pos, hr⟩ := hmem
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_lt_r : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hterm1 : (2 : ℝ) ^ (d + 2) * (1 - (1 - δ) ^ (d + 2)) < ε / 2 := hr hδ_lt_r
  have hbase_nn : 0 ≤ 1 - δ ^ (d + 2) := by
    have : δ ^ (d + 2) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    linarith
  have hbase_lt : 1 - δ ^ (d + 2) < 1 := by
    have : 0 < δ ^ (d + 2) := pow_pos hδ0 _
    linarith
  have ht_pow : Tendsto (fun n : ℕ => (2 : ℝ) ^ (d + 2) * (1 - δ ^ (d + 2)) ^ n)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt).const_mul ((2 : ℝ) ^ (d + 2))
  have hpow_ev := ht_pow.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  rw [eventually_atTop] at hpow_ev
  obtain ⟨N, hN⟩ := hpow_ev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (expected_nonneg _) (by positivity))]
  have h1 := hprob_bound δ hδ0 hδ1 n
  have h2 := hN n hn
  linarith

private lemma stepBox_disjoint {d m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (stepBox d m₁) (stepBox d m₂) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have hx1 := h1 0 (mem_univ 0)
  have hx2 := h2 0 (mem_univ 0)
  simp only [↓reduceIte] at hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
    linarith [hx1.2, hx2.1]
  · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
    linarith [hx2.2, hx1.1]

private lemma stepBox_exposed {d n k : ℕ}
    (f : Fin (n + 1) ↪ Fin (stepCount d k)) {x : Fin (n + 1) → Point d}
    (hx : ∀ i, x i ∈ stepBox d (f i).val) : extremeCount x = n + 1 := by
  have hall : ∀ i : Fin (n + 1), x ∈ exposedAt i := by
    intro i
    refine ⟨fun _ => true, fun j => ?_⟩
    simp only [↓reduceIte]
    intro hlt
    let l := i.succAbove j
    have hli : l ≠ i := Fin.succAbove_ne i j
    have hne : (f l).val ≠ (f i).val := fun h => hli (f.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne with hfl | hfg
    · have hxi := hx i 0 (mem_univ 0)
      have hxl := hx l 0 (mem_univ 0)
      simp only [↓reduceIte] at hxi hxl
      have h0 := hlt 0
      have : ((f l).val : ℝ) + 1 ≤ ((f i).val : ℝ) := by exact_mod_cast hfl
      linarith [hxi.1, hxl.2]
    · have hxi := hx i 1 (mem_univ 1)
      have hxl := hx l 1 (mem_univ 1)
      simp only [zero_ne_one_fin d |>.symm, ↓reduceIte] at hxi hxl
      have h1 := hlt 1
      have : ((f i).val : ℝ) + 1 ≤ ((f l).val : ℝ) := by exact_mod_cast hfg
      linarith [hxi.1, hxl.2]
  classical
  simp [extremeCount, hall]

private lemma pow_sub_le_descFactorial (r n : ℕ) :
    (r - n) ^ (n + 1) ≤ r.descFactorial (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    have h1 : (r - (m + 1)) ^ (m + 2) = (r - (m + 1)) * (r - (m + 1)) ^ (m + 1) := by ring
    rw [h1]
    refine Nat.mul_le_mul (Nat.le_refl _) ?_
    exact (Nat.pow_le_pow_left (by omega : r - (m + 1) ≤ r - m) (m + 1)).trans ih

private lemma part3f (d n : ℕ) :
    Tendsto (fun k : ℕ => expected (boxB d k) n) atTop (𝓝 ((n : ℝ) + 1)) := by
  have hexh := exhausts_boxB d
  have hlower_fn : ∀ k : ℕ, n ≤ stepCount d k →
      ((n : ℝ) + 1) *
        ((((stepCount d k : ℝ) - n) /
          ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3))) ^ (n + 1)) ≤
      expected (boxB d k) n := by
    intro k hnk
    have hpos := (hexh.2.2 k).2.1
    have hfin := (hexh.2.2 k).2.2
    have : IsProbabilityMeasure (cond volume (boxB d k)) := isProb_cond hpos hfin
    let μ₀ : Measure (Point d) := cond volume (boxB d k)
    let μ : Measure (Fin (n + 1) → Point d) := Measure.pi (fun _ => μ₀)
    let P : (Fin (n + 1) ↪ Fin (stepCount d k)) → Set (Fin (n + 1) → Point d) :=
      fun f => Set.univ.pi fun i => stepBox d (f i).val
    have hP_meas : ∀ f, MeasurableSet (P f) := fun f =>
      MeasurableSet.univ_pi fun i => (isCompact_stepBox d (f i).val).isClosed.measurableSet
    have hP_disj : Pairwise (Function.onFun Disjoint P) := by
      intro f₁ f₂ hne
      have hex : ∃ i, f₁ i ≠ f₂ i := by
        by_contra h
        push Not at h
        exact hne (DFunLike.ext _ _ h)
      obtain ⟨i, hi⟩ := hex
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x h1 h2
      have hne_val : (f₁ i).val ≠ (f₂ i).val := fun h => hi (Fin.ext h)
      exact Set.disjoint_left.mp (stepBox_disjoint hne_val) (h1 i (mem_univ i)) (h2 i (mem_univ i))
    have hP_vol : ∀ f, μ (P f) = ((volume (boxB d k))⁻¹) ^ (n + 1) := by
      intro f
      rw [Measure.pi_pi]
      have hterm : ∀ i : Fin (n + 1), μ₀ (stepBox d (f i).val) = (volume (boxB d k))⁻¹ := by
        intro i
        have hsub : stepBox d (f i).val ⊆ boxB d k := by
          intro x hx
          exact Or.inr (mem_biUnion (Finset.mem_range.mpr (f i).isLt) hx)
        change (cond volume (boxB d k)) _ = _
        rw [cond_apply' (isCompact_stepBox d (f i).val).isClosed.measurableSet,
          inter_eq_self_of_subset_right hsub, volume_stepBox, mul_one]
      simp_rw [hterm]
      simp
    let G : Set (Fin (n + 1) → Point d) := ⋃ f, P f
    have hG_meas : MeasurableSet G := MeasurableSet.iUnion hP_meas
    have hG_vol : μ G = ((stepCount d k).descFactorial (n + 1) : ℝ≥0∞) *
        ((volume (boxB d k))⁻¹) ^ (n + 1) := by
      rw [measure_iUnion hP_disj hP_meas]
      simp_rw [hP_vol, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
        Fintype.card_fin, nsmul_eq_mul]
    have hG_exp : ∀ x : Fin (n + 1) → Point d,
        G.indicator (fun _ => ((n : ℝ) + 1)) x ≤ (extremeCount x : ℝ) := by
      intro x
      by_cases hx : x ∈ G
      · obtain ⟨f, hf⟩ := mem_iUnion.mp hx
        rw [Set.indicator_of_mem hx, stepBox_exposed f (fun i => hf i (mem_univ i))]
        push_cast; rfl
      · rw [Set.indicator_of_notMem hx]
        exact Nat.cast_nonneg _
    have hV_pos : 0 < (volume (boxB d k)).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hD_pos : 0 < (2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3) := by
      positivity
    have hG_real : (((stepCount d k : ℝ) - n) /
        ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3))) ^ (n + 1) ≤
        (μ G).toReal := by
      have hdesc : ((stepCount d k - n : ℕ) : ℝ) ^ (n + 1) ≤
          ((stepCount d k).descFactorial (n + 1) : ℝ) := by
        exact_mod_cast pow_sub_le_descFactorial (stepCount d k) n
      have hsub_cast : ((stepCount d k - n : ℕ) : ℝ) = (stepCount d k : ℝ) - n := by
        rw [Nat.cast_sub hnk]
      rw [hG_vol, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
        ENNReal.toReal_inv, div_pow, ← hsub_cast, inv_pow, ← div_eq_mul_inv]
      have hV_le := volume_boxB_le d k
      have hnum_nn : 0 ≤ ((stepCount d k - n : ℕ) : ℝ) ^ (n + 1) := by positivity
      calc ((stepCount d k - n : ℕ) : ℝ) ^ (n + 1) /
              ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3)) ^ (n + 1)
          ≤ ((stepCount d k).descFactorial (n + 1) : ℝ) /
              ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3)) ^ (n + 1) :=
            div_le_div_of_nonneg_right hdesc (by positivity)
        _ ≤ ((stepCount d k).descFactorial (n + 1) : ℝ) / (volume (boxB d k)).toReal ^ (n + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ hV_pos.le hV_le _)
    calc ((n : ℝ) + 1) *
            ((((stepCount d k : ℝ) - n) /
              ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3))) ^ (n + 1))
        ≤ ((n : ℝ) + 1) * (μ G).toReal := mul_le_mul_of_nonneg_left hG_real (by positivity)
      _ = ∫ x, G.indicator (fun _ => ((n : ℝ) + 1)) x ∂μ := by
          rw [integral_indicator_const _ hG_meas, smul_eq_mul, mul_comm]; rfl
      _ ≤ expected (boxB d k) n :=
          integral_mono ((integrable_const _).indicator hG_meas) integrable_extremeCount hG_exp
  have hratio : Tendsto (fun k : ℕ =>
      ((stepCount d k : ℝ) - n) /
        ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3)))
      atTop (𝓝 1) := by
    have heq : ∀ k : ℕ,
        ((stepCount d k : ℝ) - n) /
          ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3)) =
        (1 - (n : ℝ) / ((k : ℝ) + 1) ^ (d + 3)) /
          ((2 : ℝ) ^ (d + 1) / ((k : ℝ) + 1) + 1) := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hs_eq : (stepCount d k : ℝ) = ((k : ℝ) + 1) ^ (d + 3) := by
        simp [stepCount]
      have hpow_ne : ((k : ℝ) + 1) ^ (d + 3) ≠ 0 := by positivity
      rw [hs_eq]
      field_simp [hk_pos.ne', hpow_ne]
      ring
    simp_rw [heq]
    have ht1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have ht_pow : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (d + 3)) atTop atTop :=
      (tendsto_pow_atTop (by omega : d + 3 ≠ 0)).comp ht1
    have hnum : Tendsto (fun k : ℕ => 1 - (n : ℝ) / ((k : ℝ) + 1) ^ (d + 3)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ht_pow)
    have hden : Tendsto (fun k : ℕ => (2 : ℝ) ^ (d + 1) / ((k : ℝ) + 1) + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop ht1).add tendsto_const_nhds
    have hdiv := hnum.div hden one_ne_zero
    simpa [Pi.div_def] using hdiv
  have hlow_lim : Tendsto (fun k : ℕ =>
      ((n : ℝ) + 1) *
        ((((stepCount d k : ℝ) - n) /
          ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3))) ^ (n + 1)))
      atTop (𝓝 ((n : ℝ) + 1)) := by
    simpa using (hratio.pow (n + 1)).const_mul ((n : ℝ) + 1)
  have hev_low : ∀ᶠ k : ℕ in atTop,
      ((n : ℝ) + 1) *
        ((((stepCount d k : ℝ) - n) /
          ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 2) + ((k : ℝ) + 1) ^ (d + 3))) ^ (n + 1)) ≤
      expected (boxB d k) n := by
    rw [eventually_atTop]
    refine ⟨n, fun k hk => hlower_fn k ?_⟩
    calc n ≤ k := hk
      _ ≤ k + 1 := Nat.le_succ k
      _ = (k + 1) ^ 1 := (pow_one _).symm
      _ ≤ (k + 1) ^ (d + 3) := Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)
  have hev_up : ∀ᶠ k : ℕ in atTop, expected (boxB d k) n ≤ (n : ℝ) + 1 :=
    Eventually.of_forall fun k => expected_le (hexh.2.2 k).2.1 (hexh.2.2 k).2.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hev_low hev_up

end OMA.P_mo_308475_c2

theorem OMA.solution : type_of% @OMA.S_mo_308475_c2.main := by
  intro d
  refine ⟨OMA.P_mo_308475_c2.part1 d, fun n hn W h0 h1 => OMA.P_mo_308475_c2.part2 d n hn W h0 h1,
    OMA.P_mo_308475_c2.boxA d, OMA.P_mo_308475_c2.boxB d,
    fun n => expected (OMA.P_mo_308475_c2.unitCube d) n,
    OMA.P_mo_308475_c2.exhausts_boxA d,
    OMA.P_mo_308475_c2.exhausts_boxB d,
    ?_,
    fun n hn => OMA.P_mo_308475_c2.part3d d n hn,
    OMA.P_mo_308475_c2.part3e d,
    fun n => OMA.P_mo_308475_c2.part3f d n⟩
  intro n
  have heq : ∀ k, expected (OMA.P_mo_308475_c2.boxA d k) n =
      expected (OMA.P_mo_308475_c2.unitCube d) n :=
    fun k => OMA.P_mo_308475_c2.expected_boxA_eq_unitCube d k n
  simp_rw [heq]
  exact tendsto_const_nhds
