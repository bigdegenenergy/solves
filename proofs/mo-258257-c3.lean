import OMAStatements.S_mo_258257_c3

/-!
The first two finite Markov matrices are from mo-258257-c2.
A third matrix gives equal correlations with unequal variances, and the
uniform digit transitions give a reversal within stationary AR(1).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open OMA.S_mo_258257_c3

namespace OMA.P_mo_258257_c3

private theorem countFormula : CountFormula := by
  intro Ω _ μ _ N X i hX
  let A (n : Fin N) : Set Ω := {ω | i n < X n ω}
  have hA (n : Fin N) : MeasurableSet (A n) :=
    measurableSet_lt measurable_const (hX n)
  have hhit (n : Fin N) : MemLp (hit (X n) (i n)) 2 μ := by
    refine memLp_of_bounded (a := 0) (b := 1) (Filter.Eventually.of_forall ?_) ?_ 2
    · intro ω
      by_cases h : ω ∈ A n
      · change Set.indicator (A n) (fun _ => (1 : ℝ)) ω ∈ Set.Icc 0 1
        simp [Set.indicator_of_mem h]
      · change Set.indicator (A n) (fun _ => (1 : ℝ)) ω ∈ Set.Icc 0 1
        simp [Set.indicator_of_notMem h]
    · exact ((measurable_const (a := (1 : ℝ))).indicator (hA n)).aestronglyMeasurable
  have htail (n : Fin N) : (∫ ω, hit (X n) (i n) ω ∂μ) = tail μ (X n) (i n) :=
    integral_indicator_one (hA n)
  rw [variance_fun_sum hhit]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [covariance_eq_sub (hhit n) (hhit m), htail, htail]
  congr 1
  have hproduct : (fun ω => hit (X n) (i n) ω * hit (X m) (i m) ω) =
      (A n ∩ A m).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    change (A n).indicator (fun _ => (1 : ℝ)) ω *
      (A m).indicator (fun _ => (1 : ℝ)) ω = (A n ∩ A m).indicator (fun _ => (1 : ℝ)) ω
    by_cases hn : ω ∈ A n <;> by_cases hm : ω ∈ A m <;>
      simp [Set.indicator, Set.mem_inter_iff, hn, hm]
  change (∫ ω, hit (X n) (i n) ω * hit (X m) (i m) ω ∂μ) = _
  rw [hproduct]
  exact integral_indicator_one ((hA n).inter (hA m))

private theorem affineFormula : AffineFormula := by
  intro Ω _ μ _ X Z a i j hX hZ h
  let B : Set (ℝ × ℝ) := {p | i < p.1 ∧ j < a * p.1 + p.2}
  have hf : Measurable (fun p : ℝ × ℝ => a * p.1 + p.2) := by fun_prop
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const hf)
  change μ.real ((fun ω => (X ω, Z ω)) ⁻¹' B) = ((μ.map X).prod (μ.map Z)).real B
  rw [← h.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable,
    measureReal_def, measureReal_def, Measure.map_apply (hX.prodMk hZ) hB]

private theorem affinePearson : AffinePearson := by
  intro Ω _ μ _ X Z a hX hZ h hvar
  change covariance X (a • X + Z) μ / variance X μ = a
  rw [covariance_add_right hX (hX.const_smul a) hZ, covariance_smul_right,
    covariance_self hX.aemeasurable, h.covariance_eq_zero hX hZ, add_zero,
    mul_div_cancel_right₀ _ hvar.ne']

private noncomputable def law : Fin 3 → ℝ := fun _ => 1 / 3

private def value (a : Fin 3) : ℝ := (a.val : ℝ) + 1

private noncomputable def P : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/2, 1/4, 1/4; 1/4, 1/2, 1/4; 1/4, 1/4, 1/2]

private noncomputable def Q : Matrix (Fin 3) (Fin 3) ℝ :=
  !![5/6, 1/12, 1/12; 1/12, 1/12, 5/6; 1/12, 5/6, 1/12]

private noncomputable def R : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2/3, 1/6, 1/6; 1/6, 1/6, 2/3; 1/6, 2/3, 1/6]

private theorem validP : StationaryChain law P := by
  refine ⟨?_, ?_, ⟨1, by decide, ?_⟩, ?_, ?_, ?_⟩
  all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, law, P]

private theorem validQ : StationaryChain law Q := by
  refine ⟨?_, ?_, ⟨1, by decide, ?_⟩, ?_, ?_, ?_⟩
  all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, law, Q]

private theorem validR : StationaryChain law R := by
  refine ⟨?_, ?_, ⟨1, by decide, ?_⟩, ?_, ?_, ?_⟩
  all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, law, R]

private theorem markov : MarkovCounterexamples := by
  refine ⟨law, value, P, Q, R, 2, ?_, ?_, ?_, validP, validQ, validR, ?_⟩
  · intro a
    unfold value
    positivity
  · intro a b h
    apply Fin.ext
    have hval : (a.val : ℝ) = (b.val : ℝ) := by
      simpa [value] using h
    exact_mod_cast hval
  · norm_num [stateVar, Fin.sum_univ_succ, law, value]
  · norm_num [chainCorr, stateVar, chainPairVar, pairVar, chainTail, chainJoint,
      Fin.sum_univ_succ, law, value, P, Q, R]

private theorem uniformTail_sub (t : ℝ) :
    uniformTail (1 + t) = max 0 (1 - t) - max 0 (-t) := by
  unfold uniformTail
  have h : 1 + t - 1 = t := by ring
  rw [h]
  rcases le_total t 0 with ht | ht
  · rw [max_eq_left ht, sub_zero, max_eq_right (by linarith : (0 : ℝ) ≤ 1),
      max_eq_right (by linarith : 0 ≤ 1 - t), max_eq_right (by linarith : 0 ≤ -t)]
    ring
  · rw [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0), sub_zero]

private theorem digit_stationary (k : ℕ) (hk : 0 < k) (j : ℝ) :
    digitJoint k 1 j = uniformTail j := by
  let c : ℝ := (k : ℝ) * (j - 1)
  let f (b : ℕ) : ℝ := max 0 ((b : ℝ) - c)
  have hterm (b : Fin k) :
      uniformTail (max 1 (1 + (k : ℝ) * (j - 1) - (b.val : ℝ))) =
        f (b.val + 1) - f b.val := by
    change uniformTail (max 1 (1 + c - (b.val : ℝ))) = _
    have hmax : uniformTail (max 1 (1 + c - (b.val : ℝ))) =
        uniformTail (1 + (c - (b.val : ℝ))) := by
      have he : 1 + c - (b.val : ℝ) = 1 + (c - (b.val : ℝ)) := by ring
      rw [he]
      rcases le_total (c - (b.val : ℝ)) 0 with h | h
      · rw [max_eq_left (by linarith : 1 + (c - (b.val : ℝ)) ≤ 1)]
        unfold uniformTail
        rw [show 1 + (c - (b.val : ℝ)) - 1 = c - (b.val : ℝ) by ring, max_eq_left h]
        norm_num
      · rw [max_eq_right (by linarith : 1 ≤ 1 + (c - (b.val : ℝ)))]
    rw [hmax, uniformTail_sub]
    simp only [f, Nat.cast_add, Nat.cast_one]
    ring_nf
  unfold digitJoint
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun b => f (b + 1) - f b) k, Finset.sum_range_sub]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hend : f k = (k : ℝ) * max 0 (1 - (j - 1)) := by
    rw [mul_max_of_nonneg _ _ hk'.le, mul_zero]
    unfold f c
    ring_nf
  have hstart : f 0 = (k : ℝ) * max 0 (-(j - 1)) := by
    rw [mul_max_of_nonneg _ _ hk'.le, mul_zero]
    unfold f c
    push_cast
    ring_nf
  rw [hend, hstart, ← mul_sub, mul_comm (k : ℝ), mul_div_cancel_right₀ _ hk'.ne',
    ← uniformTail_sub]
  congr 1
  ring

private theorem digitFormula : DigitFormula := by
  intro k hk
  refine ⟨?_, digit_stationary k hk⟩
  intro i j
  unfold digitJoint uniformTail
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he : max i (1 + (k : ℝ) * (j - 1) - (b.val : ℝ)) - 1 =
      max (i - 1) ((k : ℝ) * (j - 1) - (b.val : ℝ)) := by
    rcases le_total i (1 + (k : ℝ) * (j - 1) - (b.val : ℝ)) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  rw [he]
  have hset :
      {u : ℝ | u ∈ Set.Ioc 0 1 ∧ i < 1 + u ∧ j < 1 + (u + (b.val : ℝ)) / k} =
      Set.Ioc (max 0 (max (i - 1) ((k : ℝ) * (j - 1) - (b.val : ℝ)))) 1 := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc, max_lt_iff]
    have hj : j < 1 + (u + (b.val : ℝ)) / k ↔ (k : ℝ) * (j - 1) - (b.val : ℝ) < u := by
      rw [show j < 1 + (u + (b.val : ℝ)) / k ↔ j - 1 < (u + (b.val : ℝ)) / k by
        constructor <;> intro h <;> linarith, lt_div_iff₀ hk']
      constructor <;> intro h <;> linarith [mul_comm (j - 1) (k : ℝ)]
    rw [hj]
    constructor
    · rintro ⟨⟨h0, h1⟩, hi, hj'⟩
      exact ⟨⟨h0, by linarith, hj'⟩, h1⟩
    · rintro ⟨⟨h0, hi, hj'⟩, h1⟩
      exact ⟨⟨h0, h1⟩, by linarith, hj'⟩
  rw [hset, Real.volume_real_Ioc, max_comm]

private noncomputable def digitLaw (k : ℕ) : Measure (Fin k) :=
  uniformOn Set.univ

private instance digitLaw_prob (k : ℕ) [NeZero k] : IsProbabilityMeasure (digitLaw k) :=
  inferInstanceAs (IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin k))))

private noncomputable def digitSpace (k : ℕ) : Measure (ℤ → Fin k) :=
  Measure.infinitePi (fun _ => digitLaw k)

private instance digitSpace_prob (k : ℕ) [NeZero k] : IsProbabilityMeasure (digitSpace k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℤ => digitLaw k)))

private noncomputable def state {k : ℕ} (t : ℤ) (ω : ℤ → Fin k) : ℝ :=
  1 + Real.ofDigits (fun j => ω (t - (j : ℤ)))

private noncomputable def innovation {k : ℕ} (t : ℤ) (ω : ℤ → Fin k) : ℝ :=
  (k - 1 + ((ω (t + 1)).val : ℝ)) / k

private theorem measurable_ofDigits {k : ℕ} : Measurable (@Real.ofDigits k) := by
  unfold Real.ofDigits
  apply Measurable.tsum
  intro n
  exact ((measurable_of_finite (f := fun b : Fin k => (b.val : ℝ))).comp
    (measurable_pi_apply n)).mul_const _

private theorem measurable_state {k : ℕ} (t : ℤ) : Measurable (@state k t) := by
  exact measurable_const.add (measurable_ofDigits.comp
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))

private theorem measurable_innovation {k : ℕ} (t : ℤ) :
    Measurable (@innovation k t) := by
  exact (measurable_of_finite (f := fun b : Fin k => (k - 1 + (b.val : ℝ)) / k)).comp
    (measurable_pi_apply (t + 1))

private theorem state_bounds {k : ℕ} (t : ℤ) (ω : ℤ → Fin k) :
    state t ω ∈ Set.Icc (1 : ℝ) 2 :=
  ⟨by unfold state; linarith [Real.ofDigits_nonneg fun j => ω (t - j)],
   by unfold state; linarith [Real.ofDigits_le_one fun j => ω (t - j)]⟩

private theorem state_step {k : ℕ} (t : ℤ) (ω : ℤ → Fin k) :
    state (t + 1) ω = 1 + (state t ω - 1 + ((ω (t + 1)).val : ℝ)) / k := by
  unfold state
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, zero_add,
    pow_one, Nat.cast_zero, sub_zero]
  have h (i : ℕ) : t + 1 - ((i + 1 : ℕ) : ℤ) = t - (i : ℤ) := by push_cast; ring
  simp_rw [h]
  ring

private theorem affine_step {k : ℕ} [NeZero k] (t : ℤ) (ω : ℤ → Fin k) :
    state (t + 1) ω = (k : ℝ)⁻¹ * state t ω + innovation t ω := by
  rw [state_step]
  unfold innovation
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

private def digitShift {k : ℕ} (a : ℤ) (ω : ℤ → Fin k) : ℤ → Fin k :=
  fun t => ω (t + a)

private theorem shift_preserving {k : ℕ} [NeZero k] (a : ℤ) :
    MeasurePreserving (digitShift a) (digitSpace k) (digitSpace k) := by
  refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (f := fun t : ℤ => t + a)
    (fun _ _ h => add_right_cancel h)

private theorem state_shift {k : ℕ} (a t : ℤ) (ω : ℤ → Fin k) :
    state t (digitShift a ω) = state (t + a) ω := by
  unfold state digitShift
  congr 2
  funext j
  congr 1
  ring

private theorem law_state_shift {k : ℕ} [NeZero k] (t : ℤ) :
    (digitSpace k).map (state t) = (digitSpace k).map (state 0) := by
  calc
    _ = (digitSpace k).map (state 0 ∘ digitShift t) := by
      congr 1
      funext ω
      simp [Function.comp_def, state_shift]
    _ = _ := by
      rw [← Measure.map_map (measurable_state 0) (shift_preserving (k := k) t).measurable,
        (shift_preserving (k := k) t).map_eq]

private theorem digit_independent {k : ℕ} [NeZero k] :
    iIndepFun (fun (t : ℤ) (ω : ℤ → Fin k) => ω t) (digitSpace k) :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

private theorem blocks_independent {k : ℕ} [NeZero k] {S T : Set ℤ}
    (h : Disjoint S T) {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : (S → Fin k) → A} {g : (T → Fin k) → B}
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω : ℤ → Fin k => f fun t => ω t)
      (fun ω : ℤ → Fin k => g fun t => ω t) (digitSpace k) := by
  let m (t : ℤ) := MeasurableSpace.comap (fun ω : ℤ → Fin k => ω t) inferInstance
  have hm (t : ℤ) : m t ≤ (inferInstance : MeasurableSpace (ℤ → Fin k)) := (measurable_pi_apply t).comap_le
  have hi : iIndep m (digitSpace k) := digit_independent
  have hind : Indep (cylinderEvents (X := fun _ => Fin k) S)
      (cylinderEvents (X := fun _ => Fin k) T) (digitSpace k) :=
    indep_iSup_of_disjoint hm hi h
  have hS : MeasurableSpace.comap (fun ω : ℤ → Fin k => f fun t => ω t) inferInstance ≤
      cylinderEvents (X := fun _ => Fin k) S :=
    (hf.comp (measurable_restrict_cylinderEvents S)).comap_le
  have hT : MeasurableSpace.comap (fun ω : ℤ → Fin k => g fun t => ω t) inferInstance ≤
      cylinderEvents (X := fun _ => Fin k) T :=
    (hg.comp (measurable_restrict_cylinderEvents T)).comap_le
  intro a b ha hb
  exact hind a b (hS a ha) (hT b hb)

private theorem past_independent {k : ℕ} [NeZero k] (t : ℤ) {I : Type*}
    (times : I → ℤ) (h : ∀ i, times i ≤ t) :
    IndepFun (fun (ω : ℤ → Fin k) i => state (times i) ω)
      (fun ω => ω (t + 1)) (digitSpace k) := by
  let S := Set.Iic t
  let T := ({t + 1} : Set ℤ)
  have hd : Disjoint S T := by
    rw [Set.disjoint_singleton_right]
    simp [S]
  let f (w : S → Fin k) (i : I) : ℝ :=
    1 + Real.ofDigits (fun j => w ⟨times i - (j : ℤ), by
      have := h i
      have : 0 ≤ (j : ℤ) := by positivity
      exact sub_le_self _ (by positivity) |>.trans (h i)⟩)
  let g (w : T → Fin k) := w ⟨t + 1, by simp [T]⟩
  exact blocks_independent hd
    (f := f) (g := g)
    (measurable_pi_iff.mpr fun _ => measurable_const.add
      (measurable_ofDigits.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)))
    (measurable_pi_apply _)

private theorem current_independent {k : ℕ} [NeZero k] (t : ℤ) :
    IndepFun (@state k t) (fun ω => ω (t + 1)) (digitSpace k) :=
  (past_independent t (fun _ : Unit => t) (fun _ => le_rfl)).comp
    (measurable_pi_apply ()) measurable_id

private theorem pair_variance {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (i j : ℝ) :
    variance (pairCount X Y i j) μ =
      pairVar (tail μ X i) (tail μ Y j) (jointTail μ X Y i j) := by
  let W : Fin 2 → Ω → ℝ := ![X, Y]
  let b : Fin 2 → ℝ := ![i, j]
  have hW : ∀ n, Measurable (W n) := by
    simpa [W, Fin.forall_fin_succ] using And.intro hX hY
  have h := countFormula μ W b hW
  simp [W, b, Fin.sum_univ_succ] at h ⊢
  unfold pairCount
  rw [h]
  have hcomm : jointTail μ Y X j i = jointTail μ X Y i j := by
    simp only [jointTail, and_comm]
  rw [hcomm]
  simp only [jointTail, and_self, tail]
  unfold pairVar
  ring

private theorem digit_mass {k : ℕ} [NeZero k] (b : Fin k) :
    (digitLaw k).real {b} = (k : ℝ)⁻¹ := by
  unfold digitLaw
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, one_div, ENNReal.toReal_inv]
  simp

private theorem split_joint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} {X : Ω → ℝ} {D : Ω → Fin k}
    (hX : Measurable X) (hD : Measurable D) (hind : IndepFun X D μ)
    (hmass : ∀ b, μ.real (D ⁻¹' {b}) = (k : ℝ)⁻¹)
    (c : Fin k → ℝ) :
    μ.real {ω | c (D ω) < X ω} = (∑ b : Fin k, tail μ X (c b)) / k := by
  let E (b : Fin k) := X ⁻¹' Set.Ioi (c b) ∩ D ⁻¹' {b}
  have he : {ω | c (D ω) < X ω} = ⋃ b ∈ (Finset.univ : Finset (Fin k)), E b := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · intro h
      exact ⟨D ω, h, rfl⟩
    · rintro ⟨b, h, hb⟩
      change D ω = b at hb
      simpa [hb]
  rw [he, measureReal_biUnion_finset]
  · simp_rw [E, measureReal_def, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi
      (measurableSet_singleton _), ENNReal.toReal_mul, ← measureReal_def, hmass]
    rw [← Finset.sum_mul, div_eq_mul_inv]
    rfl
  · intro a _ b _ hab
    change Disjoint (E a) (E b)
    rw [Set.disjoint_left]
    intro ω ha hb
    exact hab (ha.2.symm.trans hb.2)
  · intro b _
    exact (hX measurableSet_Ioi).inter (hD (measurableSet_singleton _))

private theorem joint_rec {k : ℕ} [NeZero k] (t : ℤ) (i j : ℝ) :
    jointTail (digitSpace k) (state t) (state (t + 1)) i j =
      (∑ b : Fin k, tail (digitSpace k) (state t)
        (max i (1 + (k : ℝ) * (j - 1) - (b.val : ℝ)))) / k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have he : {ω : ℤ → Fin k | i < state t ω ∧ j < state (t + 1) ω} =
    {ω | max i (1 + (k : ℝ) * (j - 1) - ((ω (t + 1)).val : ℝ)) < state t ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, max_lt_iff, state_step]
    have hh : j < 1 + (state t ω - 1 + ((ω (t + 1)).val : ℝ)) / k ↔
        j - 1 < (state t ω - 1 + ((ω (t + 1)).val : ℝ)) / k := by
      constructor <;> intro h <;> linarith
    rw [hh, lt_div_iff₀ hk, mul_comm (j - 1)]
    apply and_congr_right
    intro _
    constructor <;> intro h <;> linarith
  unfold jointTail
  rw [he]
  refine split_joint _ (measurable_state t) (measurable_pi_apply _) (current_independent (k := k) t)
    (fun b => ?_) (fun b => max i (1 + (k : ℝ) * (j - 1) - (b.val : ℝ)))
  rw [← map_measureReal_apply (measurable_pi_apply (t + 1))
    (measurableSet_singleton b)]
  rw [digitSpace, Measure.infinitePi_map_eval]
  exact digit_mass b

private theorem tail_shift {k : ℕ} [NeZero k] (t : ℤ) (j : ℝ) :
    tail (digitSpace k) (state t) j = tail (digitSpace k) (state 0) j := by
  unfold tail
  change (digitSpace k).real (state t ⁻¹' Set.Ioi j) =
    (digitSpace k).real (state 0 ⁻¹' Set.Ioi j)
  rw [← map_measureReal_apply (measurable_state t) measurableSet_Ioi,
    ← map_measureReal_apply (measurable_state 0) measurableSet_Ioi, law_state_shift]

private theorem tail_rec {k : ℕ} [NeZero k] (j : ℝ) :
    tail (digitSpace k) (state 0) j =
      (∑ b : Fin k, tail (digitSpace k) (state 0)
        (1 + (k : ℝ) * (j - 1) - (b.val : ℝ))) / k := by
  rw [← tail_shift (k := k) 1 j]
  have h := joint_rec (k := k) 0 0 j
  have hl (i : ℝ) : tail (digitSpace k) (state 0) (max 0 i) =
      tail (digitSpace k) (state 0) i := by
    unfold tail
    congr 1
    ext ω
    have hb := (state_bounds (0 : ℤ) ω).1
    simp [show 0 < state 0 ω by linarith]
  rw [show (0 : ℤ) + 1 = 1 by norm_num] at h
  simp only [hl] at h
  convert h using 1
  unfold tail jointTail
  congr 1
  ext ω
  have hb := (state_bounds (0 : ℤ) ω).1
  simp [show 0 < state 0 ω by linarith]

private theorem uniform_rec (k : ℕ) (hk : 0 < k) (j : ℝ) :
    uniformTail j =
      (∑ b : Fin k, uniformTail (1 + (k : ℝ) * (j - 1) - (b.val : ℝ))) / k := by
  rw [← digit_stationary k hk j]
  unfold digitJoint
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  generalize 1 + (k : ℝ) * (j - 1) - (b.val : ℝ) = x
  rcases le_total x 1 with hx | hx
  · rw [max_eq_left hx]
    simp [uniformTail, max_eq_left (show x - 1 ≤ 0 by linarith)]
  · rw [max_eq_right hx]

private theorem tail_uniform {k : ℕ} (hk : 1 < k) [NeZero k] (j : ℝ) :
    tail (digitSpace k) (state 0) j = uniformTail j := by
  let r : ℝ := (k : ℝ)⁻¹
  let F := tail (digitSpace k) (state 0)
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := inv_lt_one_iff₀.mpr (Or.inr hk')
  have hs (n : ℕ) (x : ℝ) :
      uniformTail (x + r ^ n) ≤ F x ∧ F x ≤ uniformTail (x - r ^ n) := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero]
      constructor
      · by_cases hx : x < 1
        · have hset : {ω : ℤ → Fin k | x < state 0 ω} = Set.univ := by
            ext ω
            simp [hx.trans_le (state_bounds 0 ω).1]
          have hF : F x = 1 := by simp [F, tail, hset]
          rw [hF]
          unfold uniformTail
          exact max_le (by norm_num) (by linarith [le_max_left 0 (x + 1 - 1)])
        · have hu : uniformTail (x + 1) = 0 := by
            unfold uniformTail
            exact max_eq_left (by linarith [le_max_right 0 (x + 1 - 1)])
          rw [hu]
          exact measureReal_nonneg
      · by_cases hx : x ≤ 2
        · have hu : uniformTail (x - 1) = 1 := by
            unfold uniformTail
            rw [max_eq_left (by linarith : x - 1 - 1 ≤ 0)]
            norm_num
          rw [hu]
          exact measureReal_le_one
        · have hset : {ω : ℤ → Fin k | x < state 0 ω} = ∅ := by
            ext ω
            have hn : ¬ x < state 0 ω := by linarith [(state_bounds 0 ω).2]
            simp [hn]
          have hF : F x = 0 := by simp [F, tail, hset]
          rw [hF]
          exact le_max_left _ _
    | succ n ih =>
      have he : (k : ℝ) * r ^ (n + 1) = r ^ n := by
        rw [pow_succ, ← mul_assoc, mul_comm (k : ℝ), mul_assoc]
        simp [r, ne_of_gt (show (0 : ℝ) < k by linarith)]
      have hk0 : 0 < (k : ℝ) := by linarith
      constructor
      · rw [uniform_rec k (by omega), show F x = _ from tail_rec x]
        apply (div_le_div_iff_of_pos_right hk0).2
        apply Finset.sum_le_sum
        intro b _
        have hh : 1 + (k : ℝ) * (x + r ^ (n + 1) - 1) - (b.val : ℝ) =
            1 + (k : ℝ) * (x - 1) - (b.val : ℝ) + r ^ n := by nlinarith only [he]
        rw [hh]
        exact (ih _).1
      · rw [uniform_rec k (by omega), show F x = _ from tail_rec x]
        apply (div_le_div_iff_of_pos_right hk0).2
        apply Finset.sum_le_sum
        intro b _
        have hh : 1 + (k : ℝ) * (x - r ^ (n + 1) - 1) - (b.val : ℝ) =
            1 + (k : ℝ) * (x - 1) - (b.val : ℝ) - r ^ n := by nlinarith only [he]
        rw [hh]
        exact (ih _).2
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1
  have hcont : Continuous uniformTail := by unfold uniformTail; fun_prop
  apply le_antisymm
  · apply ge_of_tendsto (hcont.continuousAt.tendsto.comp
      (show Filter.Tendsto (fun n => j - r ^ n) Filter.atTop (nhds j) by
        simpa using tendsto_const_nhds.sub hlim))
    exact Filter.Eventually.of_forall fun n => (hs n j).2
  · apply le_of_tendsto (hcont.continuousAt.tendsto.comp
      (show Filter.Tendsto (fun n => j + r ^ n) Filter.atTop (nhds j) by
        simpa using tendsto_const_nhds.add hlim))
    exact Filter.Eventually.of_forall fun n => (hs n j).1

private theorem tail_of_restrict (i : ℝ) :
    (volume.restrict (Set.Ioc 1 2)).real (Set.Ioi i) = uniformTail i := by
  rw [measureReal_restrict_apply measurableSet_Ioi]
  have he : Set.Ioi i ∩ Set.Ioc (1 : ℝ) 2 = Set.Ioc (max 1 i) 2 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, max_lt_iff]
    tauto
  rw [he, Real.volume_real_Ioc]
  unfold uniformTail
  rcases le_total i 1 with hi | hi
  · rw [max_eq_left hi, max_eq_left (by linarith : i - 1 ≤ 0)]
    norm_num
  · rw [max_eq_right hi, max_eq_right (by linarith : 0 ≤ i - 1)]
    rw [show 1 - (i - 1) = 2 - i by ring, max_comm]

private theorem state_law {k : ℕ} (hk : 1 < k) [NeZero k] (t : ℤ) :
    (digitSpace k).map (state t) = volume.restrict (Set.Ioc 1 2) := by
  rw [law_state_shift]
  let M := (digitSpace k).map (state 0)
  let U : Measure ℝ := volume.restrict (Set.Ioc 1 2)
  haveI : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map (measurable_state 0).aemeasurable
  haveI : IsProbabilityMeasure U := ⟨by norm_num [U, Real.volume_Ioc]⟩
  apply Measure.ext_of_Iic M U
  intro i
  have h : M.real (Set.Ioi i) = U.real (Set.Ioi i) := by
    rw [tail_of_restrict]
    rw [map_measureReal_apply (measurable_state 0) measurableSet_Ioi]
    exact tail_uniform hk i
  have hc : M.real (Set.Iic i) = U.real (Set.Iic i) := by
    rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi,
      measureReal_compl measurableSet_Ioi, h]
    simp
  simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top M _),
    ENNReal.ofReal_toReal (measure_ne_top U _)] using congrArg ENNReal.ofReal hc

open scoped symmDiff

private theorem shift_ergodic {k : ℕ} [NeZero k] :
    Ergodic (digitShift 1) (digitSpace k) := by
  classical
  refine ⟨shift_preserving 1, ⟨?_⟩⟩
  intro E hE hinv
  let μ := digitSpace k
  let C := measurableCylinders (fun _ : ℤ => Fin k)
  have hring : IsSetRing C := by
    exact ⟨empty_mem_measurableCylinders _, fun {a b} hA hB => union_mem_measurableCylinders hA hB,
      fun {a b} hA hB => sdiff_mem_measurableCylinders hA hB⟩
  have hcover : ∃ D : Set (Set (ℤ → Fin k)), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    intro A hA
    rw [Set.mem_singleton_iff.mp hA]
    exact univ_mem_measurableCylinders (fun _ : ℤ => Fin k)
  have hshift (n : ℕ) : digitShift (n : ℤ) ⁻¹' E = E := by
    induction n with
    | zero =>
      have h : digitShift (0 : ℤ) = (id : (ℤ → Fin k) → _) := by ext; simp [digitShift]
      simpa using congrArg (fun f => f ⁻¹' E) h
    | succ n ih =>
      have h : digitShift (k := k) ((n + 1 : ℕ) : ℤ) = digitShift 1 ∘ digitShift (n : ℤ) := by
        ext ω i
        simp only [digitShift, Function.comp_apply]
        congr 1
        push_cast
        ring
      rw [h, Set.preimage_comp, hinv, ih]
  have herror (ε : ℝ) (hε : 0 < ε) : |μ.real E - μ.real E ^ 2| < 4 * ε := by
    obtain ⟨A, hA, hAE⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ) hring hcover (generateFrom_measurableCylinders (α := fun _ : ℤ => Fin k)).symm hE
      (ENNReal.ofReal_pos.mpr hε)
    have hAr : μ.real (A ∆ E) < ε := by
      simpa [measureReal_def, ENNReal.toReal_ofReal hε.le] using
        ENNReal.toReal_strict_mono (ENNReal.ofReal_ne_top) hAE
    obtain ⟨s, V, hV, rfl⟩ := (mem_measurableCylinders _).mp hA
    let A : Set (ℤ → Fin k) := cylinder s V
    have hAm : MeasurableSet A := hV.cylinder
    obtain ⟨u, hu⟩ := s.finite_toSet.bddAbove
    obtain ⟨l, hl⟩ := s.finite_toSet.bddBelow
    obtain ⟨n, hn⟩ := exists_nat_gt (u - l)
    let f := digitShift (k := k) (n : ℤ)
    let B := f ⁻¹' A
    let T : Set ℤ := {t | t - (n : ℤ) ∈ (s : Set ℤ)}
    have hBm : MeasurableSet B := (shift_preserving (k := k) (n : ℤ)).measurable hAm
    have hd : Disjoint (s : Set ℤ) T := by
      rw [Set.disjoint_left]
      intro t ht ht'
      have h₁ := hu ht
      have h₂ := hl ht'
      change t ≤ u at h₁
      change l ≤ t - (n : ℤ) at h₂
      omega
    have hAi : MeasurableSet[cylinderEvents (X := fun _ : ℤ => Fin k) (s : Set ℤ)] A :=
      (measurable_restrict_cylinderEvents (s : Set ℤ)) hV
    have hBi : MeasurableSet[cylinderEvents (X := fun _ : ℤ => Fin k) T] B := by
      have hm : Measurable[cylinderEvents (X := fun _ : ℤ => Fin k) T]
          (fun (ω : ℤ → Fin k) (i : s) => ω (i.val + (n : ℤ))) := by
        rw [@measurable_pi_iff]
        intro i
        apply measurable_cylinderEvent_apply
        change i.val + (n : ℤ) - (n : ℤ) ∈ (s : Set ℤ)
        simpa using i.property
      exact hm hV
    have hi : Indep (cylinderEvents (X := fun _ : ℤ => Fin k) (s : Set ℤ))
        (cylinderEvents (X := fun _ : ℤ => Fin k) T) μ :=
      indep_iSup_of_disjoint (fun t => (measurable_pi_apply t).comap_le) digit_independent hd
    have hAB : μ.real (A ∩ B) = μ.real A * μ.real B := by
      simp only [measureReal_def, (hi.indepSet_of_measurableSet hAi hBi).measure_inter_eq_mul,
        ENNReal.toReal_mul]
    have hBAr : μ.real B = μ.real A := by
      exact congrArg ENNReal.toReal ((shift_preserving (k := k) (n : ℤ)).measure_preimage hAm.nullMeasurableSet)
    have hBr : μ.real (B ∆ E) < ε := by
      have he : B ∆ E = f ⁻¹' (A ∆ E) := by
        rw [Set.preimage_symmDiff, show f ⁻¹' E = E from hshift n]
      rw [he, measureReal_def, (shift_preserving (k := k) (n : ℤ)).measure_preimage
        (hAm.symmDiff hE).nullMeasurableSet]
      exact hAr
    have hpa := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) hAm.nullMeasurableSet
      hE.nullMeasurableSet
    have hfirst : |μ.real (A ∩ B) - μ.real (E ∩ B)| < ε :=
      (abs_measureReal_sub_le_measureReal_symmDiff (hAm.inter hBm).nullMeasurableSet
        (hE.inter hBm).nullMeasurableSet).trans_lt (by
          rw [← Set.inter_symmDiff_distrib_right]
          exact (measureReal_mono Set.inter_subset_left).trans_lt hAr)
    have hsecond : |μ.real (E ∩ B) - μ.real E| < ε := by
      have hh := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
        (hE.inter hBm).nullMeasurableSet (hE.inter hE).nullMeasurableSet
      rw [← Set.inter_symmDiff_distrib_left, Set.inter_self E] at hh
      exact hh.trans_lt ((measureReal_mono Set.inter_subset_right).trans_lt hBr)
    have hprod : |μ.real A ^ 2 - μ.real E ^ 2| < 2 * ε := by
      rw [show μ.real A ^ 2 - μ.real E ^ 2 =
        (μ.real A - μ.real E) * (μ.real A + μ.real E) by ring, abs_mul,
        abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
      have ha : μ.real A ≤ 1 := measureReal_le_one
      have he : μ.real E ≤ 1 := measureReal_le_one
      calc
        _ ≤ |μ.real A - μ.real E| * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < 2 * ε := by linarith
    have hsum := abs_add_le (μ.real (A ∩ B) - μ.real (E ∩ B))
      (μ.real (E ∩ B) - μ.real E)
    rw [show (μ.real (A ∩ B) - μ.real (E ∩ B)) + (μ.real (E ∩ B) - μ.real E) =
      μ.real (A ∩ B) - μ.real E by ring, hAB, hBAr, ← pow_two] at hsum
    have htotal := abs_add_le (μ.real E - μ.real A ^ 2) (μ.real A ^ 2 - μ.real E ^ 2)
    rw [show (μ.real E - μ.real A ^ 2) + (μ.real A ^ 2 - μ.real E ^ 2) =
      μ.real E - μ.real E ^ 2 by ring, abs_sub_comm (μ.real E) (μ.real A ^ 2)] at htotal
    rw [hAB, hBAr, ← pow_two] at hfirst
    linarith
  have hz : μ.real E - μ.real E ^ 2 = 0 := by
    by_contra h
    have hp : 0 < |μ.real E - μ.real E ^ 2| := abs_pos.mpr h
    linarith [herror _ (show 0 < |μ.real E - μ.real E ^ 2| / 4 by positivity)]
  have hm : μ.real E = 0 ∨ μ.real E = 1 := by
    have h : μ.real E * (μ.real E - 1) = 0 := by nlinarith only [hz]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rw [Filter.eventuallyConst_set]
  rcases hm with h | h
  · right
    exact ae_iff.mpr (by simpa using (measureReal_eq_zero_iff (μ := μ)).mp h)
  · left
    have hc : μ.real Eᶜ = 0 := by simp [measureReal_compl hE, h]
    exact ae_iff.mpr (show μ Eᶜ = 0 from (measureReal_eq_zero_iff (μ := μ)).mp hc)

private theorem state_memLp {k : ℕ} [NeZero k] (t : ℤ) :
    MemLp (@state k t) 2 (digitSpace k) :=
  memLp_of_bounded (Filter.Eventually.of_forall (state_bounds t))
    (measurable_state t).aestronglyMeasurable 2

private theorem innovation_memLp {k : ℕ} [NeZero k] (t : ℤ) :
    MemLp (@innovation k t) 2 (digitSpace k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  refine memLp_of_bounded (a := 0) (b := 2) (Filter.Eventually.of_forall ?_)
    (measurable_innovation t).aestronglyMeasurable 2
  intro ω
  have hb : ((ω (t + 1)).val : ℝ) < k := by exact_mod_cast (ω (t + 1)).isLt
  unfold innovation
  exact ⟨div_nonneg (by positivity) hk.le, (div_le_iff₀ hk).2 (by linarith)⟩

private theorem state_var_pos {k : ℕ} (hk : 1 < k) [NeZero k] (t : ℤ) :
    0 < variance (@state k t) (digitSpace k) := by
  apply lt_of_le_of_ne (variance_nonneg _ _)
  intro hv
  have ha := ae_eq_integral_of_variance_eq_zero (state_memLp (k := k) t) hv.symm
  let i : ℝ := 3 / 2
  let E : Set (ℤ → Fin k) := {ω | i < state t ω}
  let c := ∫ ω, state t ω ∂(digitSpace k)
  have htail : (digitSpace k).real E = 1 / 2 := by
    change tail (digitSpace k) (state t) i = _
    rw [tail_shift, tail_uniform hk]
    norm_num [i, uniformTail, max_def]
  by_cases hc : i < c
  · have h : E =ᵐ[digitSpace k] (Set.univ : Set (ℤ → Fin k)) := by
      filter_upwards [ha] with ω hω
      change (i < state t ω) = True
      rw [hω]
      exact eq_true hc
    have hh := congrArg ENNReal.toReal (measure_congr h)
    change (digitSpace k).real E = (digitSpace k).real Set.univ at hh
    simp [htail] at hh
  · have h : E =ᵐ[digitSpace k] (∅ : Set (ℤ → Fin k)) := by
      filter_upwards [ha] with ω hω
      change (i < state t ω) = False
      rw [hω]
      exact eq_false hc
    have hh := congrArg ENNReal.toReal (measure_congr h)
    change (digitSpace k).real E = (digitSpace k).real ∅ at hh
    simp [htail] at hh

private theorem stationary_ar {k : ℕ} (hk : 1 < k) [NeZero k] :
    StationaryAR (digitSpace k) ((k : ℝ)⁻¹)
      (fun n => state (n : ℤ)) (fun n => innovation (n : ℤ)) := by
  let f : (ℤ → Fin k) → ℕ → ℝ := fun ω n => state (n : ℤ) ω
  have hf : Measurable f := measurable_pi_iff.mpr fun n => measurable_state n
  have hpres : MeasurePreserving f (digitSpace k) ((digitSpace k).map f) := ⟨hf, rfl⟩
  have hshift : Measurable pathShift := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hsemi : Function.Semiconj f (digitShift 1) pathShift := by
    intro ω
    funext n
    simp [f, pathShift, state_shift]
  let g (b : Fin k) : ℝ := (k - 1 + (b.val : ℝ)) / k
  have hg : Measurable g := measurable_of_finite _
  have hnoise (t : ℤ) : (digitSpace k).map (innovation t) = (digitLaw k).map g := by
    change (digitSpace k).map (g ∘ (fun ω => ω (t + 1))) = _
    rw [← Measure.map_map hg (measurable_pi_apply (t + 1)),
      digitSpace, Measure.infinitePi_map_eval]
  have hZ : iIndepFun (fun n : ℕ => @innovation k (n : ℤ)) (digitSpace k) := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ) + 1) := by
      intro a b hab
      exact_mod_cast add_right_cancel hab
    exact (iIndepFun.precomp hinj (digit_independent (k := k))).comp (fun _ => g) (fun _ => hg)
  refine ⟨fun n => ⟨measurable_state n, measurable_innovation n⟩,
    fun n ω => zero_lt_one.trans_le (state_bounds n ω).1,
    hpres.ergodic_of_ergodic_semiconj shift_ergodic hshift hsemi,
    fun n => state_law hk n, hZ, fun n => (hnoise n).trans (hnoise 0).symm,
    ?_, ?_, ?_⟩
  · intro n
    exact (past_independent (k := k) n (fun m : Fin (n + 1) => (m.val : ℤ))
      (by intro m; have := m.isLt; omega)).comp
        measurable_id hg
  · intro n ω
    simpa using affine_step (n : ℤ) ω
  · intro n
    refine ⟨state_var_pos hk n, ?_⟩
    have hind : IndepFun (@state k n) (innovation n) (digitSpace k) :=
      (current_independent (k := k) n).comp measurable_id hg
    have h := affinePearson (digitSpace k) (state (n : ℤ)) (innovation n) ((k : ℝ)⁻¹)
      (state_memLp n) (innovation_memLp n) hind (state_var_pos hk n)
    have he : (fun (ω : ℤ → Fin k) => (k : ℝ)⁻¹ * state (n : ℤ) ω + innovation n ω) =
        state ((n + 1 : ℕ) : ℤ) := by
      funext ω
      simpa using (affine_step (n : ℤ) ω).symm
    rw [he] at h
    exact h

private theorem ar_witness {k : ℕ} (hk : 1 < k) [NeZero k] (v : ℝ)
    (hv : digitPairVar k (3/2) (3/2) = v) : ARWitness k v := by
  have ht (t : ℤ) (i : ℝ) : tail (digitSpace k) (state t) i = uniformTail i := by
    rw [tail_shift, tail_uniform hk]
  have hj (i j : ℝ) : jointTail (digitSpace k) (state 0) (state 1) i j = digitJoint k i j := by
    simpa [digitJoint, ht] using joint_rec (k := k) 0 i j
  have he (i j : ℝ) : variance (pairCount (state 0) (state 1) i j) (digitSpace k) =
      digitPairVar k i j := by
    rw [pair_variance (digitSpace k) (measurable_state 0) (measurable_state 1), ht, ht, hj]
    rfl
  exact ⟨ℤ → Fin k, inferInstance, digitSpace k, inferInstance, (fun n => state (n : ℤ)),
    (fun n => innovation (n : ℤ)), stationary_ar hk, he, (he _ _).trans hv⟩

private theorem ar : ARCounterexample := by
  refine ⟨by norm_num, by norm_num, ar_witness (by decide) _ ?_, ar_witness (by decide) _ ?_⟩
  all_goals norm_num [digitPairVar, pairVar, digitJoint, uniformTail, Fin.sum_univ_succ, max_def]


open scoped Classical ENNReal

private theorem pair_measure_real {k : ℕ} (π : Fin k → ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ)
    (hw : ∀ a b, 0 ≤ π a * P a b) (A : Set (Fin k × Fin k)) :
    (chainPairMeasure π P).real A =
      ∑ a, ∑ b, if (a, b) ∈ A then π a * P a b else 0 := by
  classical
  unfold chainPairMeasure
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : (a, b) ∈ A
    · simp [Measure.smul_apply, Measure.dirac_apply_of_mem h, h, hw a b]
    · simp [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem h, h]
  · intro q _
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Measure.dirac q) A)

private theorem pair_measure_integral {k : ℕ} (π : Fin k → ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ)
    (hw : ∀ a b, 0 ≤ π a * P a b) (f : Fin k × Fin k → ℝ) :
    (∫ q, f q ∂(chainPairMeasure π P)) =
      ∑ a, ∑ b, π a * P a b * f (a, b) := by
  unfold chainPairMeasure
  rw [integral_finsetSum_measure]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [integral_smul_measure, hw a b]
  · exact fun q _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

private theorem square_memLp_of_finite {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) :
    MemLp f 2 μ := by
  refine MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable
    (∑ q, ‖f q‖) (Filter.Eventually.of_forall fun q => ?_)
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ q)

private theorem markov_pair_formula : MarkovPairFormula := by
  classical
  intro k π x P hP
  rcases hP with ⟨hn, hr, _, hp, hsum, hc⟩
  dsimp only
  let μ := chainPairMeasure π P
  let X (q : Fin k × Fin k) := x q.1
  let Y (q : Fin k × Fin k) := x q.2
  have hw (a b) : 0 ≤ π a * P a b := mul_nonneg (hp a).le (hn a b)
  have hrow (a) : ∑ b, π a * P a b = π a := by rw [← Finset.mul_sum, hr, mul_one]
  have hmass : ∀ A, μ.real A = ∑ a, ∑ b, if (a, b) ∈ A then π a * P a b else 0 :=
    pair_measure_real π P hw
  have hfinite (A : Set (Fin k × Fin k)) : μ A ≠ ∞ := by
    unfold μ chainPairMeasure
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_ne_top.mpr fun q _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Measure.dirac q) A)
  haveI hprob : IsProbabilityMeasure μ := ⟨by
    have h := hmass Set.univ
    simp only [Set.mem_univ, if_true, hrow, hsum] at h
    have h' := congrArg ENNReal.ofReal h
    simpa [measureReal_def, ENNReal.ofReal_toReal (hfinite _)] using h'⟩
  have hfst (g : Fin k → ℝ) : (∫ q, g q.1 ∂μ) = ∑ a, π a * g a := by
    rw [pair_measure_integral π P hw]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Prod.fst]
    rw [← Finset.sum_mul, hrow]
  have hsnd (g : Fin k → ℝ) : (∫ q, g q.2 ∂μ) = ∑ a, π a * g a := by
    rw [pair_measure_integral π P hw, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Prod.snd]
    rw [← Finset.sum_mul, hc]
  have hleft (A : Set ℝ) : μ.real (X ⁻¹' A) = ∑ a, if x a ∈ A then π a else 0 := by
    rw [hmass]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : x a ∈ A <;> simp [X, h, hrow]
  have hright (A : Set ℝ) : μ.real (Y ⁻¹' A) = ∑ a, if x a ∈ A then π a else 0 := by
    rw [hmass, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : x b ∈ A <;> simp [Y, h, hc]
  have hX : Measurable X := measurable_of_finite _
  have hY : Measurable Y := measurable_of_finite _
  have hlaw : μ.map X = μ.map Y := by
    ext A hA
    rw [Measure.map_apply hX hA, Measure.map_apply hY hA]
    have h := (hleft A).trans (hright A).symm
    simpa [measureReal_def, ENNReal.ofReal_toReal (hfinite _)] using congrArg ENNReal.ofReal h
  have hx2 : MemLp X 2 μ := square_memLp_of_finite _
  have hy2 : MemLp Y 2 μ := square_memLp_of_finite _
  have hvar : variance X μ = stateVar π x := by
    rw [← covariance_self hx2.aemeasurable, covariance_eq_sub hx2 hx2]
    change (∫ q, x q.1 * x q.1 ∂μ) - (∫ q, x q.1 ∂μ) * (∫ q, x q.1 ∂μ) = _
    rw [hfst (fun a => x a * x a), hfst x]
    simp [stateVar, pow_two]
  have hcorr : covariance X Y μ / variance X μ = chainCorr π x P := by
    rw [covariance_eq_sub hx2 hy2, hvar]
    change ((∫ q, x q.1 * x q.2 ∂μ) - (∫ q, x q.1 ∂μ) * (∫ q, x q.2 ∂μ)) /
      stateVar π x = _
    rw [pair_measure_integral π P hw, hfst x, hsnd x]
    simp [chainCorr, pow_two]
  refine ⟨hprob, hlaw, hvar, hcorr, fun i j => ?_⟩
  change variance (pairCount X Y i j) μ = _
  rw [pair_variance μ hX hY]
  have h₁ : tail μ X i = chainTail π x i := hleft (Set.Ioi i)
  have h₂ : tail μ Y j = chainTail π x j := hright (Set.Ioi j)
  have h₃ : jointTail μ X Y i j = chainJoint π x P i j := by
    unfold jointTail chainJoint
    rw [hmass]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : i < x a ∧ j < x b <;> simp [X, Y, h]
  rw [h₁, h₂, h₃]
  rfl

end OMA.P_mo_258257_c3

open OMA.P_mo_258257_c3

theorem OMA.solution : type_of% @OMA.S_mo_258257_c3.main :=
  ⟨countFormula, affineFormula, affinePearson, markov_pair_formula, markov, digitFormula, ar⟩
