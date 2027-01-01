import OMAStatements.S_mo_418206_c2

open OMA.S_mo_418206_c2
open Filter Set
open scoped Topology BigOperators ZeroAtInfty

private abbrev X := C₀(ℕ, ℝ)

private noncomputable def trunc (n : ℕ) (f : ℕ → ℝ) : X :=
  ⟨⟨fun i => if i < n then f i else 0, continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    apply tendsto_const_nhds.congr'
    exact (eventually_ge_atTop n).mono fun i hi => (if_neg (not_lt.mpr hi)).symm⟩

@[simp] private theorem eval_trunc (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    trunc n f i = if i < n then f i else 0 := rfl

private theorem coord_bound (x : X) (i : ℕ) : |x i| ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm x.toBCF i

private theorem norm_bound (x : X) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |x i| ≤ r) :
    ‖x‖ ≤ r :=
  (BoundedContinuousFunction.norm_le (f := x.toBCF) hr).mpr h

private theorem vanishes (x : X) : Tendsto (fun i => x i) atTop (𝓝 0) := by
  simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x

private noncomputable def ev (i : ℕ) : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => show ‖x i‖ ≤ 1 * ‖x‖ by simpa using coord_bound x i)

@[simp] private theorem ev_apply (i : ℕ) (x : X) : ev i x = x i := rfl

private def K : Set X :=
  {x | ∃ n : ℕ, (∀ i < n, |x i| = 1) ∧ ∀ i ≥ n, x i = 0}

private theorem kball : K ⊆ Metric.closedBall (0 : X) 1 := by
  rintro x ⟨n, h, hz⟩
  rw [mem_closedBall_zero_iff]
  apply norm_bound x zero_le_one
  intro i
  by_cases hi : i < n
  · exact (h i hi).le
  · simp [hz i (Nat.le_of_not_gt hi)]

private theorem trunc_hull (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    trunc n f ∈ convexHull ℝ K := by
  let F (g : Fin n → ℝ) (i : ℕ) := if hi : i < n then g ⟨i, hi⟩ else 0
  let T : (Fin n → ℝ) →ₗ[ℝ] X :=
    { toFun := fun g => trunc n (F g)
      map_add' := by
        intro g h
        ext i
        change trunc n (F (g + h)) i = trunc n (F g) i + trunc n (F h) i
        by_cases hi : i < n <;> simp [F, hi]
      map_smul' := by
        intro c g
        ext i
        change trunc n (F (c • g)) i = c * trunc n (F g) i
        by_cases hi : i < n <;> simp [F, hi] }
  let S : Set (Fin n → ℝ) := univ.pi fun _ => ({-1, 1} : Set ℝ)
  have hm : (fun i : Fin n => f i) ∈ convexHull ℝ S := by
    apply mem_convexHull_pi
    intro i _
    rw [convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    exact abs_le.mp (hf i)
  apply convexHull_mono (s := T '' S)
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨n, fun i hi => ?_, fun i hi => by simp [T, Nat.not_lt.mpr hi]⟩
    change |trunc n (F g) i| = 1
    rw [eval_trunc, if_pos hi]
    have hgi := hg ⟨i, hi⟩ (mem_univ _)
    rcases (show g ⟨i, hi⟩ = -1 ∨ g ⟨i, hi⟩ = 1 by simpa using hgi) with h | h <;>
      norm_num [F, hi, h]
  · rw [← T.image_convexHull]
    refine ⟨_, hm, ?_⟩
    ext i
    change trunc n (F (fun j : Fin n => f j)) i = trunc n f i
    by_cases hi : i < n <;> simp [F, hi]

private theorem hull_ball : closure (convexHull ℝ K) = Metric.closedBall (0 : X) 1 := by
  refine Subset.antisymm (closure_minimal (convexHull_min kball (convex_closedBall _ _))
    Metric.isClosed_closedBall) ?_
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (vanishes x) _ (half_pos hε))
  refine ⟨trunc n x, trunc_hull n x (fun i => (coord_bound x i).trans hx), ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (norm_bound _ (half_pos hε).le ?_) (half_lt_self hε)
  intro i
  change |x i - trunc n x i| ≤ ε / 2
  by_cases hi : i < n
  · simp [hi, (half_pos hε).le]
  · simpa [hi, Real.dist_eq] using (hn i (Nat.le_of_not_gt hi)).le

private theorem testK (t s : ℝ) (ht : 0 < t) : NetCondition K t s := by
  intro I _ _ _ u x hu hw hd
  have hc (j : ℕ) : Tendsto (fun i => u i j) atTop (𝓝 (x j)) := hw (ev j)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (vanishes x) (1 / 2) (by norm_num)).exists
  have htail : ∀ᶠ i in atTop, ∀ j ≥ n, u i j = 0 := by
    filter_upwards [Metric.tendsto_nhds.mp (hc n) (1 / 2) (by norm_num)] with i hi
    obtain ⟨k, hk, hz⟩ := hu i
    have hb : k ≤ n := by
      by_contra! h
      have hh := hk n h
      have ha := abs_add_le (u i n - x n) (x n)
      simp only [Real.dist_eq, sub_zero] at hi hn
      rw [sub_add_cancel, hh] at ha
      linarith
    exact fun j hj => hz j (hb.trans hj)
  have hx (j : ℕ) (hj : n ≤ j) : x j = 0 :=
    tendsto_nhds_unique (hc j) (tendsto_const_nhds.congr' (htail.mono fun i hi => (hi j hj).symm))
  have hnear : ∀ᶠ i in atTop, ∀ j ∈ Finset.range n, dist (u i j) (x j) < t / 2 :=
    (eventually_all_finset _).2 fun j _ => Metric.tendsto_nhds.mp (hc j) _ (half_pos ht)
  obtain ⟨i, hi, hi'⟩ := (hnear.and htail).exists
  have hb := norm_bound (u i - x) (half_pos ht).le (fun j => by
    change |u i j - x j| ≤ t / 2
    by_cases hj : j < n
    · exact (hi j (Finset.mem_range.mpr hj)).le
    · have hj' := Nat.le_of_not_gt hj
      simp [hi' j hj', hx j hj', (half_pos ht).le])
  linarith [hd i]

private noncomputable def basisVec (j : ℕ) : X :=
  trunc (j + 1) fun i => if i = j then 1 else 0

@[simp] private theorem unit_eval (i j : ℕ) : basisVec j i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst i
    simp [basisVec]
  · simp [basisVec, h]

private theorem weak_unit (φ : X →L[ℝ] ℝ) :
    Tendsto (fun j => φ (basisVec j)) atTop (𝓝 0) := by
  have hs : Summable (fun j => |φ (basisVec j)|) := by
    apply summable_of_sum_range_le (fun _ => abs_nonneg _) (c := ‖φ‖)
    intro n
    let c (j : ℕ) : ℝ := if 0 ≤ φ (basisVec j) then 1 else -1
    let y : X := ∑ j ∈ Finset.range n, c j • basisVec j
    have hy (i : ℕ) : y i = if i < n then c i else 0 := by
      change ev i y = _
      simp only [y, map_sum, map_smul]
      simp [unit_eval, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, Finset.mem_range]
    have hy' : ‖y‖ ≤ 1 := norm_bound y zero_le_one fun i => by
      rw [hy]
      by_cases hi : i < n <;> simp [hi, c, apply_ite]
    have he : φ y = ∑ j ∈ Finset.range n, |φ (basisVec j)| := by
      simp only [y, map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : 0 ≤ φ (basisVec j)
      · simp [c, hj, abs_of_nonneg hj]
      · simp [c, hj, abs_of_neg (lt_of_not_ge hj)]
    rw [← he]
    exact (le_abs_self _).trans ((φ.le_opNorm y).trans (by
      simpa using mul_le_mul_of_nonneg_left hy' (norm_nonneg φ)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := Metric.tendsto_nhds.mp (Nat.cofinite_eq_atTop ▸ hs.tendsto_cofinite_zero) ε hε
  simpa [Real.dist_eq] using h

private theorem testBall :
    ¬ NetCondition (Metric.closedBall (0 : X) 1) (1 / 2) (1 / 2) := by
  intro h
  have hx := h ℕ (fun j => basisVec 0 + basisVec (j + 1)) (basisVec 0) (fun j => by
    rw [mem_closedBall_zero_iff]
    apply norm_bound _ zero_le_one
    intro i
    change |basisVec 0 i + basisVec (j + 1) i| ≤ 1
    by_cases hi : i = 0
    · simp [hi]
    · simp only [unit_eval, hi, if_false, zero_add]
      split <;> norm_num) (fun φ => by
    simp only [map_add]
    simpa using tendsto_const_nhds.add ((weak_unit φ).comp (tendsto_add_atTop_nat 1)))
    (fun j => by
      rw [add_sub_cancel_left]
      have hb := coord_bound (basisVec (j + 1)) (j + 1)
      simp at hb
      linarith)
  have hb := coord_bound (basisVec 0) 0
  simp at hb
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206_c2.main) := by
  rintro ⟨b, a, hb, _, _, h⟩
  apply testBall
  exact h X K kball hull_ball (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (testK _ _ (by positivity))
