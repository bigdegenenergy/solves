import OMAStatements.S_mo_335989_c3

open OMA.S_mo_335989_c3

namespace OMA.P_mo_335989_c3

open Set Topology
open scoped BigOperators

private def face {K : ℕ} (s : Finset (Fin K)) : Submodule ℝ (Fin K → ℝ) where
  carrier := {x | ∀ j ∉ s, x j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j hj
    change x j + y j = 0
    rw [show x j = 0 from hx j hj, show y j = 0 from hy j hj, add_zero]
  smul_mem' := by
    intro t x hx j hj
    change t * x j = 0
    rw [show x j = 0 from hx j hj, mul_zero]

private noncomputable def fit {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ) :
    (Fin K → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin L) :=
  (WithLp.linearEquiv 2 ℝ (Fin L → ℝ)).symm.toLinearMap.comp (Matrix.mulVecLin B)

private theorem fit_apply {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (x : Fin K → ℝ) (i : Fin L) : fit B x i = ∑ j, B i j * x j := rfl

private def orthant {K : ℕ} (s : Finset (Fin K)) : Set (face s) :=
  {x | ∀ j, 0 ≤ x.val j}

private def imageFace {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ) (s : Finset (Fin K)) :
    Set (EuclideanSpace ℝ (Fin L)) :=
  (fit B).comp (face s).subtype '' orthant s

private theorem imageFace_mono {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    {s t : Finset (Fin K)} (hst : s ⊆ t) : imageFace B s ⊆ imageFace B t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x.val, fun j hj => x.property j (fun h => hj (hst h))⟩, hx, rfl⟩

private theorem exists_kernel_pos {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (s : Finset (Fin K)) (h : ¬ Function.Injective ((fit B).comp (face s).subtype)) :
    ∃ u : face s, fit B u.val = 0 ∧ ∃ j, 0 < u.val j := by
  classical
  unfold Function.Injective at h
  push Not at h
  obtain ⟨a, b, he, hn⟩ := h
  change fit B a.val = fit B b.val at he
  have hj : ∃ j, a.val j ≠ b.val j := by
    by_contra! hc
    exact hn (Subtype.ext (funext hc))
  obtain ⟨j, hj⟩ := hj
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · refine ⟨b - a, ?_, j, sub_pos.mpr hlt⟩
    change fit B (b.val - a.val) = 0
    rw [map_sub, he, sub_self]
  · refine ⟨a - b, ?_, j, sub_pos.mpr hgt⟩
    change fit B (a.val - b.val) = 0
    rw [map_sub, he, sub_self]

/- An injective map has closed image on the face. In the other case, subtract a kernel
   vector until a coefficient vanishes, and use the images of the smaller faces. -/
private theorem isClosed_imageFace {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (s : Finset (Fin K)) : IsClosed (imageFace B s) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hinj : Function.Injective ((fit B).comp (face s).subtype)
    · apply (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).isClosedMap
      have he : orthant s = ⋂ j : Fin K, {x : face s | 0 ≤ x.val j} := by
        ext x
        simp [orthant]
      rw [he]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        ((continuous_apply j).comp continuous_subtype_val)
    · obtain ⟨u, hu, k, hk⟩ := exists_kernel_pos B s hinj
      have he : imageFace B s = ⋃ j : s, imageFace B (s.erase j.val) := by
        refine Set.Subset.antisymm ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩
          let candidates := s.filter (fun j => 0 < u.val j)
          have hc : candidates.Nonempty := ⟨k, Finset.mem_filter.mpr
            ⟨by by_contra hn; rw [u.property k hn] at hk; exact (lt_irrefl _ hk), hk⟩⟩
          obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image candidates
            (fun j => x.val j / u.val j) hc
          obtain ⟨hjs, hju⟩ := Finset.mem_filter.mp hj
          let t := x.val j / u.val j
          have ht : 0 ≤ t := div_nonneg (hx j) hju.le
          let w : Fin K → ℝ := x.val - t • u.val
          have hw : ∀ i ∉ s.erase j, w i = 0 := by
            intro i hi
            by_cases hij : i = j
            · subst i
              change x.val j - t * u.val j = 0
              rw [div_mul_cancel₀ _ hju.ne', sub_self]
            · have his : i ∉ s := fun h => hi (Finset.mem_erase.mpr ⟨hij, h⟩)
              change x.val i - t * u.val i = 0
              rw [x.property i his, u.property i his, mul_zero, sub_zero]
          have hwn : ∀ i, 0 ≤ w i := by
            intro i
            change 0 ≤ x.val i - t * u.val i
            apply sub_nonneg.mpr
            by_cases hi : 0 < u.val i
            · have his : i ∈ s := by
                by_contra hn
                rw [u.property i hn] at hi
                exact lt_irrefl _ hi
              exact (le_div_iff₀ hi).mp (hmin i (Finset.mem_filter.mpr ⟨his, hi⟩))
            · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hi)).trans (hx i)
          refine Set.mem_iUnion.mpr ⟨⟨j, hjs⟩, ⟨⟨w, hw⟩, hwn, ?_⟩⟩
          change fit B (x.val - t • u.val) = fit B x.val
          rw [map_sub, map_smul, hu, smul_zero, sub_zero]
        · exact Set.iUnion_subset fun j => imageFace_mono B (Finset.erase_subset j.val s)
      rw [he]
      exact isClosed_iUnion_of_finite fun j => ih _ (Finset.erase_ssubset j.property)

private theorem squaredError_dist {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (x : Fin K → ℝ) :
    squaredError B c x = dist (fit B x) (WithLp.toLp 2 c) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [squaredError, OMA.S_mo_335989_c3.residual, fit_apply, Real.dist_eq, sq_abs]

private theorem exists_closed_min {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) : ∃ x : Fin K → ℝ, (∀ j, 0 ≤ x j) ∧
      ∀ y : Fin K → ℝ, (∀ j, 0 ≤ y j) → squaredError B c x ≤ squaredError B c y := by
  let s : Finset (Fin K) := Finset.univ
  have hne : (imageFace B s).Nonempty := ⟨_, 0, fun _ => le_rfl, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ :=
    (isClosed_imageFace B s).exists_infDist_eq_dist hne (WithLp.toLp 2 c)
  refine ⟨x.val, hx, fun y hy => ?_⟩
  have hm : fit B y ∈ imageFace B s :=
    ⟨⟨y, fun j hj => (hj (Finset.mem_univ j)).elim⟩, hy, rfl⟩
  have h := Metric.infDist_le_dist_of_mem (x := WithLp.toLp 2 c) hm
  rw [hd] at h
  change dist (WithLp.toLp 2 c) (fit B x.val) ≤ dist (WithLp.toLp 2 c) (fit B y) at h
  rw [squaredError_dist, squaredError_dist, dist_comm (fit B x.val), dist_comm (fit B y)]
  exact pow_le_pow_left₀ dist_nonneg h 2


private theorem residual_step {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (x d : Fin K → ℝ) (t : ℝ) (i : Fin L) :
    OMA.S_mo_335989_c3.residual B c (x + t • d) i = OMA.S_mo_335989_c3.residual B c x i + t * OMA.S_mo_335989_c3.residual B 0 d i := by
  simp only [OMA.S_mo_335989_c3.residual, Pi.zero_apply, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem residual_pair {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (x d : Fin K → ℝ) :
    (∑ i, OMA.S_mo_335989_c3.residual B c x i * OMA.S_mo_335989_c3.residual B 0 d i) = ∑ j, d j * normal B c x j := by
  unfold normal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [OMA.S_mo_335989_c3.residual, Pi.zero_apply, sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem squaredError_step {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (x d : Fin K → ℝ) (t : ℝ) :
    squaredError B c (x + t • d) =
      squaredError B c x + 2 * t * (∑ j, d j * normal B c x j) +
        t ^ 2 * squaredError B 0 d := by
  rw [← residual_pair]
  unfold squaredError
  simp only [residual_step, Finset.mul_sum, ← Finset.sum_add_distrib, mul_assoc]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/- If the linear term is negative, a sufficiently small feasible step decreases the error. -/
private theorem nonneg_direction {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (x d : Fin K → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t ≤ δ → squaredError B c x ≤ squaredError B c (x + t • d)) :
    0 ≤ ∑ j, d j * normal B c x j := by
  let a := ∑ j, d j * normal B c x j
  let q := squaredError B 0 d
  change 0 ≤ a
  by_contra! ha
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  let t := min δ (-a / (q + 1))
  have ht : 0 < t := lt_min hδ (div_pos (neg_pos.mpr ha) (by linarith))
  have hs : t * (q + 1) ≤ -a :=
    (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hn : 2 * a + t * q < 0 := by nlinarith
  have hm := h t ht (min_le_left _ _)
  rw [squaredError_step] at hm
  change squaredError B c x ≤ squaredError B c x + 2 * t * a + t ^ 2 * q at hm
  nlinarith [mul_neg_of_pos_of_neg ht hn]

private theorem sum_direction_single {K : ℕ} (j : Fin K) (r : ℝ) (g : Fin K → ℝ) :
    (∑ i, (Pi.single j r : Fin K → ℝ) i * g i) = r * g j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem closed_min_iff {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (x : Fin K → ℝ) (hx : ∀ j, 0 ≤ x j) :
    (∀ y : Fin K → ℝ, (∀ j, 0 ≤ y j) → squaredError B c x ≤ squaredError B c y) ↔
      ∀ j, 0 ≤ normal B c x j ∧ x j * normal B c x j = 0 := by
  constructor
  · intro h j
    have hg := nonneg_direction B c x (Pi.single j 1) 1 zero_lt_one (by
      intro t ht _
      apply h
      intro i
      change 0 ≤ x i + t * (Pi.single j 1 : Fin K → ℝ) i
      by_cases hi : i = j
      · subst i
        simp
        linarith [hx j]
      · simp [Pi.single_eq_of_ne hi, hx i])
    rw [sum_direction_single, one_mul] at hg
    refine ⟨hg, ?_⟩
    by_cases hj : x j = 0
    · rw [hj, zero_mul]
    · have hp : 0 < x j := lt_of_le_of_ne (hx j) (Ne.symm hj)
      have hn := nonneg_direction B c x (Pi.single j (-1)) (x j) hp (by
        intro t _ ht
        apply h
        intro i
        change 0 ≤ x i + t * (Pi.single j (-1) : Fin K → ℝ) i
        by_cases hi : i = j
        · subst i
          simpa using sub_nonneg.mpr ht
        · simp [Pi.single_eq_of_ne hi, hx i])
      rw [sum_direction_single, neg_one_mul, neg_nonneg] at hn
      rw [le_antisymm hn hg, mul_zero]
  · intro h y hy
    have he : x + (1 : ℝ) • (y - x) = y := by simp
    have hs := squaredError_step B c x (y - x) 1
    rw [he] at hs
    have hd : 0 ≤ ∑ j, (y - x) j * normal B c x j := by
      apply Finset.sum_nonneg
      intro j _
      rw [Pi.sub_apply, sub_mul, (h j).2, sub_zero]
      exact mul_nonneg (hy j) (h j).1
    have hq : 0 ≤ squaredError B 0 (y - x) := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith

/- Adding a positive constant to every coordinate approximates any point of the closed orthant. -/
private theorem nonneg_lower_bound {K : ℕ} {g : (Fin K → ℝ) → ℝ} (hg : Continuous g)
    {a : ℝ} (ha : ∀ y : Fin K → ℝ, (∀ j, 0 < y j) → a ≤ g y)
    (x : Fin K → ℝ) (hx : ∀ j, 0 ≤ x j) : a ≤ g x := by
  have hc : Continuous (fun t : ℝ => g (fun j => x j + t)) :=
    hg.comp (continuous_pi fun j => continuous_const.add continuous_id)
  have ht : Filter.Tendsto (fun t : ℝ => g (fun j => x j + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ha _ (fun j => add_pos_of_nonneg_of_pos (hx j) ht)

private theorem exists_large_error {L K : ℕ} (B : Matrix (Fin L) (Fin K) ℝ)
    (c : Fin L → ℝ) (hB : B ≠ 0) (R : ℝ) :
    ∃ x : Fin K → ℝ, (∀ j, 0 < x j) ∧ R < squaredError B c x := by
  classical
  have hex : ∃ i j, B i j ≠ 0 := by
    by_contra! h
    exact hB (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hex
  let u := OMA.S_mo_335989_c3.residual B c (fun _ => 1) i
  let t := (|u| + |R| + 2) / |B i j|
  have hp : 0 < |B i j| := abs_pos.mpr hij
  have ht : 0 < t := div_pos (by positivity) hp
  let x := (fun _ : Fin K => (1 : ℝ)) + t • Pi.single j 1
  refine ⟨x, ?_, ?_⟩
  · intro k
    change 0 < 1 + t * (Pi.single j 1 : Fin K → ℝ) k
    by_cases hk : k = j
    · subst k
      simp
      linarith
    · simp [Pi.single_eq_of_ne hk]
  have hr : OMA.S_mo_335989_c3.residual B c x i = u + t * B i j := by
    change OMA.S_mo_335989_c3.residual B c ((fun _ : Fin K => (1 : ℝ)) + t • Pi.single j 1) i = _
    rw [residual_step]
    congr 2
    simp only [OMA.S_mo_335989_c3.residual, Pi.zero_apply, sub_zero, mul_comm (B i _)]
    rw [sum_direction_single, one_mul]
  have htri := abs_add_le (u + t * B i j) (-u)
  rw [show u + t * B i j + -u = t * B i j by ring, abs_neg, abs_mul, abs_of_pos ht,
    div_mul_cancel₀ _ hp.ne'] at htri
  have hb : |R| + 2 ≤ |OMA.S_mo_335989_c3.residual B c x i| := by rw [hr]; linarith
  have hv : 1 ≤ |OMA.S_mo_335989_c3.residual B c x i| := by linarith [abs_nonneg R]
  have hsq : R < OMA.S_mo_335989_c3.residual B c x i ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hv) (abs_nonneg (OMA.S_mo_335989_c3.residual B c x i))
    rw [sub_mul, one_mul, ← pow_two, sq_abs] at hm
    linarith [le_abs_self R]
  exact hsq.trans_le (Finset.single_le_sum (fun k _ => sq_nonneg (OMA.S_mo_335989_c3.residual B c x k))
    (Finset.mem_univ i))

end OMA.P_mo_335989_c3

open OMA.P_mo_335989_c3

theorem OMA.solution : type_of% @OMA.S_mo_335989_c3.main := by
  classical
  intro L K _ blocks hb _ B c α
  dsimp only
  let g := fun x : Fin K → ℝ => (L : ℝ) + α * squaredError B c x
  have hf (x : Fin K → ℝ) (hx : ∀ j, 0 < x j) : cost blocks B c α x = g x := by
    have hn (i : Fin L) : ∑ j ∈ blocks i, x j ≠ 0 :=
      (Finset.sum_pos (fun j _ => hx j) (hb i)).ne'
    simp [cost, hn, g]
  have hc : Continuous g := by unfold g squaredError OMA.S_mo_335989_c3.residual; fun_prop
  split_ifs with ha hzero
  · refine ⟨?_, ?_, closed_min_iff B c, ?_⟩
    · obtain ⟨x, hx, hm⟩ := exists_closed_min B c
      have hk := (closed_min_iff B c x hx).mp hm
      let s := Finset.univ.filter (fun j => 0 < x j)
      refine ⟨s, Finset.mem_powerset.mpr (Finset.subset_univ s), x, ?_, ?_⟩
      · intro j hj
        have hp : 0 < x j := (Finset.mem_filter.mp hj).2
        exact ⟨hp, (mul_eq_zero.mp (hk j).2).resolve_left hp.ne'⟩
      · intro j hj
        have hn : ¬ 0 < x j := fun hp =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
        exact ⟨le_antisymm (le_of_not_gt hn) (hx j), (hk j).1⟩
    · intro s _ x hs
      have hx (j : Fin K) : 0 ≤ x j := by
        by_cases hj : j ∈ s
        · exact (hs.1 j hj).1.le
        · rw [(hs.2 j hj).1]
      have hk (j : Fin K) : 0 ≤ normal B c x j ∧ x j * normal B c x j = 0 := by
        by_cases hj : j ∈ s
        · simp [(hs.1 j hj).2]
        · simpa [(hs.2 j hj).1] using (hs.2 j hj).2
      have hm := (closed_min_iff B c x hx).mpr hk
      have hv : IsGLB (cost blocks B c α '' {y | ∀ j, 0 < y j}) (g x) := by
        constructor
        · rintro _ ⟨y, hy, rfl⟩
          rw [hf y hy]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (hm y (fun j => (hy j).le)) ha.le) _
        · intro a h
          apply nonneg_lower_bound hc _ x hx
          intro y hy
          rw [← hf y hy]
          exact h ⟨y, hy, rfl⟩
      refine ⟨hv, ?_⟩
      intro ε hε
      by_contra! hn
      have hl : g x + ε ≤ g x := hv.2 (by
        rintro _ ⟨y, hy, rfl⟩
        exact hn y hy)
      linarith
    · intro y hy
      have hyn : ∀ j, 0 ≤ y j := fun j => (hy j).le
      constructor
      · intro hm'
        have hg (z : Fin K → ℝ) (hz : ∀ j, 0 < z j) : g y ≤ g z := by
          rw [← hf y hy, ← hf z hz]
          exact hm' z hz
        have hq : ∀ z : Fin K → ℝ, (∀ j, 0 ≤ z j) →
            squaredError B c y ≤ squaredError B c z := by
          intro z hz
          have h := nonneg_lower_bound hc hg z hz
          exact le_of_mul_le_mul_left (le_of_add_le_add_left h) ha
        intro j
        exact (mul_eq_zero.mp ((closed_min_iff B c y hyn).mp hq j).2).resolve_left (hy j).ne'
      · intro hn z hz
        have hm' := (closed_min_iff B c y hyn).mpr (fun j => by simp [hn j]) z
          (fun j => (hz j).le)
        rw [hf y hy, hf z hz]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hm' ha.le) _
  · intro x hx
    rw [hf x hx]
    rcases hzero with rfl | rfl
    · simp [g]
    · simp [g, squaredError, OMA.S_mo_335989_c3.residual]
  · push Not at hzero
    have hα : α < 0 := lt_of_le_of_ne (le_of_not_gt ha) hzero.1
    intro r
    obtain ⟨x, hx, hq⟩ := exists_large_error B c hzero.2 ((r - L) / α)
    refine ⟨x, hx, ?_⟩
    rw [hf x hx]
    dsimp [g]
    linarith [(div_lt_iff_of_neg hα).mp hq]
