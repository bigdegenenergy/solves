import OMAStatements.S_mo_412548_c3

/-!
Proof of `OMA.S_mo_412548_c3.main`.

For any ultrametric normed abelian group `E` containing a bounded sequence `x` and an unbounded
sequence `y` whose open `r`-balls are pairwise disjoint, swapping each open `r`-ball around `x n`
with the open `r`-ball around `y n` defines a locally isometric involutive self-homeomorphism of
`E` carrying the closed bounded set `Set.range x` onto the unbounded set `Set.range y`.
The ultrametric power-spacing estimate and the use of `Metric.isClosedEmbedding_of_pairwise_le_dist`
build on `mo-412548-c2`.
-/

namespace OMA.P_mo_412548_c3

open OMA.S_mo_412548_c3

section SwapHomeo

variable {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E]

private noncomputable def swapMap (x y : ℕ → E) (r : ℝ) (z : E) : E :=
  open Classical in
  if hx : ∃ n, z ∈ Metric.ball (x n) r then
    z - x hx.choose + y hx.choose
  else if hy : ∃ n, z ∈ Metric.ball (y n) r then
    z - y hy.choose + x hy.choose
  else
    z

private lemma not_hasTopologicalClosedBounded_of_seqs
    {r : ℝ} (hr : 0 < r) (x y : ℕ → E)
    (hx : ∀ i j, i ≠ j → r ≤ dist (x i) (x j))
    (hy : ∀ i j, i ≠ j → r ≤ dist (y i) (y j))
    (hxy : ∀ i j, r ≤ dist (x i) (y j))
    (hbx : Bornology.IsBounded (Set.range x))
    (hby : ¬ Bornology.IsBounded (Set.range y)) :
    ¬ HasTopologicalClosedBounded E := by
  have hx_uniq : ∀ {z : E} {i j : ℕ},
      z ∈ Metric.ball (x i) r → z ∈ Metric.ball (x j) r → i = j := by
    intro z i j hi hj
    by_contra hij
    have h1 := hx i j hij
    have h2 := IsUltrametricDist.dist_triangle_max (x i) z (x j)
    rw [Metric.mem_ball, dist_comm] at hi
    rw [Metric.mem_ball] at hj
    exact h1.not_gt (h2.trans_lt (max_lt hi hj))
  have hy_uniq : ∀ {z : E} {i j : ℕ},
      z ∈ Metric.ball (y i) r → z ∈ Metric.ball (y j) r → i = j := by
    intro z i j hi hj
    by_contra hij
    have h1 := hy i j hij
    have h2 := IsUltrametricDist.dist_triangle_max (y i) z (y j)
    rw [Metric.mem_ball, dist_comm] at hi
    rw [Metric.mem_ball] at hj
    exact h1.not_gt (h2.trans_lt (max_lt hi hj))
  have hxy_disj : ∀ {z : E} {i j : ℕ},
      z ∈ Metric.ball (x i) r → z ∉ Metric.ball (y j) r := by
    intro z i j hi hj
    have h1 := hxy i j
    have h2 := IsUltrametricDist.dist_triangle_max (x i) z (y j)
    rw [Metric.mem_ball, dist_comm] at hi
    rw [Metric.mem_ball] at hj
    exact h1.not_gt (h2.trans_lt (max_lt hi hj))
  have hmap_x : ∀ {z : E} {n : ℕ}, z ∈ Metric.ball (x n) r →
      swapMap x y r z = z - x n + y n := by
    intro z n hz
    unfold swapMap
    have hex : ∃ k, z ∈ Metric.ball (x k) r := ⟨n, hz⟩
    rw [dif_pos hex]
    have hch : hex.choose = n := hx_uniq hex.choose_spec hz
    rw [hch]
  have hmap_y : ∀ {z : E} {n : ℕ}, z ∈ Metric.ball (y n) r →
      swapMap x y r z = z - y n + x n := by
    intro z n hz
    unfold swapMap
    have hnx : ¬ ∃ k, z ∈ Metric.ball (x k) r := by
      rintro ⟨k, hk⟩
      exact hxy_disj hk hz
    have hey : ∃ k, z ∈ Metric.ball (y k) r := ⟨n, hz⟩
    rw [dif_neg hnx, dif_pos hey]
    have hch : hey.choose = n := hy_uniq hey.choose_spec hz
    rw [hch]
  have hmap_else : ∀ {z : E},
      (∀ n, z ∉ Metric.ball (x n) r) → (∀ n, z ∉ Metric.ball (y n) r) →
      swapMap x y r z = z := by
    intro z hnx hny
    unfold swapMap
    rw [dif_neg (by push Not; exact hnx), dif_neg (by push Not; exact hny)]
  have hmem_y : ∀ {z : E} {n : ℕ}, z ∈ Metric.ball (x n) r →
      z - x n + y n ∈ Metric.ball (y n) r := by
    intro z n hz
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    simpa [sub_add_cancel_right] using hz
  have hmem_x : ∀ {z : E} {n : ℕ}, z ∈ Metric.ball (y n) r →
      z - y n + x n ∈ Metric.ball (x n) r := by
    intro z n hz
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    simpa [sub_add_cancel_right] using hz
  have hinv : Function.LeftInverse (swapMap x y r) (swapMap x y r) := by
    intro z
    by_cases h1 : ∃ n, z ∈ Metric.ball (x n) r
    · rcases h1 with ⟨n, hn⟩
      rw [hmap_x hn, hmap_y (hmem_y hn)]
      abel
    · by_cases h2 : ∃ n, z ∈ Metric.ball (y n) r
      · rcases h2 with ⟨n, hn⟩
        rw [hmap_y hn, hmap_x (hmem_x hn)]
        abel
      · push Not at h1 h2
        rw [hmap_else h1 h2, hmap_else h1 h2]
  have hcont : Continuous (swapMap x y r) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h1 : ∃ n, z ∈ Metric.ball (x n) r
    · rcases h1 with ⟨n, hn⟩
      have hcont_aff : ContinuousAt (fun w : E => w - x n + y n) z :=
        ((continuous_id.sub continuous_const).add continuous_const).continuousAt
      refine hcont_aff.congr ?_
      filter_upwards [Metric.ball_mem_nhds z hr] with w hw
      have hbeq := IsUltrametricDist.ball_eq_of_mem hn
      exact (hmap_x (hbeq.symm ▸ hw)).symm
    · by_cases h2 : ∃ n, z ∈ Metric.ball (y n) r
      · rcases h2 with ⟨n, hn⟩
        have hcont_aff : ContinuousAt (fun w : E => w - y n + x n) z :=
          ((continuous_id.sub continuous_const).add continuous_const).continuousAt
        refine hcont_aff.congr ?_
        filter_upwards [Metric.ball_mem_nhds z hr] with w hw
        have hbeq := IsUltrametricDist.ball_eq_of_mem hn
        exact (hmap_y (hbeq.symm ▸ hw)).symm
      · push Not at h1 h2
        refine continuousAt_id.congr ?_
        filter_upwards [Metric.ball_mem_nhds z hr] with w hw
        have hwx : ∀ n, w ∉ Metric.ball (x n) r := by
          intro n hwn
          have hbeq := IsUltrametricDist.ball_eq_of_mem hwn
          have hzw : z ∈ Metric.ball w r := by
            rw [Metric.mem_ball, dist_comm]
            exact Metric.mem_ball.mp hw
          exact h1 n (hbeq ▸ hzw)
        have hwy : ∀ n, w ∉ Metric.ball (y n) r := by
          intro n hwn
          have hbeq := IsUltrametricDist.ball_eq_of_mem hwn
          have hzw : z ∈ Metric.ball w r := by
            rw [Metric.mem_ball, dist_comm]
            exact Metric.mem_ball.mp hw
          exact h2 n (hbeq ▸ hzw)
        exact (hmap_else hwx hwy).symm
  let φ : E ≃ₜ E :=
    { toFun := swapMap x y r
      invFun := swapMap x y r
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := hcont
      continuous_invFun := hcont }
  have himg : φ '' Set.range x = Set.range y := by
    ext w
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      symm
      change swapMap x y r (x n) = y n
      rw [hmap_x (Metric.mem_ball_self hr)]
      abel
    · rintro ⟨n, rfl⟩
      refine ⟨x n, ⟨n, rfl⟩, ?_⟩
      change swapMap x y r (x n) = y n
      rw [hmap_x (Metric.mem_ball_self hr)]
      abel
  have hcl : IsClosed (Set.range x) :=
    (Metric.isClosedEmbedding_of_pairwise_le_dist hr hx).isClosed_range
  rintro ⟨P, hPinv, hPcb⟩
  have hPx : P (Set.range x) := (hPcb _).mpr ⟨hcl, hbx⟩
  have hPy : P (φ '' Set.range x) := (hPinv φ _).mpr hPx
  rw [himg] at hPy
  exact hby ((hPcb _).mp hPy).2

end SwapHomeo

section GeneralField

private lemma exists_seqs_of_not_totallyBounded
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (hntb : ¬ TotallyBounded (Metric.closedBall (0 : K) 1)) :
    ∃ (r : ℝ) (x y : ℕ → K), 0 < r ∧
      (∀ i j, i ≠ j → r ≤ dist (x i) (x j)) ∧
      (∀ i j, i ≠ j → r ≤ dist (y i) (y j)) ∧
      (∀ i j, r ≤ dist (x i) (y j)) ∧
      Bornology.IsBounded (Set.range x) ∧
      ¬ Bornology.IsBounded (Set.range y) := by
  classical
  rw [Metric.totallyBounded_iff] at hntb
  push Not at hntb
  obtain ⟨ε, hε, hcov⟩ := hntb
  have hstep : ∀ s : Finset K, ∃ z ∈ Metric.closedBall (0 : K) 1,
      ∀ w ∈ s, ε ≤ dist z w := by
    intro s
    have hns := hcov (s : Set K) s.finite_toSet
    rw [Set.not_subset] at hns
    obtain ⟨z, hz1, hz2⟩ := hns
    refine ⟨z, hz1, fun w hw => ?_⟩
    by_contra hlt
    push Not at hlt
    exact hz2 (Set.mem_biUnion hw (Metric.mem_ball.mpr hlt))
  let pick : Finset K → K := fun s => (hstep s).choose
  let S : ℕ → Finset K := Nat.rec ∅ (fun _ s => insert (pick s) s)
  let x : ℕ → K := fun n => pick (S n)
  have hx_ball : ∀ n, x n ∈ Metric.closedBall (0 : K) 1 := fun n => (hstep (S n)).choose_spec.1
  have hmem_S : ∀ {i n : ℕ}, i < n → x i ∈ S n := by
    intro i n
    induction n with
    | zero => intro h; exact (Nat.not_lt_zero i h).elim
    | succ n ih =>
      intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · exact Finset.mem_insert_of_mem (ih hlt)
      · exact Finset.mem_insert_self (pick (S i)) (S i)
  have hx_dist : ∀ i j, i ≠ j → ε ≤ dist (x i) (x j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [dist_comm]
      exact (hstep (S j)).choose_spec.2 (x i) (hmem_S hlt)
    · exact (hstep (S i)).choose_spec.2 (x j) (hmem_S hgt)
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max 1 ε) ha
  let b : K := a ^ m
  have hb_norm : max 1 ε < ‖b‖ := by simpa [b, norm_pow] using hm
  have hb1 : 1 < ‖b‖ := lt_of_le_of_lt (le_max_left 1 ε) hb_norm
  have hbε : ε < ‖b‖ := lt_of_le_of_lt (le_max_right 1 ε) hb_norm
  let y : ℕ → K := fun n => b ^ (n + 1)
  have hy_norm : ∀ n, ‖b‖ ≤ ‖y n‖ := by
    intro n
    simp only [y, norm_pow]
    calc ‖b‖ = ‖b‖ ^ 1 := (pow_one _).symm
      _ ≤ ‖b‖ ^ (n + 1) := pow_le_pow_right₀ hb1.le (Nat.succ_pos n)
  let r : ℝ := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hrε : r ≤ ε := min_le_left ε 1
  have hr1 : r ≤ 1 := min_le_right ε 1
  have hy_dist : ∀ i j, i ≠ j → r ≤ dist (y i) (y j) := by
    intro i j hij
    have aux : ∀ u v, u < v → r ≤ dist (y v) (y u) := by
      intro u v huv
      have t := IsUltrametricDist.dist_triangle_max (y v) (y u) 0
      rw [dist_zero_right, dist_zero_right] at t
      have hlt : ‖y u‖ < ‖y v‖ := by
        simp only [y, norm_pow]
        exact pow_right_strictMono₀ hb1 (Nat.add_lt_add_right huv 1)
      have hle : r ≤ ‖y v‖ := (hrε.trans hbε.le).trans (hy_norm v)
      exact hle.trans ((le_max_iff.mp t).resolve_right hlt.not_ge)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [dist_comm]; exact aux i j hlt
    · exact aux j i hgt
  have hxy_dist : ∀ i j, r ≤ dist (x i) (y j) := by
    intro i j
    rw [dist_comm]
    have t := IsUltrametricDist.dist_triangle_max (y j) (x i) 0
    rw [dist_zero_right, dist_zero_right] at t
    have hx1 : ‖x i‖ ≤ 1 := by
      have h := hx_ball i
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hlt : ‖x i‖ < ‖y j‖ := hx1.trans_lt (hb1.trans_le (hy_norm j))
    have hle : r ≤ ‖y j‖ := (hr1.trans hb1.le).trans (hy_norm j)
    exact hle.trans ((le_max_iff.mp t).resolve_right hlt.not_ge)
  have hbx : Bornology.IsBounded (Set.range x) := by
    refine (Metric.isBounded_closedBall (x := (0 : K)) (r := 1)).subset ?_
    rintro _ ⟨n, rfl⟩
    exact hx_ball n
  have hby : ¬ Bornology.IsBounded (Set.range y) := by
    intro hb
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : K)).mp hb
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R hb1
    have hmem := hR (Set.mem_range_self n)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hle : ‖b‖ ^ n ≤ ‖b‖ ^ (n + 1) := pow_le_pow_right₀ hb1.le (Nat.le_succ n)
    exact hn.not_ge (hle.trans (by simpa [y, norm_pow] using hmem))
  exact ⟨r, x, y, hr, fun i j hij => hrε.trans (hx_dist i j hij), hy_dist, hxy_dist, hbx, hby⟩

private lemma general_part
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (hntb : ¬ TotallyBounded (Metric.closedBall (0 : K) 1)) :
    ¬ HasTopologicalClosedBounded K ∧
    ∀ d : ℕ, 0 < d → ¬ HasTopologicalClosedBounded (Fin d → K) := by
  obtain ⟨r, x, y, hr, hx, hy, hxy, hbx, hby⟩ := exists_seqs_of_not_totallyBounded K hntb
  refine ⟨not_hasTopologicalClosedBounded_of_seqs hr x y hx hy hxy hbx hby, ?_⟩
  intro d hd
  let i0 : Fin d := ⟨0, hd⟩
  let x' : ℕ → (Fin d → K) := fun n => Pi.single i0 (x n)
  let y' : ℕ → (Fin d → K) := fun n => Pi.single i0 (y n)
  have hdist_single : ∀ a b : K, dist (Pi.single i0 a : Fin d → K) (Pi.single i0 b) = dist a b := by
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← Pi.single_sub, Pi.norm_single]
  have hx' : ∀ i j, i ≠ j → r ≤ dist (x' i) (x' j) := fun i j hij => by
    simpa [x', hdist_single] using hx i j hij
  have hy' : ∀ i j, i ≠ j → r ≤ dist (y' i) (y' j) := fun i j hij => by
    simpa [y', hdist_single] using hy i j hij
  have hxy' : ∀ i j, r ≤ dist (x' i) (y' j) := fun i j => by
    simpa [x', y', hdist_single] using hxy i j
  have hbx' : Bornology.IsBounded (Set.range x') := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : K)).mp hbx
    refine (Metric.isBounded_iff_subset_closedBall (0 : Fin d → K)).mpr ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_single]
    have h := hR (Set.mem_range_self n)
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  have hby' : ¬ Bornology.IsBounded (Set.range y') := by
    intro hb
    apply hby
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → K)).mp hb
    refine (Metric.isBounded_iff_subset_closedBall (0 : K)).mpr ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := hR (Set.mem_range_self n)
    rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_single] at h
    rwa [Metric.mem_closedBall, dist_zero_right]
  exact not_hasTopologicalClosedBounded_of_seqs hr x' y' hx' hy' hxy' hbx' hby'

end GeneralField

section HahnPart

variable {Γ : AddSubgroup ℝ} {c : ℝ}

private lemma hahnNorm_zero : hahnNorm (Γ := Γ) c 0 = 0 := by
  simp [hahnNorm]

private lemma hahnNorm_nonneg (hc : 1 < c) (x : HahnSeries Γ ℂ) : 0 ≤ hahnNorm c x := by
  unfold hahnNorm
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (zero_lt_one.trans hc).le _

private lemma hahnNorm_eq_zero_iff (hc : 1 < c) (x : HahnSeries Γ ℂ) :
    hahnNorm c x = 0 ↔ x = 0 := by
  unfold hahnNorm
  split_ifs with hx
  · simp [hx]
  · simp only [hx, iff_false]
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans hc) _).ne'

private lemma hahnNorm_neg (x : HahnSeries Γ ℂ) : hahnNorm c (-x) = hahnNorm c x := by
  unfold hahnNorm
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    simp only [hx, hnx, ↓reduceIte]
    rw [HahnSeries.order_neg]

private lemma hahnNorm_mul (hc : 1 < c) (x y : HahnSeries Γ ℂ) :
    hahnNorm c (x * y) = hahnNorm c x * hahnNorm c y := by
  unfold hahnNorm
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hy : y = 0
    · simp [hy]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [hx, hy, hxy, ↓reduceIte]
      rw [HahnSeries.order_mul hx hy, AddSubgroup.coe_add, neg_add,
        Real.rpow_add (zero_lt_one.trans hc)]

private lemma hahnNorm_add_le_max (hc : 1 < c) (x y : HahnSeries Γ ℂ) :
    hahnNorm c (x + y) ≤ max (hahnNorm c x) (hahnNorm c y) := by
  by_cases hx : x = 0
  · simp [hx, hahnNorm_zero, hahnNorm_nonneg hc]
  · by_cases hy : y = 0
    · simp [hy, hahnNorm_zero, hahnNorm_nonneg hc]
    · by_cases hxy : x + y = 0
      · rw [hxy, hahnNorm_zero]
        exact le_max_of_le_left (hahnNorm_nonneg hc x)
      · have hord := HahnSeries.min_orderTop_le_orderTop_add (x := x) (y := y)
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx,
          ← HahnSeries.order_eq_orderTop_of_ne_zero hy,
          ← HahnSeries.order_eq_orderTop_of_ne_zero hxy,
          ← WithTop.coe_min, WithTop.coe_le_coe] at hord
        unfold hahnNorm
        simp only [hx, hy, hxy, ↓reduceIte]
        rcases le_total x.order y.order with h | h
        · rw [min_eq_left h] at hord
          have hle : -((x + y).order : ℝ) ≤ -(x.order : ℝ) :=
            neg_le_neg (Subtype.coe_le_coe.mpr hord)
          exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_le hc.le hle)
        · rw [min_eq_right h] at hord
          have hle : -((x + y).order : ℝ) ≤ -(y.order : ℝ) :=
            neg_le_neg (Subtype.coe_le_coe.mpr hord)
          exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hc.le hle)

private lemma hahnNorm_add_le (hc : 1 < c) (x y : HahnSeries Γ ℂ) :
    hahnNorm c (x + y) ≤ hahnNorm c x + hahnNorm c y := by
  refine (hahnNorm_add_le_max hc x y).trans ?_
  exact max_le (le_add_of_nonneg_right (hahnNorm_nonneg hc y))
    (le_add_of_nonneg_left (hahnNorm_nonneg hc x))

private lemma exists_neg_mem_subgroup (hΓ : Γ ≠ ⊥) : ∃ g : Γ, (g : ℝ) < 0 := by
  have hne : ∃ g : Γ, g ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hΓ
    ext r
    simp only [AddSubgroup.mem_bot]
    constructor
    · intro hr
      have := hall ⟨r, hr⟩
      exact congrArg Subtype.val this
    · rintro rfl
      exact Γ.zero_mem
  obtain ⟨g, hg⟩ := hne
  have hval : (g : ℝ) ≠ 0 := fun h => hg (Subtype.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact ⟨g, hlt⟩
  · exact ⟨-g, by simpa using hgt⟩

private lemma hahnNorm_natCast (n : ℕ) (hn : n ≠ 0) :
    hahnNorm (Γ := Γ) c (n : HahnSeries Γ ℂ) = 1 := by
  have hcast : (n : HahnSeries Γ ℂ) = HahnSeries.single (0 : Γ) (n : ℂ) := by
    rw [← HahnSeries.C_apply, map_natCast]
  have hne : (n : HahnSeries Γ ℂ) ≠ 0 := by
    rw [hcast]
    exact HahnSeries.single_ne_zero (Nat.cast_ne_zero.mpr hn)
  unfold hahnNorm
  simp only [hne, ↓reduceIte]
  rw [hcast, HahnSeries.order_single (Nat.cast_ne_zero.mpr hn)]
  simp

private lemma exists_hahnNontriviallyNormedField (hΓ : Γ ≠ ⊥) (hc : 1 < c) :
    ∃ inst : NontriviallyNormedField (HahnSeries Γ ℂ),
      inst.toField = HahnSeries.instField ∧
      @IsUltrametricDist (HahnSeries Γ ℂ) inst.toDist ∧
      ∀ x : HahnSeries Γ ℂ, @norm _ inst.toNorm x = hahnNorm c x := by
  let inst : NontriviallyNormedField (HahnSeries Γ ℂ) :=
    { toField := HahnSeries.instField
      norm := hahnNorm c
      dist := fun x y => hahnNorm c (-x + y)
      dist_self := fun x => by rw [neg_add_cancel, hahnNorm_zero]
      dist_comm := fun x y => by
        have : -y + x = -(-x + y) := by abel
        rw [this, hahnNorm_neg]
      dist_triangle := fun x y z => by
        have : -x + z = (-x + y) + (-y + z) := by abel
        rw [this]
        exact hahnNorm_add_le hc _ _
      eq_of_dist_eq_zero := fun {x y} h => by
        have h0 := (hahnNorm_eq_zero_iff hc (-x + y)).mp h
        exact neg_add_eq_zero.mp h0
      dist_eq := fun x y => rfl
      norm_mul := hahnNorm_mul hc
      non_trivial := by
        obtain ⟨g, hg⟩ := exists_neg_mem_subgroup hΓ
        refine ⟨HahnSeries.single g (1 : ℂ), ?_⟩
        have hne : HahnSeries.single g (1 : ℂ) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
        unfold hahnNorm
        simp only [hne, ↓reduceIte]
        rw [HahnSeries.order_single one_ne_zero]
        exact Real.one_lt_rpow hc (neg_pos.mpr hg) }
  refine ⟨inst, rfl, ?_, fun _ => rfl⟩
  constructor
  intro x y z
  change hahnNorm c (-x + z) ≤ max (hahnNorm c (-x + y)) (hahnNorm c (-y + z))
  have hsplit : (-x + z : HahnSeries Γ ℂ) = (-x + y) + (-y + z) := by abel
  rw [hsplit]
  exact hahnNorm_add_le_max hc _ _

private lemma hahn_dist_eq
    (inst : NormedField (HahnSeries Γ ℂ))
    (hfield : inst.toField = HahnSeries.instField)
    (hnorm : ∀ x, @norm _ inst.toNorm x = hahnNorm c x)
    (u v : HahnSeries Γ ℂ) :
    @dist _ inst.toDist u v = hahnNorm c (-u + v) := by
  rw [inst.dist_eq, hnorm]
  congr 1
  exact congrArg (fun F : Field (HahnSeries Γ ℂ) =>
    @HAdd.hAdd _ _ _ (@instHAdd _ F.toAdd) (@Neg.neg _ F.toNeg u) v) hfield

private lemma hahn_isUltrametricDist (hc : 1 < c)
    (inst : NormedField (HahnSeries Γ ℂ))
    (hfield : inst.toField = HahnSeries.instField)
    (hnorm : ∀ x, @norm _ inst.toNorm x = hahnNorm c x) :
    @IsUltrametricDist (HahnSeries Γ ℂ) inst.toDist := by
  constructor
  intro x y z
  rw [hahn_dist_eq inst hfield hnorm x z,
    hahn_dist_eq inst hfield hnorm x y,
    hahn_dist_eq inst hfield hnorm y z]
  have hsplit : (-x + z : HahnSeries Γ ℂ) = (-x + y) + (-y + z) := by abel
  rw [hsplit]
  exact hahnNorm_add_le_max hc _ _

private lemma hahn_not_totallyBounded
    (inst : NormedField (HahnSeries Γ ℂ))
    (hfield : inst.toField = HahnSeries.instField)
    (hnorm : ∀ x, @norm _ inst.toNorm x = hahnNorm c x) :
    ¬ @TotallyBounded _ inst.toUniformSpace
      (@Metric.closedBall _ inst.toPseudoMetricSpace
        (@OfNat.ofNat (HahnSeries Γ ℂ) 0 inst.toField.toZero.toOfNat0) 1) := by
  let _ := inst
  have hzero : @OfNat.ofNat (HahnSeries Γ ℂ) 0 inst.toField.toZero.toOfNat0 = 0 :=
    congrArg (fun F : Field (HahnSeries Γ ℂ) => @OfNat.ofNat _ 0 F.toZero.toOfNat0) hfield
  have hdist_nat : ∀ i j : ℕ, i ≠ j →
      dist (i : HahnSeries Γ ℂ) (j : HahnSeries Γ ℂ) = 1 := by
    intro i j hij
    rw [hahn_dist_eq inst hfield hnorm]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsub : -(i : HahnSeries Γ ℂ) + (j : HahnSeries Γ ℂ) = ((j - i : ℕ) : HahnSeries Γ ℂ) := by
        rw [Nat.cast_sub hlt.le]; abel
      rw [hsub]
      exact hahnNorm_natCast (j - i) (Nat.sub_ne_zero_of_lt hlt)
    · have hsub : -(i : HahnSeries Γ ℂ) + (j : HahnSeries Γ ℂ) = -(((i - j : ℕ) : HahnSeries Γ ℂ)) := by
        rw [Nat.cast_sub hgt.le]; abel
      rw [hsub, hahnNorm_neg]
      exact hahnNorm_natCast (i - j) (Nat.sub_ne_zero_of_lt hgt)
  have hmem_ball : ∀ n : ℕ,
      (n : HahnSeries Γ ℂ) ∈ Metric.closedBall (@OfNat.ofNat (HahnSeries Γ ℂ) 0 inst.toField.toZero.toOfNat0) 1 := by
    intro n
    rw [Metric.mem_closedBall, hzero, hahn_dist_eq inst hfield hnorm, add_zero, hahnNorm_neg]
    by_cases hn : n = 0
    · simp [hn, hahnNorm_zero]
    · exact (hahnNorm_natCast n hn).le
  intro htb
  rw [Metric.totallyBounded_iff] at htb
  obtain ⟨t, htfin, hcov⟩ := htb (1 / 2) (by norm_num)
  have hex : ∀ n : ℕ, ∃ w ∈ t, (n : HahnSeries Γ ℂ) ∈ Metric.ball w (1 / 2) := by
    intro n
    have hm := hcov (hmem_ball n)
    simpa [Set.mem_iUnion] using hm
  choose f hft hfb using hex
  have hfin_range : (Set.range f).Finite := htfin.subset (by rintro _ ⟨n, rfl⟩; exact hft n)
  obtain ⟨i, j, hij, hfeq⟩ : ∃ i j : ℕ, i ≠ j ∧ f i = f j := by
    by_contra h
    push Not at h
    have hinj : Function.Injective f := fun i j hEq => by
      by_contra hne; exact h i j hne hEq
    exact Set.infinite_range_of_injective hinj hfin_range
  have h1 := hdist_nat i j hij
  have h2 : dist (i : HahnSeries Γ ℂ) (j : HahnSeries Γ ℂ) < 1 := by
    calc dist (i : HahnSeries Γ ℂ) (j : HahnSeries Γ ℂ)
        ≤ dist (i : HahnSeries Γ ℂ) (f i) + dist (f i) (j : HahnSeries Γ ℂ) := dist_triangle _ (f i) _
      _ = dist (i : HahnSeries Γ ℂ) (f i) + dist (j : HahnSeries Γ ℂ) (f j) := by rw [hfeq, dist_comm (f j)]
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp (hfb i)) (Metric.mem_ball.mp (hfb j))
      _ = 1 := by norm_num
  linarith

end HahnPart

end OMA.P_mo_412548_c3

theorem OMA.solution : type_of% @OMA.S_mo_412548_c3.main := by
  refine ⟨?_, fun K _ _ hntb => OMA.P_mo_412548_c3.general_part K hntb⟩
  intro Γ hΓ c hc
  refine ⟨?_, ?_⟩
  · exact OMA.P_mo_412548_c3.exists_hahnNontriviallyNormedField hΓ hc
  · intro inst hfield hnorm
    have _ : IsUltrametricDist (HahnSeries Γ ℂ) :=
      OMA.P_mo_412548_c3.hahn_isUltrametricDist hc inst hfield hnorm
    have hnt : ∃ x : HahnSeries Γ ℂ, 1 < @norm _ inst.toNorm x := by
      obtain ⟨g, hg⟩ := OMA.P_mo_412548_c3.exists_neg_mem_subgroup hΓ
      refine ⟨HahnSeries.single g (1 : ℂ), ?_⟩
      rw [hnorm]
      have hne : HahnSeries.single g (1 : ℂ) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
      unfold OMA.S_mo_412548_c3.hahnNorm
      simp only [hne, ↓reduceIte]
      rw [HahnSeries.order_single one_ne_zero]
      exact Real.one_lt_rpow hc (neg_pos.mpr hg)
    let _ : NontriviallyNormedField (HahnSeries Γ ℂ) := { inst with non_trivial := hnt }
    have hntb := OMA.P_mo_412548_c3.hahn_not_totallyBounded inst hfield hnorm
    exact OMA.P_mo_412548_c3.general_part (HahnSeries Γ ℂ) hntb
