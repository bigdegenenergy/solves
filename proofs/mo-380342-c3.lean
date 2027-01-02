import OMAStatements.S_mo_380342_c3

/-!
Proof of `OMA.S_mo_380342_c3.main` settling the boundary-layer volume estimate question
from https://mathoverflow.net/questions/380342 in all dimensions:
- Part (1), for bounded domains with local bi-Lipschitz boundary charts in all dimensions
  `n + 1 ≥ 1`, reuses the slab, chart, local, and compactness-induction lemmas from
  `mo-380342-c2`.
- Part (2a), in dimension `1`, shows every bounded domain is an open interval via an
  isometry to `ℝ`, giving the bound with constant `1` for all `r > 0`.
- Part (2b), in every dimension `d = n + 2 ≥ 2`, constructs a bounded open cube
  `U = (-2, 2)^d`, a bounded domain `Ω = (-1, 1)^d \ ({0} ∪ ⋃ K_{m,α})` obtained by
  removing `{0}` and pairwise disjoint tiny closed cubes arranged in shrinking grids inside
  dyadic boxes `Q_m`, and `f = -1_Ω ∈ BV(U)`. Every sublevel set `{x ∈ U | f x < t}` for
  `t ∈ (-1, 0)` equals `Ω`, has finite `(d - 1)`-Hausdorff boundary measure and finite
  perimeter (via the box divergence theorem), yet violates `H^d(Ω_r) ≤ C · r · M` for
  every finite `M`, even with `∂Ω` in `Ω_r` replaced by the essential boundary `∂^M Ω`.
-/

namespace OMA.P_mo_380342_c3

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped NNReal ENNReal
open OMA.S_mo_380342_c3

-- =========================================================================
-- Part (1): Bi-Lipschitz charts (reused from mo-380342-c2)
-- =========================================================================

private lemma slab (n : ℕ) :
    ∃ a : ℝ≥0, ∀ (B : Set (Fin n → ℝ)) (t : ℝ), 0 ≤ t →
      μH[(↑(n + 1) : ℝ)] (B ×ˢ Icc (-t) t) =
        (a : ℝ≥0∞) * μH[(n : ℝ)] B * ENNReal.ofReal t := by
  have hd : Module.finrank ℝ (Model n) = n + 1 := by
    simp [Model, Module.finrank_prod]
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, (μH[(↑(n + 1) : ℝ)] : Measure (Model n)) =
      b • (volume.prod volume) := by
    rw [← hd]
    exact ⟨_, isAddLeftInvariant_eq_smul _ _⟩
  have hv : (μH[(n : ℝ)] : Measure (Fin n → ℝ)) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin n))
  refine ⟨b * 2, fun B t ht => ?_⟩
  rw [hb, Measure.smul_apply, prod_prod, Real.volume_Icc, hv, show t - -t = 2 * t by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.smul_def]
  simp only [smul_eq_mul]
  ac_rfl

private lemma chart_bound {n : ℕ} (e : Space n ≃ Model n) {K L : ℝ≥0}
    (he : LipschitzWith K e) (hi : LipschitzWith L e.symm) (F : Set (Space n)) :
    ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r →
      μH[(↑(n + 1) : ℝ)] (e.symm '' (((fun x => (e x).1) '' F) ×ˢ Icc (-(K * r)) (K * r))) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r * μH[(n : ℝ)] F := by
  obtain ⟨a, ha⟩ := slab n
  have hp : LipschitzWith K (fun x => (e x).1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := he.dist_le_mul x y
    rw [Prod.dist_eq] at h
    exact (max_le_iff.mp h).1
  refine ⟨L ^ (↑(n + 1) : ℝ) * a * K ^ (n : ℝ) * K, fun r hr => ?_⟩
  refine (hi.hausdorffMeasure_image_le (by positivity) _).trans ?_
  rw [ha _ _ (by positivity), ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have h := hp.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity) F
  refine (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right h _) _) _).trans ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (Nat.cast_nonneg _)]
  exact le_of_eq (by ac_rfl)

private def Bound {n : ℕ} (F S : Set (Space n)) : Prop :=
  ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    μH[(↑(n + 1) : ℝ)] (thickening r S) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal r * μH[(n : ℝ)] F

private lemma local_bound {n : ℕ} {Ω : Set (Space n)} (hc : HasLipschitzCharts Ω)
    (p : Space n) (hp : p ∈ frontier Ω) :
    ∃ S ∈ nhdsWithin p (frontier Ω), Bound (frontier Ω) S := by
  obtain ⟨e, K, L, U, he, hi, ho, hu, hU⟩ := hc p hp
  let P := fun x => e.symm ((e x).1, 0)
  have hP : Continuous P := hi.continuous.comp (he.continuous.fst.prodMk continuous_const)
  have hfix : P p = p := by
    unfold P
    rw [← (hU p hu).1.mp hp, Prod.mk.eta, e.symm_apply_apply]
  obtain ⟨d, hd, hdU⟩ := Metric.isOpen_iff.mp (ho.inter (ho.preimage hP)) p
    ⟨hu, show P p ∈ U by rwa [hfix]⟩
  have hd2 : 0 < d / 2 := half_pos hd
  obtain ⟨C, hC⟩ := chart_bound e he hi (frontier Ω)
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds p hd2), C, d / 2, hd2, ?_⟩
  intro r hr hrd
  refine (measure_mono ?_).trans (hC r hr)
  intro x hx
  obtain ⟨y, ⟨hy, hyp⟩, hxy⟩ := mem_thickening_iff.mp hx
  change dist y p < d / 2 at hyp
  have hxU := hdU (show x ∈ ball p d from (dist_triangle x y p).trans_lt (by linarith))
  have hyU := hdU (show y ∈ ball p d from hyp.trans (by linarith))
  have hfront : P x ∈ frontier Ω := (hU _ hxU.2).1.mpr (by simp [P])
  refine ⟨e x, ⟨⟨P x, hfront, by simp [P]⟩, ?_⟩, e.symm_apply_apply _⟩
  have h := (he.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hxy.le K.coe_nonneg)
  rw [Prod.dist_eq, max_le_iff, (hU y hyU.1).1.mp hy, Real.dist_eq, sub_zero] at h
  exact abs_le.mp h.2

private lemma global_bound {n : ℕ} {Ω : Set (Space n)} (hb : Bornology.IsBounded Ω)
    (hc : HasLipschitzCharts Ω) : Bound (frontier Ω) (frontier Ω) := by
  have hcompact : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  refine hcompact.induction_on (p := Bound (frontier Ω)) ?_ ?_ ?_ (local_bound hc)
  · exact ⟨0, 1, one_pos, fun r _ _ => by simp⟩
  · rintro S T hST ⟨C, d, hd, h⟩
    exact ⟨C, d, hd, fun r hr hrd =>
      (measure_mono (thickening_subset_of_subset r hST)).trans (h r hr hrd)⟩
  · rintro S T ⟨C, d, hd, h⟩ ⟨D, b, hb', h'⟩
    refine ⟨C + D, min d b, lt_min hd hb', fun r hr hrm => ?_⟩
    rw [thickening_union, ENNReal.coe_add, add_mul, add_mul]
    exact (measure_union_le _ _).trans
      (add_le_add (h r hr (lt_min_iff.mp hrm).1) (h' r hr (lt_min_iff.mp hrm).2))

private lemma part1_lipschitz :
    ∀ (n : ℕ) (Ω : Set (Space n)), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → HasLipschitzCharts Ω →
      ∃ C : ℝ≥0, 1 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
        μH[(↑(n + 1) : ℝ)] (Ω ∩ thickening r (frontier Ω)) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal r * μH[(n : ℝ)] (frontier Ω) := by
  intro n Ω _ _ hb hc
  obtain ⟨C, d, hd, h⟩ := global_bound hb hc
  refine ⟨max C 1, le_max_right _ _, d, hd, fun r hr hrd => ?_⟩
  refine (measure_mono inter_subset_right).trans ((h r hr hrd).trans ?_)
  gcongr
  exact le_max_left _ _

-- =========================================================================
-- Part (2a): Dimension 1 (Space 0)
-- =========================================================================

private noncomputable def space0EquivReal : Space 0 ≃ᵢ ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by
    ext i
    fin_cases i
    simp [EuclideanSpace.single]
  right_inv t := by
    simp [EuclideanSpace.single]
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [EuclideanSpace.dist_eq]
    simp [Real.dist_eq]
    exact (Real.sqrt_sq_eq_abs _).symm

private lemma part2a_dim1 (Ω : Set (Space 0)) (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (hbdd : Bornology.IsBounded Ω) (r : ℝ) (_ : 0 < r) :
    μH[(1 : ℝ)] (Ω ∩ thickening r (frontier Ω)) ≤
      ENNReal.ofReal r * μH[(0 : ℝ)] (frontier Ω) := by
  let e := space0EquivReal
  let S : Set ℝ := e '' Ω
  have hS_open : IsOpen S := e.toHomeomorph.isOpenMap Ω hopen
  have hS_conn : IsConnected S := hconn.image e e.continuous.continuousOn
  have hS_bdd : Bornology.IsBounded S := e.isometry.lipschitz.isBounded_image hbdd
  have hS_ne : S.Nonempty := hS_conn.nonempty
  have hS_bddBelow : BddBelow S := hS_bdd.bddBelow
  have hS_bddAbove : BddAbove S := hS_bdd.bddAbove
  let a := sInf S
  let b := sSup S
  have hab : a < b := by
    obtain ⟨x, hx⟩ := hS_ne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open x hx
    have h1 : x - ε / 2 ∈ S := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
    have h2 : x + ε / 2 ∈ S := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
    have ha : a ≤ x - ε / 2 := csInf_le hS_bddBelow h1
    have hb : x + ε / 2 ≤ b := le_csSup hS_bddAbove h2
    linarith
  have hS_eq : S = Set.Ioo a b := by
    ext y
    constructor
    · intro hy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open y hy
      have h1 : y - ε / 2 ∈ S := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
      have h2 : y + ε / 2 ∈ S := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hS_bddBelow h1) (by linarith),
             lt_of_lt_of_le (by linarith) (le_csSup hS_bddAbove h2)⟩
    · rintro ⟨hay, hyb⟩
      obtain ⟨u, huS, huy⟩ := exists_lt_of_csInf_lt hS_ne hay
      obtain ⟨v, hvS, hyv⟩ := exists_lt_of_lt_csSup hS_ne hyb
      exact hS_conn.isPreconnected.ordConnected.out huS hvS ⟨huy.le, hyv.le⟩
  have hfrontS : frontier S = {a, b} := by
    rw [hS_eq, frontier_Ioo hab]
  have hfront_eq : e '' frontier Ω = frontier S := e.toHomeomorph.image_frontier Ω
  have hthick_eq : e '' (Ω ∩ thickening r (frontier Ω)) = S ∩ thickening r (frontier S) := by
    rw [Set.image_inter e.injective, ← hfront_eq]
    congr 1
    ext y
    simp only [Set.mem_image, Metric.mem_thickening_iff]
    constructor
    · rintro ⟨x, ⟨z, hz, hxz⟩, rfl⟩
      exact ⟨e z, ⟨z, hz, rfl⟩, by rwa [e.dist_eq]⟩
    · rintro ⟨w, ⟨z, hz, rfl⟩, hyz⟩
      refine ⟨e.symm y, ⟨z, hz, ?_⟩, e.apply_symm_apply y⟩
      rw [← e.dist_eq, e.apply_symm_apply]
      exact hyz
  have h1 : μH[(1 : ℝ)] (Ω ∩ thickening r (frontier Ω)) =
      μH[(1 : ℝ)] (S ∩ thickening r (frontier S)) := by
    rw [← hthick_eq, e.isometry.hausdorffMeasure_image (Or.inr e.surjective)]
  have h0 : μH[(0 : ℝ)] (frontier Ω) = μH[(0 : ℝ)] (frontier S) := by
    rw [← hfront_eq, e.isometry.hausdorffMeasure_image (Or.inr e.surjective)]
  rw [h1, h0, hfrontS]
  have hμ0 : μH[(0 : ℝ)] ({a, b} : Set ℝ) = 2 := by
    have hpair : ({a, b} : Set ℝ) = {a} ∪ {b} := rfl
    rw [hpair, measure_union (Set.disjoint_singleton.mpr hab.ne) (measurableSet_singleton b),
      hausdorffMeasure_zero_singleton, hausdorffMeasure_zero_singleton]
    norm_num
  rw [hμ0]
  have hsub : S ∩ thickening r ({a, b} : Set ℝ) ⊆ Set.Ioo a (a + r) ∪ Set.Ioo (b - r) b := by
    intro x ⟨hxS, hxT⟩
    rw [hS_eq] at hxS
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hxT
    rcases hy with rfl | rfl
    · left
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxS.1)] at hxy
      exact ⟨hxS.1, by linarith⟩
    · right
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hxS.2)] at hxy
      exact ⟨by linarith, hxS.2⟩
  have hμ1 : (μH[(1 : ℝ)] : Measure ℝ) = volume := MeasureTheory.hausdorffMeasure_real
  rw [hμ1]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Ioo, Real.volume_Ioo]
  simp only [add_sub_cancel_left, sub_sub_cancel]
  rw [mul_two]

-- =========================================================================
-- Core Euclidean / cube lemmas
-- =========================================================================

private lemma convex_lt {t u v b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : u < b) (hv : v < b) :
    (1 - t) * u + t * v < b := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · linarith
  · nlinarith

private lemma convex_gt {t u v b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : b < u) (hv : b < v) :
    b < (1 - t) * u + t * v := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · linarith
  · nlinarith

private noncomputable def lpCLE (k : ℕ) : Space k ≃L[ℝ] (Fin (k + 1) → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℝ)).toContinuousLinearEquiv

private lemma volume_le_hausdorff {k : ℕ} (s : Set (Space k)) :
    volume s ≤ μH[(↑(k + 1) : ℝ)] s := by
  have hlip : LipschitzWith 1 (WithLp.ofLp : Space k → (Fin (k + 1) → ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact PiLp.norm_apply_le (x - y) i
  have h1 := hlip.hausdorffMeasure_image_le (d := (↑(k + 1) : ℝ)) (by positivity) s
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1
  have h2 : (μH[(↑(k + 1) : ℝ)] : Measure (Fin (k + 1) → ℝ)) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin (k + 1)))
  rw [h2] at h1
  have hvp := PiLp.volume_preserving_ofLp (Fin (k + 1))
  have hpre : s = WithLp.ofLp ⁻¹' (WithLp.ofLp '' s) := by
    ext x
    simp only [mem_preimage, mem_image]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, h⟩ => by rwa [WithLp.ofLp_injective 2 h] at hy⟩
  calc volume s = volume (WithLp.ofLp ⁻¹' (WithLp.ofLp '' s)) := by rw [← hpre]
    _ = volume (WithLp.ofLp '' s) :=
        hvp.measure_preimage_emb (lpCLE k).toHomeomorph.measurableEmbedding _
    _ ≤ μH[(↑(k + 1) : ℝ)] s := h1

private lemma volume_hyperplane {k : ℕ} (i : Fin (k + 1)) (c : ℝ) :
    volume {x : Space k | x i = c} = 0 := by
  have hvp := PiLp.volume_preserving_toLp (Fin (k + 1))
  rw [← hvp.measure_preimage_emb (lpCLE k).symm.toHomeomorph.measurableEmbedding]
  have hpre : WithLp.toLp 2 ⁻¹' {x : Space k | x i = c} =
      Set.univ.pi (fun j : Fin (k + 1) => if j = i then ({c} : Set ℝ) else Set.univ) := by
    ext y
    simp [Set.mem_pi]
  rw [hpre]
  change (Measure.pi fun _ : Fin (k + 1) => (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

private lemma cube_volume {k : ℕ} (u : Fin (k + 1) → ℝ) (L : ℝ) (hL : 0 ≤ L) :
    volume {x : Space k | ∀ i, x i ∈ Set.Icc (u i) (u i + L)} = ENNReal.ofReal (L ^ (k + 1)) := by
  have hvp := PiLp.volume_preserving_toLp (Fin (k + 1))
  let v : Fin (k + 1) → ℝ := fun i => u i + L
  have hset : WithLp.toLp 2 ⁻¹' {x : Space k | ∀ i, x i ∈ Set.Icc (u i) (u i + L)} = Set.Icc u v := by
    ext y
    simp [v, Pi.le_def, forall_and]
  rw [← hvp.measure_preimage_emb (lpCLE k).symm.toHomeomorph.measurableEmbedding, hset, Real.volume_Icc_pi]
  simp [v, ENNReal.ofReal_pow hL]

private lemma cube_Ioo_diff_null {k : ℕ} (u : Fin (k + 1) → ℝ) (L : ℝ) :
    volume ({x : Space k | ∀ i, x i ∈ Set.Icc (u i) (u i + L)} \
            {x : Space k | ∀ i, x i ∈ Set.Ioo (u i) (u i + L)}) = 0 := by
  have hsub : {x : Space k | ∀ i, x i ∈ Set.Icc (u i) (u i + L)} \
      {x : Space k | ∀ i, x i ∈ Set.Ioo (u i) (u i + L)} ⊆
      ⋃ i : Fin (k + 1), ({x : Space k | x i = u i} ∪ {x : Space k | x i = u i + L}) := by
    intro x ⟨hcc, hoo⟩
    simp only [mem_ofPred_eq, not_forall] at hoo
    obtain ⟨i, hi⟩ := hoo
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hci := hcc i
    rcases eq_or_lt_of_le hci.1 with h1 | h1
    · left; exact h1.symm
    · right
      rcases eq_or_lt_of_le hci.2 with h2 | h2
      · exact h2
      · exact absurd ⟨h1, h2⟩ hi
  refine measure_mono_null hsub (measure_iUnion_null fun i =>
    measure_union_null (volume_hyperplane i (u i)) (volume_hyperplane i (u i + L)))

private lemma cube_div_bound {k : ℕ} (φ : Space k → Space k)
    (hφ : ContDiff ℝ 1 φ) (hbound : ∀ x, ‖φ x‖ ≤ 1)
    (u : Fin (k + 1) → ℝ) (L : ℝ) (hL : 0 < L) :
    |∫ x in {x : Space k | ∀ i, x i ∈ Set.Icc (u i) (u i + L)}, divergence φ x| ≤
      2 * (k + 1 : ℝ) * L ^ k := by
  let eC := lpCLE k
  let g : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun y => eC (φ (eC.symm y))
  have hg_cd : ContDiff ℝ 1 g := eC.contDiff.comp (hφ.comp eC.symm.contDiff)
  have hg_diff : ∀ y, DifferentiableAt ℝ g y := fun y => hg_cd.differentiable one_ne_zero y
  have hdiv_eq : ∀ y, divergence φ (eC.symm y) = ∑ i, fderiv ℝ g y (Pi.single i 1) i := by
    intro y
    unfold divergence
    refine Finset.sum_congr rfl fun i _ => ?_
    have hφ' : HasFDerivAt φ (fderiv ℝ φ (eC.symm y)) (eC.symm y) :=
      (hφ.differentiable one_ne_zero _).hasFDerivAt
    have h1 : HasFDerivAt g (eC.toContinuousLinearMap.comp ((fderiv ℝ φ (eC.symm y)).comp eC.symm.toContinuousLinearMap)) y :=
      eC.hasFDerivAt.comp y (hφ'.comp y eC.symm.hasFDerivAt)
    rw [h1.fderiv]
    simp [eC, lpCLE, EuclideanSpace.single]
  let v : Fin (k + 1) → ℝ := fun i => u i + L
  have huv : u ≤ v := fun i => by simp [v]; linarith
  have hvp := PiLp.volume_preserving_toLp (Fin (k + 1))
  have hset : WithLp.toLp 2 ⁻¹' {x : Space k | ∀ i, x i ∈ Set.Icc (u i) (u i + L)} = Set.Icc u v := by
    ext y; simp [v, Pi.le_def, forall_and]
  have hint_eq : ∫ x in {x : Space k | ∀ i, x i ∈ Set.Icc (u i) (u i + L)}, divergence φ x =
      ∫ y in Set.Icc u v, ∑ i, fderiv ℝ g y (Pi.single i 1) i := by
    rw [← hvp.setIntegral_preimage_emb (lpCLE k).symm.toHomeomorph.measurableEmbedding, hset]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => hdiv_eq y
  rw [hint_eq]
  have hdiv_int : IntegrableOn (fun y => ∑ i, fderiv ℝ g y (Pi.single i 1) i) (Set.Icc u v) volume := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hc : Continuous (fun y => fderiv ℝ g y (Pi.single i 1) i) :=
      (continuous_apply i).comp ((hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact hc.continuousOn
  rw [MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable u v huv g (fderiv ℝ g) ∅
    Set.countable_empty hg_cd.continuous.continuousOn (fun y _ => (hg_diff y).hasFDerivAt) hdiv_int]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hface : ∀ i : Fin (k + 1),
      |(∫ x in Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove), g (i.insertNth (α := fun _ => ℝ) (v i) x) i) -
       (∫ x in Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove), g (i.insertNth (α := fun _ => ℝ) (u i) x) i)| ≤ 2 * L ^ k := by
    intro i
    have hvol : volume.real (Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove)) = L ^ k := by
      rw [Measure.real_def, Real.volume_Icc_pi]
      simp [v, hL.le]
    have hfin : volume (Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove)) ≠ ⊤ :=
      isCompact_Icc.measure_lt_top.ne
    have hbd : ∀ c : ℝ, |∫ x in Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove), g (i.insertNth (α := fun _ => ℝ) c x) i| ≤ L ^ k := by
      intro c
      calc |∫ x in Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove), g (i.insertNth (α := fun _ => ℝ) c x) i|
          = ‖∫ x in Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove), g (i.insertNth (α := fun _ => ℝ) c x) i‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove), ‖g (i.insertNth (α := fun _ => ℝ) c x) i‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _x in Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove), (1 : ℝ) := by
            refine setIntegral_mono_on ?_ (integrableOn_const hfin) measurableSet_Icc ?_
            · have hins : Continuous (fun x : Fin k → ℝ => i.insertNth (α := fun _ => ℝ) c x) := by
                rw [continuous_pi_iff]
                intro j
                refine Fin.succAboveCases (i := i) ?_ ?_ j
                · simpa using continuous_const
                · intro r; simpa using continuous_apply r
              exact ((continuous_apply i).comp (hg_cd.continuous.comp hins)).norm.continuousOn.integrableOn_Icc
            · intro x _
              have h1 := PiLp.norm_apply_le (φ (eC.symm (i.insertNth (α := fun _ => ℝ) c x))) i
              have h2 := hbound (eC.symm (i.insertNth (α := fun _ => ℝ) c x))
              simpa [g, eC, lpCLE] using h1.trans h2
        _ = L ^ k := by simp [hvol]
    exact (abs_sub _ _).trans (by linarith [hbd (v i), hbd (u i)])
  calc ∑ i : Fin (k + 1), |(∫ x in Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove), g (i.insertNth (α := fun _ => ℝ) (v i) x) i) -
         (∫ x in Set.Icc (u ∘ i.succAbove) (v ∘ i.succAbove), g (i.insertNth (α := fun _ => ℝ) (u i) x) i)|
      ≤ ∑ _i : Fin (k + 1), (2 * L ^ k) := Finset.sum_le_sum fun i _ => hface i
    _ = 2 * (k + 1 : ℝ) * L ^ k := by simp; ring

private lemma cube_frontier_hausdorff {k : ℕ} (u : Fin (k + 1) → ℝ) (L : ℝ) (hL : 0 ≤ L) :
    μH[(k : ℝ)] (frontier {x : Space k | ∀ i, x i ∈ Set.Icc (u i) (u i + L)}) ≤
      ((2 * (k + 1) * (k + 1) ^ k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (L ^ k) := by
  let B : Set (Space k) := {x | ∀ i, x i ∈ Set.Icc (u i) (u i + L)}
  have hB_eq : B = ⋂ i : Fin (k + 1), (fun x : Space k => x i) ⁻¹' Set.Icc (u i) (u i + L) := by
    ext x; simp [B]
  have hB_closed : IsClosed B := by
    rw [hB_eq]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  have hsub : frontier B ⊆ ⋃ i : Fin (k + 1), ({x ∈ B | x i = u i} ∪ {x ∈ B | x i = u i + L}) := by
    intro x hx
    have hxB : x ∈ B := hB_closed.closure_eq ▸ hx.1
    by_contra hnot
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or, not_and] at hnot
    let O : Set (Space k) := ⋂ i : Fin (k + 1), (fun x : Space k => x i) ⁻¹' Set.Ioo (u i) (u i + L)
    have ho_open : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    have ho_sub : O ⊆ B := by
      intro y hy i
      exact Ioo_subset_Icc_self (mem_iInter.mp hy i)
    have hoo : x ∈ O := by
      refine mem_iInter.mpr fun i => ?_
      have h1 := (hnot i).1 hxB
      have h2 := (hnot i).2 hxB
      exact ⟨lt_of_le_of_ne (hxB i).1 (Ne.symm h1), lt_of_le_of_ne (hxB i).2 h2⟩
    exact hx.2 (interior_maximal ho_sub ho_open hoo)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hface : ∀ (i : Fin (k + 1)) (c : ℝ),
      μH[(k : ℝ)] {x ∈ B | x i = c} ≤ (((k + 1 : ℕ) ^ k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (L ^ k) := by
    intro i c
    let F : (Fin k → ℝ) → Space k := fun y => WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) c y)
    have hlip : LipschitzWith (k + 1 : ℝ≥0) F := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ j : Fin (k + 1), dist (F y₁ j) (F y₂ j) ^ 2 ≤ (k + 1 : ℝ) * dist y₁ y₂ ^ 2 := by
        calc ∑ j : Fin (k + 1), dist (F y₁ j) (F y₂ j) ^ 2
            ≤ ∑ _j : Fin (k + 1), dist y₁ y₂ ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              refine Fin.succAboveCases (i := i) ?_ ?_ j
              · simp [F]
              · intro r
                have hr : dist (y₁ r) (y₂ r) ≤ dist y₁ y₂ := dist_le_pi_dist y₁ y₂ r
                simpa [F] using sq_le_sq' (by linarith [dist_nonneg (x := y₁ r) (y := y₂ r)]) hr
          _ = (k + 1 : ℝ) * dist y₁ y₂ ^ 2 := by simp
      calc Real.sqrt (∑ j : Fin (k + 1), dist (F y₁ j) (F y₂ j) ^ 2)
          ≤ Real.sqrt (((k + 1 : ℝ) * dist y₁ y₂) ^ 2) := by
            refine Real.sqrt_le_sqrt (hsum.trans ?_)
            have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by norm_cast; omega
            nlinarith [sq_nonneg (dist y₁ y₂)]
        _ = (k + 1 : ℝ) * dist y₁ y₂ := Real.sqrt_sq (by positivity)
    let S : Set (Fin k → ℝ) := Set.Icc (u ∘ i.succAbove) (fun j => u (i.succAbove j) + L)
    have himg : {x ∈ B | x i = c} ⊆ F '' S := by
      intro x ⟨hxB, hxi⟩
      refine ⟨fun j => x (i.succAbove j), ?_, ?_⟩
      · exact ⟨fun j => (hxB (i.succAbove j)).1, fun j => (hxB (i.succAbove j)).2⟩
      · ext j
        refine Fin.succAboveCases (i := i) ?_ ?_ j
        · simp [F, hxi]
        · intro r; simp [F]
    refine (measure_mono himg).trans ((hlip.hausdorffMeasure_image_le (d := (k : ℝ)) (by positivity) S).trans ?_)
    have hv : (μH[(k : ℝ)] : Measure (Fin k → ℝ)) = volume := by
      simpa using (hausdorffMeasure_pi_real (ι := Fin k))
    rw [hv, Real.volume_Icc_pi]
    simp [ENNReal.ofReal_pow hL]
  calc ∑' i : Fin (k + 1), μH[(k : ℝ)] ({x ∈ B | x i = u i} ∪ {x ∈ B | x i = u i + L})
      = ∑ i : Fin (k + 1), μH[(k : ℝ)] ({x ∈ B | x i = u i} ∪ {x ∈ B | x i = u i + L}) := tsum_fintype _
    _ ≤ ∑ i : Fin (k + 1), ((((k + 1 : ℕ) ^ k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (L ^ k) +
          (((k + 1 : ℕ) ^ k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (L ^ k)) :=
        Finset.sum_le_sum fun i _ => (measure_union_le _ _).trans (add_le_add (hface i _) (hface i _))
    _ = ((2 * (k + 1) * (k + 1) ^ k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (L ^ k) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

private lemma essentialBoundary_subset_frontier {k : ℕ} (Ω : Set (Space k)) :
    essentialBoundary Ω ⊆ frontier Ω := by
  intro x ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr, hrε, hvol⟩ := h₁ ε hε
    have hpos : 0 < volume (Ω ∩ Metric.ball x r) := by
      refine lt_of_lt_of_le ?_ hvol
      exact ENNReal.mul_pos (ENNReal.coe_pos.mpr hc₁).ne' (Metric.measure_ball_pos volume x hr).ne'
    have hne : (Ω ∩ Metric.ball x r).Nonempty := nonempty_of_measure_ne_zero hpos.ne'
    obtain ⟨y, hyΩ, hyB⟩ := hne
    exact ⟨y, hyΩ, (Metric.mem_ball'.mp hyB).trans hrε⟩
  · intro hxint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
    obtain ⟨r, hr, hrε, hvol⟩ := h₂ ε hε
    have hemp : Ωᶜ ∩ Metric.ball x r = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hy hyB
      exact hy (interior_subset (hball (Metric.ball_subset_ball hrε.le hyB)))
    rw [hemp, measure_empty] at hvol
    have hpos : 0 < (c₂ : ℝ≥0∞) * volume (Metric.ball x r) :=
      ENNReal.mul_pos (ENNReal.coe_pos.mpr hc₂).ne' (Metric.measure_ball_pos volume x hr).ne'
    exact absurd hvol (not_le_of_gt hpos)

-- =========================================================================
-- Part (2b): Counterexample in Space (n + 1) (dimension n + 2 >= 2)
-- =========================================================================

noncomputable section Counterexample

private def a (m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (m + 3)

private def M (n m : ℕ) : ℕ := 2 ^ ((m + 1) * (n + 2))

private def s (n m : ℕ) : ℝ := a m / (M n m : ℝ)

private def ρ (n m : ℕ) : ℝ := a m / (4 * ((M n m : ℝ) ^ (n + 2)))

private def base (n m : ℕ) (i : Fin (n + 2)) : ℝ := if i = 0 then 3 * a m else 0

private def lo (n m : ℕ) (α : Fin (n + 2) → Fin (M n m)) (i : Fin (n + 2)) : ℝ :=
  base n m i + (α i : ℝ) * s n m

private def ctr (n m : ℕ) (α : Fin (n + 2) → Fin (M n m)) (i : Fin (n + 2)) : ℝ :=
  lo n m α i + s n m / 2

private def Q0 (n : ℕ) : Set (Space (n + 1)) := {x | ∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1}
private def Q0c (n : ℕ) : Set (Space (n + 1)) := {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
private def U0 (n : ℕ) : Set (Space (n + 1)) := {x | ∀ i, x i ∈ Set.Ioo (-2 : ℝ) 2}

private def Qm (n m : ℕ) : Set (Space (n + 1)) :=
  {x | ∀ i, x i ∈ Set.Icc (base n m i) (base n m i + a m)}

private def Cm (n m : ℕ) (α : Fin (n + 2) → Fin (M n m)) : Set (Space (n + 1)) :=
  {x | ∀ i, x i ∈ Set.Icc (lo n m α i) (lo n m α i + s n m)}

private def Km (n m : ℕ) (α : Fin (n + 2) → Fin (M n m)) : Set (Space (n + 1)) :=
  {x | ∀ i, x i ∈ Set.Icc (ctr n m α i - ρ n m) (ctr n m α i + ρ n m)}

private abbrev Idx (n : ℕ) := Σ m : ℕ, (Fin (n + 2) → Fin (M n m))

private def Kset (n : ℕ) : Set (Space (n + 1)) :=
  {0} ∪ ⋃ p : Idx n, Km n p.1 p.2

private def Ωset (n : ℕ) : Set (Space (n + 1)) := Q0 n \ Kset n

private def fBV (n : ℕ) : Space (n + 1) → ℝ := -((Ωset n).indicator 1)

private def qpt (n m : ℕ) (α : Fin (n + 2) → Fin (M n m)) : Space (n + 1) :=
  WithLp.toLp 2 (fun i => if i = 0 then ctr n m α 0 + ρ n m else ctr n m α i)

private lemma a_pos (m : ℕ) : 0 < a m := by unfold a; positivity

private lemma a_le (m : ℕ) : a m ≤ 1 / 8 := by
  unfold a
  have h : (2 : ℝ)⁻¹ ^ (m + 3) ≤ (2 : ℝ)⁻¹ ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at h
  linarith

private lemma a_succ (m : ℕ) : a (m + 1) = a m / 2 := by
  unfold a
  rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ]
  ring

private lemma a_lt_half {k m : ℕ} (h : k < m) : 2 * a m ≤ a k := by
  have h1 : a m ≤ a (k + 1) := by
    unfold a
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [a_succ] at h1
  linarith

private lemma M_ge_four (n m : ℕ) : 4 ≤ M n m := by
  unfold M
  have h1 : 2 ≤ (m + 1) * (n + 2) := by nlinarith
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ ((m + 1) * (n + 2)) := Nat.pow_le_pow_right (by norm_num) h1

private lemma M_pos (n m : ℕ) : (0 : ℝ) < (M n m : ℝ) := by
  have := M_ge_four n m
  positivity

private lemma s_pos (n m : ℕ) : 0 < s n m := div_pos (a_pos m) (M_pos n m)

private lemma ρ_pos (n m : ℕ) : 0 < ρ n m := by
  unfold ρ
  have := a_pos m
  have := M_pos n m
  positivity

private lemma ρ_le_s_div_8 (n m : ℕ) : ρ n m ≤ s n m / 8 := by
  unfold ρ s
  have hM4 : (4 : ℝ) ≤ (M n m : ℝ) := by exact_mod_cast M_ge_four n m
  have hMpos : (0 : ℝ) < (M n m : ℝ) := by linarith
  have hpow : (4 : ℝ) * (M n m : ℝ) ≤ (M n m : ℝ) ^ (n + 2) := by
    calc (4 : ℝ) * (M n m : ℝ) ≤ (M n m : ℝ) * (M n m : ℝ) := by nlinarith
      _ = (M n m : ℝ) ^ 2 := by ring
      _ ≤ (M n m : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [div_div]
  refine div_le_div_of_nonneg_left (a_pos m).le (by positivity) ?_
  linarith

private lemma two_ρ_le_one (n m : ℕ) : 2 * ρ n m ≤ 1 := by
  have h1 := ρ_le_s_div_8 n m
  have h2 : s n m ≤ a m := div_le_self (a_pos m).le (by exact_mod_cast (by have := M_ge_four n m; omega : 1 ≤ M n m))
  have h3 := a_le m
  linarith

private lemma sum_term_bound (n m : ℕ) :
    ((M n m : ℝ) ^ (n + 2)) * (2 * ρ n m) ^ (n + 1) ≤ a m / 2 := by
  have h0 : 0 ≤ 2 * ρ n m := by linarith [ρ_pos n m]
  have h1 : 2 * ρ n m ≤ 1 := two_ρ_le_one n m
  have hpow : (2 * ρ n m) ^ (n + 1) ≤ 2 * ρ n m := by
    calc (2 * ρ n m) ^ (n + 1) ≤ (2 * ρ n m) ^ 1 := pow_le_pow_of_le_one h0 h1 (by omega)
      _ = 2 * ρ n m := pow_one _
  calc ((M n m : ℝ) ^ (n + 2)) * (2 * ρ n m) ^ (n + 1)
      ≤ ((M n m : ℝ) ^ (n + 2)) * (2 * ρ n m) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = a m / 2 := by
        unfold ρ
        have hMne : ((M n m : ℝ) ^ (n + 2)) ≠ 0 := (pow_pos (M_pos n m) _).ne'
        field_simp
        ring

private lemma Qm_subset_Q0 {n m : ℕ} : Qm n m ⊆ Q0 n := by
  intro x hx i
  rcases hx i with ⟨h1, h2⟩
  have ha := a_pos m
  have hale := a_le m
  by_cases hi : i = 0
  · subst hi; simp [base] at h1 h2; exact ⟨by linarith, by linarith⟩
  · simp [base, hi] at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma Cm_subset_Qm {n m : ℕ} (α : Fin (n + 2) → Fin (M n m)) :
    Cm n m α ⊆ Qm n m := by
  intro x hx i
  rcases hx i with ⟨h1, h2⟩
  have hs := s_pos n m
  have hMpos := M_pos n m
  have hα : (α i : ℝ) + 1 ≤ (M n m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (α i).isLt
  have hmul : ((α i : ℝ) + 1) * s n m ≤ a m := by
    unfold s
    rw [mul_div_assoc', div_le_iff₀ hMpos]
    nlinarith [a_pos m]
  simp only [lo] at h1 h2
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α i : ℕ)) hs.le], by linarith⟩

private lemma Km_subset_Cm {n m : ℕ} (α : Fin (n + 2) → Fin (M n m)) :
    Km n m α ⊆ Cm n m α := by
  intro x hx i
  rcases hx i with ⟨h1, h2⟩
  have hρ := ρ_le_s_div_8 n m
  have hs := s_pos n m
  simp only [ctr] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma Qm_disjoint {n m m' : ℕ} (hne : m ≠ m') : Disjoint (Qm n m) (Qm n m') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rcases hx 0 with ⟨h0l, h0r⟩
  rcases hx' 0 with ⟨h0l', h0r'⟩
  simp only [base, ↓reduceIte] at h0l h0r h0l' h0r'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := a_lt_half hlt; have := a_pos m; linarith
  · have := a_lt_half hgt; have := a_pos m'; linarith

private lemma Km_pairwise_disjoint (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun p : Idx n => Km n p.1 p.2) := by
  intro p q hpq
  by_cases hm : p.1 = q.1
  · rcases p with ⟨m, α⟩
    rcases q with ⟨m', β⟩
    dsimp at hm
    subst hm
    have hαβ : α ≠ β := fun h => hpq (by rw [h])
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
      by_contra hall; push Not at hall; exact hαβ (funext hall)
    rw [Function.onFun, Set.disjoint_left]
    intro x hxα hxβ
    rcases hxα i with ⟨h1l, h1r⟩
    rcases hxβ i with ⟨h2l, h2r⟩
    have hρ := ρ_le_s_div_8 n m
    have hs := s_pos n m
    simp only [ctr, lo] at h1l h1r h2l h2r
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hnat : (α i : ℝ) + 1 ≤ (β i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
      nlinarith
    · have hnat : (β i : ℝ) + 1 ≤ (α i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
      nlinarith
  · exact (Qm_disjoint hm).mono ((Km_subset_Cm p.2).trans (Cm_subset_Qm p.2))
      ((Km_subset_Cm q.2).trans (Cm_subset_Qm q.2))

private lemma Qm_eq_iUnion_Cm (n m : ℕ) :
    Qm n m = ⋃ α : Fin (n + 2) → Fin (M n m), Cm n m α := by
  ext x
  constructor
  · intro hx
    have hs := s_pos n m
    have hMpos := M_pos n m
    have hcoord : ∀ i : Fin (n + 2), ∃ k : Fin (M n m),
        x i ∈ Set.Icc (base n m i + (k : ℝ) * s n m) (base n m i + ((k : ℝ) + 1) * s n m) := by
      intro i
      rcases hx i with ⟨hxl, hxr⟩
      let q : ℝ := (x i - base n m i) / s n m
      have hq0 : 0 ≤ q := div_nonneg (by linarith) hs.le
      have hqM : q ≤ (M n m : ℝ) := by
        dsimp [q, s]
        rw [div_div_eq_mul_div, div_le_iff₀ (a_pos m)]
        nlinarith [a_pos m]
      by_cases htop : q = (M n m : ℝ)
      · refine ⟨⟨M n m - 1, by have := M_ge_four n m; omega⟩, ?_⟩
        have hM1 : ((M n m - 1 : ℕ) : ℝ) + 1 = (M n m : ℝ) := by
          have := M_ge_four n m
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hxi_eq : x i - base n m i = (M n m : ℝ) * s n m := by
          have := (div_eq_iff hs.ne').mp htop; linarith
        refine ⟨?_, ?_⟩ <;> nlinarith
      · have hqlt : q < (M n m : ℝ) := lt_of_le_of_ne hqM htop
        have hflt : Nat.floor q < M n m := (Nat.floor_lt hq0).mpr hqlt
        refine ⟨⟨Nat.floor q, hflt⟩, ?_⟩
        have h1 : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq0
        have h2 : q ≤ (Nat.floor q : ℝ) + 1 := (Nat.lt_floor_add_one q).le
        have h1' : (Nat.floor q : ℝ) * s n m ≤ x i - base n m i := (le_div_iff₀ hs).mp h1
        have h2' : x i - base n m i ≤ ((Nat.floor q : ℝ) + 1) * s n m := (div_le_iff₀ hs).mp h2
        exact ⟨by linarith, by linarith⟩
    choose α hα using hcoord
    refine mem_iUnion.mpr ⟨α, fun i => ?_⟩
    rcases hα i with ⟨h1, h2⟩
    simp only [lo]
    exact ⟨h1, by linarith⟩
  · intro hx
    obtain ⟨α, hα⟩ := mem_iUnion.mp hx
    exact Cm_subset_Qm α hα

private lemma isClosed_Km (n m : ℕ) (α : Fin (n + 2) → Fin (M n m)) : IsClosed (Km n m α) := by
  have heq : Km n m α = ⋂ i : Fin (n + 2),
      (fun x : Space (n + 1) => x i) ⁻¹' Set.Icc (ctr n m α i - ρ n m) (ctr n m α i + ρ n m) := by
    ext x; simp [Km]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

private lemma isOpen_Q0 (n : ℕ) : IsOpen (Q0 n) := by
  have heq : Q0 n = ⋂ i : Fin (n + 2), (fun x : Space (n + 1) => x i) ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    ext x; simp [Q0]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private lemma isOpen_U0 (n : ℕ) : IsOpen (U0 n) := by
  have heq : U0 n = ⋂ i : Fin (n + 2), (fun x : Space (n + 1) => x i) ⁻¹' Set.Ioo (-2 : ℝ) 2 := by
    ext x; simp [U0]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private lemma isClosed_Kset (n : ℕ) : IsClosed (Kset n) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
  have hcoord : ∃ i : Fin (n + 2), 0 < |x i| := by
    by_contra h
    push Not at h
    apply hx0
    ext i
    exact abs_nonpos_iff.mp (h i)
  obtain ⟨i₀, hi₀⟩ := hcoord
  have hlim : ∃ N : ℕ, 4 * a N < |x i₀| / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x i₀|)
    refine ⟨N, ?_⟩
    have h1 : 1 / |x i₀| < (2 : ℝ) ^ N := hN.trans (by exact_mod_cast Nat.lt_two_pow_self)
    have h2 : 1 < (2 : ℝ) ^ N * |x i₀| := (div_lt_iff₀ hi₀).mp h1
    unfold a
    rw [pow_add, inv_pow, inv_pow]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [show (4 : ℝ) * (((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ 3)⁻¹) = (2 : ℝ)⁻¹ / (2 : ℝ) ^ N by ring]
    rw [div_lt_iff₀ hpow_pos]
    linarith
  obtain ⟨N, hN⟩ := hlim
  let F : Set (Space (n + 1)) := {0} ∪ ⋃ m : Fin N, ⋃ α : Fin (n + 2) → Fin (M n m), Km n m α
  have hF_closed : IsClosed F :=
    isClosed_singleton.union (isClosed_iUnion_of_finite fun m =>
      isClosed_iUnion_of_finite fun α => isClosed_Km n m α)
  have hxF : x ∉ F := by
    intro h
    rcases h with rfl | hmem
    · exact hx0 rfl
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hmem
      obtain ⟨α, hα⟩ := mem_iUnion.mp hm
      exact hx (Or.inr (mem_iUnion.mpr ⟨⟨m.val, α⟩, hα⟩))
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hF_closed.isOpen_compl x hxF
  refine ⟨min ε₁ (|x i₀| / 2), lt_min hε₁ (half_pos hi₀), fun y hy => ?_⟩
  intro hyK
  rcases hyK with rfl | hyU
  · exact hball₁ (Metric.ball_subset_ball (min_le_left _ _) hy) (Or.inl rfl)
  · obtain ⟨⟨m, α⟩, hα⟩ := mem_iUnion.mp hyU
    by_cases hm : m < N
    · exact hball₁ (Metric.ball_subset_ball (min_le_left _ _) hy)
        (Or.inr (mem_iUnion.mpr ⟨⟨m, hm⟩, mem_iUnion.mpr ⟨α, hα⟩⟩))
    · have hyQ : y ∈ Qm n m := Cm_subset_Qm α (Km_subset_Cm α hα)
      rcases hyQ i₀ with ⟨hy1, hy2⟩
      have h4 : |y i₀| ≤ 4 * a m := by
        by_cases h0 : i₀ = 0
        · subst h0; simp [base] at hy1 hy2; rw [abs_of_nonneg (by linarith [a_pos m])]; linarith
        · simp [base, h0] at hy1 hy2; rw [abs_of_nonneg hy1]; linarith [a_pos m]
      have ham : a m ≤ a N := by
        unfold a; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hdist : |y i₀ - x i₀| < |x i₀| / 2 := by
        have h1 : |y i₀ - x i₀| ≤ dist y x := by
          simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i₀
        exact h1.trans_lt ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _))
      have habs : |x i₀| - |y i₀| ≤ |y i₀ - x i₀| := by
        have := abs_sub_abs_le_abs_sub (x i₀) (y i₀)
        simpa [abs_sub_comm] using this
      linarith

private lemma isOpen_Ωset (n : ℕ) : IsOpen (Ωset n) :=
  (isOpen_Q0 n).sdiff (isClosed_Kset n)

private lemma isBounded_U0 (n : ℕ) : Bornology.IsBounded (U0 n) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2 * (n + 2 : ℝ), fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin (n + 2), ‖x i‖ ^ 2 ≤ (n + 2 : ℝ) * 4 := by
    calc ∑ i : Fin (n + 2), ‖x i‖ ^ 2
        ≤ ∑ _i : Fin (n + 2), (4 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases hx i with ⟨h1, h2⟩
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith
      _ = (n + 2 : ℝ) * 4 := by simp
  calc Real.sqrt (∑ i : Fin (n + 2), ‖x i‖ ^ 2)
      ≤ Real.sqrt ((2 * (n + 2 : ℝ)) ^ 2) := by
        refine Real.sqrt_le_sqrt (hsum.trans ?_)
        have h1 : (1 : ℝ) ≤ (n + 2 : ℝ) := by norm_cast; omega
        nlinarith
    _ = 2 * (n + 2 : ℝ) := Real.sqrt_sq (by positivity)

private lemma isBounded_Ωset (n : ℕ) : Bornology.IsBounded (Ωset n) :=
  (isBounded_U0 n).subset fun x hx i => by
    rcases hx.1 i with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

private lemma closure_Ωset_subset_U0 (n : ℕ) : closure (Ωset n) ⊆ U0 n := by
  have hQ0c_closed : IsClosed (Q0c n) := by
    have heq : Q0c n = ⋂ i : Fin (n + 2), (fun x : Space (n + 1) => x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext x; simp [Q0c]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  have hsub : Ωset n ⊆ Q0c n := fun x hx i => Ioo_subset_Icc_self (hx.1 i)
  exact (closure_minimal hsub hQ0c_closed).trans fun x hx i => by
    rcases hx i with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

-- =========================================================================
-- Path connectedness of Ωset n
-- =========================================================================

private lemma mem_Ωset_of_x0_lt_zero {n : ℕ} {x : Space (n + 1)} (hxQ : x ∈ Q0 n) (h0 : x 0 < 0) :
    x ∈ Ωset n := by
  refine ⟨hxQ, ?_⟩
  rintro (rfl | hU)
  · simp at h0
  · obtain ⟨⟨m, α⟩, hα⟩ := mem_iUnion.mp hU
    rcases (Cm_subset_Qm α (Km_subset_Cm α hα)) 0 with ⟨h1, _⟩
    simp only [base, ↓reduceIte] at h1
    linarith [a_pos m]

private lemma mem_Ωset_of_x1_eq_three_quarters {n : ℕ} {x : Space (n + 1)} (hxQ : x ∈ Q0 n)
    (h1 : x 1 = 3 / 4) : x ∈ Ωset n := by
  refine ⟨hxQ, ?_⟩
  rintro (rfl | hU)
  · simp at h1; norm_num at h1
  · obtain ⟨⟨m, α⟩, hα⟩ := mem_iUnion.mp hU
    rcases (Cm_subset_Qm α (Km_subset_Cm α hα)) 1 with ⟨_, hQ2⟩
    have hne : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_ne_one.symm
    simp only [base, hne, ↓reduceIte, zero_add] at hQ2
    linarith [a_le m]

private lemma joinedIn_update {n : ℕ} (x : Space (n + 1)) (j : Fin (n + 2)) (c : ℝ)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      WithLp.toLp 2 (Function.update (WithLp.ofLp x) j ((1 - t) * x j + t * c)) ∈ Ωset n) :
    JoinedIn (Ωset n) x (WithLp.toLp 2 (Function.update (WithLp.ofLp x) j c)) := by
  let γ : unitInterval → Space (n + 1) :=
    fun t => WithLp.toLp 2 (Function.update (WithLp.ofLp x) j ((1 - (t : ℝ)) * x j + (t : ℝ) * c))
  have hcont : Continuous γ := by
    have h1 : Continuous (fun t : unitInterval => Function.update (WithLp.ofLp x) j ((1 - (t : ℝ)) * x j + (t : ℝ) * c)) := by
      rw [continuous_pi_iff]
      intro i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        fun_prop
      · simp only [Function.update_of_ne hi]
        exact continuous_const
    exact (lpCLE (n + 1)).symm.continuous.comp h1
  refine ⟨⟨⟨γ, hcont⟩, ?_, ?_⟩, fun t => hseg t.1 t.2⟩
  · ext i
    by_cases hi : i = j
    · subst hi; simp [γ]
    · simp [γ, Function.update_of_ne hi]
  · ext i
    by_cases hi : i = j
    · subst hi; simp [γ]
    · simp [γ, Function.update_of_ne hi]

private lemma isPathConnected_Ωset (n : ℕ) : IsPathConnected (Ωset n) := by
  let p0 : Space (n + 1) := EuclideanSpace.single 0 (-1 / 2)
  have hp0Q : p0 ∈ Q0 n := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp [p0, EuclideanSpace.single]; norm_num
    · simp [p0, EuclideanSpace.single, hi]
  have hp0 : p0 ∈ Ωset n := mem_Ωset_of_x0_lt_zero hp0Q (by simp [p0, EuclideanSpace.single]; norm_num)
  have hjoin_neg : ∀ x : Space (n + 1), x ∈ Q0 n → x 0 < 0 → JoinedIn (Ωset n) x p0 := by
    intro x hxQ hx0
    let γ : unitInterval → Space (n + 1) := fun t => (1 - (t : ℝ)) • x + (t : ℝ) • p0
    have hcont : Continuous γ := by fun_prop
    refine ⟨⟨⟨γ, hcont⟩, by simp [γ], by simp [γ]⟩, fun t => ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine mem_Ωset_of_x0_lt_zero (fun i => ?_) ?_
    · rcases hxQ i with ⟨hxi1, hxi2⟩
      rcases hp0Q i with ⟨hpi1, hpi2⟩
      change (1 - (t : ℝ)) * x i + (t : ℝ) * p0 i ∈ Set.Ioo (-1 : ℝ) 1
      exact ⟨convex_gt ht0 ht1 hxi1 hpi1, convex_lt ht0 ht1 hxi2 hpi2⟩
    · change (1 - (t : ℝ)) * x 0 + (t : ℝ) * p0 0 < 0
      have hp00 : p0 0 = -1 / 2 := by simp [p0, EuclideanSpace.single]
      rw [hp00]
      exact convex_lt ht0 ht1 hx0 (by norm_num)
  have hjoin_hi : ∀ x : Space (n + 1), x ∈ Q0 n → x 1 = 3 / 4 → JoinedIn (Ωset n) x p0 := by
    intro x hxQ hx1
    have h10 : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_ne_one.symm
    let y : Space (n + 1) := WithLp.toLp 2 (Function.update (WithLp.ofLp x) 0 (-1 / 2))
    have hxy : JoinedIn (Ωset n) x y := by
      refine joinedIn_update x 0 (-1 / 2) fun t ht => ?_
      refine mem_Ωset_of_x1_eq_three_quarters (fun i => ?_) ?_
      · by_cases hi : i = 0
        · subst hi; simp only [Function.update_self]
          rcases hxQ 0 with ⟨h0l, h0r⟩
          exact ⟨convex_gt ht.1 ht.2 h0l (by norm_num), convex_lt ht.1 ht.2 h0r (by norm_num)⟩
        · simp only [Function.update_of_ne hi]; exact hxQ i
      · simp only [Function.update_of_ne h10]; exact hx1
    have hyQ : y ∈ Q0 n := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp [y]; norm_num
      · simp [y, Function.update_of_ne hi]; exact hxQ i
    exact hxy.trans (hjoin_neg y hyQ (by simp [y]; norm_num))
  have hjoin_clean : ∀ x : Space (n + 1), x ∈ Q0 n → 0 < x 0 →
      (∀ m, x 0 ∉ Set.Icc (3 * a m) (4 * a m)) → JoinedIn (Ωset n) x p0 := by
    intro x hxQ hx0 hclean
    have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
    let y : Space (n + 1) := WithLp.toLp 2 (Function.update (WithLp.ofLp x) 1 (3 / 4))
    have hxy : JoinedIn (Ωset n) x y := by
      refine joinedIn_update x 1 (3 / 4) fun t ht => ?_
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = 1
        · subst hi; simp only [Function.update_self]
          rcases hxQ 1 with ⟨h1l, h1r⟩
          exact ⟨convex_gt ht.1 ht.2 h1l (by norm_num), convex_lt ht.1 ht.2 h1r (by norm_num)⟩
        · simp only [Function.update_of_ne hi]; exact hxQ i
      · rintro (hz | hU)
        · have : x 0 = 0 := by
            have := congr_arg (fun z : Space (n + 1) => z 0) hz
            simpa [Function.update_of_ne h01] using this
          linarith
        · obtain ⟨⟨m, α⟩, hα⟩ := mem_iUnion.mp hU
          rcases (Cm_subset_Qm α (Km_subset_Cm α hα)) 0 with ⟨hQ1, hQ2⟩
          simp only [base, ↓reduceIte, Function.update_of_ne h01] at hQ1 hQ2
          exact hclean m ⟨hQ1, by linarith⟩
    have hyQ : y ∈ Q0 n := by
      intro i
      by_cases hi : i = 1
      · subst hi; simp [y]; norm_num
      · simp [y, Function.update_of_ne hi]; exact hxQ i
    exact hxy.trans (hjoin_hi y hyQ (by simp [y]))
  have h5a_clean : ∀ m k, 5 * a m ∉ Set.Icc (3 * a k) (4 * a k) := by
    intro m k ⟨hk1, hk2⟩
    by_cases hmk : m = k
    · subst hmk; linarith [a_pos m]
    · rcases lt_or_gt_of_ne hmk with hlt | hgt
      · have := a_lt_half hlt; have := a_pos m; linarith
      · have := a_lt_half hgt; have := a_pos k; linarith
  have h5a_lt_one : ∀ m, 5 * a m < 1 := fun m => by linarith [a_le m]
  have hjoin_escape0 : ∀ (m : ℕ) (y : Space (n + 1)) (j : Fin (n + 2)),
      j ≠ 0 → y ∈ Q0 n → y 0 ∈ Set.Icc (3 * a m) (4 * a m) →
      (∀ z : Space (n + 1), z j = y j → ∀ β, z ∉ Km n m β) →
      JoinedIn (Ωset n) y p0 := by
    intro m y j hj0 hyQ ⟨hy0l, hy0r⟩ havoid
    let z : Space (n + 1) := WithLp.toLp 2 (Function.update (WithLp.ofLp y) 0 (5 * a m))
    have hyz : JoinedIn (Ωset n) y z := by
      refine joinedIn_update y 0 (5 * a m) fun t ht => ?_
      have hw0_lo : 3 * a m ≤ (1 - t) * y 0 + t * (5 * a m) := by nlinarith [ht.1, ht.2, a_pos m]
      have hw0_hi : (1 - t) * y 0 + t * (5 * a m) ≤ 5 * a m := by nlinarith [ht.1, ht.2, a_pos m]
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = 0
        · subst hi; simp only [Function.update_self]
          exact ⟨by linarith [a_pos m], by linarith [h5a_lt_one m]⟩
        · simp only [Function.update_of_ne hi]; exact hyQ i
      · rintro (hz0 | hU)
        · have : (1 - t) * y 0 + t * (5 * a m) = 0 := by
            have := congr_arg (fun w : Space (n + 1) => w 0) hz0
            simpa using this
          linarith [a_pos m]
        · obtain ⟨⟨k, β⟩, hβ⟩ := mem_iUnion.mp hU
          by_cases hkm : k = m
          · subst hkm
            exact havoid _ (by simp [Function.update_of_ne hj0]) β hβ
          · rcases (Cm_subset_Qm β (Km_subset_Cm β hβ)) 0 with ⟨hQ1, hQ2⟩
            simp only [base, ↓reduceIte, Function.update_self] at hQ1 hQ2
            rcases lt_or_gt_of_ne hkm with hlt | hgt
            · have := a_lt_half hlt; have := a_pos m; linarith
            · have := a_lt_half hgt; have := a_pos k; linarith
    have hzQ : z ∈ Q0 n := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp [z]; exact ⟨by linarith [a_pos m], h5a_lt_one m⟩
      · simp [z, Function.update_of_ne hi]; exact hyQ i
    exact hyz.trans (hjoin_clean z hzQ (by simp [z]; linarith [a_pos m]) (by simpa [z] using h5a_clean m))
  refine ⟨p0, hp0, fun x hx => ?_⟩
  have hxQ : x ∈ Q0 n := hx.1
  symm
  by_cases hx0_neg : x 0 < 0
  · exact hjoin_neg x hxQ hx0_neg
  · push Not at hx0_neg
    rcases eq_or_lt_of_le hx0_neg with hx0_zero | hx0_pos
    · let y : Space (n + 1) := WithLp.toLp 2 (Function.update (WithLp.ofLp x) 0 (-1 / 2))
      have hxy : JoinedIn (Ωset n) x y := by
        refine joinedIn_update x 0 (-1 / 2) fun t ht => ?_
        by_cases ht0 : t = 0
        · subst ht0
          convert hx using 1
          ext i
          by_cases hi : i = 0
          · subst hi; simp
          · simp [Function.update_of_ne hi]
        · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          refine mem_Ωset_of_x0_lt_zero (fun i => ?_) ?_
          · by_cases hi : i = 0
            · subst hi; simp only [Function.update_self, ← hx0_zero]
              exact ⟨by linarith [ht.2], by linarith⟩
            · simp only [Function.update_of_ne hi]; exact hxQ i
          · simp only [Function.update_self, ← hx0_zero]; linarith
      have hyQ : y ∈ Q0 n := by
        intro i
        by_cases hi : i = 0
        · subst hi; simp [y]; norm_num
        · simp [y, Function.update_of_ne hi]; exact hxQ i
      exact hxy.trans (hjoin_neg y hyQ (by simp [y]; norm_num))
    · by_cases hband : ∃ m, x 0 ∈ Set.Icc (3 * a m) (4 * a m)
      · obtain ⟨m, hm⟩ := hband
        by_cases hxQm : x ∈ Qm n m
        · rw [Qm_eq_iUnion_Cm] at hxQm
          obtain ⟨α, hxC⟩ := mem_iUnion.mp hxQm
          have hxnotK : x ∉ Km n m α := fun h => hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨m, α⟩, h⟩))
          have hcoord : ∃ j : Fin (n + 2),
              x j < ctr n m α j - ρ n m ∨ ctr n m α j + ρ n m < x j := by
            by_contra hall
            push Not at hall
            exact hxnotK fun j => hall j
          obtain ⟨j, hj⟩ := hcoord
          let b : ℝ := if x j < ctr n m α j - ρ n m then lo n m α j else lo n m α j + s n m
          have hb_grid : ∃ k : ℕ, b = base n m j + (k : ℝ) * s n m := by
            by_cases hlt : x j < ctr n m α j - ρ n m
            · exact ⟨α j, by simp [b, hlt, lo]⟩
            · exact ⟨(α j : ℕ) + 1, by simp [b, hlt, lo]; ring⟩
          have hgrid_avoid : ∀ z : Space (n + 1), z j = b → ∀ β, z ∉ Km n m β := by
            intro z hzj β hβ
            obtain ⟨k, hk⟩ := hb_grid
            rcases hβ j with ⟨h1l, h1r⟩
            have hρ := ρ_le_s_div_8 n m
            have hs := s_pos n m
            simp only [ctr, lo] at h1l h1r
            rw [hzj, hk] at h1l h1r
            rcases le_or_gt k (β j : ℕ) with hle | hgt
            · have : (k : ℝ) ≤ (β j : ℝ) := by exact_mod_cast hle
              nlinarith
            · have : (β j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              nlinarith
          have hb_mem : b ∈ Set.Icc (lo n m α j) (lo n m α j + s n m) := by
            by_cases hlt : x j < ctr n m α j - ρ n m
            · simp only [b, if_pos hlt, mem_Icc]; exact ⟨le_rfl, by linarith [s_pos n m]⟩
            · simp only [b, if_neg hlt, mem_Icc]; exact ⟨by linarith [s_pos n m], le_rfl⟩
          let y : Space (n + 1) := WithLp.toLp 2 (Function.update (WithLp.ofLp x) j b)
          have hxy : JoinedIn (Ωset n) x y := by
            refine joinedIn_update x j b fun t ht => ?_
            let w : Space (n + 1) := WithLp.toLp 2 (Function.update (WithLp.ofLp x) j ((1 - t) * x j + t * b))
            have hwC : w ∈ Cm n m α := by
              intro i
              rcases eq_or_ne i j with rfl | hi
              · rcases hxC i with ⟨hx1, hx2⟩
                rcases hb_mem with ⟨hb1, hb2⟩
                simp only [w, Function.update_self, mem_Icc]
                exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
              · simp only [w, Function.update_of_ne hi]
                exact hxC i
            have hw_not_K : w ∉ Km n m α := by
              intro hK
              rcases hK j with ⟨hKj1, hKj2⟩
              have hρ := ρ_le_s_div_8 n m
              have hs := s_pos n m
              rcases hj with hlt | hgt
              · have hb_eq : b = lo n m α j := if_pos hlt
                have h1 : b < ctr n m α j - ρ n m := by rw [hb_eq]; simp only [ctr]; linarith
                have h2 : (1 - t) * x j + t * b < ctr n m α j - ρ n m := convex_lt ht.1 ht.2 hlt h1
                have h3 : ctr n m α j - ρ n m ≤ (1 - t) * x j + t * b := by simpa [w] using hKj1
                linarith
              · have hnotlt : ¬ (x j < ctr n m α j - ρ n m) := by linarith [ρ_pos n m]
                have hb_eq : b = lo n m α j + s n m := if_neg hnotlt
                have h1 : ctr n m α j + ρ n m < b := by rw [hb_eq]; simp only [ctr]; linarith
                have h2 : ctr n m α j + ρ n m < (1 - t) * x j + t * b := convex_gt ht.1 ht.2 hgt h1
                have h3 : (1 - t) * x j + t * b ≤ ctr n m α j + ρ n m := by simpa [w] using hKj2
                linarith
            refine ⟨Qm_subset_Q0 (Cm_subset_Qm α hwC), ?_⟩
            rintro (hw0 | hU)
            · rcases (Cm_subset_Qm α hwC) 0 with ⟨h0l, _⟩
              have h0zero : w 0 = 0 := by
                have := congr_arg (fun z : Space (n + 1) => z 0) hw0
                simpa [w] using this
              rw [h0zero] at h0l; simp [base] at h0l; linarith [a_pos m]
            · obtain ⟨⟨k, β⟩, hβ⟩ := mem_iUnion.mp hU
              by_cases hkm : k = m
              · subst k
                by_cases hβα : β = α
                · subst β; exact hw_not_K hβ
                · obtain ⟨i, hi⟩ : ∃ i, β i ≠ α i := by
                    by_contra hall; push Not at hall; exact hβα (funext hall)
                  rcases hwC i with ⟨h1l, h1r⟩
                  rcases hβ i with ⟨h2l, h2r⟩
                  have hρ := ρ_le_s_div_8 n m
                  have hs := s_pos n m
                  simp only [ctr, lo] at h1l h1r h2l h2r
                  rcases lt_or_gt_of_ne hi with hlt | hgt
                  · have : (β i : ℝ) + 1 ≤ (α i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
                    nlinarith
                  · have : (α i : ℝ) + 1 ≤ (β i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
                    nlinarith
              · exact Set.disjoint_left.mp (Qm_disjoint hkm) (Cm_subset_Qm β (Km_subset_Cm β hβ)) (Cm_subset_Qm α hwC)
          have hyC : y ∈ Cm n m α := by
            intro i
            rcases eq_or_ne i j with rfl | hi
            · simpa [y] using hb_mem
            · simp only [y, Function.update_of_ne hi]; exact hxC i
          have hyQ : y ∈ Q0 n := Qm_subset_Q0 (Cm_subset_Qm α hyC)
          have hy0 : y 0 ∈ Set.Icc (3 * a m) (4 * a m) := by
            rcases (Cm_subset_Qm α hyC) 0 with ⟨h0l, h0r⟩
            simp only [base, ↓reduceIte] at h0l h0r
            exact ⟨h0l, by linarith⟩
          by_cases hj0 : j = 0
          · subst j
            have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
            let z : Space (n + 1) := WithLp.toLp 2 (Function.update (WithLp.ofLp y) 1 (3 / 4))
            have hyz : JoinedIn (Ωset n) y z := by
              refine joinedIn_update y 1 (3 / 4) fun t ht => ?_
              refine ⟨fun i => ?_, ?_⟩
              · by_cases hi : i = 1
                · subst hi; simp only [Function.update_self]
                  rcases hyQ 1 with ⟨h1l, h1r⟩
                  exact ⟨convex_gt ht.1 ht.2 h1l (by norm_num), convex_lt ht.1 ht.2 h1r (by norm_num)⟩
                · simp only [Function.update_of_ne hi]; exact hyQ i
              · rintro (hz0 | hU)
                · have : y 0 = 0 := by
                    have := congr_arg (fun w : Space (n + 1) => w 0) hz0
                    simpa [Function.update_of_ne h01] using this
                  linarith [hy0.1, a_pos m]
                · obtain ⟨⟨k, β⟩, hβ⟩ := mem_iUnion.mp hU
                  by_cases hkm : k = m
                  · subst k
                    exact hgrid_avoid _ (by simp [y]) β hβ
                  · rcases (Cm_subset_Qm β (Km_subset_Cm β hβ)) 0 with ⟨hQ1, hQ2⟩
                    simp only [base, ↓reduceIte, Function.update_of_ne h01] at hQ1 hQ2
                    rcases lt_or_gt_of_ne hkm with hlt | hgt
                    · have := a_lt_half hlt; have := a_pos m; linarith [hy0.2]
                    · have := a_lt_half hgt; have := a_pos k; linarith [hy0.1]
            have hzQ : z ∈ Q0 n := by
              intro i
              by_cases hi : i = 1
              · subst hi; simp [z]; norm_num
              · simp [z, Function.update_of_ne hi]; exact hyQ i
            exact (hxy.trans hyz).trans (hjoin_hi z hzQ (by simp [z]))
          · exact hxy.trans (hjoin_escape0 m y j hj0 hyQ hy0 fun z hzj => hgrid_avoid z (by simpa [y] using hzj))
        · have hcoord : ∃ j : Fin (n + 2), x j ∉ Set.Icc (base n m j) (base n m j + a m) := by
            by_contra hall; push Not at hall; exact hxQm hall
          obtain ⟨j, hj⟩ := hcoord
          have hj0 : j ≠ 0 := by
            rintro rfl
            apply hj
            simp only [base, ↓reduceIte]
            exact ⟨hm.1, by linarith [hm.2]⟩
          exact hjoin_escape0 m x j hj0 hxQ hm fun z hzj β hβ =>
            hj (by rw [← hzj]; exact (Cm_subset_Qm β (Km_subset_Cm β hβ)) j)
      · push Not at hband
        exact hjoin_clean x hxQ hx0_pos hband

-- =========================================================================
-- qpt n m α ∈ essentialBoundary (Ωset n)
-- =========================================================================

private lemma qpt_mem_essentialBoundary (n m : ℕ) (α : Fin (n + 2) → Fin (M n m)) :
    qpt n m α ∈ essentialBoundary (Ωset n) := by
  let q := qpt n m α
  let R0_lin : Space (n + 1) ≃ₗ[ℝ] Space (n + 1) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then -x 0 else x i)
      invFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then -x 0 else x i)
      left_inv := fun x => by ext i; by_cases hi : i = 0 <;> simp [hi]
      right_inv := fun x => by ext i; by_cases hi : i = 0 <;> simp [hi]
      map_add' := fun x y => by ext i; by_cases hi : i = 0 <;> simp [hi]; ring
      map_smul' := fun c x => by ext i; by_cases hi : i = 0 <;> simp [hi] }
  let R0 : Space (n + 1) ≃ₗᵢ[ℝ] Space (n + 1) :=
    { R0_lin with
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = 0 <;> simp [R0_lin, hi] }
  let cvec : Space (n + 1) := WithLp.toLp 2 (fun i => if i = 0 then 2 * q 0 else 0)
  let R : Space (n + 1) → Space (n + 1) := fun x => cvec + R0 x
  have hR_mp : MeasurePreserving R volume volume :=
    (measurePreserving_add_left volume cvec).comp R0.measurePreserving
  have hR_coord : ∀ x i, R x i = if i = 0 then 2 * q 0 - x 0 else x i := by
    intro x i
    by_cases hi : i = 0
    · subst hi
      have hc : cvec 0 = 2 * q 0 := by simp [cvec]
      have hr : (R0 x) 0 = -x 0 := by simp [R0, R0_lin]
      change cvec 0 + (R0 x) 0 = _
      rw [hc, hr]; simp only [↓reduceIte]; ring
    · have hc : cvec i = 0 := by simp [cvec, hi]
      have hr : (R0 x) i = x i := by simp [R0, R0_lin, hi]
      change cvec i + (R0 x) i = _
      rw [hc, hr, zero_add]; simp [hi]
  have hR_dist : ∀ x, dist (R x) q = dist x q := by
    intro x
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hR_coord x i]
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, Real.dist_eq]
      have : 2 * q 0 - x 0 - q 0 = -(x 0 - q 0) := by ring
      rw [this, abs_neg]
    · simp [hi]
  have hboth : ∀ r : ℝ, 0 < r → r < ρ n m →
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * volume (Metric.ball q r) ≤ volume (Ωset n ∩ Metric.ball q r) ∧
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * volume (Metric.ball q r) ≤ volume ((Ωset n)ᶜ ∩ Metric.ball q r) := by
    intro r hr hrρ
    let Bpos : Set (Space (n + 1)) := {x ∈ Metric.ball q r | q 0 < x 0}
    let Bneg : Set (Space (n + 1)) := {x ∈ Metric.ball q r | x 0 < q 0}
    let H : Set (Space (n + 1)) := {x : Space (n + 1) | x 0 = q 0}
    have hBpos_meas : MeasurableSet Bpos :=
      measurableSet_ball.inter (measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ 0).measurable)
    have hR_pre : R ⁻¹' Bpos = Bneg := by
      ext x
      simp only [mem_preimage, Bpos, Bneg, mem_ofPred_eq, Metric.mem_ball, hR_dist, hR_coord, ↓reduceIte]
      constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩)
    have hvol_eq : volume Bneg = volume Bpos := by
      rw [← hR_pre, hR_mp.measure_preimage hBpos_meas.nullMeasurableSet]
    have hcover : Metric.ball q r ⊆ Bpos ∪ Bneg ∪ H := by
      intro x hx
      rcases lt_trichotomy (x 0) (q 0) with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hx, hlt⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inl ⟨hx, hgt⟩)
    have hvol_ball : volume (Metric.ball q r) ≤ 2 * volume Bpos := by
      calc volume (Metric.ball q r)
          ≤ volume (Bpos ∪ Bneg ∪ H) := measure_mono hcover
        _ ≤ volume (Bpos ∪ Bneg) + volume H := measure_union_le _ _
        _ ≤ volume Bpos + volume Bneg + 0 := add_le_add (measure_union_le _ _) (le_of_eq (volume_hyperplane 0 (q 0)))
        _ = 2 * volume Bpos := by rw [hvol_eq, add_zero, two_mul]
    have hhalf_pos : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * volume (Metric.ball q r) ≤ volume Bpos := by
      calc ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * volume (Metric.ball q r)
          ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (2 * volume Bpos) := by gcongr
        _ = (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * 2) * volume Bpos := by ring
        _ = volume Bpos := by
            have hinv : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * 2 = 1 := by
              rw [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
              exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
            rw [hinv, one_mul]
    have hhalf_neg : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * volume (Metric.ball q r) ≤ volume Bneg := by
      rwa [hvol_eq]
    have hBpos_sub : Bpos ⊆ Ωset n ∩ Metric.ball q r := by
      intro x ⟨hxB, hxq⟩
      refine ⟨?_, hxB⟩
      have hρ := ρ_le_s_div_8 n m
      have hs := s_pos n m
      have hcoord_close : ∀ i, |x i - q i| < ρ n m := fun i =>
        (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - q) i : |x i - q i| ≤ dist x q).trans_lt
          ((Metric.mem_ball.mp hxB).trans hrρ)
      have hxC_strict : ∀ i, lo n m α i < x i ∧ x i < lo n m α i + s n m := by
        intro i
        have hc := abs_lt.mp (hcoord_close i)
        by_cases hi : i = 0
        · subst hi
          have hq0 : q 0 = ctr n m α 0 + ρ n m := by simp [q, qpt]
          rw [hq0] at hc hxq
          simp only [ctr] at hc hxq ⊢
          exact ⟨by linarith, by linarith⟩
        · have hqi : q i = ctr n m α i := by simp [q, qpt, hi]
          rw [hqi] at hc
          simp only [ctr] at hc ⊢
          exact ⟨by linarith, by linarith⟩
      have hxC : x ∈ Cm n m α := fun i => ⟨(hxC_strict i).1.le, (hxC_strict i).2.le⟩
      refine ⟨Qm_subset_Q0 (Cm_subset_Qm α hxC), ?_⟩
      rintro (rfl | hU)
      · rcases (Cm_subset_Qm α hxC) 0 with ⟨h0l, _⟩; simp [base] at h0l; linarith [a_pos m]
      · obtain ⟨⟨k, β⟩, hβ⟩ := mem_iUnion.mp hU
        by_cases hkm : k = m
        · subst k
          by_cases hβα : β = α
          · subst β
            have h0 := (hβ 0).2
            have hq0 : q 0 = ctr n m α 0 + ρ n m := by simp [q, qpt]
            linarith
          · obtain ⟨i, hi⟩ : ∃ i, β i ≠ α i := by
              by_contra hall; push Not at hall; exact hβα (funext hall)
            have h1 := hxC_strict i
            rcases Km_subset_Cm β hβ i with ⟨h2l, h2r⟩
            simp only [lo] at h1 h2l h2r
            rcases lt_or_gt_of_ne hi with hlt | hgt
            · have : (β i : ℝ) + 1 ≤ (α i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
              nlinarith
            · have : (α i : ℝ) + 1 ≤ (β i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
              nlinarith
        · exact Set.disjoint_left.mp (Qm_disjoint hkm) (Cm_subset_Qm β (Km_subset_Cm β hβ)) (Cm_subset_Qm α hxC)
    have hBneg_sub : Bneg ⊆ (Ωset n)ᶜ ∩ Metric.ball q r := by
      intro x ⟨hxB, hxq⟩
      refine ⟨?_, hxB⟩
      have hcoord_close : ∀ i, |x i - q i| < ρ n m := fun i =>
        (by simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - q) i : |x i - q i| ≤ dist x q).trans_lt
          ((Metric.mem_ball.mp hxB).trans hrρ)
      have hxK : x ∈ Km n m α := by
        intro i
        have hc := abs_lt.mp (hcoord_close i)
        by_cases hi : i = 0
        · subst hi
          have hq0 : q 0 = ctr n m α 0 + ρ n m := by simp [q, qpt]
          rw [hq0] at hc hxq
          exact ⟨by linarith [ρ_pos n m], by linarith⟩
        · have hqi : q i = ctr n m α i := by simp [q, qpt, hi]
          rw [hqi] at hc
          exact ⟨by linarith, by linarith⟩
      exact fun hxΩ => hxΩ.2 (Or.inr (mem_iUnion.mpr ⟨⟨m, α⟩, hxK⟩))
    exact ⟨hhalf_pos.trans (measure_mono hBpos_sub), hhalf_neg.trans (measure_mono hBneg_sub)⟩
  refine ⟨⟨2⁻¹, by norm_num, fun δ hδ => ?_⟩, ⟨2⁻¹, by norm_num, fun δ hδ => ?_⟩⟩
  · let r := min (δ / 2) (ρ n m / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (half_pos (ρ_pos n m))
    exact ⟨r, hr, (min_le_left _ _).trans_lt (half_lt_self hδ),
      (hboth r hr ((min_le_right _ _).trans_lt (half_lt_self (ρ_pos n m)))).1⟩
  · let r := min (δ / 2) (ρ n m / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (half_pos (ρ_pos n m))
    exact ⟨r, hr, (min_le_left _ _).trans_lt (half_lt_self hδ),
      (hboth r hr ((min_le_right _ _).trans_lt (half_lt_self (ρ_pos n m)))).2⟩

-- =========================================================================
-- Finite H^{n+1}(frontier Ωset n)
-- =========================================================================

private lemma frontier_Ωset_subset (n : ℕ) :
    frontier (Ωset n) ⊆ frontier (Q0c n) ∪ {0} ∪ ⋃ p : Idx n, frontier (Km n p.1 p.2) := by
  intro x ⟨hxcl, hxint⟩
  rw [(isOpen_Ωset n).interior_eq] at hxint
  have hQ0c_closed : IsClosed (Q0c n) := by
    have heq : Q0c n = ⋂ i : Fin (n + 2), (fun x : Space (n + 1) => x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext y; simp [Q0c]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  have hsubQ0c : Ωset n ⊆ Q0c n := fun y hy i => Ioo_subset_Icc_self (hy.1 i)
  have hxQ0c : x ∈ Q0c n := closure_minimal hsubQ0c hQ0c_closed hxcl
  by_cases hxQ0 : x ∈ Q0 n
  · have hxK : x ∈ Kset n := by
      by_contra hnot; exact hxint ⟨hxQ0, hnot⟩
    rcases hxK with rfl | hU
    · exact Or.inl (Or.inr rfl)
    · obtain ⟨p, hp⟩ := mem_iUnion.mp hU
      refine Or.inr (mem_iUnion.mpr ⟨p, ?_, ?_⟩)
      · exact subset_closure hp
      · intro hpint
        have hdisj : interior (Km n p.1 p.2) ∩ Ωset n = ∅ := by
          ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hy1 hy2
          exact hy2.2 (Or.inr (mem_iUnion.mpr ⟨p, interior_subset hy1⟩))
        have hnotcl : x ∉ closure (Ωset n) := by
          rw [_root_.mem_closure_iff]
          push Not
          exact ⟨interior (Km n p.1 p.2), isOpen_interior, hpint, hdisj⟩
        exact hnotcl hxcl
  · left; left
    refine ⟨subset_closure hxQ0c, ?_⟩
    intro hxintQ0c
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxintQ0c
    apply hxQ0
    intro i
    have hnorm_e : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      rw [PiLp.norm_single, norm_one]
    have h1 : x + (ε / 2) • EuclideanSpace.single i 1 ∈ Q0c n := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), hnorm_e, mul_one]
      linarith
    have h2 : x - (ε / 2) • EuclideanSpace.single i 1 ∈ Q0c n := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), hnorm_e, mul_one]
      linarith
    have h1i := (h1 i).2
    have h2i := (h2 i).1
    have hse : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp [EuclideanSpace.single]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hse, mul_one] at h1i h2i
    exact ⟨by linarith, by linarith⟩

private lemma hausdorff_singleton_zero (n : ℕ) :
    μH[(↑(n + 1) : ℝ)] ({0} : Set (Space (n + 1))) = 0 := by
  have hsub : ({0} : Set (Space (n + 1))) ⊆ frontier {x : Space (n + 1) | ∀ i, x i ∈ Set.Icc (0 : ℝ) (0 + 0)} := by
    have heq : {x : Space (n + 1) | ∀ i, x i ∈ Set.Icc (0 : ℝ) (0 + 0)} = {0} := by
      ext x
      simp only [add_zero, Set.Icc_self, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · intro h; ext i; exact h i
      · rintro rfl i; rfl
    rw [heq]
    intro x hx
    refine ⟨subset_closure hx, ?_⟩
    intro hxint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
    have hpt : x + (ε / 2) • EuclideanSpace.single 0 (1 : ℝ) ∈ ({0} : Set (Space (n + 1))) := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), PiLp.norm_single, norm_one, mul_one]
      linarith
    rw [mem_singleton_iff] at hx hpt
    rw [hx, zero_add] at hpt
    have h0 := congr_arg (fun y : Space (n + 1) => y 0) hpt
    simp [EuclideanSpace.single] at h0
    linarith
  have hle := (measure_mono hsub).trans (cube_frontier_hausdorff (k := n + 1) (fun _ => 0) 0 le_rfl)
  simp only [zero_pow (Nat.succ_ne_zero n), ENNReal.ofReal_zero, mul_zero] at hle
  exact le_antisymm hle zero_le

private lemma hausdorff_frontier_Ωset_lt_top (n : ℕ) :
    μH[(↑(n + 1) : ℝ)] (frontier (Ωset n)) < ⊤ := by
  let C : ℝ≥0∞ := ((2 * (n + 2) * (n + 2) ^ (n + 1) : ℕ) : ℝ≥0∞)
  have hQ0c_eq : Q0c n = {x : Space (n + 1) | ∀ i, x i ∈ Set.Icc ((-1 : ℝ)) ((-1 : ℝ) + 2)} := by
    have h : (-1 : ℝ) + 2 = 1 := by norm_num
    ext x; simp only [Q0c, h]
  have hQ0c : μH[(↑(n + 1) : ℝ)] (frontier (Q0c n)) ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := by
    rw [hQ0c_eq]
    exact cube_frontier_hausdorff (k := n + 1) (fun _ => -1) 2 (by norm_num)
  have h0 : μH[(↑(n + 1) : ℝ)] ({0} : Set (Space (n + 1))) = 0 := hausdorff_singleton_zero n
  have hKm : ∀ (m : ℕ) (α : Fin (n + 2) → Fin (M n m)),
      μH[(↑(n + 1) : ℝ)] (frontier (Km n m α)) ≤ C * ENNReal.ofReal ((2 * ρ n m) ^ (n + 1)) := by
    intro m α
    have h : ∀ i, ctr n m α i - ρ n m + 2 * ρ n m = ctr n m α i + ρ n m := fun i => by ring
    have heq : Km n m α = {x : Space (n + 1) | ∀ i, x i ∈ Set.Icc (ctr n m α i - ρ n m) ((ctr n m α i - ρ n m) + 2 * ρ n m)} := by
      ext x; simp only [Km, h]
    rw [heq]
    exact cube_frontier_hausdorff (k := n + 1) (fun i => ctr n m α i - ρ n m) (2 * ρ n m) (by linarith [ρ_pos n m])
  have hsum : ∑' p : Idx n, μH[(↑(n + 1) : ℝ)] (frontier (Km n p.1 p.2)) ≤ C * 2 := by
    rw [show (∑' p : Idx n, μH[(↑(n + 1) : ℝ)] (frontier (Km n p.1 p.2))) =
        ∑' m : ℕ, ∑' α : Fin (n + 2) → Fin (M n m), μH[(↑(n + 1) : ℝ)] (frontier (Km n m α)) from
      ENNReal.tsum_sigma (f := fun m (α : Fin (n + 2) → Fin (M n m)) =>
        μH[(↑(n + 1) : ℝ)] (frontier (Km n m α)))]
    calc ∑' m : ℕ, ∑' α : Fin (n + 2) → Fin (M n m), μH[(↑(n + 1) : ℝ)] (frontier (Km n m α))
        ≤ ∑' m : ℕ, ∑' _α : Fin (n + 2) → Fin (M n m), C * ENNReal.ofReal ((2 * ρ n m) ^ (n + 1)) :=
          ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun α => hKm m α
      _ = ∑' m : ℕ, C * ENNReal.ofReal (((M n m : ℝ) ^ (n + 2)) * (2 * ρ n m) ^ (n + 1)) := by
          refine tsum_congr fun m => ?_
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (M_pos n m).le,
            ENNReal.ofReal_natCast]
          push_cast; ring
      _ ≤ ∑' m : ℕ, C * ENNReal.ofReal (a m / 2) :=
          ENNReal.tsum_le_tsum fun m => by gcongr; exact sum_term_bound n m
      _ = C * ∑' m : ℕ, ENNReal.ofReal (a m / 2) := ENNReal.tsum_mul_left
      _ ≤ C * 2 := by
          gcongr
          have hgeom : ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ m) = 2 := by
            have h1 : ∀ m : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ m) = ((2 : ℝ≥0∞)⁻¹) ^ m := by
              intro m; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
            simp_rw [h1]
            rw [ENNReal.tsum_geometric]
            have : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
              rw [show (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ by rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)],
                ENNReal.add_sub_cancel_right (by norm_num)]
            rw [this, inv_inv]
          refine le_trans ?_ hgeom.le
          refine ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal ?_
          unfold a
          have h1 : (2 : ℝ)⁻¹ ^ (m + 3) ≤ (2 : ℝ)⁻¹ ^ m :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) m]
  have hle : μH[(↑(n + 1) : ℝ)] (frontier (Ωset n)) ≤
      C * ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) + C * 2 := by
    calc μH[(↑(n + 1) : ℝ)] (frontier (Ωset n))
        ≤ μH[(↑(n + 1) : ℝ)] (frontier (Q0c n) ∪ {0} ∪ ⋃ p : Idx n, frontier (Km n p.1 p.2)) :=
          measure_mono (frontier_Ωset_subset n)
      _ ≤ μH[(↑(n + 1) : ℝ)] (frontier (Q0c n) ∪ {0}) + μH[(↑(n + 1) : ℝ)] (⋃ p : Idx n, frontier (Km n p.1 p.2)) :=
          measure_union_le _ _
      _ ≤ (μH[(↑(n + 1) : ℝ)] (frontier (Q0c n)) + μH[(↑(n + 1) : ℝ)] {0}) +
          ∑' p : Idx n, μH[(↑(n + 1) : ℝ)] (frontier (Km n p.1 p.2)) :=
          add_le_add (measure_union_le _ _) (measure_iUnion_le _)
      _ ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) + C * 2 := by
          rw [h0, add_zero]
          exact add_le_add hQ0c hsum
  have hC_ne : C ≠ ⊤ := ENNReal.natCast_ne_top _
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hC_ne.lt_top ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top hC_ne.lt_top (by norm_num)⟩)

-- =========================================================================
-- Finite perimeter and InBV (fBV n) (U0 n)
-- =========================================================================

private lemma perimeter_Ωset_lt_top (n : ℕ) : perimeter (Ωset n) (U0 n) < ⊤ := by
  let B : ℝ := 2 * (n + 2 : ℝ) * ((2 : ℝ) ^ (n + 1) + 2)
  have hbound : ∀ (φ : Space (n + 1) → Space (n + 1)),
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U0 n → (∀ x, ‖φ x‖ ≤ 1) →
      |∫ x in U0 n, (Ωset n).indicator 1 x * divergence φ x| ≤ B := by
    intro φ hφ _ _ hφb
    have hdiv_cont : Continuous (divergence φ) := by
      unfold divergence
      refine continuous_finsetSum _ fun i _ => ?_
      exact (PiLp.continuous_apply 2 _ i).comp ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have h12 : (-1 : ℝ) + 2 = 1 := by norm_num
    have hQ0c_eq : Q0c n = {x : Space (n + 1) | ∀ i, x i ∈ Set.Icc ((-1 : ℝ)) ((-1 : ℝ) + 2)} := by
      ext x; simp only [Q0c, h12]
    have hQ0_eq : Q0 n = {x : Space (n + 1) | ∀ i, x i ∈ Set.Ioo ((-1 : ℝ)) ((-1 : ℝ) + 2)} := by
      ext x; simp only [Q0, h12]
    have hQ0c_compact : IsCompact (Q0c n) := by
      have hQ0c_closed : IsClosed (Q0c n) := by
        have heq : Q0c n = ⋂ i : Fin (n + 2), (fun x : Space (n + 1) => x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
          ext y; simp [Q0c]
        rw [heq]
        exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
      exact Metric.isCompact_of_isClosed_isBounded hQ0c_closed
        ((isBounded_U0 n).subset fun x hx i => by rcases hx i with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
    have hdiv_int_Q0c : IntegrableOn (divergence φ) (Q0c n) volume :=
      hdiv_cont.continuousOn.integrableOn_compact hQ0c_compact
    have hΩ_sub_U0 : Ωset n ⊆ U0 n := fun x hx i => by
      rcases hx.1 i with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    have hΩ_meas : MeasurableSet (Ωset n) := (isOpen_Ωset n).measurableSet
    have hint_Ω : ∫ x in U0 n, (Ωset n).indicator 1 x * divergence φ x = ∫ x in Ωset n, divergence φ x := by
      have h1 : ∀ x, (Ωset n).indicator (1 : Space (n + 1) → ℝ) x * divergence φ x =
          (Ωset n).indicator (divergence φ) x := by
        intro x; by_cases hx : x ∈ Ωset n <;> simp [hx]
      simp_rw [h1]
      rw [setIntegral_indicator hΩ_meas, Set.inter_eq_right.mpr hΩ_sub_U0]
    rw [hint_Ω]
    let Kbig : Set (Space (n + 1)) := ⋃ p : Idx n, Km n p.1 p.2
    have hKbig_meas : MeasurableSet Kbig := MeasurableSet.iUnion fun p => (isClosed_Km n p.1 p.2).measurableSet
    have hKbig_sub : Kbig ⊆ Q0 n := by
      intro x hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact Qm_subset_Q0 (Cm_subset_Qm p.2 (Km_subset_Cm p.2 hp))
    have hQ0_int : ∫ x in Q0 n, divergence φ x = ∫ x in Q0c n, divergence φ x := by
      refine setIntegral_congr_set ?_
      have hsub : Q0 n ⊆ Q0c n := fun x hx i => Ioo_subset_Icc_self (hx i)
      have hnull : volume (Q0c n \ Q0 n) = 0 := by
        rw [hQ0c_eq, hQ0_eq]; exact cube_Ioo_diff_null (fun _ => -1) 2
      exact Filter.EventuallyEq.symm (MeasureTheory.ae_eq_set.mpr ⟨hnull, by simp [Set.sdiff_eq_empty.mpr hsub]⟩)
    have hΩ_union : (Ωset n ∪ Kbig : Set (Space (n + 1))) =ᵐ[volume] Q0 n := by
      have h1 : Ωset n ∪ Kbig ⊆ Q0 n := Set.union_subset (fun x hx => hx.1) hKbig_sub
      have h2 : Q0 n \ (Ωset n ∪ Kbig) ⊆ ({0} : Set (Space (n + 1))) := by
        intro x ⟨hxQ, hnot⟩
        simp only [mem_union, not_or] at hnot
        by_contra hx0
        refine hnot.1 ⟨hxQ, ?_⟩
        rintro (rfl | hU)
        · exact hx0 rfl
        · exact hnot.2 hU
      have hnull : volume (Q0 n \ (Ωset n ∪ Kbig)) = 0 :=
        measure_mono_null h2 (by simp)
      exact MeasureTheory.ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr h1], hnull⟩
    have hdisj_ΩK : Disjoint (Ωset n) Kbig := by
      rw [Set.disjoint_left]
      intro x hxΩ hxK
      exact hxΩ.2 (Or.inr hxK)
    have hdiv_int_Q0 : IntegrableOn (divergence φ) (Q0 n) volume :=
      hdiv_int_Q0c.mono_set fun x hx i => Ioo_subset_Icc_self (hx i)
    have hsplit : ∫ x in Q0c n, divergence φ x = (∫ x in Ωset n, divergence φ x) + ∫ x in Kbig, divergence φ x := by
      rw [← hQ0_int, ← setIntegral_congr_set hΩ_union,
        setIntegral_union hdisj_ΩK hKbig_meas (hdiv_int_Q0.mono_set fun x hx => hx.1) (hdiv_int_Q0.mono_set hKbig_sub)]
    have hKbig_int : ∫ x in Kbig, divergence φ x = ∑' p : Idx n, ∫ x in Km n p.1 p.2, divergence φ x :=
      MeasureTheory.integral_iUnion (fun p => (isClosed_Km n p.1 p.2).measurableSet)
        (Km_pairwise_disjoint n) (hdiv_int_Q0.mono_set hKbig_sub)
    have hterm : ∀ p : Idx n, |∫ x in Km n p.1 p.2, divergence φ x| ≤
        2 * (n + 2 : ℝ) * (2 * ρ n p.1) ^ (n + 1) := by
      intro p
      have hring : ∀ i, ctr n p.1 p.2 i - ρ n p.1 + 2 * ρ n p.1 = ctr n p.1 p.2 i + ρ n p.1 := fun i => by ring
      have heq : Km n p.1 p.2 = {x : Space (n + 1) | ∀ i, x i ∈ Set.Icc (ctr n p.1 p.2 i - ρ n p.1)
          ((ctr n p.1 p.2 i - ρ n p.1) + 2 * ρ n p.1)} := by
        ext x; simp only [Km, hring]
      rw [heq]
      have h := cube_div_bound (k := n + 1) φ hφ hφb (fun i => ctr n p.1 p.2 i - ρ n p.1) (2 * ρ n p.1) (by linarith [ρ_pos n p.1])
      have hcast : (↑(n + 1) + 1 : ℝ) = (n + 2 : ℝ) := by push_cast; ring
      rwa [hcast] at h
    have hQ0c_bd : |∫ x in Q0c n, divergence φ x| ≤ 2 * (n + 2 : ℝ) * (2 : ℝ) ^ (n + 1) := by
      rw [hQ0c_eq]
      have h := cube_div_bound (k := n + 1) φ hφ hφb (fun _ => -1) 2 (by norm_num)
      have hcast : (↑(n + 1) + 1 : ℝ) = (n + 2 : ℝ) := by push_cast; ring
      rwa [hcast] at h
    have hsumm_m : Summable (fun m : ℕ => 2 * (n + 2 : ℝ) * (a m / 2)) := by
      have h1 : Summable (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 : Summable (fun m : ℕ => 2 * (n + 2 : ℝ) * (((2 : ℝ)⁻¹ ^ 3 * ((2 : ℝ)⁻¹) ^ m) / 2)) :=
        ((h1.mul_left _).div_const _).mul_left _
      refine h2.congr fun m => ?_
      simp [a, pow_add, mul_comm]
    have hnonneg_p : ∀ p : Idx n, 0 ≤ 2 * (n + 2 : ℝ) * (2 * ρ n p.1) ^ (n + 1) := fun p => by
      have := ρ_pos n p.1; positivity
    have hsumm_upper : Summable (fun p : Idx n => 2 * (n + 2 : ℝ) * (2 * ρ n p.1) ^ (n + 1)) := by
      change Summable (fun p : (m : ℕ) × (Fin (n + 2) → Fin (M n m)) => 2 * (n + 2 : ℝ) * (2 * ρ n p.1) ^ (n + 1))
      rw [summable_sigma_of_nonneg hnonneg_p]
      refine ⟨fun m => summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
      refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun b => hnonneg_p ⟨m, b⟩) (fun m => ?_) hsumm_m
      rw [tsum_fintype]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      nlinarith [sum_term_bound n m]
    have hsumm_abs : Summable (fun p : Idx n => |∫ x in Km n p.1 p.2, divergence φ x|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm hsumm_upper
    have hKbig_bd : |∫ x in Kbig, divergence φ x| ≤ 2 * (n + 2 : ℝ) * 2 := by
      rw [hKbig_int]
      calc |∑' p : Idx n, ∫ x in Km n p.1 p.2, divergence φ x|
          = ‖∑' p : Idx n, ∫ x in Km n p.1 p.2, divergence φ x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' p : Idx n, ‖∫ x in Km n p.1 p.2, divergence φ x‖ := norm_tsum_le_tsum_norm hsumm_abs
        _ = ∑' p : Idx n, |∫ x in Km n p.1 p.2, divergence φ x| := by simp only [Real.norm_eq_abs]
        _ ≤ ∑' p : Idx n, 2 * (n + 2 : ℝ) * (2 * ρ n p.1) ^ (n + 1) :=
            hsumm_abs.tsum_le_tsum hterm hsumm_upper
        _ = ∑' m : ℕ, ∑' _α : Fin (n + 2) → Fin (M n m), 2 * (n + 2 : ℝ) * (2 * ρ n m) ^ (n + 1) :=
            hsumm_upper.tsum_sigma
        _ ≤ ∑' m : ℕ, 2 * (n + 2 : ℝ) * (a m / 2) := by
            refine Summable.tsum_le_tsum (fun m => ?_) ?_ hsumm_m
            · rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow]
              nlinarith [sum_term_bound n m]
            · exact ((summable_sigma_of_nonneg hnonneg_p).mp hsumm_upper).2
        _ ≤ 2 * (n + 2 : ℝ) * 2 := by
            rw [tsum_mul_left]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hgeom : ∑' m : ℕ, ((2 : ℝ)⁻¹) ^ m = 2 := by
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
            refine le_trans ?_ hgeom.le
            refine Summable.tsum_le_tsum (fun m => ?_) ?_ (summable_geometric_of_lt_one (by norm_num) (by norm_num))
            · unfold a
              have h1 : (2 : ℝ)⁻¹ ^ (m + 3) ≤ (2 : ℝ)⁻¹ ^ m :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) m]
            · have h1 : Summable (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
              exact ((h1.mul_left ((2 : ℝ)⁻¹ ^ 3)).div_const 2).congr fun m => by
                simp [a, pow_add, mul_comm]
    have hΩ_eq : ∫ x in Ωset n, divergence φ x = (∫ x in Q0c n, divergence φ x) - ∫ x in Kbig, divergence φ x := by
      linarith
    rw [hΩ_eq]
    have := abs_sub (∫ x in Q0c n, divergence φ x) (∫ x in Kbig, divergence φ x)
    linarith [hQ0c_bd, hKbig_bd]
  unfold perimeter bvTotalVariation
  have hle : (⨆ (φ : Space (n + 1) → Space (n + 1)) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ)
      (_ : tsupport φ ⊆ U0 n) (_ : ∀ x, ‖φ x‖ ≤ 1),
      ENNReal.ofReal |∫ x in U0 n, (Ωset n).indicator 1 x * divergence φ x|) ≤ ENNReal.ofReal B := by
    refine iSup_le fun φ => iSup_le fun hφ => iSup_le fun hsupp => iSup_le fun htsupp => iSup_le fun hφb => ?_
    exact ENNReal.ofReal_le_ofReal (hbound φ hφ hsupp htsupp hφb)
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma inBV_fBV (n : ℕ) : InBV (fBV n) (U0 n) := by
  constructor
  · have hvol : volume (U0 n) < ⊤ := by
      have hsub : U0 n ⊆ {x : Space (n + 1) | ∀ i, x i ∈ Set.Icc (-2 : ℝ) ((-2 : ℝ) + 4)} := by
        intro x hx i; rcases hx i with ⟨h1, h2⟩; exact ⟨h1.le, by linarith⟩
      refine lt_of_le_of_lt (measure_mono hsub) ?_
      rw [cube_volume (k := n + 1) (fun _ => -2) 4 (by norm_num)]
      exact ENNReal.ofReal_lt_top
    have hmeas : AEStronglyMeasurable (fBV n) (volume.restrict (U0 n)) := by
      have h1 : Measurable (fBV n) := (measurable_const.indicator (isOpen_Ωset n).measurableSet).neg
      exact h1.aestronglyMeasurable
    have hbd : ∀ᵐ x ∂(volume.restrict (U0 n)), ‖fBV n x‖ ≤ 1 := by
      refine Filter.Eventually.of_forall fun x => ?_
      unfold fBV
      by_cases hx : x ∈ Ωset n <;> simp [hx]
    exact IntegrableOn.of_bound hvol hmeas 1 hbd
  · have heq : bvTotalVariation (fBV n) (U0 n) = perimeter (Ωset n) (U0 n) := by
      unfold perimeter bvTotalVariation fBV
      refine iSup_congr fun φ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => ?_
      have : (fun x => -((Ωset n).indicator (1 : Space (n + 1) → ℝ) x) * divergence φ x) =
          fun x => -((Ωset n).indicator 1 x * divergence φ x) := by ext x; ring
      simp only [Pi.neg_apply, this, integral_neg, abs_neg]
    rw [heq]
    exact perimeter_Ωset_lt_top n

-- =========================================================================
-- Lower bound on Ωset n ∩ thickening r (essentialBoundary (Ωset n))
-- =========================================================================

private lemma lower_bound_Ωset (n : ℕ) :
    ∀ M_bd : ℝ≥0∞, M_bd < ⊤ →
      ∀ C : ℝ≥0, ∀ δ : ℝ, 0 < δ →
        ∃ r : ℝ, 0 < r ∧ r < δ ∧
          (C : ℝ≥0∞) * ENNReal.ofReal r * M_bd <
            μH[(↑(n + 2) : ℝ)] (Ωset n ∩ thickening r (essentialBoundary (Ωset n))) := by
  intro M_bd hMlt C δ hδ
  let mval : ℝ≥0 := M_bd.toNNReal
  have hM_eq : M_bd = (mval : ℝ≥0∞) := (ENNReal.coe_toNNReal hMlt.ne).symm
  let rm : ℕ → ℝ := fun m => 2 * (n + 2 : ℝ) * s n m
  have hrm_pos : ∀ m, 0 < rm m := fun m => by dsimp [rm]; have := s_pos n m; positivity
  have hvol_lb : ∀ m, ENNReal.ofReal ((a m) ^ (n + 2) / 2) ≤
      μH[(↑(n + 2) : ℝ)] (Ωset n ∩ thickening (rm m) (essentialBoundary (Ωset n))) := by
    intro m
    let T : Set (Space (n + 1)) := Qm n m \ ⋃ α : Fin (n + 2) → Fin (M n m), Km n m α
    have hT_sub : T ⊆ Ωset n ∩ thickening (rm m) (essentialBoundary (Ωset n)) := by
      intro x ⟨hxQ, hxnotK⟩
      refine ⟨⟨Qm_subset_Q0 hxQ, ?_⟩, ?_⟩
      · rintro (rfl | hU)
        · rcases hxQ 0 with ⟨h0l, _⟩; simp [base] at h0l; linarith [a_pos m]
        · obtain ⟨⟨k, β⟩, hβ⟩ := mem_iUnion.mp hU
          by_cases hkm : k = m
          · subst k; exact hxnotK (mem_iUnion.mpr ⟨β, hβ⟩)
          · exact Set.disjoint_left.mp (Qm_disjoint hkm) (Cm_subset_Qm β (Km_subset_Cm β hβ)) hxQ
      · rw [Qm_eq_iUnion_Cm] at hxQ
        obtain ⟨α, hxC⟩ := mem_iUnion.mp hxQ
        rw [Metric.mem_thickening_iff]
        refine ⟨qpt n m α, qpt_mem_essentialBoundary n m α, ?_⟩
        rw [EuclideanSpace.dist_eq]
        have hqC : qpt n m α ∈ Cm n m α := by
          intro i
          have hρ := ρ_le_s_div_8 n m
          have hs := s_pos n m
          by_cases hi : i = 0
          · subst hi; simp [qpt, ctr]; exact ⟨by linarith [ρ_pos n m], by linarith⟩
          · simp [qpt, ctr, hi]; exact ⟨by linarith, by linarith⟩
        have hsum : ∑ i : Fin (n + 2), dist (x i) (qpt n m α i) ^ 2 ≤ (n + 2 : ℝ) * (s n m) ^ 2 := by
          calc ∑ i : Fin (n + 2), dist (x i) (qpt n m α i) ^ 2
              ≤ ∑ _i : Fin (n + 2), (s n m) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                rcases hxC i with ⟨h1l, h1r⟩
                rcases hqC i with ⟨h2l, h2r⟩
                rw [Real.dist_eq, sq_abs]
                have hdiff : |x i - qpt n m α i| ≤ s n m := abs_le.mpr ⟨by linarith, by linarith⟩
                simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i - qpt n m α i)]) hdiff
            _ = (n + 2 : ℝ) * (s n m) ^ 2 := by simp
        have hsnm_nn : 0 ≤ (n + 2 : ℝ) * s n m := mul_nonneg (by positivity) (s_pos n m).le
        calc Real.sqrt (∑ i : Fin (n + 2), dist (x i) (qpt n m α i) ^ 2)
            ≤ Real.sqrt (((n + 2 : ℝ) * s n m) ^ 2) := by
              refine Real.sqrt_le_sqrt (hsum.trans ?_)
              have h1 : (1 : ℝ) ≤ (n + 2 : ℝ) := by norm_cast; omega
              nlinarith [sq_nonneg (s n m)]
          _ = (n + 2 : ℝ) * s n m := Real.sqrt_sq hsnm_nn
          _ < rm m := by dsimp [rm]; have := s_pos n m; nlinarith
    have hvol_Qm : volume (Qm n m) = ENNReal.ofReal ((a m) ^ (n + 2)) :=
      cube_volume (k := n + 1) (base n m) (a m) (a_pos m).le
    have hvol_Km_union : volume (⋃ α : Fin (n + 2) → Fin (M n m), Km n m α) ≤
        ENNReal.ofReal ((a m) ^ (n + 2) / 2) := by
      calc volume (⋃ α : Fin (n + 2) → Fin (M n m), Km n m α)
          ≤ ∑' α : Fin (n + 2) → Fin (M n m), volume (Km n m α) := measure_iUnion_le _
        _ = ∑ α : Fin (n + 2) → Fin (M n m), ENNReal.ofReal ((2 * ρ n m) ^ (n + 2)) := by
            rw [tsum_fintype]
            refine Finset.sum_congr rfl fun α _ => ?_
            have hring : ∀ i, ctr n m α i - ρ n m + 2 * ρ n m = ctr n m α i + ρ n m := fun i => by ring
            have heq : Km n m α = {x : Space (n + 1) | ∀ i, x i ∈ Set.Icc (ctr n m α i - ρ n m)
                ((ctr n m α i - ρ n m) + 2 * ρ n m)} := by
              ext x; simp only [Km, hring]
            rw [heq]
            exact cube_volume (k := n + 1) (fun i => ctr n m α i - ρ n m) (2 * ρ n m) (by linarith [ρ_pos n m])
        _ = ENNReal.ofReal (((M n m : ℝ) ^ (n + 2)) * (2 * ρ n m) ^ (n + 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (M_pos n m).le,
              ENNReal.ofReal_natCast]
            push_cast; rfl
        _ ≤ ENNReal.ofReal ((a m) ^ (n + 2) / 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : 2 * ρ n m ≤ s n m / 2 := by linarith [ρ_le_s_div_8 n m, s_pos n m]
            have h2 : (2 * ρ n m) ^ (n + 2) ≤ (s n m / 2) ^ (n + 2) :=
              pow_le_pow_left₀ (by linarith [ρ_pos n m]) h1 _
            have ha_nn : 0 ≤ (a m) ^ (n + 2) := pow_nonneg (a_pos m).le _
            calc ((M n m : ℝ) ^ (n + 2)) * (2 * ρ n m) ^ (n + 2)
                ≤ ((M n m : ℝ) ^ (n + 2)) * (s n m / 2) ^ (n + 2) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = ((M n m : ℝ) * (s n m / 2)) ^ (n + 2) := (mul_pow _ _ _).symm
              _ = (a m / 2) ^ (n + 2) := by
                  unfold s; congr 1; have hMne : (M n m : ℝ) ≠ 0 := (M_pos n m).ne'; field_simp
              _ = (a m) ^ (n + 2) / (2 : ℝ) ^ (n + 2) := div_pow _ _ _
              _ ≤ (a m) ^ (n + 2) / 2 := by
                  refine div_le_div_of_nonneg_left ha_nn (by norm_num) ?_
                  calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                    _ ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hvol_T : ENNReal.ofReal ((a m) ^ (n + 2) / 2) ≤ volume T := by
      have hunion : Qm n m ⊆ T ∪ ⋃ α : Fin (n + 2) → Fin (M n m), Km n m α := fun x hx =>
        by by_cases h : x ∈ ⋃ α, Km n m α; exact Or.inr h; exact Or.inl ⟨hx, h⟩
      have hadd : ENNReal.ofReal ((a m) ^ (n + 2)) ≤ volume T + ENNReal.ofReal ((a m) ^ (n + 2) / 2) := by
        calc ENNReal.ofReal ((a m) ^ (n + 2))
            = volume (Qm n m) := hvol_Qm.symm
          _ ≤ volume (T ∪ ⋃ α, Km n m α) := measure_mono hunion
          _ ≤ volume T + volume (⋃ α, Km n m α) := measure_union_le _ _
          _ ≤ volume T + ENNReal.ofReal ((a m) ^ (n + 2) / 2) := by gcongr
      have ha2_nn : 0 ≤ (a m) ^ (n + 2) / 2 := div_nonneg (pow_nonneg (a_pos m).le _) (by norm_num)
      have hsplit_a : ENNReal.ofReal ((a m) ^ (n + 2)) =
          ENNReal.ofReal ((a m) ^ (n + 2) / 2) + ENNReal.ofReal ((a m) ^ (n + 2) / 2) := by
        rw [← ENNReal.ofReal_add ha2_nn ha2_nn]
        congr 1; ring
      rw [hsplit_a] at hadd
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd
    exact hvol_T.trans ((volume_le_hausdorff T).trans (measure_mono hT_sub))
  have hratio : ∀ m : ℕ, 2 * (n + 2) ≤ m →
      (2 : ℝ) ^ (m - 2 * (n + 2)) / (4 * (n + 2 : ℝ)) ≤ (a m) ^ (n + 2) / 2 / rm m := by
    intro m hm
    have hexp : (m + 1) * (n + 2) = (m + 3) * (n + 1) + (m + 3 - 2 * (n + 2)) := by
      have hle : 2 * (n + 2) ≤ m + 3 := by omega
      zify [hle]
      ring
    have hpow_eq : (a m) ^ (n + 1) * (M n m : ℝ) = (2 : ℝ) ^ (m + 3 - 2 * (n + 2)) := by
      unfold a M
      rw [inv_pow, inv_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      rw [hexp, pow_add]
      field_simp
    have hge : (2 : ℝ) ^ (m - 2 * (n + 2)) ≤ (2 : ℝ) ^ (m + 3 - 2 * (n + 2)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hrm_eq : (a m) ^ (n + 2) / 2 / rm m = (a m) ^ (n + 1) * (M n m : ℝ) / (4 * (n + 2 : ℝ)) := by
      dsimp [rm]; unfold s
      have ha_ne : a m ≠ 0 := (a_pos m).ne'
      have hM_ne : (M n m : ℝ) ≠ 0 := (M_pos n m).ne'
      have hd_ne : (n + 2 : ℝ) ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
      norm_num
    rw [hrm_eq, hpow_eq]
    exact div_le_div_of_nonneg_right hge (by positivity)
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((C : ℝ) * (mval : ℝ) * (4 * (n + 2 : ℝ)))
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (2 * (n + 2 : ℝ) / δ)
  let m : ℕ := max (m₁ + 2 * (n + 2)) m₂
  refine ⟨rm m, hrm_pos m, ?_, ?_⟩
  · have hm2 : m₂ ≤ m := le_max_right _ _
    have h1 : 2 * (n + 2 : ℝ) / δ < (m : ℝ) := hm₂.trans_le (by exact_mod_cast hm2)
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (2 : ℝ) ^ m ≤ (M n m : ℝ) := by
      unfold M
      have : m ≤ (m + 1) * (n + 2) := by nlinarith
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
    have h4 : a m < 1 := by linarith [a_le m]
    dsimp [rm]; unfold s
    rw [mul_div_assoc', div_lt_iff₀ (M_pos n m)]
    have h5 : 2 * (n + 2 : ℝ) < δ * (M n m : ℝ) := by
      have := (div_lt_iff₀ hδ).mp (h1.trans_le (h2.trans h3))
      linarith
    nlinarith [a_pos m]
  · have hm_ge : 2 * (n + 2) ≤ m := by omega
    have hpow_gt : (C : ℝ) * (mval : ℝ) * (4 * (n + 2 : ℝ)) < (2 : ℝ) ^ (m - 2 * (n + 2)) := by
      have h1 : m₁ ≤ m - 2 * (n + 2) := by omega
      have h2 : (m₁ : ℝ) ≤ (m - 2 * (n + 2) : ℕ) := by exact_mod_cast h1
      have h3 : ((m - 2 * (n + 2) : ℕ) : ℝ) < (2 : ℝ) ^ (m - 2 * (n + 2)) := by
        exact_mod_cast Nat.lt_two_pow_self
      linarith
    have hlt_real : (C : ℝ) * rm m * (mval : ℝ) < (a m) ^ (n + 2) / 2 := by
      have h1 := hratio m hm_ge
      have h2 : (C : ℝ) * (mval : ℝ) < (2 : ℝ) ^ (m - 2 * (n + 2)) / (4 * (n + 2 : ℝ)) :=
        (lt_div_iff₀ (by positivity)).mpr hpow_gt
      have h3 : (C : ℝ) * (mval : ℝ) < (a m) ^ (n + 2) / 2 / rm m := h2.trans_le h1
      have h4 := (lt_div_iff₀ (hrm_pos m)).mp h3
      linarith
    have ha2_pos : 0 < (a m) ^ (n + 2) / 2 := div_pos (pow_pos (a_pos m) _) (by norm_num)
    have hCrm_nn : 0 ≤ (C : ℝ) * rm m := mul_nonneg C.coe_nonneg (hrm_pos m).le
    have hlt_enn : (C : ℝ≥0∞) * ENNReal.ofReal (rm m) * M_bd < ENNReal.ofReal ((a m) ^ (n + 2) / 2) := by
      rw [hM_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_mul hCrm_nn]
      exact (ENNReal.ofReal_lt_ofReal_iff ha2_pos).mpr hlt_real
    exact lt_of_lt_of_le hlt_enn (hvol_lb m)

private lemma part2b_bv (n : ℕ) :
    ∃ (U : Set (Space (n + 1))) (f : Space (n + 1) → ℝ) (a b : ℝ),
      IsOpen U ∧ Bornology.IsBounded U ∧ InBV f U ∧ a < b ∧
      ∀ t ∈ Set.Ioo a b,
        let Ω := {x ∈ U | f x < t}
        IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ closure Ω ⊆ U ∧
        μH[(↑(n + 1) : ℝ)] (frontier Ω) < ⊤ ∧
        perimeter Ω U < ⊤ ∧
        essentialBoundary Ω ⊆ frontier Ω ∧
        ∀ M : ℝ≥0∞, M < ⊤ →
          ∀ C : ℝ≥0, ∀ δ : ℝ, 0 < δ →
            ∃ r : ℝ, 0 < r ∧ r < δ ∧
              (C : ℝ≥0∞) * ENNReal.ofReal r * M <
                μH[(↑(n + 2) : ℝ)] (Ω ∩ thickening r (essentialBoundary Ω)) := by
  refine ⟨U0 n, fBV n, -1, 0, isOpen_U0 n, isBounded_U0 n, inBV_fBV n, by norm_num, fun t ht => ?_⟩
  have hsublevel : {x ∈ U0 n | fBV n x < t} = Ωset n := by
    ext x
    simp only [mem_ofPred_eq, fBV, Pi.neg_apply]
    constructor
    · rintro ⟨_, hlt⟩
      by_contra hnot
      simp only [Set.indicator_of_notMem hnot, neg_zero] at hlt
      linarith [ht.2]
    · intro hx
      refine ⟨fun i => by rcases hx.1 i with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩, ?_⟩
      simp only [Set.indicator_of_mem hx, Pi.one_apply]
      exact ht.1
  dsimp only
  rw [hsublevel]
  exact ⟨isOpen_Ωset n, (isPathConnected_Ωset n).isConnected, isBounded_Ωset n,
    closure_Ωset_subset_U0 n, hausdorff_frontier_Ωset_lt_top n,
    perimeter_Ωset_lt_top n, essentialBoundary_subset_frontier (Ωset n),
    lower_bound_Ωset n⟩

end Counterexample

end OMA.P_mo_380342_c3

theorem OMA.solution : type_of% @OMA.S_mo_380342_c3.main :=
  ⟨OMA.P_mo_380342_c3.part1_lipschitz,
   OMA.P_mo_380342_c3.part2a_dim1,
   OMA.P_mo_380342_c3.part2b_bv⟩
