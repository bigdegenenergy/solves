import OMAStatements.S_mo_218180_c3

/-!
Proof of `OMA.S_mo_218180_c3.main`.

The first-order oracle lower bound adapts the adversary-tree and corner-covering
argument of `mo-218180-c2` to smooth globally convex functions built from
squared positive-part bumps around each vertex so that both function values and
exact gradients (which are also global subgradients) agree with a common oracle
away from the hidden corner. The second part establishes global convexity of
every real matrix spectral-norm objective. The third part verifies the explicit
linear-size diagonal ternary 3-CNF reduction and its `[2, 3]` spectral-norm gap.
-/

open OMA.S_mo_218180_c3

namespace OMA.P_mo_218180_c3

section OracleLowerBound
noncomputable section

variable {n : ℕ}

def corner (x : Fin n → ℝ) : Vertex n :=
  fun i => decide (0 < x i)

def plane (w : Vertex n) (x : Fin n → ℝ) : ℝ :=
  1 - 2 * ∑ i : Fin n, (1 - vertex w i * x i)

lemma plane_sub (w : Vertex n) (x y : Fin n → ℝ) :
    plane w y - plane w x = ∑ i : Fin n, (2 * vertex w i) * (y i - x i) := by
  unfold plane
  have h1 : (∑ i : Fin n, (1 - vertex w i * x i)) -
      (∑ i : Fin n, (1 - vertex w i * y i)) =
      ∑ i : Fin n, vertex w i * (y i - x i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∑ i : Fin n, (2 * vertex w i) * (y i - x i) =
      2 * ∑ i : Fin n, vertex w i * (y i - x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

lemma hasGradAt_plane (w : Vertex n) (x : Fin n → ℝ) :
    HasGradAt (plane w) (fun i => 2 * vertex w i) x := by
  unfold HasGradAt
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin n, (2 * vertex w i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have hEq : plane w = fun y => plane w 0 + L y := by
    funext y
    have hL : L y = ∑ i : Fin n, (2 * vertex w i) * y i := by
      simp [L]
    have hsub := plane_sub w 0 y
    simp only [Pi.zero_apply, sub_zero] at hsub
    linarith
  rw [hEq]
  exact L.hasFDerivAt.const_add (plane w 0)

def phi (t : ℝ) : ℝ := (max 0 t) ^ 2

def dphi (t : ℝ) : ℝ := 2 * max 0 t

lemma phi_nonneg (t : ℝ) : 0 ≤ phi t := sq_nonneg _

lemma phi_subgrad (t s : ℝ) : phi t + dphi t * (s - t) ≤ phi s := by
  unfold phi dphi
  by_cases ht : 0 ≤ t
  · rw [max_eq_right ht]
    by_cases hs : 0 ≤ s
    · rw [max_eq_right hs]
      nlinarith [sq_nonneg (s - t)]
    · push Not at hs
      rw [max_eq_left hs.le]
      nlinarith
  · push Not at ht
    rw [max_eq_left ht.le]
    nlinarith [sq_nonneg (max 0 s)]

lemma hasDerivAt_phi (t : ℝ) : HasDerivAt phi (dphi t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : phi =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      simp [phi, max_eq_left hs.le]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
    have hd : dphi t = 0 := by simp [dphi, max_eq_left ht.le]
    rw [hd]
    exact h0.congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hmh : 0 ≤ max 0 h := le_max_left 0 h
    have hmle : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    simp only [phi, dphi, zero_add, max_self, mul_zero, smul_zero, sub_zero,
      Real.norm_eq_abs, sq]
    rw [abs_of_nonneg (mul_nonneg hmh hmh)]
    calc max 0 h * max 0 h ≤ |h| * |h| :=
          mul_le_mul hmle hmle hmh (abs_nonneg h)
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hEq : phi =ᶠ[nhds t] fun s => s ^ 2 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [phi, max_eq_right hs.le]
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa [pow_one] using hasDerivAt_pow 2 t
    have hd : dphi t = 2 * t := by simp [dphi, max_eq_right ht.le]
    rw [hd]
    exact hsq.congr_of_eventuallyEq hEq

def bump (w : Vertex n) (x : Fin n → ℝ) : ℝ := phi (plane w x)

def gradBump (w : Vertex n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => dphi (plane w x) * (2 * vertex w i)

lemma hasGradAt_bump (w : Vertex n) (x : Fin n → ℝ) :
    HasGradAt (bump w) (gradBump w x) x := by
  unfold HasGradAt bump gradBump
  have hc := (hasDerivAt_phi (plane w x)).comp_hasFDerivAt x (hasGradAt_plane w x)
  have hL : dphi (plane w x) •
      (∑ i : Fin n, (2 * vertex w i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) =
      ∑ i : Fin n, (dphi (plane w x) * (2 * vertex w i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  rw [hL] at hc
  exact hc

lemma bump_subgrad (w : Vertex n) (x y : Fin n → ℝ) :
    bump w x + ∑ i : Fin n, gradBump w x i * (y i - x i) ≤ bump w y := by
  have hsum : ∑ i : Fin n, gradBump w x i * (y i - x i) =
      dphi (plane w x) * (plane w y - plane w x) := by
    rw [plane_sub w x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold gradBump
    ring
  rw [hsum]
  exact phi_subgrad (plane w x) (plane w y)

def obj (c : ℝ) (v : Vertex n) (x : Fin n → ℝ) : ℝ :=
  (∑ w ∈ Finset.univ.erase v, bump w x) + (c - 1)

def gradObj (v : Vertex n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ w ∈ Finset.univ.erase v, gradBump w x i

lemma hasGradAt_obj (c : ℝ) (v : Vertex n) (x : Fin n → ℝ) :
    HasGradAt (obj c v) (gradObj v x) x := by
  unfold HasGradAt obj gradObj
  have hsum : HasFDerivAt (fun y => ∑ w ∈ Finset.univ.erase v, bump w y)
      (∑ w ∈ Finset.univ.erase v,
        ∑ i : Fin n, gradBump w x i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
    HasFDerivAt.fun_sum fun w _ => hasGradAt_bump w x
  have hadd := hsum.add_const (c - 1)
  have hL : (∑ w ∈ Finset.univ.erase v,
        ∑ i : Fin n, gradBump w x i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) =
      ∑ i : Fin n, (∑ w ∈ Finset.univ.erase v, gradBump w x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
  rw [hL] at hadd
  exact hadd

lemma subgrad_obj (c : ℝ) (v : Vertex n) (x : Fin n → ℝ) :
    IsSubgradientOn Set.univ (obj c v) x (gradObj v x) := by
  intro y _
  unfold obj gradObj
  have h1 : ∑ i : Fin n, (∑ w ∈ Finset.univ.erase v, gradBump w x i) * (y i - x i) =
      ∑ w ∈ Finset.univ.erase v, ∑ i : Fin n, gradBump w x i * (y i - x i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h1]
  have h2 : ∑ w ∈ Finset.univ.erase v, (bump w x + ∑ i : Fin n, gradBump w x i * (y i - x i)) ≤
      ∑ w ∈ Finset.univ.erase v, bump w y :=
    Finset.sum_le_sum fun w _ => bump_subgrad w x y
  rw [Finset.sum_add_distrib] at h2
  linarith

lemma convex_of_subgrad {g : (Fin n → ℝ) → ℝ} {sg : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsg : ∀ x, IsSubgradientOn Set.univ g x (sg x)) :
    ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  set z : Fin n → ℝ := a • x + b • y
  have hx := hsg z x (Set.mem_univ x)
  have hy := hsg z y (Set.mem_univ y)
  have hzero : a * (∑ i : Fin n, sg z i * (x i - z i)) +
      b * (∑ i : Fin n, sg z i * (y i - z i)) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : z i = a * x i + b * y i := by simp [z]
    have hlin : a * (x i - z i) + b * (y i - z i) = 0 := by
      rw [hz]
      calc a * (x i - (a * x i + b * y i)) + b * (y i - (a * x i + b * y i))
          = (1 - (a + b)) * (a * x i + b * y i) := by ring
        _ = 0 := by rw [hab]; ring
    calc a * (sg z i * (x i - z i)) + b * (sg z i * (y i - z i))
        = sg z i * (a * (x i - z i) + b * (y i - z i)) := by ring
      _ = 0 := by rw [hlin, mul_zero]
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  simp only [smul_eq_mul]
  calc g z = (a + b) * g z := by rw [hab, one_mul]
    _ = a * (g z + ∑ i : Fin n, sg z i * (x i - z i)) +
          b * (g z + ∑ i : Fin n, sg z i * (y i - z i)) -
          (a * ∑ i : Fin n, sg z i * (x i - z i) +
            b * ∑ i : Fin n, sg z i * (y i - z i)) := by ring
    _ ≤ a * g x + b * g y - 0 := by linarith
    _ = a * g x + b * g y := by ring

lemma off (w : Vertex n) (x : Fin n → ℝ) (hx : x ∈ cube n)
    (h : w ≠ corner x) : plane w x ≤ -1 := by
  have hn : ∀ j ∈ Finset.univ, 0 ≤ 1 - vertex w j * x j := by
    intro j _
    have hl : -1 ≤ x j := hx.1 j
    have hu : x j ≤ 1 := hx.2 j
    unfold vertex
    split <;> linarith
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have ht : vertex w i * x i ≤ 0 := by
    cases e : w i <;> simp [vertex, corner, e] at hi ⊢ <;> linarith
  unfold plane
  linarith [Finset.single_le_sum hn (Finset.mem_univ i)]

lemma bump_eq_zero_of_plane_le {w : Vertex n} {x : Fin n → ℝ} (h : plane w x ≤ 0) :
    bump w x = 0 := by
  simp [bump, phi, max_eq_left h]

lemma gradBump_eq_zero_of_plane_le {w : Vertex n} {x : Fin n → ℝ} (h : plane w x ≤ 0) (i : Fin n) :
    gradBump w x i = 0 := by
  simp [gradBump, dphi, max_eq_left h]

def commonObj (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ w : Vertex n, bump w x) + (c - 1)

def commonGrad (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ w : Vertex n, gradBump w x i

lemma common_val (c : ℝ) (x : ↥(cube n)) (v : Vertex n) (h : v ≠ corner x.val) :
    obj c v x.val = commonObj c x.val := by
  have hp : plane v x.val ≤ 0 := le_trans (off v x.val x.property h) (by norm_num)
  have hb : bump v x.val = 0 := bump_eq_zero_of_plane_le hp
  unfold obj commonObj
  have hs := Finset.add_sum_erase Finset.univ (fun w => bump w x.val) (Finset.mem_univ v)
  linarith

lemma common_grad (x : ↥(cube n)) (v : Vertex n) (h : v ≠ corner x.val) :
    gradObj v x.val = commonGrad x.val := by
  have hp : plane v x.val ≤ 0 := le_trans (off v x.val x.property h) (by norm_num)
  funext i
  have hg : gradBump v x.val i = 0 := gradBump_eq_zero_of_plane_le hp i
  unfold gradObj commonGrad
  have hs := Finset.add_sum_erase Finset.univ (fun w => gradBump w x.val i) (Finset.mem_univ v)
  linarith

lemma vertex_mem_cube (v : Vertex n) : vertex v ∈ cube n := by
  constructor <;> intro i <;> simp [vertex] <;> split <;> norm_num

lemma corner_vertex (v : Vertex n) : corner (vertex v) = v := by
  funext i
  cases e : v i <;> simp [corner, vertex, e]

lemma low (c : ℝ) (v : Vertex n) : obj c v (vertex v) < c := by
  have hx := vertex_mem_cube v
  have he := corner_vertex v
  have hsum : ∑ w ∈ Finset.univ.erase v, bump w (vertex v) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hne : w ≠ v := (Finset.mem_erase.mp hw).1
    have hp : plane w (vertex v) ≤ 0 :=
      le_trans (off w (vertex v) hx (by rwa [he])) (by norm_num)
    exact bump_eq_zero_of_plane_le hp
  unfold obj
  linarith

lemma high (c : ℝ) (v w : Vertex n) (h : w ≠ v) : c ≤ obj c v (vertex w) := by
  have hp : plane w (vertex w) = 1 := by
    have hz : ∀ i : Fin n, 1 - vertex w i * vertex w i = 0 := by
      intro i
      cases e : w i <;> norm_num [vertex, e]
    simp [plane, hz]
  have hbw : bump w (vertex w) = 1 := by
    simp [bump, phi, hp]
  have hmem : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨h, Finset.mem_univ w⟩
  have hge : bump w (vertex w) ≤ ∑ u ∈ Finset.univ.erase v, bump u (vertex w) :=
    Finset.single_le_sum (fun u _ => phi_nonneg (plane u (vertex w))) hmem
  unfold obj
  linarith

lemma valid_obj (c : ℝ) (v : Vertex n) : SmoothInstanceOK c (obj c v) (gradObj v) :=
  ⟨convex_of_subgrad (subgrad_obj c v), hasGradAt_obj c v, subgrad_obj c v, v, low c v⟩

lemma cover (c : ℝ) (t : FirstOrderTree n) (k : ℕ) :
    ∃ s : Finset (Vertex n), s.card ≤ k + 1 ∧
      ∀ v, (t.run (obj c v) (gradObj v)).1 = v →
        (t.run (obj c v) (gradObj v)).2 ≤ k → v ∈ s := by
  induction t generalizing k with
  | answer w =>
    refine ⟨{w}, by simp, ?_⟩
    intro v hv _
    exact Finset.mem_singleton.mpr (by simpa [FirstOrderTree.run] using hv.symm)
  | query x next ih =>
    cases k with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      intro v _ hk
      simp [FirstOrderTree.run] at hk
    | succ k =>
      obtain ⟨s, hs, hc⟩ := ih (commonObj c x.val) (commonGrad x.val) k
      refine ⟨insert (corner x.val) s, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs)
      intro v hv hk
      by_cases h : v = corner x.val
      · exact Finset.mem_insert.mpr (.inl h)
      have ev : obj c v x.val = commonObj c x.val := common_val c x v h
      have eg : gradObj v x.val = commonGrad x.val := common_grad x v h
      simp only [FirstOrderTree.run, ev, eg, Nat.succ_le_succ_iff] at hv hk
      exact Finset.mem_insert.mpr (.inr (hc v hv hk))

lemma part1 :
    ∀ (n : ℕ) (c : ℝ) (t : FirstOrderTree n),
      (∀ g sg, SmoothInstanceOK c g sg →
        (∀ w : Vertex n, g (vertex (t.run g sg).1) ≤ g (vertex w)) ∨
          g (vertex (t.run g sg).1) < c) →
      ∃ g sg, SmoothInstanceOK c g sg ∧ 2 ^ n - 1 ≤ (t.run g sg).2 := by
  intro n c t ht
  have correct (v : Vertex n) : (t.run (obj c v) (gradObj v)).1 = v := by
    by_contra h
    have hh := high c v _ h
    rcases ht _ _ (valid_obj c v) with hm | hl
    · exact (low c v).not_ge (hh.trans (hm v))
    · exact hl.not_ge hh
  by_cases h0 : 2 ^ n - 1 = (0 : ℕ)
  · let v : Vertex n := fun _ => false
    exact ⟨obj c v, gradObj v, valid_obj c v, by rw [h0]; exact Nat.zero_le _⟩
  by_contra hn
  obtain ⟨s, hs, hc⟩ := cover c t (2 ^ n - 2)
  have hall : Finset.univ ⊆ s := by
    intro v _
    apply hc v (correct v)
    have hlt : ¬ 2 ^ n - 1 ≤ (t.run (obj c v) (gradObj v)).2 :=
      fun le => hn ⟨_, _, valid_obj c v, le⟩
    omega
  have hcard : 2 ^ n ≤ s.card := by
    simpa [Vertex, Fintype.card_fun] using Finset.card_le_card hall
  omega

end
end OracleLowerBound

section SpectralNormConvex

lemma spectralNorm_add_le {m : ℕ} (B₁ B₂ : Matrix (Fin m) (Fin m) ℝ) :
    OMA.S_mo_218180_c3.spectralNorm (B₁ + B₂) ≤
      OMA.S_mo_218180_c3.spectralNorm B₁ + OMA.S_mo_218180_c3.spectralNorm B₂ := by
  unfold OMA.S_mo_218180_c3.spectralNorm
  have h : (Matrix.toEuclideanLin (B₁ + B₂)).toContinuousLinearMap =
      (Matrix.toEuclideanLin B₁).toContinuousLinearMap +
        (Matrix.toEuclideanLin B₂).toContinuousLinearMap := by
    ext v k
    simp [map_add]
  rw [h]
  exact norm_add_le _ _

lemma spectralNorm_smul {m : ℕ} (a : ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
    OMA.S_mo_218180_c3.spectralNorm (a • B) = |a| * OMA.S_mo_218180_c3.spectralNorm B := by
  unfold OMA.S_mo_218180_c3.spectralNorm
  have h : (Matrix.toEuclideanLin (a • B)).toContinuousLinearMap =
      a • (Matrix.toEuclideanLin B).toContinuousLinearMap := by
    ext v k
    simp [map_smul]
  rw [h, norm_smul, Real.norm_eq_abs]

lemma part2 :
    ∀ (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
        (M : Fin n → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ),
      ConvexOn ℝ Set.univ (SpectralObj A M) := by
  intro n A M
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  unfold SpectralObj
  have hlin : A + ∑ i : Fin n, (a • x + b • y) i • M i =
      a • (A + ∑ i : Fin n, x i • M i) + b • (A + ∑ i : Fin n, y i • M i) := by
    have hA : a • A + b • A = A := by
      rw [← add_smul, hab, one_smul]
    have hS : ∑ i : Fin n, (a • x + b • y) i • M i =
        a • (∑ i : Fin n, x i • M i) + b • (∑ i : Fin n, y i • M i) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [add_smul, smul_smul]
    rw [smul_add, smul_add, hS]
    calc A + (a • ∑ i : Fin n, x i • M i + b • ∑ i : Fin n, y i • M i)
        = (a • A + b • A) + (a • ∑ i : Fin n, x i • M i + b • ∑ i : Fin n, y i • M i) := by
          rw [hA]
      _ = (a • A + a • ∑ i : Fin n, x i • M i) + (b • A + b • ∑ i : Fin n, y i • M i) := by
          abel
  rw [hlin]
  have hle := spectralNorm_add_le
    (a • (A + ∑ i : Fin n, x i • M i)) (b • (A + ∑ i : Fin n, y i • M i))
  rw [spectralNorm_smul, spectralNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb] at hle
  simpa [smul_eq_mul] using hle

end SpectralNormConvex

section ThreeSATReduction

lemma toEuclideanLin_diagonal_apply {m : ℕ} (d : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    (Matrix.toEuclideanLin (Matrix.diagonal d) v) k = d k * v k := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

lemma spectralNorm_diagonal_le {m : ℕ} (d : Fin m → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hd : ∀ k, |d k| ≤ B) :
    OMA.S_mo_218180_c3.spectralNorm (Matrix.diagonal d) ≤ B := by
  unfold OMA.S_mo_218180_c3.spectralNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  have hsq : ‖(Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap v‖ ^ 2 ≤
      (B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    change ‖(Matrix.toEuclideanLin (Matrix.diagonal d) v) k‖ ^ 2 ≤ B ^ 2 * ‖v k‖ ^ 2
    rw [toEuclideanLin_diagonal_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
    have hdk : |d k| ^ 2 ≤ B ^ 2 := by
      have h1 := hd k
      have h2 := abs_nonneg (d k)
      nlinarith
    exact mul_le_mul_of_nonneg_right hdk (sq_nonneg _)
  have h1 : 0 ≤ ‖(Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap v‖ :=
    norm_nonneg _
  have h2 : 0 ≤ B * ‖v‖ := mul_nonneg hB (norm_nonneg v)
  nlinarith

lemma abs_le_spectralNorm_diagonal {m : ℕ} (d : Fin m → ℝ) (k : Fin m) :
    |d k| ≤ OMA.S_mo_218180_c3.spectralNorm (Matrix.diagonal d) := by
  unfold OMA.S_mo_218180_c3.spectralNorm
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single k (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : ‖((Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap e) k‖ ≤
      ‖(Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap e‖ :=
    PiLp.norm_apply_le _ k
  have h2 : ‖(Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap e‖ ≤
      ‖(Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap‖ * ‖e‖ :=
    ContinuousLinearMap.le_opNorm _ e
  have h3 : ((Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap e) k = d k := by
    change (Matrix.toEuclideanLin (Matrix.diagonal d) e) k = d k
    rw [toEuclideanLin_diagonal_apply]
    simp [e]
  rw [h3, Real.norm_eq_abs] at h1
  rw [he, mul_one] at h2
  exact h1.trans h2

lemma redADiag_ternary {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (k : Fin (2 * redDim numVars numClauses)) :
    (redADiag Φ k : ℝ) = -1 ∨ (redADiag Φ k : ℝ) = 0 ∨ (redADiag Φ k : ℝ) = 1 := by
  unfold redADiag
  split_ifs <;> norm_num

lemma redMDiag_ternary {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (i : Fin (redDim numVars numClauses)) (k : Fin (2 * redDim numVars numClauses)) :
    (redMDiag Φ i k : ℝ) = -1 ∨ (redMDiag Φ i k : ℝ) = 0 ∨ (redMDiag Φ i k : ℝ) = 1 := by
  unfold redMDiag
  dsimp only
  repeat (split_ifs <;> try norm_num)

lemma hasTernary_diagonal {m : ℕ} (d : Fin m → ℝ)
    (hd : ∀ k, d k = -1 ∨ d k = 0 ∨ d k = 1) :
    HasTernaryEntries (Matrix.diagonal d) := by
  intro i j
  by_cases h : i = j
  · subst h
    simpa [Matrix.diagonal] using hd i
  · right
    left
    simp [Matrix.diagonal, h]

lemma valid_red {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses) :
    ValidSpectralInstance (redA Φ) (redM Φ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Matrix.isSymm_diagonal _
  · exact hasTernary_diagonal _ (redADiag_ternary Φ)
  · intro i
    exact ⟨Matrix.isSymm_diagonal _, hasTernary_diagonal _ (redMDiag_ternary Φ i)⟩
  · refine ⟨1, by simp, by simp, fun i => ?_⟩
    exact ⟨fun k => (redMDiag Φ i k : ℝ), by simp [redM]⟩

def diagVal {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (y : Vertex (redDim numVars numClauses))
    (k : Fin (2 * redDim numVars numClauses)) : ℝ :=
  (redADiag Φ k : ℝ) + ∑ i : Fin (redDim numVars numClauses), vertex y i * (redMDiag Φ i k : ℝ)

lemma red_matrix_eq_diagonal {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (y : Vertex (redDim numVars numClauses)) :
    redA Φ + ∑ i : Fin (redDim numVars numClauses), vertex y i • redM Φ i =
      Matrix.diagonal (diagVal Φ y) := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [redA, redM, diagVal, Matrix.sum_apply, Matrix.diagonal]
  · simp [redA, redM, Matrix.sum_apply, Matrix.diagonal, h]

lemma spectralObj_red_eq {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (y : Vertex (redDim numVars numClauses)) :
    SpectralObj (redA Φ) (redM Φ) (vertex y) =
      OMA.S_mo_218180_c3.spectralNorm (Matrix.diagonal (diagVal Φ y)) := by
  unfold SpectralObj
  rw [red_matrix_eq_diagonal]

lemma sum_three_indicators {m : ℕ} (f : Fin m → ℝ) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ i : Fin m, f i * (if i = a ∨ i = b ∨ i = c then (1 : ℝ) else 0)) =
      f a + f b + f c := by
  have h1 : ∀ i : Fin m, f i * (if i = a ∨ i = b ∨ i = c then (1 : ℝ) else 0) =
      (if i = a then f i else 0) + (if i = b then f i else 0) + (if i = c then f i else 0) := by
    intro i
    by_cases ha : i = a
    · subst ha
      simp [hab, hac]
    · by_cases hb : i = b
      · subst hb
        simp [ha, hbc]
      · by_cases hc : i = c
        · subst hc
          simp [ha, hb]
        · simp [ha, hb, hc]
  simp [h1, Finset.sum_add_distrib]

lemma sum_two_indicators {m : ℕ} (f : Fin m → ℝ) (a b : Fin m) (hab : a ≠ b) (s : ℝ) :
    (∑ i : Fin m, f i * (if i = a then (1 : ℝ) else if i = b then s else 0)) =
      f a + f b * s := by
  have h1 : ∀ i : Fin m, f i * (if i = a then (1 : ℝ) else if i = b then s else 0) =
      (if i = a then f i else 0) + (if i = b then f i * s else 0) := by
    intro i
    by_cases ha : i = a
    · subst ha
      simp [hab]
    · by_cases hb : i = b
      · subst hb
        simp [ha]
      · simp [ha, hb]
  simp [h1, Finset.sum_add_distrib]

lemma diagVal_clause {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (y : Vertex (redDim numVars numClauses))
    (k : Fin (2 * redDim numVars numClauses)) (hk : k.1 < numClauses) :
    diagVal Φ y k = -1 +
      vertex y ⟨numVars + 3 * k.1, by dsimp [redDim]; omega⟩ +
      vertex y ⟨numVars + 3 * k.1 + 1, by dsimp [redDim]; omega⟩ +
      vertex y ⟨numVars + 3 * k.1 + 2, by dsimp [redDim]; omega⟩ := by
  let a : Fin (redDim numVars numClauses) := ⟨numVars + 3 * k.1, by dsimp [redDim]; omega⟩
  let b : Fin (redDim numVars numClauses) := ⟨numVars + 3 * k.1 + 1, by dsimp [redDim]; omega⟩
  let c : Fin (redDim numVars numClauses) := ⟨numVars + 3 * k.1 + 2, by dsimp [redDim]; omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
  unfold diagVal
  have hA : (redADiag Φ k : ℝ) = -1 := by simp [redADiag, hk]
  have hM : ∀ i : Fin (redDim numVars numClauses),
      (redMDiag Φ i k : ℝ) = if i = a ∨ i = b ∨ i = c then 1 else 0 := by
    intro i
    have hcond : (i.1 = numVars + 3 * k.1 ∨ i.1 = numVars + 3 * k.1 + 1 ∨
        i.1 = numVars + 3 * k.1 + 2) ↔ (i = a ∨ i = b ∨ i = c) := by
      simp [Fin.ext_iff, a, b, c]
    unfold redMDiag
    simp only [hk, ↓reduceIte, hcond]
    split_ifs <;> norm_num
  simp_rw [hA, hM]
  rw [sum_three_indicators (vertex y) a b c hab hac hbc]
  ring

lemma lit_sign_mul {numVars : ℕ} (α : Fin numVars → Bool) (lit : Literal numVars) :
    vertex α lit.1 * (if lit.2 then (-1 : ℝ) else 1) =
      -(if evalLiteral α lit then (1 : ℝ) else -1) := by
  unfold vertex evalLiteral
  cases h1 : α lit.1 <;> cases h2 : lit.2 <;> norm_num

lemma diagVal_copy_pos {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (y : Vertex (redDim numVars numClauses))
    (k : Fin (2 * redDim numVars numClauses))
    (hk1 : ¬ k.1 < numClauses) (hk2 : k.1 < 4 * numClauses) :
    let t := k.1 - numClauses
    let j : Fin numClauses := ⟨t / 3, by omega⟩
    let r : Fin 3 := ⟨t % 3, by omega⟩
    diagVal Φ y k = 1 +
      vertex y ⟨numVars + t, by dsimp [redDim]; omega⟩ -
      (if evalLiteral (fun i : Fin numVars => y (embedVar i)) (Φ j r) then 1 else -1) := by
  dsimp only
  set t := k.1 - numClauses
  set j : Fin numClauses := ⟨t / 3, by omega⟩
  set r : Fin 3 := ⟨t % 3, by omega⟩
  set lit := Φ j r
  let a : Fin (redDim numVars numClauses) := ⟨numVars + t, by dsimp [redDim]; omega⟩
  let b : Fin (redDim numVars numClauses) := embedVar lit.1
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    have hl := lit.1.2
    dsimp [a, b, embedVar] at this
    omega
  unfold diagVal
  have hA : (redADiag Φ k : ℝ) = 1 := by simp [redADiag, hk1, hk2]
  have hM : ∀ i : Fin (redDim numVars numClauses),
      (redMDiag Φ i k : ℝ) =
        if i = a then 1 else if i = b then (if lit.2 then -1 else 1) else 0 := by
    intro i
    have hca : i.1 = numVars + t ↔ i = a := by simp [Fin.ext_iff, a]
    have hcb : i.1 = lit.1.1 ↔ i = b := by simp [Fin.ext_iff, b, embedVar]
    unfold redMDiag
    simp only [hk1, hk2, ↓reduceDIte, ↓reduceIte]
    change (((if i.1 = numVars + t then (1 : ℤ)
      else if i.1 = lit.1.1 then (if lit.2 then -1 else 1) else 0) : ℤ) : ℝ) = _
    simp only [hca, hcb]
    split_ifs <;> norm_num
  simp_rw [hA, hM]
  rw [sum_two_indicators (vertex y) a b hab]
  have hb : vertex y b = vertex (fun i : Fin numVars => y (embedVar i)) lit.1 := by
    rfl
  rw [hb, lit_sign_mul]
  ring

lemma diagVal_copy_neg {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (y : Vertex (redDim numVars numClauses))
    (k : Fin (2 * redDim numVars numClauses))
    (hk2 : ¬ k.1 < 4 * numClauses) (hk3 : k.1 < 7 * numClauses) :
    let t := k.1 - 4 * numClauses
    let j : Fin numClauses := ⟨t / 3, by omega⟩
    let r : Fin 3 := ⟨t % 3, by omega⟩
    diagVal Φ y k = -1 +
      vertex y ⟨numVars + t, by dsimp [redDim]; omega⟩ -
      (if evalLiteral (fun i : Fin numVars => y (embedVar i)) (Φ j r) then 1 else -1) := by
  dsimp only
  have hk1 : ¬ k.1 < numClauses := by omega
  set t := k.1 - 4 * numClauses
  set j : Fin numClauses := ⟨t / 3, by omega⟩
  set r : Fin 3 := ⟨t % 3, by omega⟩
  set lit := Φ j r
  let a : Fin (redDim numVars numClauses) := ⟨numVars + t, by dsimp [redDim]; omega⟩
  let b : Fin (redDim numVars numClauses) := embedVar lit.1
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    have hl := lit.1.2
    dsimp [a, b, embedVar] at this
    omega
  unfold diagVal
  have hA : (redADiag Φ k : ℝ) = -1 := by simp [redADiag, hk1, hk2, hk3]
  have hM : ∀ i : Fin (redDim numVars numClauses),
      (redMDiag Φ i k : ℝ) =
        if i = a then 1 else if i = b then (if lit.2 then -1 else 1) else 0 := by
    intro i
    have hca : i.1 = numVars + t ↔ i = a := by simp [Fin.ext_iff, a]
    have hcb : i.1 = lit.1.1 ↔ i = b := by simp [Fin.ext_iff, b, embedVar]
    unfold redMDiag
    simp only [hk1, hk2, hk3, ↓reduceDIte, ↓reduceIte]
    change (((if i.1 = numVars + t then (1 : ℤ)
      else if i.1 = lit.1.1 then (if lit.2 then -1 else 1) else 0) : ℤ) : ℝ) = _
    simp only [hca, hcb]
    split_ifs <;> norm_num
  simp_rw [hA, hM]
  rw [sum_two_indicators (vertex y) a b hab]
  have hb : vertex y b = vertex (fun i : Fin numVars => y (embedVar i)) lit.1 := by
    rfl
  rw [hb, lit_sign_mul]
  ring

lemma diagVal_unused {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (y : Vertex (redDim numVars numClauses))
    (k : Fin (2 * redDim numVars numClauses)) (hk3 : ¬ k.1 < 7 * numClauses) :
    diagVal Φ y k = 0 := by
  have hk1 : ¬ k.1 < numClauses := by omega
  have hk2 : ¬ k.1 < 4 * numClauses := by omega
  unfold diagVal
  simp [redADiag, redMDiag, hk1, hk2, hk3]

def extendAssign {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (α : Fin numVars → Bool) : Vertex (redDim numVars numClauses) :=
  fun i =>
    if h1 : i.1 < numVars then
      α ⟨i.1, h1⟩
    else if h2 : i.1 < numVars + 3 * numClauses then
      let t := i.1 - numVars
      evalLiteral α (Φ ⟨t / 3, by omega⟩ ⟨t % 3, by omega⟩)
    else
      false

lemma extendAssign_embedVar {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (α : Fin numVars → Bool) (i : Fin numVars) :
    extendAssign Φ α (embedVar i) = α i := by
  simp [extendAssign, embedVar, i.2]

lemma extendAssign_copy {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (α : Fin numVars → Bool) (t : ℕ) (ht : t < 3 * numClauses) :
    extendAssign Φ α ⟨numVars + t, by dsimp [redDim]; omega⟩ =
      evalLiteral α (Φ ⟨t / 3, by omega⟩ ⟨t % 3, by omega⟩) := by
  have h1 : ¬ numVars + t < numVars := by omega
  have h2 : numVars + t < numVars + 3 * numClauses := by omega
  simp [extendAssign, h1, h2]

lemma red_yes {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (α : Fin numVars → Bool) (hα : Satisfies Φ α) :
    ∃ y : Vertex (redDim numVars numClauses),
      (∀ i : Fin numVars, y (embedVar i) = α i) ∧
      SpectralObj (redA Φ) (redM Φ) (vertex y) ≤ 2 := by
  refine ⟨extendAssign Φ α, extendAssign_embedVar Φ α, ?_⟩
  rw [spectralObj_red_eq]
  refine spectralNorm_diagonal_le _ 2 (by norm_num) fun k => ?_
  by_cases hk1 : k.1 < numClauses
  · rw [diagVal_clause Φ _ k hk1]
    have hc0 : extendAssign Φ α ⟨numVars + 3 * k.1, by dsimp [redDim]; omega⟩ =
        evalLiteral α (Φ ⟨k.1, hk1⟩ ⟨0, by omega⟩) := by
      simpa [Nat.mul_div_right, Nat.mul_mod_right] using
        extendAssign_copy Φ α (3 * k.1) (by omega)
    have hc1 : extendAssign Φ α ⟨numVars + 3 * k.1 + 1, by dsimp [redDim]; omega⟩ =
        evalLiteral α (Φ ⟨k.1, hk1⟩ ⟨1, by omega⟩) := by
      have hdiv : (3 * k.1 + 1) / 3 = k.1 := by omega
      have hmod : (3 * k.1 + 1) % 3 = 1 := by omega
      simpa [Nat.add_assoc, hdiv, hmod] using
        extendAssign_copy Φ α (3 * k.1 + 1) (by omega)
    have hc2 : extendAssign Φ α ⟨numVars + 3 * k.1 + 2, by dsimp [redDim]; omega⟩ =
        evalLiteral α (Φ ⟨k.1, hk1⟩ ⟨2, by omega⟩) := by
      have hdiv : (3 * k.1 + 2) / 3 = k.1 := by omega
      have hmod : (3 * k.1 + 2) % 3 = 2 := by omega
      simpa [Nat.add_assoc, hdiv, hmod] using
        extendAssign_copy Φ α (3 * k.1 + 2) (by omega)
    unfold vertex
    rw [hc0, hc1, hc2]
    obtain ⟨r, hr⟩ := hα ⟨k.1, hk1⟩
    fin_cases r
    · rw [hr]
      cases evalLiteral α (Φ ⟨k.1, hk1⟩ ⟨1, by omega⟩) <;>
        cases evalLiteral α (Φ ⟨k.1, hk1⟩ ⟨2, by omega⟩) <;> norm_num
    · rw [hr]
      cases evalLiteral α (Φ ⟨k.1, hk1⟩ ⟨0, by omega⟩) <;>
        cases evalLiteral α (Φ ⟨k.1, hk1⟩ ⟨2, by omega⟩) <;> norm_num
    · rw [hr]
      cases evalLiteral α (Φ ⟨k.1, hk1⟩ ⟨0, by omega⟩) <;>
        cases evalLiteral α (Φ ⟨k.1, hk1⟩ ⟨1, by omega⟩) <;> norm_num
  · by_cases hk2 : k.1 < 4 * numClauses
    · rw [diagVal_copy_pos Φ _ k hk1 hk2]
      have hproj : (fun i : Fin numVars => extendAssign Φ α (embedVar i)) = α :=
        funext (extendAssign_embedVar Φ α)
      rw [hproj]
      unfold vertex
      rw [extendAssign_copy Φ α (k.1 - numClauses) (by omega)]
      cases evalLiteral α (Φ ⟨(k.1 - numClauses) / 3, by omega⟩
        ⟨(k.1 - numClauses) % 3, by omega⟩) <;> norm_num
    · by_cases hk3 : k.1 < 7 * numClauses
      · rw [diagVal_copy_neg Φ _ k hk2 hk3]
        have hproj : (fun i : Fin numVars => extendAssign Φ α (embedVar i)) = α :=
          funext (extendAssign_embedVar Φ α)
        rw [hproj]
        unfold vertex
        rw [extendAssign_copy Φ α (k.1 - 4 * numClauses) (by omega)]
        cases evalLiteral α (Φ ⟨(k.1 - 4 * numClauses) / 3, by omega⟩
          ⟨(k.1 - 4 * numClauses) % 3, by omega⟩) <;> norm_num
      · rw [diagVal_unused Φ _ k hk3]
        norm_num

lemma red_no_recover {numVars numClauses : ℕ} (Φ : ThreeCNF numVars numClauses)
    (y : Vertex (redDim numVars numClauses))
    (hy : SpectralObj (redA Φ) (redM Φ) (vertex y) < 3) :
    Satisfies Φ (fun i : Fin numVars => y (embedVar i)) := by
  rw [spectralObj_red_eq] at hy
  have hdiag : ∀ k : Fin (2 * redDim numVars numClauses), |diagVal Φ y k| < 3 := fun k =>
    lt_of_le_of_lt (abs_le_spectralNorm_diagonal (diagVal Φ y) k) hy
  let α : Fin numVars → Bool := fun i => y (embedVar i)
  have hcopy : ∀ (j : Fin numClauses) (r : Fin 3),
      y ⟨numVars + (3 * j.1 + r.1), by dsimp [redDim]; omega⟩ = evalLiteral α (Φ j r) := by
    intro j r
    let t := 3 * j.1 + r.1
    have ht : t < 3 * numClauses := by omega
    have hdiv : t / 3 = j.1 := by omega
    have hmod : t % 3 = r.1 := by omega
    let kp : Fin (2 * redDim numVars numClauses) :=
      ⟨numClauses + t, by dsimp [redDim]; omega⟩
    let kn : Fin (2 * redDim numVars numClauses) :=
      ⟨4 * numClauses + t, by dsimp [redDim]; omega⟩
    have hkp := hdiag kp
    have hkn := hdiag kn
    rw [diagVal_copy_pos Φ y kp (by dsimp [kp]; omega) (by dsimp [kp]; omega)] at hkp
    rw [diagVal_copy_neg Φ y kn (by dsimp [kn]; omega) (by dsimp [kn]; omega)] at hkn
    have hsub1 : kp.1 - numClauses = t := by dsimp [kp]; omega
    have hsub2 : kn.1 - 4 * numClauses = t := by dsimp [kn]; omega
    have hfj1 : (⟨(kp.1 - numClauses) / 3, by omega⟩ : Fin numClauses) = j := by
      ext; simp [hsub1, hdiv]
    have hfr1 : (⟨(kp.1 - numClauses) % 3, by omega⟩ : Fin 3) = r := by
      ext; simp [hsub1, hmod]
    have hfj2 : (⟨(kn.1 - 4 * numClauses) / 3, by omega⟩ : Fin numClauses) = j := by
      ext; simp [hsub2, hdiv]
    have hfr2 : (⟨(kn.1 - 4 * numClauses) % 3, by omega⟩ : Fin 3) = r := by
      ext; simp [hsub2, hmod]
    have hidx1 : (⟨numVars + (kp.1 - numClauses), by dsimp [redDim]; omega⟩ :
        Fin (redDim numVars numClauses)) =
        ⟨numVars + t, by dsimp [redDim]; omega⟩ := by
      ext; simp [hsub1]
    have hidx2 : (⟨numVars + (kn.1 - 4 * numClauses), by dsimp [redDim]; omega⟩ :
        Fin (redDim numVars numClauses)) =
        ⟨numVars + t, by dsimp [redDim]; omega⟩ := by
      ext; simp [hsub2]
    rw [hfj1, hfr1, hidx1] at hkp
    rw [hfj2, hfr2, hidx2] at hkn
    change |1 + vertex y ⟨numVars + t, by dsimp [redDim]; omega⟩ -
      (if evalLiteral α (Φ j r) then 1 else -1)| < 3 at hkp
    change |-1 + vertex y ⟨numVars + t, by dsimp [redDim]; omega⟩ -
      (if evalLiteral α (Φ j r) then 1 else -1)| < 3 at hkn
    unfold vertex at hkp hkn
    cases hb1 : y ⟨numVars + t, by dsimp [redDim]; omega⟩ <;>
      cases hb2 : evalLiteral α (Φ j r)
    · rfl
    · rw [hb1, hb2] at hkn; norm_num at hkn
    · rw [hb1, hb2] at hkp; norm_num at hkp
    · rfl
  intro j
  let kc : Fin (2 * redDim numVars numClauses) := ⟨j.1, by dsimp [redDim]; omega⟩
  have hkc := hdiag kc
  rw [diagVal_clause Φ y kc j.2] at hkc
  have h0 := hcopy j ⟨0, by omega⟩
  have h1 := hcopy j ⟨1, by omega⟩
  have h2 := hcopy j ⟨2, by omega⟩
  have he0 : y ⟨numVars + 3 * kc.1, by have := j.2; dsimp [kc, redDim]; omega⟩ =
      evalLiteral α (Φ j ⟨0, by omega⟩) := by
    simpa [kc] using h0
  have he1 : y ⟨numVars + 3 * kc.1 + 1, by have := j.2; dsimp [kc, redDim]; omega⟩ =
      evalLiteral α (Φ j ⟨1, by omega⟩) := by
    simpa [kc, Nat.add_assoc] using h1
  have he2 : y ⟨numVars + 3 * kc.1 + 2, by have := j.2; dsimp [kc, redDim]; omega⟩ =
      evalLiteral α (Φ j ⟨2, by omega⟩) := by
    simpa [kc, Nat.add_assoc] using h2
  unfold vertex at hkc
  rw [he0, he1, he2] at hkc
  cases e0 : evalLiteral α (Φ j ⟨0, by omega⟩)
  · cases e1 : evalLiteral α (Φ j ⟨1, by omega⟩)
    · cases e2 : evalLiteral α (Φ j ⟨2, by omega⟩)
      · rw [e0, e1, e2] at hkc; norm_num at hkc
      · exact ⟨⟨2, by omega⟩, e2⟩
    · exact ⟨⟨1, by omega⟩, e1⟩
  · exact ⟨⟨0, by omega⟩, e0⟩

lemma part3 :
    ∀ (numVars numClauses : ℕ) (Φ : ThreeCNF numVars numClauses),
      let A := redA Φ
      let M := redM Φ
      ValidSpectralInstance A M ∧
      (∀ α : Fin numVars → Bool, Satisfies Φ α →
        ∃ y : Vertex (redDim numVars numClauses),
          (∀ i : Fin numVars, y (embedVar i) = α i) ∧
          SpectralObj A M (vertex y) ≤ 2) ∧
      (∀ y : Vertex (redDim numVars numClauses),
        SpectralObj A M (vertex y) < 3 →
        Satisfies Φ (fun i : Fin numVars => y (embedVar i))) ∧
      (∀ (c : ℝ), 2 < c → c ≤ 3 →
        ∀ y : Vertex (redDim numVars numClauses),
          ((∀ w : Vertex (redDim numVars numClauses),
              SpectralObj A M (vertex y) ≤ SpectralObj A M (vertex w)) ∨
            SpectralObj A M (vertex y) < c) →
          (Satisfiable Φ ↔ SpectralObj A M (vertex y) < c) ∧
          (Satisfiable Φ → Satisfies Φ (fun i : Fin numVars => y (embedVar i)))) := by
  intro numVars numClauses Φ
  refine ⟨valid_red Φ, red_yes Φ, red_no_recover Φ, ?_⟩
  intro c hc2 hc3 y hy
  have hiff : Satisfiable Φ ↔ SpectralObj (redA Φ) (redM Φ) (vertex y) < c := by
    constructor
    · rintro ⟨α, hα⟩
      obtain ⟨w, _, hw⟩ := red_yes Φ α hα
      rcases hy with hmin | hlt
      · linarith [hmin w]
      · exact hlt
    · intro hlt
      exact ⟨fun i => y (embedVar i), red_no_recover Φ y (lt_of_lt_of_le hlt hc3)⟩
  refine ⟨hiff, ?_⟩
  intro hsat
  exact red_no_recover Φ y (lt_of_lt_of_le (hiff.mp hsat) hc3)

end ThreeSATReduction

end OMA.P_mo_218180_c3

theorem OMA.solution : type_of% @OMA.S_mo_218180_c3.main :=
  ⟨OMA.P_mo_218180_c3.part1, OMA.P_mo_218180_c3.part2, OMA.P_mo_218180_c3.part3⟩
