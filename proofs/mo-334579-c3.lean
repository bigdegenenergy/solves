import OMAStatements.S_mo_334579_c3

/-!
Complete proof of OMA.S_mo_334579_c3.main:
1. Non-analytical conservative advancement for exact unit-sphere surface contact
   in full generality, reusing and extending the conservative-advancement
   framework of mo-334579-c2.
2. Exact analytical quadratic vertex reduction when starting strictly inside
   the open unit ball.
3. Exact analytical simplification under pure translation (degree at most 2:
   3 quadratic vertex candidates, 3 quadratic edge candidates, 1 linear face
   candidate) when starting outside the closed unit ball.
-/

namespace OMA.P_mo_334579_c3

open OMA.S_mo_334579_c3 Filter Topology
open scoped Classical

/-! Section 1: Abstract conservative advancement (adapted from mo-334579-c2) -/

theorem abstract_ca0 (g : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hnn : ∀ s : ℝ, 0 ≤ g s)
    (hlip : ∀ s r : ℝ, g s ≤ g r + L * |s - r|)
    (t : ℕ → ℝ) (h0 : t 0 = 0)
    (hs : ∀ n, t (n + 1) = min 1 (t n + g (t n) / L)) :
    (∀ n, 0 ≤ t n ∧ t n ≤ t (n + 1) ∧ t (n + 1) ≤ 1) ∧
    (∀ n s, 0 ≤ s → s < t n → 0 < g s) ∧
    ∃ T, 0 ≤ T ∧ T ≤ 1 ∧ (∀ n, t n ≤ T) ∧ Tendsto t atTop (𝓝 T) ∧
      (∀ s, 0 ≤ s → s < T → 0 < g s) ∧ ((∃ n, t n = 1) ∨ g T = 0) := by
  have hstep_nonneg : ∀ n, 0 ≤ g (t n) / L := fun n => div_nonneg (hnn _) hL.le
  have hb : ∀ n, 0 ≤ t n ∧ t n ≤ 1 := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih =>
      rw [hs n]
      refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
      have := hstep_nonneg n
      linarith [ih.1]
  have hmono_step : ∀ n, t n ≤ t (n + 1) := by
    intro n
    rw [hs n]
    exact le_min (hb n).2 (le_add_of_nonneg_right (hstep_nonneg n))
  have hsafe : ∀ n s, 0 ≤ s → s < t n → 0 < g s := by
    intro n
    induction n with
    | zero => intro s hs0 hst; rw [h0] at hst; linarith
    | succ n ih =>
      intro s hs0 hst
      by_cases hlt : s < t n
      · exact ih s hs0 hlt
      · push_neg at hlt
        have hst' : s - t n < g (t n) / L := by
          have := min_le_right 1 (t n + g (t n) / L)
          rw [hs n] at hst
          linarith
        rw [lt_div_iff₀ hL] at hst'
        have hl := hlip (t n) s
        rw [abs_of_nonpos (by linarith : t n - s ≤ 0), neg_sub] at hl
        nlinarith
  have hmono : Monotone t := monotone_nat_of_le_succ hmono_step
  have hbdd : BddAbove (Set.range t) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩
  obtain ⟨T, hTdef⟩ : ∃ T, T = ⨆ n, t n := ⟨_, rfl⟩
  have hle : ∀ n, t n ≤ T := fun n => hTdef ▸ le_ciSup hbdd n
  have hT1 : T ≤ 1 := hTdef ▸ ciSup_le fun n => (hb n).2
  have hT0 : 0 ≤ T := (hb 0).1.trans (hle 0)
  have htend : Tendsto t atTop (𝓝 T) := hTdef ▸ tendsto_atTop_ciSup hmono hbdd
  have hex_lt : ∀ b, b < T → ∃ n, b < t n := by
    intro b hbT
    rw [hTdef] at hbT
    exact exists_lt_of_lt_ciSup hbT
  have hfirst : ∀ s, 0 ≤ s → s < T → 0 < g s := by
    intro s hs0 hsT
    obtain ⟨n, hn⟩ := hex_lt s hsT
    exact hsafe n s hs0 hn
  refine ⟨fun n => ⟨(hb n).1, hmono_step n, (hb (n + 1)).2⟩, hsafe, T, hT0, hT1, hle, htend,
    hfirst, ?_⟩
  by_cases hex : ∃ n, t n = 1
  · exact Or.inl hex
  · right
    push_neg at hex
    have hstep : ∀ n, t (n + 1) = t n + g (t n) / L := by
      intro n
      have h := hs n
      rcases le_total 1 (t n + g (t n) / L) with hc | hc
      · rw [min_eq_left hc] at h; exact absurd h (hex (n + 1))
      · rw [min_eq_right hc] at h; exact h
    have hbound : ∀ n, g T ≤ 2 * L * (T - t n) := by
      intro n
      have e2 : g (t n) / L ≤ T - t n := by
        have := hle (n + 1)
        rw [hstep n] at this
        linarith
      rw [div_le_iff₀ hL] at e2
      have h3 := hlip T (t n)
      rw [abs_of_nonneg (by linarith [hle n] : 0 ≤ T - t n)] at h3
      nlinarith
    have hle0 : g T ≤ 0 := by
      by_contra hcon
      push_neg at hcon
      have hε : 0 < g T / (2 * L) := div_pos hcon (by linarith)
      obtain ⟨n, hn⟩ := hex_lt (T - g T / (2 * L)) (by linarith)
      have hb' := hbound n
      have h4 : T - t n < g T / (2 * L) := by linarith
      rw [lt_div_iff₀ (by linarith)] at h4
      nlinarith
    exact le_antisymm hle0 (hnn T)

/-! Section 2: Triangle geometry and exact sphere distance -/

theorem simplex_compact : IsCompact simplex := by
  have hsub : simplex ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨hu, by simp only at huv hv; linarith⟩, ⟨hv, by simp only at huv hu; linarith⟩⟩
  have hclosed : IsClosed simplex := by
    unfold simplex
    simp only [Set.setOf_and]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

section TriGeom

variable (a0 a1 b0 b1 c0 c1 : E)

theorem cont_tri (t : ℝ) :
    Continuous (fun p : ℝ × ℝ => triangle a0 a1 b0 b1 c0 c1 t p.1 p.2) := by
  unfold triangle move
  fun_prop

theorem triSet_compact (t : ℝ) : IsCompact (triSet a0 a1 b0 b1 c0 c1 t) :=
  simplex_compact.image (cont_tri a0 a1 b0 b1 c0 c1 t)

theorem mem_triSet {t : ℝ} {x : E} : x ∈ triSet a0 a1 b0 b1 c0 c1 t ↔
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ triangle a0 a1 b0 b1 c0 c1 t u v = x := by
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
    exact ⟨u, v, hu, hv, huv, rfl⟩
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    exact ⟨(u, v), ⟨hu, hv, huv⟩, rfl⟩

theorem move_a_mem (t : ℝ) : move a0 a1 t ∈ triSet a0 a1 b0 b1 c0 c1 t :=
  (mem_triSet a0 a1 b0 b1 c0 c1).2 ⟨0, 0, le_refl _, le_refl _, by norm_num, by
    simp [triangle]⟩

theorem move_b_mem (t : ℝ) : move b0 b1 t ∈ triSet a0 a1 b0 b1 c0 c1 t :=
  (mem_triSet a0 a1 b0 b1 c0 c1).2 ⟨1, 0, zero_le_one, le_refl _, by norm_num, by
    simp [triangle]⟩

theorem move_c_mem (t : ℝ) : move c0 c1 t ∈ triSet a0 a1 b0 b1 c0 c1 t :=
  (mem_triSet a0 a1 b0 b1 c0 c1).2 ⟨0, 1, le_refl _, zero_le_one, by norm_num, by
    simp [triangle]⟩

theorem triSet_nonempty (t : ℝ) : (triSet a0 a1 b0 b1 c0 c1 t).Nonempty :=
  ⟨move a0 a1 t, move_a_mem a0 a1 b0 b1 c0 c1 t⟩

theorem triSet_convex {t : ℝ} {x y : E} (hx : x ∈ triSet a0 a1 b0 b1 c0 c1 t)
    (hy : y ∈ triSet a0 a1 b0 b1 c0 c1 t) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) • x + r • y ∈ triSet a0 a1 b0 b1 c0 c1 t := by
  obtain ⟨u1, v1, hu1, hv1, huv1, rfl⟩ := (mem_triSet a0 a1 b0 b1 c0 c1).1 hx
  obtain ⟨u2, v2, hu2, hv2, huv2, rfl⟩ := (mem_triSet a0 a1 b0 b1 c0 c1).1 hy
  refine (mem_triSet a0 a1 b0 b1 c0 c1).2
    ⟨(1 - r) * u1 + r * u2, (1 - r) * v1 + r * v2,
      by nlinarith, by nlinarith, by nlinarith, ?_⟩
  simp only [triangle]
  module

theorem cd_le {t : ℝ} {x : E} (hx : x ∈ triSet a0 a1 b0 b1 c0 c1 t) :
    centerDist a0 a1 b0 b1 c0 c1 t ≤ ‖x‖ := by
  unfold centerDist
  rw [← dist_zero_left]
  exact Metric.infDist_le_dist_of_mem hx

theorem cd_attain (t : ℝ) : ∃ x ∈ triSet a0 a1 b0 b1 c0 c1 t,
    centerDist a0 a1 b0 b1 c0 c1 t = ‖x‖ := by
  obtain ⟨y, hy, h⟩ := (triSet_compact a0 a1 b0 b1 c0 c1 t).exists_infDist_eq_dist
    (triSet_nonempty a0 a1 b0 b1 c0 c1 t) (0 : E)
  exact ⟨y, hy, by rw [centerDist, h, dist_zero_left]⟩

theorem norm_le_mvn {t : ℝ} {x : E} (hx : x ∈ triSet a0 a1 b0 b1 c0 c1 t) :
    ‖x‖ ≤ maxVertexNorm a0 a1 b0 b1 c0 c1 t := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := (mem_triSet a0 a1 b0 b1 c0 c1).1 hx
  set M := maxVertexNorm a0 a1 b0 b1 c0 c1 t
  have hA : ‖move a0 a1 t‖ ≤ M := le_max_left _ _
  have hB : ‖move b0 b1 t‖ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC : ‖move c0 c1 t‖ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  calc ‖triangle a0 a1 b0 b1 c0 c1 t u v‖
      ≤ ‖(1 - u - v) • move a0 a1 t + u • move b0 b1 t‖ + ‖v • move c0 c1 t‖ := norm_add_le _ _
    _ ≤ ‖(1 - u - v) • move a0 a1 t‖ + ‖u • move b0 b1 t‖ + ‖v • move c0 c1 t‖ := by
        gcongr; exact norm_add_le _ _
    _ = (1 - u - v) * ‖move a0 a1 t‖ + u * ‖move b0 b1 t‖ + v * ‖move c0 c1 t‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    _ ≤ (1 - u - v) * M + u * M + v * M := by nlinarith
    _ = M := by ring

theorem mvn_attain (t : ℝ) : ∃ x ∈ triSet a0 a1 b0 b1 c0 c1 t,
    maxVertexNorm a0 a1 b0 b1 c0 c1 t = ‖x‖ := by
  unfold maxVertexNorm
  rcases le_total ‖move a0 a1 t‖ (max ‖move b0 b1 t‖ ‖move c0 c1 t‖) with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total ‖move b0 b1 t‖ ‖move c0 c1 t‖ with h2 | h2
    · rw [max_eq_right h2]
      exact ⟨move c0 c1 t, move_c_mem a0 a1 b0 b1 c0 c1 t, rfl⟩
    · rw [max_eq_left h2]
      exact ⟨move b0 b1 t, move_b_mem a0 a1 b0 b1 c0 c1 t, rfl⟩
  · rw [max_eq_left h1]
    exact ⟨move a0 a1 t, move_a_mem a0 a1 b0 b1 c0 c1 t, rfl⟩

theorem cd_le_mvn (t : ℝ) :
    centerDist a0 a1 b0 b1 c0 c1 t ≤ maxVertexNorm a0 a1 b0 b1 c0 c1 t :=
  (cd_le a0 a1 b0 b1 c0 c1 (move_a_mem a0 a1 b0 b1 c0 c1 t)).trans (le_max_left _ _)

theorem sphereContact_iff (t : ℝ) :
    SphereContact a0 a1 b0 b1 c0 c1 t ↔
      centerDist a0 a1 b0 b1 c0 c1 t ≤ 1 ∧ 1 ≤ maxVertexNorm a0 a1 b0 b1 c0 c1 t := by
  constructor
  · rintro ⟨x, hx, h1⟩
    exact ⟨(cd_le a0 a1 b0 b1 c0 c1 hx).trans h1.le,
      h1.symm.le.trans (norm_le_mvn a0 a1 b0 b1 c0 c1 hx)⟩
  · rintro ⟨hcd, hmvn⟩
    obtain ⟨x, hx, hxe⟩ := cd_attain a0 a1 b0 b1 c0 c1 t
    obtain ⟨y, hy, hye⟩ := mvn_attain a0 a1 b0 b1 c0 c1 t
    let φ : ℝ → ℝ := fun r => ‖(1 - r) • x + r • y‖
    have hcont : ContinuousOn φ (Set.Icc 0 1) := by
      have : Continuous φ := by fun_prop
      exact this.continuousOn
    have h0 : φ 0 ≤ 1 := by
      change ‖(1 - (0 : ℝ)) • x + (0 : ℝ) • y‖ ≤ 1
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      linarith
    have h1 : 1 ≤ φ 1 := by
      change 1 ≤ ‖(1 - (1 : ℝ)) • x + (1 : ℝ) • y‖
      simp only [sub_self, zero_smul, one_smul, zero_add]
      linarith
    have hmem : (1 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := ⟨h0, h1⟩
    obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem
    exact ⟨(1 - r) • x + r • y, triSet_convex a0 a1 b0 b1 c0 c1 hx hy hr0 hr1, hr⟩

theorem sd_nonneg (t : ℝ) : 0 ≤ sphereDist a0 a1 b0 b1 c0 c1 t :=
  le_max_left _ _

theorem sd_eq_zero_iff (t : ℝ) :
    sphereDist a0 a1 b0 b1 c0 c1 t = 0 ↔ SphereContact a0 a1 b0 b1 c0 c1 t := by
  rw [sphereContact_iff]
  unfold sphereDist
  constructor
  · intro h
    have h1 : max (centerDist a0 a1 b0 b1 c0 c1 t - 1)
        (1 - maxVertexNorm a0 a1 b0 b1 c0 c1 t) ≤ 0 := by
      have := le_max_right (0 : ℝ) (max (centerDist a0 a1 b0 b1 c0 c1 t - 1)
        (1 - maxVertexNorm a0 a1 b0 b1 c0 c1 t))
      linarith
    have h2 := (le_max_left _ _).trans h1
    have h3 := (le_max_right _ _).trans h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hcd, hmvn⟩
    apply max_eq_left
    exact max_le (by linarith) (by linarith)

theorem sd_pos_iff (t : ℝ) :
    0 < sphereDist a0 a1 b0 b1 c0 c1 t ↔ ¬ SphereContact a0 a1 b0 b1 c0 c1 t := by
  rw [← sd_eq_zero_iff]
  constructor
  · intro h heq; linarith
  · intro hne
    exact lt_of_le_of_ne (sd_nonneg a0 a1 b0 b1 c0 c1 t) (Ne.symm hne)

theorem sd_exact (t : ℝ) :
    (∀ x ∈ triSet a0 a1 b0 b1 c0 c1 t, sphereDist a0 a1 b0 b1 c0 c1 t ≤ |‖x‖ - 1|) ∧
    (∃ x ∈ triSet a0 a1 b0 b1 c0 c1 t, sphereDist a0 a1 b0 b1 c0 c1 t = |‖x‖ - 1|) := by
  constructor
  · intro x hx
    have hcd := cd_le a0 a1 b0 b1 c0 c1 hx
    have hmvn := norm_le_mvn a0 a1 b0 b1 c0 c1 hx
    unfold sphereDist
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact (by linarith : centerDist a0 a1 b0 b1 c0 c1 t - 1 ≤ ‖x‖ - 1).trans (le_abs_self _)
    · exact (by linarith : 1 - maxVertexNorm a0 a1 b0 b1 c0 c1 t ≤ -(‖x‖ - 1)).trans
        (neg_le_abs _)
  · by_cases h1 : 1 < centerDist a0 a1 b0 b1 c0 c1 t
    · have hcm := cd_le_mvn a0 a1 b0 b1 c0 c1 t
      obtain ⟨x, hx, hxe⟩ := cd_attain a0 a1 b0 b1 c0 c1 t
      refine ⟨x, hx, ?_⟩
      unfold sphereDist
      rw [max_eq_left (by linarith : 1 - maxVertexNorm a0 a1 b0 b1 c0 c1 t ≤
            centerDist a0 a1 b0 b1 c0 c1 t - 1),
          max_eq_right (by linarith : (0 : ℝ) ≤ centerDist a0 a1 b0 b1 c0 c1 t - 1),
          abs_of_nonneg (by linarith : 0 ≤ ‖x‖ - 1), hxe]
    · push_neg at h1
      by_cases h2 : maxVertexNorm a0 a1 b0 b1 c0 c1 t < 1
      · obtain ⟨x, hx, hxe⟩ := mvn_attain a0 a1 b0 b1 c0 c1 t
        refine ⟨x, hx, ?_⟩
        unfold sphereDist
        rw [max_eq_right (by linarith : centerDist a0 a1 b0 b1 c0 c1 t - 1 ≤
              1 - maxVertexNorm a0 a1 b0 b1 c0 c1 t),
            max_eq_right (by linarith : (0 : ℝ) ≤ 1 - maxVertexNorm a0 a1 b0 b1 c0 c1 t),
            abs_of_nonpos (by linarith : ‖x‖ - 1 ≤ 0)]
        linarith
      · push_neg at h2
        have hsc : SphereContact a0 a1 b0 b1 c0 c1 t :=
          (sphereContact_iff a0 a1 b0 b1 c0 c1 t).2 ⟨h1, h2⟩
        obtain ⟨x, hx, hx1⟩ := hsc
        refine ⟨x, hx, ?_⟩
        rw [(sd_eq_zero_iff a0 a1 b0 b1 c0 c1 t).2 ⟨x, hx, hx1⟩, hx1, sub_self, abs_zero]

theorem speed_max {L : ℝ} (hL : maxSpeed a0 a1 b0 b1 c0 c1 ≤ L) (s r u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    ‖triangle a0 a1 b0 b1 c0 c1 s u v - triangle a0 a1 b0 b1 c0 c1 r u v‖ ≤ L * |s - r| := by
  have heq : triangle a0 a1 b0 b1 c0 c1 s u v - triangle a0 a1 b0 b1 c0 c1 r u v =
      (s - r) • ((1 - u - v) • (a1 - a0) + u • (b1 - b0) + v • (c1 - c0)) := by
    simp only [triangle, move]
    module
  rw [heq, norm_smul, Real.norm_eq_abs]
  have hA : ‖a1 - a0‖ ≤ L := (le_max_left _ _).trans hL
  have hB : ‖b1 - b0‖ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hC : ‖c1 - c0‖ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hw : ‖(1 - u - v) • (a1 - a0) + u • (b1 - b0) + v • (c1 - c0)‖ ≤ L := by
    calc _ ≤ ‖(1 - u - v) • (a1 - a0) + u • (b1 - b0)‖ + ‖v • (c1 - c0)‖ := norm_add_le _ _
      _ ≤ ‖(1 - u - v) • (a1 - a0)‖ + ‖u • (b1 - b0)‖ + ‖v • (c1 - c0)‖ := by
        gcongr; exact norm_add_le _ _
      _ = (1 - u - v) * ‖a1 - a0‖ + u * ‖b1 - b0‖ + v * ‖c1 - c0‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
      _ ≤ (1 - u - v) * L + u * L + v * L := by nlinarith
      _ = L := by ring
  calc |s - r| * ‖(1 - u - v) • (a1 - a0) + u • (b1 - b0) + v • (c1 - c0)‖
      ≤ |s - r| * L := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ = L * |s - r| := mul_comm _ _

theorem cd_lip {L : ℝ} (hL : maxSpeed a0 a1 b0 b1 c0 c1 ≤ L) (s r : ℝ) :
    centerDist a0 a1 b0 b1 c0 c1 s ≤ centerDist a0 a1 b0 b1 c0 c1 r + L * |s - r| := by
  obtain ⟨x, hx, hxe⟩ := cd_attain a0 a1 b0 b1 c0 c1 r
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := (mem_triSet a0 a1 b0 b1 c0 c1).1 hx
  have hy : triangle a0 a1 b0 b1 c0 c1 s u v ∈ triSet a0 a1 b0 b1 c0 c1 s :=
    (mem_triSet a0 a1 b0 b1 c0 c1).2 ⟨u, v, hu, hv, huv, rfl⟩
  have h1 := cd_le a0 a1 b0 b1 c0 c1 hy
  have h2 := speed_max a0 a1 b0 b1 c0 c1 hL s r u v hu hv huv
  have h3 := norm_sub_norm_le (triangle a0 a1 b0 b1 c0 c1 s u v)
    (triangle a0 a1 b0 b1 c0 c1 r u v)
  linarith

theorem mvn_lip {L : ℝ} (hL : maxSpeed a0 a1 b0 b1 c0 c1 ≤ L) (s r : ℝ) :
    maxVertexNorm a0 a1 b0 b1 c0 c1 s ≤ maxVertexNorm a0 a1 b0 b1 c0 c1 r + L * |s - r| := by
  have hA : ‖a1 - a0‖ ≤ L := (le_max_left _ _).trans hL
  have hB : ‖b1 - b0‖ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hC : ‖c1 - c0‖ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hstep : ∀ p0 p1 : E, ‖p1 - p0‖ ≤ L →
      ‖move p0 p1 s‖ ≤ ‖move p0 p1 r‖ + L * |s - r| := by
    intro p0 p1 hp
    have hdiff : move p0 p1 s - move p0 p1 r = (s - r) • (p1 - p0) := by
      simp only [move]; module
    have h1 := norm_sub_norm_le (move p0 p1 s) (move p0 p1 r)
    rw [hdiff, norm_smul, Real.norm_eq_abs] at h1
    have h2 : |s - r| * ‖p1 - p0‖ ≤ L * |s - r| := by
      calc |s - r| * ‖p1 - p0‖ ≤ |s - r| * L := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = L * |s - r| := mul_comm _ _
    linarith
  have hmrA : ‖move a0 a1 r‖ ≤ maxVertexNorm a0 a1 b0 b1 c0 c1 r := le_max_left _ _
  have hmrB : ‖move b0 b1 r‖ ≤ maxVertexNorm a0 a1 b0 b1 c0 c1 r :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hmrC : ‖move c0 c1 r‖ ≤ maxVertexNorm a0 a1 b0 b1 c0 c1 r :=
    (le_max_right _ _).trans (le_max_right _ _)
  change max ‖move a0 a1 s‖ (max ‖move b0 b1 s‖ ‖move c0 c1 s‖) ≤
    maxVertexNorm a0 a1 b0 b1 c0 c1 r + L * |s - r|
  refine max_le ?_ (max_le ?_ ?_)
  · linarith [hstep a0 a1 hA]
  · linarith [hstep b0 b1 hB]
  · linarith [hstep c0 c1 hC]

theorem sd_lip {L : ℝ} (hL : maxSpeed a0 a1 b0 b1 c0 c1 ≤ L) (hL0 : 0 ≤ L) (s r : ℝ) :
    sphereDist a0 a1 b0 b1 c0 c1 s ≤ sphereDist a0 a1 b0 b1 c0 c1 r + L * |s - r| := by
  have h1 := cd_lip a0 a1 b0 b1 c0 c1 hL s r
  have h2 := mvn_lip a0 a1 b0 b1 c0 c1 hL r s
  rw [abs_sub_comm] at h2
  have hsd_nn := sd_nonneg a0 a1 b0 b1 c0 c1 r
  have hmul_nn : 0 ≤ L * |s - r| := mul_nonneg hL0 (abs_nonneg _)
  have hcd_le : centerDist a0 a1 b0 b1 c0 c1 r - 1 ≤ sphereDist a0 a1 b0 b1 c0 c1 r :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hmvn_le : 1 - maxVertexNorm a0 a1 b0 b1 c0 c1 r ≤ sphereDist a0 a1 b0 b1 c0 c1 r :=
    (le_max_right _ _).trans (le_max_right _ _)
  change max 0 (max (centerDist a0 a1 b0 b1 c0 c1 s - 1) (1 - maxVertexNorm a0 a1 b0 b1 c0 c1 s)) ≤
    sphereDist a0 a1 b0 b1 c0 c1 r + L * |s - r|
  refine max_le (by linarith) (max_le (by linarith) (by linarith))

theorem cont_cd : Continuous (centerDist a0 a1 b0 b1 c0 c1) := by
  set L := maxSpeed a0 a1 b0 b1 c0 c1 + 1
  have hL0 : 0 < L := by
    have : 0 ≤ maxSpeed a0 a1 b0 b1 c0 c1 :=
      (norm_nonneg (a1 - a0)).trans (le_max_left _ _)
    linarith
  have hLb : maxSpeed a0 a1 b0 b1 c0 c1 ≤ L := by linarith
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / L, div_pos hε hL0, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have h1 := cd_lip a0 a1 b0 b1 c0 c1 hLb s t
  have h2 := cd_lip a0 a1 b0 b1 c0 c1 hLb t s
  rw [abs_sub_comm] at h2
  have hmul : L * |s - t| < ε := by
    have := (lt_div_iff₀ hL0).1 hs
    linarith
  rw [abs_lt]
  constructor <;> linarith

theorem cont_mvn : Continuous (maxVertexNorm a0 a1 b0 b1 c0 c1) := by
  unfold maxVertexNorm move
  fun_prop

theorem outside_before_first {T : ℝ} (hT0 : 0 ≤ T)
    (hno : ∀ s : ℝ, 0 ≤ s → s < T → ¬ SphereContact a0 a1 b0 b1 c0 c1 s)
    (h0 : 1 < centerDist a0 a1 b0 b1 c0 c1 0) :
    (∀ s : ℝ, 0 ≤ s → s < T → ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 s, 1 < ‖y‖) ∧
    ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 T, 1 ≤ ‖y‖ := by
  have hcd_gt : ∀ s : ℝ, 0 ≤ s → s < T → 1 < centerDist a0 a1 b0 b1 c0 c1 s := by
    intro s hs0 hsT
    by_contra hle
    push_neg at hle
    have hmem : (1 : ℝ) ∈ Set.Icc (centerDist a0 a1 b0 b1 c0 c1 s)
        (centerDist a0 a1 b0 b1 c0 c1 0) := ⟨hle, h0.le⟩
    obtain ⟨r, ⟨hr0, hrs⟩, hr⟩ :=
      intermediate_value_Icc' hs0 (cont_cd a0 a1 b0 b1 c0 c1).continuousOn hmem
    have hsc : SphereContact a0 a1 b0 b1 c0 c1 r :=
      (sphereContact_iff a0 a1 b0 b1 c0 c1 r).2
        ⟨hr.le, hr.symm.le.trans (cd_le_mvn a0 a1 b0 b1 c0 c1 r)⟩
    exact hno r hr0 (lt_of_le_of_lt hrs hsT) hsc
  refine ⟨fun s hs0 hsT y hy => lt_of_lt_of_le (hcd_gt s hs0 hsT)
    (cd_le a0 a1 b0 b1 c0 c1 hy), ?_⟩
  have hcdT : 1 ≤ centerDist a0 a1 b0 b1 c0 c1 T := by
    rcases lt_or_eq_of_le hT0 with hTpos | rfl
    · by_contra hlt
      push_neg at hlt
      set L := maxSpeed a0 a1 b0 b1 c0 c1 + 1
      have hL0 : 0 < L := by
        have : 0 ≤ maxSpeed a0 a1 b0 b1 c0 c1 :=
          (norm_nonneg (a1 - a0)).trans (le_max_left _ _)
        linarith
      have hLb : maxSpeed a0 a1 b0 b1 c0 c1 ≤ L := by linarith
      set δ := (1 - centerDist a0 a1 b0 b1 c0 c1 T) / (2 * L)
      have hδpos : 0 < δ := div_pos (by linarith) (by linarith)
      set s := max 0 (T - δ)
      have hs0 : 0 ≤ s := le_max_left _ _
      have hsT : s < T := max_lt hTpos (by linarith)
      have hfs := cd_lip a0 a1 b0 b1 c0 c1 hLb s T
      have habs : |s - T| ≤ δ := by
        rw [abs_of_neg (by linarith)]
        have := le_max_right 0 (T - δ)
        linarith
      have hmul : L * |s - T| ≤ L * δ := mul_le_mul_of_nonneg_left habs hL0.le
      have hLδ : L * δ = (1 - centerDist a0 a1 b0 b1 c0 c1 T) / 2 := by
        dsimp [δ]; field_simp
      have := hcd_gt s hs0 hsT
      linarith
    · exact h0.le
  intro y hy
  exact hcdT.trans (cd_le a0 a1 b0 b1 c0 c1 hy)

theorem inside_before_first {T : ℝ} (hT0 : 0 ≤ T)
    (hno : ∀ s : ℝ, 0 ≤ s → s < T → ¬ SphereContact a0 a1 b0 b1 c0 c1 s)
    (h0 : maxVertexNorm a0 a1 b0 b1 c0 c1 0 < 1) :
    (∀ s : ℝ, 0 ≤ s → s < T → ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 s, ‖y‖ < 1) ∧
    ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 T, ‖y‖ ≤ 1 := by
  have hmvn_lt : ∀ s : ℝ, 0 ≤ s → s < T → maxVertexNorm a0 a1 b0 b1 c0 c1 s < 1 := by
    intro s hs0 hsT
    by_contra hle
    push_neg at hle
    have hmem : (1 : ℝ) ∈ Set.Icc (maxVertexNorm a0 a1 b0 b1 c0 c1 0)
        (maxVertexNorm a0 a1 b0 b1 c0 c1 s) := ⟨h0.le, hle⟩
    obtain ⟨r, ⟨hr0, hrs⟩, hr⟩ :=
      intermediate_value_Icc hs0 (cont_mvn a0 a1 b0 b1 c0 c1).continuousOn hmem
    have hsc : SphereContact a0 a1 b0 b1 c0 c1 r :=
      (sphereContact_iff a0 a1 b0 b1 c0 c1 r).2
        ⟨(cd_le_mvn a0 a1 b0 b1 c0 c1 r).trans hr.le, hr.symm.le⟩
    exact hno r hr0 (lt_of_le_of_lt hrs hsT) hsc
  refine ⟨fun s hs0 hsT y hy => lt_of_le_of_lt (norm_le_mvn a0 a1 b0 b1 c0 c1 hy)
    (hmvn_lt s hs0 hsT), ?_⟩
  have hmvnT : maxVertexNorm a0 a1 b0 b1 c0 c1 T ≤ 1 := by
    rcases lt_or_eq_of_le hT0 with hTpos | rfl
    · by_contra hlt
      push_neg at hlt
      set L := maxSpeed a0 a1 b0 b1 c0 c1 + 1
      have hL0 : 0 < L := by
        have : 0 ≤ maxSpeed a0 a1 b0 b1 c0 c1 :=
          (norm_nonneg (a1 - a0)).trans (le_max_left _ _)
        linarith
      have hLb : maxSpeed a0 a1 b0 b1 c0 c1 ≤ L := by linarith
      set δ := (maxVertexNorm a0 a1 b0 b1 c0 c1 T - 1) / (2 * L)
      have hδpos : 0 < δ := div_pos (by linarith) (by linarith)
      set s := max 0 (T - δ)
      have hs0 : 0 ≤ s := le_max_left _ _
      have hsT : s < T := max_lt hTpos (by linarith)
      have hfs := mvn_lip a0 a1 b0 b1 c0 c1 hLb T s
      have habs : |T - s| ≤ δ := by
        rw [abs_of_pos (by linarith)]
        have := le_max_right 0 (T - δ)
        linarith
      have hmul : L * |T - s| ≤ L * δ := mul_le_mul_of_nonneg_left habs hL0.le
      have hLδ : L * δ = (maxVertexNorm a0 a1 b0 b1 c0 c1 T - 1) / 2 := by
        dsimp [δ]; field_simp
      have := hmvn_lt s hs0 hsT
      linarith
    · exact h0.le
  intro y hy
  exact (norm_le_mvn a0 a1 b0 b1 c0 c1 hy).trans hmvnT

theorem part1_main (L : ℝ) (hL : 0 < L) (hLb : maxSpeed a0 a1 b0 b1 c0 c1 ≤ L) :
    (∀ t : ℝ,
      (∀ x ∈ triSet a0 a1 b0 b1 c0 c1 t, sphereDist a0 a1 b0 b1 c0 c1 t ≤ |‖x‖ - 1|) ∧
      (∃ x ∈ triSet a0 a1 b0 b1 c0 c1 t, sphereDist a0 a1 b0 b1 c0 c1 t = |‖x‖ - 1|)) ∧
    (∀ n : ℕ, 0 ≤ advance a0 a1 b0 b1 c0 c1 L n ∧
        advance a0 a1 b0 b1 c0 c1 L n ≤ advance a0 a1 b0 b1 c0 c1 L (n + 1) ∧
        advance a0 a1 b0 b1 c0 c1 L (n + 1) ≤ 1) ∧
    (∀ (n : ℕ) (s : ℝ), 0 ≤ s → s < advance a0 a1 b0 b1 c0 c1 L n →
        ¬ SphereContact a0 a1 b0 b1 c0 c1 s) ∧
    ((∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 s) →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 T ∧
        (∀ s : ℝ, 0 ≤ s → s < T → ¬ SphereContact a0 a1 b0 b1 c0 c1 s) ∧
        Tendsto (advance a0 a1 b0 b1 c0 c1 L) atTop (𝓝 T) ∧
        (1 < centerDist a0 a1 b0 b1 c0 c1 0 →
          (∀ s : ℝ, 0 ≤ s → s < T → ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 s, 1 < ‖y‖) ∧
          ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 T, 1 ≤ ‖y‖) ∧
        (maxVertexNorm a0 a1 b0 b1 c0 c1 0 < 1 →
          (∀ s : ℝ, 0 ≤ s → s < T → ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 s, ‖y‖ < 1) ∧
          ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 T, ‖y‖ ≤ 1)) ∧
    ((¬ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 s) ↔
      ∃ n : ℕ, advance a0 a1 b0 b1 c0 c1 L n = 1 ∧
        0 < sphereDist a0 a1 b0 b1 c0 c1 1) := by
  obtain ⟨hb, hsafe, T, hT0, hT1, hle, htend, hfirst, hdich⟩ :=
    abstract_ca0 (sphereDist a0 a1 b0 b1 c0 c1) L hL
      (sd_nonneg a0 a1 b0 b1 c0 c1) (sd_lip a0 a1 b0 b1 c0 c1 hLb hL.le)
      (advance a0 a1 b0 b1 c0 c1 L) rfl (fun n => rfl)
  have hnc : ∀ s, 0 ≤ s → s < T → ¬ SphereContact a0 a1 b0 b1 c0 c1 s :=
    fun s h1 h2 => (sd_pos_iff a0 a1 b0 b1 c0 c1 s).1 (hfirst s h1 h2)
  have hcontT : (∃ s, 0 ≤ s ∧ s ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 s) →
      SphereContact a0 a1 b0 b1 c0 c1 T := by
    rintro ⟨s, hs0, hs1, hcs⟩
    rcases hdich with ⟨n, hn⟩ | hfT
    · have hTeq : T = 1 := le_antisymm hT1 (by rw [← hn]; exact hle n)
      rcases lt_or_eq_of_le hs1 with hlt | heq
      · exact absurd hcs ((sd_pos_iff a0 a1 b0 b1 c0 c1 s).1
          (hsafe n s hs0 (by rw [hn]; exact hlt)))
      · rw [hTeq, ← heq]; exact hcs
    · exact (sd_eq_zero_iff a0 a1 b0 b1 c0 c1 T).1 hfT
  refine ⟨sd_exact a0 a1 b0 b1 c0 c1, hb,
    fun n s h1 h2 => (sd_pos_iff a0 a1 b0 b1 c0 c1 s).1 (hsafe n s h1 h2),
    fun hex => ⟨T, hT0, hT1, hcontT hex, hnc, htend,
      outside_before_first a0 a1 b0 b1 c0 c1 hT0 hnc,
      inside_before_first a0 a1 b0 b1 c0 c1 hT0 hnc⟩,
    ?_⟩
  constructor
  · intro hno
    rcases hdich with ⟨n, hn⟩ | hfT
    · refine ⟨n, hn, ?_⟩
      exact (sd_pos_iff a0 a1 b0 b1 c0 c1 1).2
        fun h1 => hno ⟨1, zero_le_one, le_refl _, h1⟩
    · exact absurd ⟨T, hT0, hT1, (sd_eq_zero_iff a0 a1 b0 b1 c0 c1 T).1 hfT⟩ hno
  · rintro ⟨n, hn, hf1⟩ ⟨s, hs0, hs1, hcs⟩
    rcases lt_or_eq_of_le hs1 with hlt | heq
    · exact ((sd_pos_iff a0 a1 b0 b1 c0 c1 s).1
        (hsafe n s hs0 (by rw [hn]; exact hlt))) hcs
    · rw [heq] at hcs
      exact ((sd_pos_iff a0 a1 b0 b1 c0 c1 1).1 hf1) hcs

end TriGeom

/-! Section 3: Quadratic algebra and Part 2 (starting strictly inside) -/

theorem norm_add_smul_sq (p w : E) (t : ℝ) :
    ‖p + t • w‖ ^ 2 = ‖w‖ ^ 2 * t ^ 2 + 2 * inner ℝ p w * t + ‖p‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
  ring

theorem quad_root_plus (a b c : ℝ) (ha : 0 < a) (hdisc : 0 ≤ b ^ 2 - a * c) :
    a * ((-b + Real.sqrt (b ^ 2 - a * c)) / a) ^ 2 +
      2 * b * ((-b + Real.sqrt (b ^ 2 - a * c)) / a) + c = 0 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  field_simp [ha0]
  nlinarith [Real.sq_sqrt hdisc]

theorem quad_root_minus (a b c : ℝ) (ha : 0 < a) (hdisc : 0 ≤ b ^ 2 - a * c) :
    a * ((-b - Real.sqrt (b ^ 2 - a * c)) / a) ^ 2 +
      2 * b * ((-b - Real.sqrt (b ^ 2 - a * c)) / a) + c = 0 := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  field_simp [ha0]
  nlinarith [Real.sq_sqrt hdisc]

theorem quad_roots_eq (a b c t : ℝ) (ha : 0 < a) (hq : a * t ^ 2 + 2 * b * t + c = 0) :
    0 ≤ b ^ 2 - a * c ∧
      (t = (-b - Real.sqrt (b ^ 2 - a * c)) / a ∨
       t = (-b + Real.sqrt (b ^ 2 - a * c)) / a) := by
  have hsq : (a * t + b) ^ 2 = b ^ 2 - a * c := by nlinarith
  have hdisc : 0 ≤ b ^ 2 - a * c := by rw [← hsq]; exact sq_nonneg _
  refine ⟨hdisc, ?_⟩
  have hsq2 : (a * t + b) ^ 2 = (Real.sqrt (b ^ 2 - a * c)) ^ 2 := by
    rw [hsq, Real.sq_sqrt hdisc]
  have ha0 : a ≠ 0 := ne_of_gt ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq2 with h | h
  · right; field_simp [ha0]; linarith
  · left; field_simp [ha0]; linarith

theorem quad_neg_between (a b c t : ℝ) (ha : 0 < a) (hdisc : 0 ≤ b ^ 2 - a * c)
    (h1 : (-b - Real.sqrt (b ^ 2 - a * c)) / a < t)
    (h2 : t < (-b + Real.sqrt (b ^ 2 - a * c)) / a) :
    a * t ^ 2 + 2 * b * t + c < 0 := by
  have h1' : -b - Real.sqrt (b ^ 2 - a * c) < a * t := by
    have := (div_lt_iff₀ ha).1 h1; linarith
  have h2' : a * t < -b + Real.sqrt (b ^ 2 - a * c) := by
    have := (lt_div_iff₀ ha).1 h2; linarith
  have hsq : (a * t + b) ^ 2 < (Real.sqrt (b ^ 2 - a * c)) ^ 2 := by nlinarith
  rw [Real.sq_sqrt hdisc] at hsq
  nlinarith

theorem innerVertexCandidate_card (p0 p1 : E) : (innerVertexCandidate p0 p1).card ≤ 1 := by
  unfold innerVertexCandidate
  dsimp only
  split_ifs <;> simp

theorem innerVertexCandidate_sound {p0 p1 : E} {t : ℝ} (ht : t ∈ innerVertexCandidate p0 p1) :
    0 ≤ t ∧ t ≤ 1 ∧ ‖move p0 p1 t‖ = 1 := by
  unfold innerVertexCandidate at ht
  dsimp only at ht
  split_ifs at ht with h1 h2
  · simp only [Finset.mem_singleton] at ht
    subst ht
    refine ⟨h2.1, h2.2, ?_⟩
    have hsq : ‖move p0 p1 ((-inner ℝ p0 (p1 - p0) +
        Real.sqrt (inner ℝ p0 (p1 - p0) ^ 2 - ‖p1 - p0‖ ^ 2 * (‖p0‖ ^ 2 - 1))) /
        ‖p1 - p0‖ ^ 2)‖ ^ 2 = 1 := by
      unfold move
      rw [norm_add_smul_sq]
      have hq := quad_root_plus (‖p1 - p0‖ ^ 2) (inner ℝ p0 (p1 - p0)) (‖p0‖ ^ 2 - 1) h1.1 h1.2
      linarith
    nlinarith [norm_nonneg (move p0 p1 ((-inner ℝ p0 (p1 - p0) +
      Real.sqrt (inner ℝ p0 (p1 - p0) ^ 2 - ‖p1 - p0‖ ^ 2 * (‖p0‖ ^ 2 - 1))) /
      ‖p1 - p0‖ ^ 2))]
  · simp at ht
  · simp at ht

theorem innerVertexCandidate_mem_of_exit {p0 p1 : E} {T : ℝ}
    (hp0 : ‖p0‖ < 1) (hT0 : 0 < T) (hT1 : T ≤ 1) (hnorm : ‖move p0 p1 T‖ = 1) :
    T ∈ innerVertexCandidate p0 p1 := by
  set w := p1 - p0
  have hw0 : w ≠ 0 := by
    intro hw
    have : move p0 p1 T = p0 := by
      unfold move
      rw [show p1 - p0 = 0 from hw, smul_zero, add_zero]
    rw [this] at hnorm
    linarith
  have ha : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw0)
  have hq : ‖w‖ ^ 2 * T ^ 2 + 2 * inner ℝ p0 w * T + (‖p0‖ ^ 2 - 1) = 0 := by
    have hsq : ‖move p0 p1 T‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    unfold move at hsq
    rw [norm_add_smul_sq] at hsq
    linarith
  obtain ⟨hdisc, hroot⟩ := quad_roots_eq (‖w‖ ^ 2) (inner ℝ p0 w) (‖p0‖ ^ 2 - 1) T ha hq
  have hc : ‖p0‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg p0]
  have hTeq : T = (-inner ℝ p0 w + Real.sqrt (inner ℝ p0 w ^ 2 - ‖w‖ ^ 2 * (‖p0‖ ^ 2 - 1))) /
      ‖w‖ ^ 2 := by
    rcases hroot with hm | hp
    · exfalso
      have hgt : inner ℝ p0 w ^ 2 <
          (Real.sqrt (inner ℝ p0 w ^ 2 - ‖w‖ ^ 2 * (‖p0‖ ^ 2 - 1))) ^ 2 := by
        rw [Real.sq_sqrt hdisc]; nlinarith
      have hnum : -inner ℝ p0 w -
          Real.sqrt (inner ℝ p0 w ^ 2 - ‖w‖ ^ 2 * (‖p0‖ ^ 2 - 1)) < 0 := by
        nlinarith [Real.sqrt_nonneg (inner ℝ p0 w ^ 2 - ‖w‖ ^ 2 * (‖p0‖ ^ 2 - 1))]
      have hneg : T < 0 := by rw [hm]; exact div_neg_of_neg_of_pos hnum ha
      linarith
    · exact hp
  unfold innerVertexCandidate
  dsimp only
  rw [if_pos ⟨ha, hdisc⟩]
  have hrange : 0 ≤ (-inner ℝ p0 w +
      Real.sqrt (inner ℝ p0 w ^ 2 - ‖w‖ ^ 2 * (‖p0‖ ^ 2 - 1))) / ‖w‖ ^ 2 ∧
      (-inner ℝ p0 w + Real.sqrt (inner ℝ p0 w ^ 2 - ‖w‖ ^ 2 * (‖p0‖ ^ 2 - 1))) /
      ‖w‖ ^ 2 ≤ 1 := by
    rw [← hTeq]; exact ⟨hT0.le, hT1⟩
  rw [if_pos hrange, Finset.mem_singleton]
  exact hTeq

theorem part2_main (a0 a1 b0 b1 c0 c1 : E) (h0 : maxVertexNorm a0 a1 b0 b1 c0 c1 0 < 1) :
    (innerCandidates a0 a1 b0 b1 c0 c1).card ≤ 3 ∧
    (∀ t ∈ innerCandidates a0 a1 b0 b1 c0 c1,
      0 ≤ t ∧ t ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 t) ∧
    ((∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 s) ↔
      (innerCandidates a0 a1 b0 b1 c0 c1).Nonempty) ∧
    (∀ T : ℝ, 0 ≤ T → T ≤ 1 → SphereContact a0 a1 b0 b1 c0 c1 T →
      (∀ s : ℝ, 0 ≤ s → s < T → ¬ SphereContact a0 a1 b0 b1 c0 c1 s) →
      T ∈ innerCandidates a0 a1 b0 b1 c0 c1 ∧
      ∀ t ∈ innerCandidates a0 a1 b0 b1 c0 c1, T ≤ t) := by
  have hcard : (innerCandidates a0 a1 b0 b1 c0 c1).card ≤ 3 := by
    unfold innerCandidates
    calc _ ≤ (innerVertexCandidate a0 a1 ∪ innerVertexCandidate b0 b1).card +
            (innerVertexCandidate c0 c1).card := Finset.card_union_le _ _
      _ ≤ (innerVertexCandidate a0 a1).card + (innerVertexCandidate b0 b1).card +
            (innerVertexCandidate c0 c1).card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + 1 + 1 := by
          gcongr
          · exact innerVertexCandidate_card a0 a1
          · exact innerVertexCandidate_card b0 b1
          · exact innerVertexCandidate_card c0 c1
      _ = 3 := by norm_num
  have hsound : ∀ t ∈ innerCandidates a0 a1 b0 b1 c0 c1,
      0 ≤ t ∧ t ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 t := by
    intro t ht
    unfold innerCandidates at ht
    simp only [Finset.mem_union] at ht
    rcases ht with (ha | hb) | hc
    · obtain ⟨h1, h2, h3⟩ := innerVertexCandidate_sound ha
      exact ⟨h1, h2, move a0 a1 t, move_a_mem a0 a1 b0 b1 c0 c1 t, h3⟩
    · obtain ⟨h1, h2, h3⟩ := innerVertexCandidate_sound hb
      exact ⟨h1, h2, move b0 b1 t, move_b_mem a0 a1 b0 b1 c0 c1 t, h3⟩
    · obtain ⟨h1, h2, h3⟩ := innerVertexCandidate_sound hc
      exact ⟨h1, h2, move c0 c1 t, move_c_mem a0 a1 b0 b1 c0 c1 t, h3⟩
  have hfirst : ∀ T : ℝ, 0 ≤ T → T ≤ 1 → SphereContact a0 a1 b0 b1 c0 c1 T →
      (∀ s : ℝ, 0 ≤ s → s < T → ¬ SphereContact a0 a1 b0 b1 c0 c1 s) →
      T ∈ innerCandidates a0 a1 b0 b1 c0 c1 ∧
      ∀ t ∈ innerCandidates a0 a1 b0 b1 c0 c1, T ≤ t := by
    intro T hT0 hT1 hscT hno
    have hmin : ∀ t ∈ innerCandidates a0 a1 b0 b1 c0 c1, T ≤ t := by
      intro t ht
      obtain ⟨ht0, _, hts⟩ := hsound t ht
      by_contra hlt
      push_neg at hlt
      exact hno t ht0 hlt hts
    refine ⟨?_, hmin⟩
    have hTpos : 0 < T := by
      rcases lt_or_eq_of_le hT0 with h | rfl
      · exact h
      · exfalso
        have := ((sphereContact_iff a0 a1 b0 b1 c0 c1 0).1 hscT).2
        linarith
    have hin := (inside_before_first a0 a1 b0 b1 c0 c1 hT0 hno h0).2
    have hmvn_le : maxVertexNorm a0 a1 b0 b1 c0 c1 T ≤ 1 := by
      obtain ⟨x, hx, hxe⟩ := mvn_attain a0 a1 b0 b1 c0 c1 T
      rw [hxe]; exact hin x hx
    have hmvn_ge : 1 ≤ maxVertexNorm a0 a1 b0 b1 c0 c1 T :=
      ((sphereContact_iff a0 a1 b0 b1 c0 c1 T).1 hscT).2
    have hmvn_eq : maxVertexNorm a0 a1 b0 b1 c0 c1 T = 1 := le_antisymm hmvn_le hmvn_ge
    have ha0 : ‖a0‖ < 1 := by
      have h := lt_of_le_of_lt (le_max_left ‖move a0 a1 0‖ _) h0
      simpa [move] using h
    have hb0 : ‖b0‖ < 1 := by
      have h := lt_of_le_of_lt (le_trans (le_max_left ‖move b0 b1 0‖ ‖move c0 c1 0‖)
        (le_max_right ‖move a0 a1 0‖ _)) h0
      simpa [move] using h
    have hc0 : ‖c0‖ < 1 := by
      have h := lt_of_le_of_lt (le_trans (le_max_right ‖move b0 b1 0‖ ‖move c0 c1 0‖)
        (le_max_right ‖move a0 a1 0‖ _)) h0
      simpa [move] using h
    unfold innerCandidates
    simp only [Finset.mem_union]
    unfold maxVertexNorm at hmvn_eq
    rcases le_total ‖move a0 a1 T‖ (max ‖move b0 b1 T‖ ‖move c0 c1 T‖) with h1 | h1
    · rw [max_eq_right h1] at hmvn_eq
      rcases le_total ‖move b0 b1 T‖ ‖move c0 c1 T‖ with h2 | h2
      · rw [max_eq_right h2] at hmvn_eq
        exact Or.inr (innerVertexCandidate_mem_of_exit hc0 hTpos hT1 hmvn_eq)
      · rw [max_eq_left h2] at hmvn_eq
        exact Or.inl (Or.inr (innerVertexCandidate_mem_of_exit hb0 hTpos hT1 hmvn_eq))
    · rw [max_eq_left h1] at hmvn_eq
      exact Or.inl (Or.inl (innerVertexCandidate_mem_of_exit ha0 hTpos hT1 hmvn_eq))
  refine ⟨hcard, hsound, ?_, hfirst⟩
  constructor
  · intro hex
    set L := maxSpeed a0 a1 b0 b1 c0 c1 + 1
    have hL0 : 0 < L := by
      have : 0 ≤ maxSpeed a0 a1 b0 b1 c0 c1 :=
        (norm_nonneg (a1 - a0)).trans (le_max_left _ _)
      linarith
    obtain ⟨_, _, _, hconv, _⟩ := part1_main a0 a1 b0 b1 c0 c1 L hL0 (by linarith)
    obtain ⟨T, hT0, hT1, hscT, hno, _, _, _⟩ := hconv hex
    exact ⟨T, (hfirst T hT0 hT1 hscT hno).1⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, hsound t ht⟩

/-! Section 4: 3D cross product identities and Part 3 (pure translation) -/

theorem inner_eq_sum3 (x y : E) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem norm_sq_eq_sum3 (x : E) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum3]
  ring

theorem cross3_apply_0 (x y : E) :
    cross3 x y 0 = x 1 * y 2 - x 2 * y 1 := by
  simp [cross3, crossProduct]

theorem cross3_apply_1 (x y : E) :
    cross3 x y 1 = x 2 * y 0 - x 0 * y 2 := by
  simp [cross3, crossProduct]

theorem cross3_apply_2 (x y : E) :
    cross3 x y 2 = x 0 * y 1 - x 1 * y 0 := by
  simp [cross3, crossProduct]

theorem inner_cross3_left (x y : E) : inner ℝ x (cross3 x y) = 0 := by
  rw [inner_eq_sum3, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

theorem inner_cross3_right (x y : E) : inner ℝ y (cross3 x y) = 0 := by
  rw [inner_eq_sum3, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

theorem norm_cross3_sq (x y : E) :
    ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y) ^ 2 := by
  rw [norm_sq_eq_sum3, norm_sq_eq_sum3, norm_sq_eq_sum3, inner_eq_sum3,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

theorem decomp_3d (d e1 e2 : E) :
    ‖cross3 e1 e2‖ ^ 2 • d =
      inner ℝ (cross3 d e2) (cross3 e1 e2) • e1 +
      inner ℝ (cross3 e1 d) (cross3 e1 e2) • e2 +
      inner ℝ d (cross3 e1 e2) • cross3 e1 e2 := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      inner_eq_sum3, norm_sq_eq_sum3,
      cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

theorem ortho_to_plane_id (w e1 e2 : E) :
    ‖cross3 e1 e2‖ ^ 2 • w - inner ℝ w (cross3 e1 e2) • cross3 e1 e2 =
      -(cross3 (cross3 e1 e2) (inner ℝ w e1 • e2 - inner ℝ w e2 • e1)) := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      inner_eq_sum3, norm_sq_eq_sum3,
      cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

theorem ortho_to_plane (w e1 e2 : E) (h1 : inner ℝ w e1 = 0) (h2 : inner ℝ w e2 = 0) :
    ‖cross3 e1 e2‖ ^ 2 • w = inner ℝ w (cross3 e1 e2) • cross3 e1 e2 := by
  have hid := ortho_to_plane_id w e1 e2
  rw [h1, h2, zero_smul, zero_smul, sub_zero] at hid
  have hz : cross3 (cross3 e1 e2) 0 = 0 := by
    ext i
    fin_cases i <;> simp [cross3_apply_0, cross3_apply_1, cross3_apply_2]
  rw [hz, neg_zero] at hid
  exact sub_eq_zero.1 hid

theorem inner_cross3_basis_left (e1 e2 : E) (u w : ℝ) :
    inner ℝ (cross3 (u • e1 + w • e2) e2) (cross3 e1 e2) = u * ‖cross3 e1 e2‖ ^ 2 := by
  simp only [inner_eq_sum3, norm_sq_eq_sum3, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem inner_cross3_basis_right (e1 e2 : E) (u w : ℝ) :
    inner ℝ (cross3 e1 (u • e1 + w • e2)) (cross3 e1 e2) = w * ‖cross3 e1 e2‖ ^ 2 := by
  simp only [inner_eq_sum3, norm_sq_eq_sum3, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem first_order_opt {x d : E} {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ ε : ℝ, |ε| ≤ δ → ‖x‖ ^ 2 ≤ ‖x + ε • d‖ ^ 2) :
    inner ℝ x d = 0 := by
  by_contra hne
  have h1 : ∀ ε : ℝ, |ε| ≤ δ → 0 ≤ 2 * inner ℝ x d * ε + ‖d‖ ^ 2 * ε ^ 2 := by
    intro ε hε
    have hm := hmin ε hε
    rw [norm_add_smul_sq] at hm
    linarith
  have hd : 0 < ‖d‖ ^ 2 + 1 := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set ε := min δ ((-inner ℝ x d) / (‖d‖ ^ 2 + 1))
    have hε_pos : 0 < ε := lt_min hδ (div_pos (by linarith) hd)
    have hε_le : |ε| ≤ δ := by rw [abs_of_pos hε_pos]; exact min_le_left _ _
    have hε_bd : ε * (‖d‖ ^ 2 + 1) ≤ -inner ℝ x d :=
      (le_div_iff₀ hd).1 (min_le_right _ _)
    have hge := h1 ε hε_le
    nlinarith [sq_nonneg ε]
  · set ε := min δ (inner ℝ x d / (‖d‖ ^ 2 + 1))
    have hε_pos : 0 < ε := lt_min hδ (div_pos hgt hd)
    have hε_le : |-ε| ≤ δ := by rw [abs_neg, abs_of_pos hε_pos]; exact min_le_left _ _
    have hε_bd : ε * (‖d‖ ^ 2 + 1) ≤ inner ℝ x d :=
      (le_div_iff₀ hd).1 (min_le_right _ _)
    have hge := h1 (-ε) hε_le
    nlinarith [sq_nonneg ε]

theorem collinear_mem_edge (a0 b0 c0 : E) (u w : ℝ)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w ≤ 1)
    (hcross : cross3 (b0 - a0) (c0 - a0) = 0) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (1 - u - w) • a0 + u • b0 + w • c0 = (1 - s) • a0 + s • b0) ∨
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (1 - u - w) • a0 + u • b0 + w • c0 = (1 - s) • b0 + s • c0) ∨
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (1 - u - w) • a0 + u • b0 + w • c0 = (1 - s) • c0 + s • a0) := by
  set e1 := b0 - a0
  set e2 := c0 - a0
  by_cases he1 : e1 = 0
  · right; right
    refine ⟨1 - w, by linarith, by linarith, ?_⟩
    have hb : b0 = a0 := sub_eq_zero.1 he1
    rw [hb]; module
  · have he1_pos : 0 < ‖e1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 he1)
    have hnorm0 : ‖cross3 e1 e2‖ ^ 2 = 0 := by rw [hcross, norm_zero, zero_pow two_ne_zero]
    rw [norm_cross3_sq] at hnorm0
    set lam := inner ℝ e1 e2 / ‖e1‖ ^ 2
    have he2_eq : e2 = lam • e1 := by
      have hr : ‖e2 - lam • e1‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm]
        have hne : ‖e1‖ ^ 2 ≠ 0 := ne_of_gt he1_pos
        dsimp [lam]
        field_simp [hne]
        linarith
      have h0 : ‖e2 - lam • e1‖ = 0 := by nlinarith [norm_nonneg (e2 - lam • e1)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h0)
    have hx : (1 - u - w) • a0 + u • b0 + w • c0 = a0 + (u + lam * w) • e1 := by
      have h1 : (1 - u - w) • a0 + u • b0 + w • c0 = a0 + u • e1 + w • e2 := by
        simp only [e1, e2]; module
      rw [h1, he2_eq]; module
    by_cases hlam0 : lam < 0
    · right; left
      set s := (1 - u - lam * w) / (1 - lam)
      have hden : 0 < 1 - lam := by linarith
      refine ⟨s, div_nonneg (by nlinarith) hden.le, (div_le_one hden).2 (by nlinarith), ?_⟩
      rw [hx]
      have hbc : (1 - s) • b0 + s • c0 = a0 + (1 + s * (lam - 1)) • e1 := by
        have h2 : (1 - s) • b0 + s • c0 = a0 + (1 - s) • e1 + s • e2 := by
          simp only [e1, e2]; module
        rw [h2, he2_eq]; module
      rw [hbc]
      congr 2
      have hne : 1 - lam ≠ 0 := ne_of_gt hden
      dsimp [s]
      field_simp [hne]
      ring
    · push_neg at hlam0
      by_cases hlam1 : lam ≤ 1
      · left
        refine ⟨u + lam * w, by nlinarith, by nlinarith, ?_⟩
        rw [hx]
        simp only [e1]; module
      · push_neg at hlam1
        right; right
        set s := 1 - (u + lam * w) / lam
        have hlam_pos : 0 < lam := by linarith
        refine ⟨s, ?_, ?_, ?_⟩
        · dsimp [s]
          have : (u + lam * w) / lam ≤ 1 := (div_le_one hlam_pos).2 (by nlinarith)
          linarith
        · dsimp [s]
          have : 0 ≤ (u + lam * w) / lam := div_nonneg (by nlinarith) hlam_pos.le
          linarith
        · rw [hx]
          have hca : (1 - s) • c0 + s • a0 = a0 + ((1 - s) * lam) • e1 := by
            have h3 : (1 - s) • c0 + s • a0 = a0 + (1 - s) • e2 := by
              simp only [e2]; module
            rw [h3, he2_eq]; module
          rw [hca]
          congr 2
          have hne : lam ≠ 0 := ne_of_gt hlam_pos
          dsimp [s]
          field_simp [hne]
          ring

theorem triangle_trans (a0 b0 c0 v : E) (t u w : ℝ) :
    triangle a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) t u w =
      ((1 - u - w) • a0 + u • b0 + w • c0) + t • v := by
  simp only [triangle, move, add_sub_cancel_left]
  module

theorem outerVertexCandidate_card (p v : E) : (outerVertexCandidate p v).card ≤ 1 := by
  unfold outerVertexCandidate; dsimp only; split_ifs <;> simp

theorem edgeCandidate_card (p q v : E) : (edgeCandidate p q v).card ≤ 1 := by
  unfold edgeCandidate; dsimp only; split_ifs <;> simp

theorem faceCandidate_card (a0 b0 c0 v : E) : (faceCandidate a0 b0 c0 v).card ≤ 1 := by
  unfold faceCandidate; dsimp only; split_ifs <;> simp

theorem outerVertexCandidate_sound {p v : E} {t : ℝ} (ht : t ∈ outerVertexCandidate p v) :
    0 ≤ t ∧ t ≤ 1 ∧ ‖p + t • v‖ = 1 := by
  unfold outerVertexCandidate at ht
  dsimp only at ht
  split_ifs at ht with h1 h2
  · simp only [Finset.mem_singleton] at ht
    subst ht
    refine ⟨h2.1, h2.2, ?_⟩
    have hsq : ‖p + ((-inner ℝ p v -
        Real.sqrt (inner ℝ p v ^ 2 - ‖v‖ ^ 2 * (‖p‖ ^ 2 - 1))) / ‖v‖ ^ 2) • v‖ ^ 2 = 1 := by
      rw [norm_add_smul_sq]
      have hq := quad_root_minus (‖v‖ ^ 2) (inner ℝ p v) (‖p‖ ^ 2 - 1) h1.1 h1.2
      linarith
    nlinarith [norm_nonneg (p + ((-inner ℝ p v -
      Real.sqrt (inner ℝ p v ^ 2 - ‖v‖ ^ 2 * (‖p‖ ^ 2 - 1))) / ‖v‖ ^ 2) • v)]
  · simp at ht
  · simp at ht

theorem edgeCandidate_sound {p q v : E} {t : ℝ} (ht : t ∈ edgeCandidate p q v) :
    0 ≤ t ∧ t ≤ 1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ‖((1 - s) • p + s • q) + t • v‖ = 1 := by
  unfold edgeCandidate at ht
  dsimp only at ht
  split_ifs at ht with hee h1 h2
  · simp only [Finset.mem_singleton] at ht
    subst ht
    set e := q - p
    set ee := ‖e‖ ^ 2
    set pPerp := p - (inner ℝ p e / ee) • e
    set vPerp := v - (inner ℝ v e / ee) • e
    set t0 := (-inner ℝ pPerp vPerp -
      Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1))) / ‖vPerp‖ ^ 2
    set s0 := -(inner ℝ (p + t0 • v) e) / ee
    refine ⟨h2.1, h2.2.1, s0, h2.2.2.1, h2.2.2.2, ?_⟩
    have hpt : ((1 - s0) • p + s0 • q) + t0 • v = pPerp + t0 • vPerp := by
      have hs0 : s0 = -(inner ℝ p e / ee) - t0 * (inner ℝ v e / ee) := by
        dsimp [s0]
        rw [inner_add_left, inner_smul_left]
        simp only [conj_trivial]
        ring
      have hlhs : ((1 - s0) • p + s0 • q) + t0 • v = p + s0 • e + t0 • v := by
        dsimp [e]; module
      rw [hlhs, hs0]
      dsimp [pPerp, vPerp]
      module
    rw [hpt]
    have hsq : ‖pPerp + t0 • vPerp‖ ^ 2 = 1 := by
      rw [norm_add_smul_sq]
      have hq := quad_root_minus (‖vPerp‖ ^ 2) (inner ℝ pPerp vPerp) (‖pPerp‖ ^ 2 - 1) h1.1 h1.2
      linarith
    nlinarith [norm_nonneg (pPerp + t0 • vPerp)]
  · simp at ht
  · simp at ht
  · simp at ht

theorem face_min_abs {a0n vn norm_n : ℝ} (hn : 0 < norm_n) (hvn : vn ≠ 0) :
    let t := min ((norm_n - a0n) / vn) ((-norm_n - a0n) / vn)
    |a0n + t * vn| = norm_n := by
  dsimp only
  rcases lt_or_gt_of_ne hvn with hneg | hpos
  · have hle : (norm_n - a0n) / vn ≤ (-norm_n - a0n) / vn := by
      have hpos_neg : 0 ≤ -vn := by linarith
      have h1 : (-norm_n - a0n) / (-vn) ≤ (norm_n - a0n) / (-vn) :=
        div_le_div_of_nonneg_right (by linarith) hpos_neg
      have e1 : (norm_n - a0n) / vn = -((norm_n - a0n) / (-vn)) := by rw [div_neg, neg_neg]
      have e2 : (-norm_n - a0n) / vn = -((-norm_n - a0n) / (-vn)) := by rw [div_neg, neg_neg]
      linarith
    rw [min_eq_left hle, div_mul_cancel₀ _ hvn]
    have : a0n + (norm_n - a0n) = norm_n := by ring
    rw [this, abs_of_pos hn]
  · have hle : (-norm_n - a0n) / vn ≤ (norm_n - a0n) / vn :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    rw [min_eq_right hle, div_mul_cancel₀ _ hvn]
    have : a0n + (-norm_n - a0n) = -norm_n := by ring
    rw [this, abs_neg, abs_of_pos hn]

theorem face_between_lt {a0n vn norm_n s : ℝ} (hn : 0 < norm_n) (hvn : vn ≠ 0)
    (h1 : min ((norm_n - a0n) / vn) ((-norm_n - a0n) / vn) < s)
    (h2 : s < max ((norm_n - a0n) / vn) ((-norm_n - a0n) / vn)) :
    |a0n + s * vn| < norm_n := by
  rcases lt_or_gt_of_ne hvn with hneg | hpos
  · have hle : (norm_n - a0n) / vn ≤ (-norm_n - a0n) / vn := by
      have hpos_neg : 0 ≤ -vn := by linarith
      have h1 : (-norm_n - a0n) / (-vn) ≤ (norm_n - a0n) / (-vn) :=
        div_le_div_of_nonneg_right (by linarith) hpos_neg
      have e1 : (norm_n - a0n) / vn = -((norm_n - a0n) / (-vn)) := by rw [div_neg, neg_neg]
      have e2 : (-norm_n - a0n) / vn = -((-norm_n - a0n) / (-vn)) := by rw [div_neg, neg_neg]
      linarith
    rw [min_eq_left hle] at h1
    rw [max_eq_right hle] at h2
    have h1' : s * vn < norm_n - a0n := by
      have := mul_lt_mul_of_neg_right h1 hneg
      rwa [div_mul_cancel₀ _ hvn] at this
    have h2' : -norm_n - a0n < s * vn := by
      have := mul_lt_mul_of_neg_right h2 hneg
      rwa [div_mul_cancel₀ _ hvn] at this
    rw [abs_lt]; constructor <;> linarith
  · have hle : (-norm_n - a0n) / vn ≤ (norm_n - a0n) / vn :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    rw [min_eq_right hle] at h1
    rw [max_eq_left hle] at h2
    have h1' : -norm_n - a0n < s * vn := by
      have := mul_lt_mul_of_pos_right h1 hpos
      rwa [div_mul_cancel₀ _ hvn] at this
    have h2' : s * vn < norm_n - a0n := by
      have := mul_lt_mul_of_pos_right h2 hpos
      rwa [div_mul_cancel₀ _ hvn] at this
    rw [abs_lt]; constructor <;> linarith

theorem faceCandidate_sound {a0 b0 c0 v : E} {t : ℝ} (ht : t ∈ faceCandidate a0 b0 c0 v) :
    0 ≤ t ∧ t ≤ 1 ∧ SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) t := by
  unfold faceCandidate at ht
  dsimp only at ht
  split_ifs at ht with h1 h2
  · simp only [Finset.mem_singleton] at ht
    subst ht
    set e1 := b0 - a0
    set e2 := c0 - a0
    set n := cross3 e1 e2
    set nn := ‖n‖ ^ 2
    set vn := inner ℝ v n
    set t0 := min ((‖n‖ - inner ℝ a0 n) / vn) ((-‖n‖ - inner ℝ a0 n) / vn)
    set h := inner ℝ (a0 + t0 • v) n
    set xPlane := (h / nn) • n
    set d := xPlane - t0 • v - a0
    set u := inner ℝ (cross3 d e2) n / nn
    set w := inner ℝ (cross3 e1 d) n / nn
    refine ⟨h2.1, h2.2.1, xPlane, ?_, ?_⟩
    · have hdn : inner ℝ d n = 0 := by
        dsimp [d, xPlane]
        rw [inner_sub_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
        have hnn0 : nn ≠ 0 := ne_of_gt h1.1
        have hh : h = inner ℝ a0 n + t0 * vn := by
          dsimp [h, vn]; rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]
        rw [div_mul_cancel₀ _ hnn0, hh]
        dsimp [vn]
        rw [inner_smul_left]
        simp only [conj_trivial]
        ring
      have hdeq : d = u • e1 + w • e2 := by
        have hdec := decomp_3d d e1 e2
        change nn • d = inner ℝ (cross3 d e2) n • e1 +
          inner ℝ (cross3 e1 d) n • e2 + inner ℝ d n • n at hdec
        rw [hdn, zero_smul, add_zero] at hdec
        have hnn0 : nn ≠ 0 := ne_of_gt h1.1
        have hinv : nn⁻¹ • (nn • d) = d := by rw [smul_smul, inv_mul_cancel₀ hnn0, one_smul]
        rw [← hinv, hdec, smul_add, smul_smul, smul_smul]
        simp only [u, w, div_eq_inv_mul]
      refine (mem_triSet a0 (a0 + v) b0 (b0 + v) c0 (c0 + v)).2
        ⟨u, w, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, ?_⟩
      rw [triangle_trans]
      have hx : xPlane = a0 + d + t0 • v := by dsimp [d]; abel
      rw [hx, hdeq]
      dsimp [e1, e2]
      module
    · have hn_pos : 0 < ‖n‖ := by nlinarith [norm_nonneg n, h1.1]
      have habs : |h| = ‖n‖ := by
        have hh : h = inner ℝ a0 n + t0 * vn := by
          dsimp [h, vn]; rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]
        rw [hh]
        exact face_min_abs hn_pos h1.2
      dsimp [xPlane]
      rw [norm_smul, Real.norm_eq_abs, abs_div, habs, abs_of_pos h1.1]
      have hn0 : ‖n‖ ≠ 0 := ne_of_gt hn_pos
      dsimp [nn]
      field_simp [hn0]
  · simp at ht
  · simp at ht

theorem outerVertexCandidate_mem_of_first {p v : E} {T : ℝ}
    (hp : 1 < ‖p‖) (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hnorm : ‖p + T • v‖ = 1)
    (hbefore : ∀ s : ℝ, 0 ≤ s → s < T → 1 < ‖p + s • v‖) :
    T ∈ outerVertexCandidate p v := by
  have hv0 : v ≠ 0 := by
    intro hv
    rw [hv, smul_zero, add_zero] at hnorm
    linarith
  have ha : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv0)
  have hq : ‖v‖ ^ 2 * T ^ 2 + 2 * inner ℝ p v * T + (‖p‖ ^ 2 - 1) = 0 := by
    have hsq : ‖p + T • v‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    rw [norm_add_smul_sq] at hsq
    linarith
  obtain ⟨hdisc, hroot⟩ := quad_roots_eq (‖v‖ ^ 2) (inner ℝ p v) (‖p‖ ^ 2 - 1) T ha hq
  have hc : 0 < ‖p‖ ^ 2 - 1 := by nlinarith [norm_nonneg p]
  have hTeq : T = (-inner ℝ p v - Real.sqrt (inner ℝ p v ^ 2 - ‖v‖ ^ 2 * (‖p‖ ^ 2 - 1))) /
      ‖v‖ ^ 2 := by
    rcases hroot with hm | hplus
    · exact hm
    · set r1 := (-inner ℝ p v - Real.sqrt (inner ℝ p v ^ 2 - ‖v‖ ^ 2 * (‖p‖ ^ 2 - 1))) /
        ‖v‖ ^ 2
      by_cases hsq0 : Real.sqrt (inner ℝ p v ^ 2 - ‖v‖ ^ 2 * (‖p‖ ^ 2 - 1)) = 0
      · dsimp [r1]; rw [hplus, hsq0, add_zero, sub_zero]
      · exfalso
        have hsqrt_pos : 0 < Real.sqrt (inner ℝ p v ^ 2 - ‖v‖ ^ 2 * (‖p‖ ^ 2 - 1)) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsq0)
        have hr1_lt : r1 < T := by
          rw [hplus]
          dsimp [r1]
          exact div_lt_div_of_pos_right (by linarith) ha
        have hprod : r1 * T = (‖p‖ ^ 2 - 1) / ‖v‖ ^ 2 := by
          rw [hplus]
          dsimp [r1]
          have ha0 : ‖v‖ ^ 2 ≠ 0 := ne_of_gt ha
          field_simp [ha0]
          nlinarith [Real.sq_sqrt hdisc]
        have hr1_pos : 0 < r1 := by
          have : 0 < r1 * T := by rw [hprod]; exact div_pos hc ha
          nlinarith
        have hq1 : ‖p + r1 • v‖ ^ 2 = 1 := by
          rw [norm_add_smul_sq]
          have := quad_root_minus (‖v‖ ^ 2) (inner ℝ p v) (‖p‖ ^ 2 - 1) ha hdisc
          linarith
        have hb1 := hbefore r1 hr1_pos.le hr1_lt
        nlinarith [norm_nonneg (p + r1 • v)]
  unfold outerVertexCandidate
  dsimp only
  rw [if_pos ⟨ha, hdisc⟩]
  have hrange : 0 ≤ (-inner ℝ p v -
      Real.sqrt (inner ℝ p v ^ 2 - ‖v‖ ^ 2 * (‖p‖ ^ 2 - 1))) / ‖v‖ ^ 2 ∧
      (-inner ℝ p v - Real.sqrt (inner ℝ p v ^ 2 - ‖v‖ ^ 2 * (‖p‖ ^ 2 - 1))) /
      ‖v‖ ^ 2 ≤ 1 := by
    rw [← hTeq]; exact ⟨hT0.le, hT1⟩
  rw [if_pos hrange, Finset.mem_singleton]
  exact hTeq

theorem open_edge_contact_mem {p q v : E} {T s0 : ℝ}
    (hs0_pos : 0 < s0) (hs0_lt : s0 < 1)
    (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hnorm : ‖((1 - s0) • p + s0 • q) + T • v‖ = 1)
    (hminT : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 1 ≤ ‖((1 - s) • p + s • q) + T • v‖)
    (hbefore : ∀ t : ℝ, 0 ≤ t → t < T → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      1 < ‖((1 - s) • p + s • q) + t • v‖) :
    T ∈ outerVertexCandidate p v ∪ edgeCandidate p q v := by
  set e := q - p
  by_cases he0 : e = 0
  · rw [Finset.mem_union]; left
    have hqp : q = p := sub_eq_zero.1 he0
    have hpeq : ∀ s : ℝ, (1 - s) • p + s • q = p := by
      intro s; rw [hqp]; module
    rw [hpeq s0] at hnorm
    have hp1 : 1 < ‖p‖ := by
      have := hbefore 0 (le_refl _) hT0 0 (le_refl _) zero_le_one
      rw [hpeq 0, zero_smul, add_zero] at this
      exact this
    refine outerVertexCandidate_mem_of_first hp1 hT0 hT1 hnorm ?_
    intro t ht0 htT
    have := hbefore t ht0 htT 0 (le_refl _) zero_le_one
    rwa [hpeq 0] at this
  · rw [Finset.mem_union]; right
    set ee := ‖e‖ ^ 2
    have hee : 0 < ee := sq_pos_of_pos (norm_pos_iff.2 he0)
    have hee0 : ee ≠ 0 := ne_of_gt hee
    set xT := ((1 - s0) • p + s0 • q) + T • v
    have hopt : inner ℝ xT e = 0 := by
      refine first_order_opt (lt_min hs0_pos (sub_pos.2 hs0_lt)) ?_
      intro ε hε
      have hε1 : 0 ≤ s0 + ε := by
        have := (abs_le.1 hε).1
        have := min_le_left s0 (1 - s0)
        linarith
      have hε2 : s0 + ε ≤ 1 := by
        have := (abs_le.1 hε).2
        have := min_le_right s0 (1 - s0)
        linarith
      have hshift : xT + ε • e = ((1 - (s0 + ε)) • p + (s0 + ε) • q) + T • v := by
        dsimp [xT, e]; module
      rw [hshift, hnorm, one_pow]
      have := hminT (s0 + ε) hε1 hε2
      nlinarith [norm_nonneg (((1 - (s0 + ε)) • p + (s0 + ε) • q) + T • v)]
    set sFun : ℝ → ℝ := fun t => -(inner ℝ (p + t • v) e) / ee
    have hs0_eq : s0 = sFun T := by
      have hxT : xT = (p + T • v) + s0 • e := by dsimp [xT, e]; module
      rw [hxT, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq] at hopt
      simp only [conj_trivial] at hopt
      dsimp [sFun, ee]
      field_simp [hee0]
      linarith
    set pPerp := p - (inner ℝ p e / ee) • e
    set vPerp := v - (inner ℝ v e / ee) • e
    have hpt_eq : ∀ t : ℝ, ((1 - sFun t) • p + sFun t • q) + t • v = pPerp + t • vPerp := by
      intro t
      have hsf : sFun t = -(inner ℝ p e / ee) - t * (inner ℝ v e / ee) := by
        dsimp [sFun]
        rw [inner_add_left, inner_smul_left]
        simp only [conj_trivial]
        ring
      have h1 : ((1 - sFun t) • p + sFun t • q) + t • v = p + sFun t • e + t • v := by
        dsimp [e]; module
      rw [h1, hsf]
      dsimp [pPerp, vPerp]
      module
    have hperpT : ‖pPerp + T • vPerp‖ = 1 := by
      rw [← hpt_eq T, ← hs0_eq]; exact hnorm
    have hvPerp_ne : vPerp ≠ 0 := by
      intro hv0
      have hnorm_const : ∀ t : ℝ, ‖((1 - sFun t) • p + sFun t • q) + t • v‖ = 1 := by
        intro t
        rw [hpt_eq t, hv0, smul_zero, add_zero]
        have := hperpT
        rwa [hv0, smul_zero, add_zero] at this
      have hcont_s : Continuous sFun := by
        have hlin : ∀ t : ℝ, sFun t = -(inner ℝ p e / ee) - t * (inner ℝ v e / ee) := by
          intro t; dsimp [sFun]; rw [inner_add_left, inner_smul_left]
          simp only [conj_trivial]; ring
        change Continuous (fun t => sFun t)
        simp_rw [hlin]
        fun_prop
      by_cases hs_in : 0 ≤ sFun 0 ∧ sFun 0 ≤ 1
      · have h1 := hbefore 0 (le_refl _) hT0 (sFun 0) hs_in.1 hs_in.2
        have h2 := hnorm_const 0
        linarith
      · have hcases : sFun 0 < 0 ∨ 1 < sFun 0 := by
          by_contra hc; push_neg at hc; exact hs_in hc
        rcases hcases with hlt0 | hgt1
        · have hmem : (0 : ℝ) ∈ Set.Icc (sFun 0) (sFun T) :=
            ⟨hlt0.le, hs0_eq ▸ hs0_pos.le⟩
          obtain ⟨t0, ⟨ht0_ge, ht0_le⟩, ht0_eq⟩ :=
            intermediate_value_Icc hT0.le hcont_s.continuousOn hmem
          have ht0_lt : t0 < T := by
            rcases lt_or_eq_of_le ht0_le with h | rfl
            · exact h
            · linarith [hs0_eq, hs0_pos]
          have h1 := hbefore t0 ht0_ge ht0_lt (sFun t0)
            (by rw [ht0_eq]) (by rw [ht0_eq]; exact zero_le_one)
          have h2 := hnorm_const t0
          linarith
        · have hmem : (1 : ℝ) ∈ Set.Icc (sFun T) (sFun 0) :=
            ⟨hs0_eq ▸ hs0_lt.le, hgt1.le⟩
          obtain ⟨t0, ⟨ht0_ge, ht0_le⟩, ht0_eq⟩ :=
            intermediate_value_Icc' hT0.le hcont_s.continuousOn hmem
          have ht0_lt : t0 < T := by
            rcases lt_or_eq_of_le ht0_le with h | rfl
            · exact h
            · linarith [hs0_eq, hs0_lt]
          have h1 := hbefore t0 ht0_ge ht0_lt (sFun t0)
            (by rw [ht0_eq]; exact zero_le_one) (by rw [ht0_eq])
          have h2 := hnorm_const t0
          linarith
    have ha : 0 < ‖vPerp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hvPerp_ne)
    have hq : ‖vPerp‖ ^ 2 * T ^ 2 + 2 * inner ℝ pPerp vPerp * T + (‖pPerp‖ ^ 2 - 1) = 0 := by
      have hsq : ‖pPerp + T • vPerp‖ ^ 2 = 1 := by rw [hperpT]; norm_num
      rw [norm_add_smul_sq] at hsq
      linarith
    obtain ⟨hdisc, hroot⟩ :=
      quad_roots_eq (‖vPerp‖ ^ 2) (inner ℝ pPerp vPerp) (‖pPerp‖ ^ 2 - 1) T ha hq
    have hTeq : T = (-inner ℝ pPerp vPerp -
        Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1))) /
        ‖vPerp‖ ^ 2 := by
      rcases hroot with hm | hplus
      · exact hm
      · set r1 := (-inner ℝ pPerp vPerp -
          Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1))) / ‖vPerp‖ ^ 2
        by_cases hsq0 :
            Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1)) = 0
        · dsimp [r1]; rw [hplus, hsq0, add_zero, sub_zero]
        · exfalso
          have hsqrt_pos :
              0 < Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1)) :=
            lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsq0)
          have hr1_lt : r1 < T := by
            rw [hplus]; dsimp [r1]
            exact div_lt_div_of_pos_right (by linarith) ha
          have hcont_s : Continuous sFun := by
            have hlin : ∀ t : ℝ, sFun t = -(inner ℝ p e / ee) - t * (inner ℝ v e / ee) := by
              intro t; dsimp [sFun]; rw [inner_add_left, inner_smul_left]
              simp only [conj_trivial]; ring
            change Continuous (fun t => sFun t)
            simp_rw [hlin]
            fun_prop
          set εs := min s0 (1 - s0)
          have hεs : 0 < εs := lt_min hs0_pos (sub_pos.2 hs0_lt)
          obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.1 hcont_s T εs hεs
          set step := min (δ / 2) (min (T / 2) ((T - r1) / 2))
          have hstep_pos : 0 < step :=
            lt_min (by linarith) (lt_min (by linarith) (by linarith))
          set t1 := T - step
          have ht1_0 : 0 ≤ t1 := by
            have h1 : step ≤ min (T / 2) ((T - r1) / 2) :=
              min_le_right (δ / 2) (min (T / 2) ((T - r1) / 2))
            have h2 : min (T / 2) ((T - r1) / 2) ≤ T / 2 :=
              min_le_left (T / 2) ((T - r1) / 2)
            linarith
          have ht1_T : t1 < T := by linarith
          have hr1_t1 : r1 < t1 := by
            have h1 : step ≤ min (T / 2) ((T - r1) / 2) :=
              min_le_right (δ / 2) (min (T / 2) ((T - r1) / 2))
            have h2 : min (T / 2) ((T - r1) / 2) ≤ (T - r1) / 2 :=
              min_le_right (T / 2) ((T - r1) / 2)
            linarith
          have hdist : dist t1 T < δ := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            have := min_le_left (δ / 2) (min (T / 2) ((T - r1) / 2))
            linarith
          have hs_dist := hδ t1 hdist
          rw [Real.dist_eq, ← hs0_eq, abs_lt] at hs_dist
          have hs1_0 : 0 ≤ sFun t1 := by
            have := min_le_left s0 (1 - s0); linarith
          have hs1_1 : sFun t1 ≤ 1 := by
            have := min_le_right s0 (1 - s0); linarith
          have hqneg : ‖pPerp + t1 • vPerp‖ ^ 2 < 1 := by
            rw [norm_add_smul_sq]
            have hlt_r2 : t1 < (-inner ℝ pPerp vPerp +
                Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1))) /
                ‖vPerp‖ ^ 2 := by rw [← hplus]; exact ht1_T
            have := quad_neg_between (‖vPerp‖ ^ 2) (inner ℝ pPerp vPerp) (‖pPerp‖ ^ 2 - 1)
              t1 ha hdisc hr1_t1 hlt_r2
            linarith
          have hgt1 := hbefore t1 ht1_0 ht1_T (sFun t1) hs1_0 hs1_1
          rw [hpt_eq t1] at hgt1
          nlinarith [norm_nonneg (pPerp + t1 • vPerp)]
    unfold edgeCandidate
    dsimp only
    rw [if_pos hee, if_pos ⟨ha, hdisc⟩]
    have hcond : 0 ≤ T ∧ T ≤ 1 ∧ 0 ≤ sFun T ∧ sFun T ≤ 1 :=
      ⟨hT0.le, hT1, hs0_eq ▸ hs0_pos.le, hs0_eq ▸ hs0_lt.le⟩
    change T ∈ if 0 ≤ (-inner ℝ pPerp vPerp -
        Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1))) / ‖vPerp‖ ^ 2 ∧
        (-inner ℝ pPerp vPerp -
        Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1))) / ‖vPerp‖ ^ 2 ≤ 1 ∧
        0 ≤ sFun ((-inner ℝ pPerp vPerp -
        Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1))) / ‖vPerp‖ ^ 2) ∧
        sFun ((-inner ℝ pPerp vPerp -
        Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1))) / ‖vPerp‖ ^ 2) ≤ 1
      then {(-inner ℝ pPerp vPerp -
        Real.sqrt (inner ℝ pPerp vPerp ^ 2 - ‖vPerp‖ ^ 2 * (‖pPerp‖ ^ 2 - 1))) / ‖vPerp‖ ^ 2}
      else ∅
    rw [← hTeq, if_pos hcond, Finset.mem_singleton]

theorem cont_inner_cross3_left (z n : E) :
    Continuous (fun d : E => inner ℝ (cross3 d z) n) := by
  have hform : ∀ d : E, inner ℝ (cross3 d z) n =
      (d 1 * z 2 - d 2 * z 1) * n 0 + (d 2 * z 0 - d 0 * z 2) * n 1 +
      (d 0 * z 1 - d 1 * z 0) * n 2 := by
    intro d
    rw [inner_eq_sum3, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  simp_rw [hform]
  have hc0 : Continuous (fun d : E => d 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun d : E => d 1) := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous (fun d : E => d 2) := PiLp.continuous_apply 2 _ 2
  fun_prop

theorem cont_inner_cross3_right (z n : E) :
    Continuous (fun d : E => inner ℝ (cross3 z d) n) := by
  have hform : ∀ d : E, inner ℝ (cross3 z d) n =
      (z 1 * d 2 - z 2 * d 1) * n 0 + (z 2 * d 0 - z 0 * d 2) * n 1 +
      (z 0 * d 1 - z 1 * d 0) * n 2 := by
    intro d
    rw [inner_eq_sum3, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  simp_rw [hform]
  have hc0 : Continuous (fun d : E => d 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun d : E => d 1) := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous (fun d : E => d 2) := PiLp.continuous_apply 2 _ 2
  fun_prop

theorem mem_faceCandidate_of_eq {a0 b0 c0 v : E} {T : ℝ}
    (hnn : 0 < ‖cross3 (b0 - a0) (c0 - a0)‖ ^ 2)
    (hvn : inner ℝ v (cross3 (b0 - a0) (c0 - a0)) ≠ 0)
    (hT : T = min ((‖cross3 (b0 - a0) (c0 - a0)‖ - inner ℝ a0 (cross3 (b0 - a0) (c0 - a0))) /
          inner ℝ v (cross3 (b0 - a0) (c0 - a0)))
        ((-‖cross3 (b0 - a0) (c0 - a0)‖ - inner ℝ a0 (cross3 (b0 - a0) (c0 - a0))) /
          inner ℝ v (cross3 (b0 - a0) (c0 - a0))))
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hu : 0 ≤ inner ℝ (cross3 ((inner ℝ (a0 + T • v) (cross3 (b0 - a0) (c0 - a0)) /
        ‖cross3 (b0 - a0) (c0 - a0)‖ ^ 2) • cross3 (b0 - a0) (c0 - a0) - T • v - a0)
        (c0 - a0)) (cross3 (b0 - a0) (c0 - a0)) / ‖cross3 (b0 - a0) (c0 - a0)‖ ^ 2)
    (hw : 0 ≤ inner ℝ (cross3 (b0 - a0) ((inner ℝ (a0 + T • v) (cross3 (b0 - a0) (c0 - a0)) /
        ‖cross3 (b0 - a0) (c0 - a0)‖ ^ 2) • cross3 (b0 - a0) (c0 - a0) - T • v - a0))
        (cross3 (b0 - a0) (c0 - a0)) / ‖cross3 (b0 - a0) (c0 - a0)‖ ^ 2)
    (huw : inner ℝ (cross3 ((inner ℝ (a0 + T • v) (cross3 (b0 - a0) (c0 - a0)) /
        ‖cross3 (b0 - a0) (c0 - a0)‖ ^ 2) • cross3 (b0 - a0) (c0 - a0) - T • v - a0)
        (c0 - a0)) (cross3 (b0 - a0) (c0 - a0)) / ‖cross3 (b0 - a0) (c0 - a0)‖ ^ 2 +
        inner ℝ (cross3 (b0 - a0) ((inner ℝ (a0 + T • v) (cross3 (b0 - a0) (c0 - a0)) /
        ‖cross3 (b0 - a0) (c0 - a0)‖ ^ 2) • cross3 (b0 - a0) (c0 - a0) - T • v - a0))
        (cross3 (b0 - a0) (c0 - a0)) / ‖cross3 (b0 - a0) (c0 - a0)‖ ^ 2 ≤ 1) :
    T ∈ faceCandidate a0 b0 c0 v := by
  unfold faceCandidate
  dsimp only
  rw [if_pos ⟨hnn, hvn⟩, ← hT, if_pos ⟨hT0, hT1, hu, hw, huw⟩, Finset.mem_singleton]

theorem open_face_contact_mem {a0 b0 c0 v : E} {T u0 w0 : ℝ}
    (hu0 : 0 < u0) (hw0 : 0 < w0) (huw0 : u0 + w0 < 1)
    (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hn0 : cross3 (b0 - a0) (c0 - a0) ≠ 0)
    (hnorm : ‖((1 - u0 - w0) • a0 + u0 • b0 + w0 • c0) + T • v‖ = 1)
    (hminT : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → u + w ≤ 1 →
      1 ≤ ‖((1 - u - w) • a0 + u • b0 + w • c0) + T • v‖)
    (hbefore : ∀ t : ℝ, 0 ≤ t → t < T → ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → u + w ≤ 1 →
      1 < ‖((1 - u - w) • a0 + u • b0 + w • c0) + t • v‖) :
    T ∈ faceCandidate a0 b0 c0 v := by
  set e1 := b0 - a0
  set e2 := c0 - a0
  set n := cross3 e1 e2
  set nn := ‖n‖ ^ 2
  have hnn : 0 < nn := sq_pos_of_pos (norm_pos_iff.2 hn0)
  have hnn0 : nn ≠ 0 := ne_of_gt hnn
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.2 hn0
  set x0 := (1 - u0 - w0) • a0 + u0 • b0 + w0 • c0
  set xT := x0 + T • v
  have hopt1 : inner ℝ xT e1 = 0 := by
    refine first_order_opt (lt_min hu0 (sub_pos.2 huw0)) ?_
    intro ε hε
    have hε1 : 0 ≤ u0 + ε := by
      have := (abs_le.1 hε).1; have := min_le_left u0 (1 - (u0 + w0)); linarith
    have hε2 : (u0 + ε) + w0 ≤ 1 := by
      have := (abs_le.1 hε).2; have := min_le_right u0 (1 - (u0 + w0)); linarith
    have hshift : xT + ε • e1 = ((1 - (u0 + ε) - w0) • a0 + (u0 + ε) • b0 + w0 • c0) + T • v := by
      dsimp [xT, x0, e1]; module
    rw [hshift, hnorm, one_pow]
    have := hminT (u0 + ε) w0 hε1 hw0.le hε2
    nlinarith [norm_nonneg (((1 - (u0 + ε) - w0) • a0 + (u0 + ε) • b0 + w0 • c0) + T • v)]
  have hopt2 : inner ℝ xT e2 = 0 := by
    refine first_order_opt (lt_min hw0 (sub_pos.2 huw0)) ?_
    intro ε hε
    have hε1 : 0 ≤ w0 + ε := by
      have := (abs_le.1 hε).1; have := min_le_left w0 (1 - (u0 + w0)); linarith
    have hε2 : u0 + (w0 + ε) ≤ 1 := by
      have := (abs_le.1 hε).2; have := min_le_right w0 (1 - (u0 + w0)); linarith
    have hshift : xT + ε • e2 = ((1 - u0 - (w0 + ε)) • a0 + u0 • b0 + (w0 + ε) • c0) + T • v := by
      dsimp [xT, x0, e2]; module
    rw [hshift, hnorm, one_pow]
    have := hminT u0 (w0 + ε) hu0.le hε1 hε2
    nlinarith [norm_nonneg (((1 - u0 - (w0 + ε)) • a0 + u0 • b0 + (w0 + ε) • c0) + T • v)]
  have hxT_par : xT = (inner ℝ xT n / nn) • n := by
    have hor := ortho_to_plane xT e1 e2 hopt1 hopt2
    change nn • xT = inner ℝ xT n • n at hor
    calc xT = nn⁻¹ • (nn • xT) := by rw [smul_smul, inv_mul_cancel₀ hnn0, one_smul]
      _ = nn⁻¹ • (inner ℝ xT n • n) := by rw [hor]
      _ = (inner ℝ xT n / nn) • n := by rw [smul_smul, div_eq_inv_mul]
  have hx0_a0 : x0 - a0 = u0 • e1 + w0 • e2 := by
    dsimp [x0, e1, e2]; module
  have hxT_inner : inner ℝ xT n = inner ℝ (a0 + T • v) n := by
    have hsub : xT - (a0 + T • v) = u0 • e1 + w0 • e2 := by
      have : xT - (a0 + T • v) = x0 - a0 := by dsimp [xT]; abel
      rw [this, hx0_a0]
    have hzero : inner ℝ (xT - (a0 + T • v)) n = 0 := by
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left,
        inner_cross3_left, inner_cross3_right]
      simp
    rw [inner_sub_left] at hzero
    linarith
  set xPlaneFun : ℝ → E := fun t => (inner ℝ (a0 + t • v) n / nn) • n
  set dFun : ℝ → E := fun t => xPlaneFun t - t • v - a0
  set uFun : ℝ → ℝ := fun t => inner ℝ (cross3 (dFun t) e2) n / nn
  set wFun : ℝ → ℝ := fun t => inner ℝ (cross3 e1 (dFun t)) n / nn
  have hdFun_ortho : ∀ t : ℝ, inner ℝ (dFun t) n = 0 := by
    intro t
    dsimp [dFun, xPlaneFun]
    rw [inner_sub_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    change inner ℝ (a0 + t • v) n / nn * nn - inner ℝ (t • v) n - inner ℝ a0 n = 0
    rw [div_mul_cancel₀ _ hnn0, inner_add_left]
    ring
  have hdFun_decomp : ∀ t : ℝ,
      ((1 - uFun t - wFun t) • a0 + uFun t • b0 + wFun t • c0) + t • v = xPlaneFun t := by
    intro t
    have hdeq : dFun t = uFun t • e1 + wFun t • e2 := by
      have hdec := decomp_3d (dFun t) e1 e2
      change nn • dFun t = inner ℝ (cross3 (dFun t) e2) n • e1 +
        inner ℝ (cross3 e1 (dFun t)) n • e2 + inner ℝ (dFun t) n • n at hdec
      rw [hdFun_ortho t, zero_smul, add_zero] at hdec
      have hinv : nn⁻¹ • (nn • dFun t) = dFun t := by
        rw [smul_smul, inv_mul_cancel₀ hnn0, one_smul]
      rw [← hinv, hdec, smul_add, smul_smul, smul_smul]
      simp only [uFun, wFun, div_eq_inv_mul]
    have hx : xPlaneFun t = a0 + dFun t + t • v := by dsimp [dFun]; abel
    rw [hx, hdeq]
    dsimp [e1, e2]
    module
  have hdT : dFun T = u0 • e1 + w0 • e2 := by
    have : xPlaneFun T = xT := by
      dsimp [xPlaneFun]; rw [← hxT_inner, ← hxT_par]
    dsimp [dFun]
    rw [this]
    have : xT - T • v - a0 = x0 - a0 := by dsimp [xT]; abel
    rw [this, hx0_a0]
  have huT : uFun T = u0 := by
    dsimp [uFun]; rw [hdT, inner_cross3_basis_left]; exact mul_div_cancel_right₀ u0 hnn0
  have hwT : wFun T = w0 := by
    dsimp [wFun]; rw [hdT, inner_cross3_basis_right]; exact mul_div_cancel_right₀ w0 hnn0
  have hcont_d : Continuous dFun := by
    dsimp [dFun, xPlaneFun]
    have hcont_in : Continuous (fun t : ℝ => inner ℝ (a0 + t • v) n) := by
      have : ∀ t : ℝ, inner ℝ (a0 + t • v) n = inner ℝ a0 n + t * inner ℝ v n := by
        intro t; rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]
      simp_rw [this]
      fun_prop
    fun_prop
  have hcont_u : Continuous uFun :=
    ((cont_inner_cross3_left e2 n).comp hcont_d).div_const nn
  have hcont_w : Continuous wFun :=
    ((cont_inner_cross3_right e1 n).comp hcont_d).div_const nn
  have hnorm_planeT : |inner ℝ (a0 + T • v) n| = ‖n‖ := by
    have hx1 : ‖xPlaneFun T‖ = 1 := by
      have : xPlaneFun T = xT := by dsimp [xPlaneFun]; rw [← hxT_inner, ← hxT_par]
      rw [this, hnorm]
    dsimp [xPlaneFun] at hx1
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnn] at hx1
    have hn_ne : ‖n‖ ≠ 0 := ne_of_gt hn_pos
    dsimp [nn] at hx1
    field_simp [hn_ne] at hx1
    linarith
  set vn := inner ℝ v n
  have hvn_ne : vn ≠ 0 := by
    intro hvn0
    have hxp_const : ∀ t : ℝ, ‖xPlaneFun t‖ = 1 := by
      intro t
      have heq : inner ℝ (a0 + t • v) n = inner ℝ (a0 + T • v) n := by
        rw [inner_add_left, inner_smul_left, inner_add_left, inner_smul_left]
        simp only [conj_trivial]
        change inner ℝ a0 n + t * vn = inner ℝ a0 n + T * vn
        rw [hvn0]; ring
      dsimp [xPlaneFun]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_div, hnorm_planeT, abs_of_pos hnn]
      have hn_ne : ‖n‖ ≠ 0 := ne_of_gt hn_pos
      dsimp [nn]
      field_simp [hn_ne]
    set mFun : ℝ → ℝ := fun t => min (uFun t) (min (wFun t) (1 - uFun t - wFun t))
    have hcont_m : Continuous mFun := by
      dsimp [mFun]
      exact hcont_u.min (hcont_w.min ((continuous_const.sub hcont_u).sub hcont_w))
    have hmT : 0 < mFun T := by
      dsimp [mFun]; rw [huT, hwT]
      exact lt_min hu0 (lt_min hw0 (by linarith))
    by_cases hm0 : 0 ≤ mFun 0
    · have hu0' : 0 ≤ uFun 0 := hm0.trans (min_le_left _ _)
      have hw0' : 0 ≤ wFun 0 := hm0.trans ((min_le_right _ _).trans (min_le_left _ _))
      have huw0' : uFun 0 + wFun 0 ≤ 1 := by
        have := hm0.trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      have h1 := hbefore 0 (le_refl _) hT0 (uFun 0) (wFun 0) hu0' hw0' huw0'
      rw [hdFun_decomp 0, hxp_const 0] at h1
      linarith
    · push_neg at hm0
      have hmem : (0 : ℝ) ∈ Set.Icc (mFun 0) (mFun T) := ⟨hm0.le, hmT.le⟩
      obtain ⟨t0, ⟨ht0_0, ht0_T⟩, ht0_eq⟩ :=
        intermediate_value_Icc hT0.le hcont_m.continuousOn hmem
      have ht0_lt : t0 < T := by
        rcases lt_or_eq_of_le ht0_T with h | rfl
        · exact h
        · linarith
      have hm_ge : 0 ≤ mFun t0 := ht0_eq.symm.le
      have hu' : 0 ≤ uFun t0 := hm_ge.trans (min_le_left _ _)
      have hw' : 0 ≤ wFun t0 := hm_ge.trans ((min_le_right _ _).trans (min_le_left _ _))
      have huw' : uFun t0 + wFun t0 ≤ 1 := by
        have := hm_ge.trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      have h1 := hbefore t0 ht0_0 ht0_lt (uFun t0) (wFun t0) hu' hw' huw'
      rw [hdFun_decomp t0, hxp_const t0] at h1
      linarith
  set t1 := (‖n‖ - inner ℝ a0 n) / vn
  set t2 := (-‖n‖ - inner ℝ a0 n) / vn
  have hTeq_or : T = t1 ∨ T = t2 := by
    have hh : inner ℝ (a0 + T • v) n = inner ℝ a0 n + T * vn := by
      rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]; rfl
    rw [hh] at hnorm_planeT
    rcases abs_eq hn_pos.le |>.1 hnorm_planeT with hpos | hneg
    · left; dsimp [t1]; field_simp [hvn_ne]; linarith
    · right; dsimp [t2]; field_simp [hvn_ne]; linarith
  have hTeq : T = min t1 t2 := by
    have hlt_min_max : min t1 t2 < max t1 t2 := by
      rcases lt_or_gt_of_ne hvn_ne with hneg | hpos
      · have h12 : t1 < t2 := by
          have hpos_neg : 0 < -vn := neg_pos.2 hneg
          have hlt : (-‖n‖ - inner ℝ a0 n) / (-vn) < (‖n‖ - inner ℝ a0 n) / (-vn) :=
            div_lt_div_of_pos_right (by linarith) hpos_neg
          have e1 : t1 = -((‖n‖ - inner ℝ a0 n) / (-vn)) := by dsimp [t1]; rw [div_neg, neg_neg]
          have e2 : t2 = -((-‖n‖ - inner ℝ a0 n) / (-vn)) := by dsimp [t2]; rw [div_neg, neg_neg]
          linarith
        rw [min_eq_left h12.le, max_eq_right h12.le]; exact h12
      · have h21 : t2 < t1 := div_lt_div_of_pos_right (by linarith) hpos
        rw [min_eq_right h21.le, max_eq_left h21.le]; exact h21
    have hT_min_or_max : T = min t1 t2 ∨ T = max t1 t2 := by
      rcases le_total t1 t2 with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact hTeq_or
      · rw [min_eq_right hle, max_eq_left hle]; exact hTeq_or.symm
    rcases hT_min_or_max with hmin | hmax
    · exact hmin
    · exfalso
      set mFun : ℝ → ℝ := fun t => min (uFun t) (min (wFun t) (1 - uFun t - wFun t))
      have hcont_m : Continuous mFun :=
        hcont_u.min (hcont_w.min ((continuous_const.sub hcont_u).sub hcont_w))
      have hmT : 0 < mFun T := by
        dsimp [mFun]; rw [huT, hwT]; exact lt_min hu0 (lt_min hw0 (by linarith))
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.1 hcont_m T (mFun T) hmT
      set step := min (δ / 2) (min (T / 2) ((T - min t1 t2) / 2))
      have hstep_pos : 0 < step :=
        lt_min (by linarith) (lt_min (by linarith) (by linarith))
      set s := T - step
      have hs0 : 0 ≤ s := by
        have h1 : step ≤ min (T / 2) ((T - min t1 t2) / 2) :=
          min_le_right (δ / 2) (min (T / 2) ((T - min t1 t2) / 2))
        have h2 : min (T / 2) ((T - min t1 t2) / 2) ≤ T / 2 :=
          min_le_left (T / 2) ((T - min t1 t2) / 2)
        linarith
      have hsT : s < T := by linarith
      have hmin_s : min t1 t2 < s := by
        have h1 : step ≤ min (T / 2) ((T - min t1 t2) / 2) :=
          min_le_right (δ / 2) (min (T / 2) ((T - min t1 t2) / 2))
        have h2 : min (T / 2) ((T - min t1 t2) / 2) ≤ (T - min t1 t2) / 2 :=
          min_le_right (T / 2) ((T - min t1 t2) / 2)
        linarith
      have hs_max : s < max t1 t2 := by rw [← hmax]; exact hsT
      have hdist : dist s T < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have := min_le_left (δ / 2) (min (T / 2) ((T - min t1 t2) / 2))
        linarith
      have hms := hδ s hdist
      rw [Real.dist_eq, abs_lt] at hms
      have hms_ge : 0 ≤ mFun s := by linarith
      have hus : 0 ≤ uFun s := hms_ge.trans (min_le_left _ _)
      have hws : 0 ≤ wFun s := hms_ge.trans ((min_le_right _ _).trans (min_le_left _ _))
      have huws : uFun s + wFun s ≤ 1 := by
        have := hms_ge.trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      have habs_lt : |inner ℝ (a0 + s • v) n| < ‖n‖ := by
        rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]
        exact face_between_lt hn_pos hvn_ne hmin_s hs_max
      have hxp_lt : ‖xPlaneFun s‖ < 1 := by
        dsimp [xPlaneFun]
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnn]
        have : |inner ℝ (a0 + s • v) n| / ‖n‖ ^ 2 * ‖n‖ =
            |inner ℝ (a0 + s • v) n| / ‖n‖ := by
          have hn_ne : ‖n‖ ≠ 0 := ne_of_gt hn_pos
          field_simp [hn_ne]
        dsimp [nn]
        rw [this, div_lt_one hn_pos]
        exact habs_lt
      have hgt1 := hbefore s hs0 hsT (uFun s) (wFun s) hus hws huws
      rw [hdFun_decomp s] at hgt1
      linarith
  exact mem_faceCandidate_of_eq hnn hvn_ne hTeq hT0.le hT1
    (by change 0 ≤ uFun T; rw [huT]; exact hu0.le)
    (by change 0 ≤ wFun T; rw [hwT]; exact hw0.le)
    (by change uFun T + wFun T ≤ 1; rw [huT, hwT]; linarith)

theorem part3_main (a0 b0 c0 v : E)
    (h0 : 1 < centerDist a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) 0) :
    (transCandidates a0 b0 c0 v).card ≤ 7 ∧
    (∀ t ∈ transCandidates a0 b0 c0 v,
      0 ≤ t ∧ t ≤ 1 ∧ SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) t) ∧
    ((∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) s) ↔
      (transCandidates a0 b0 c0 v).Nonempty) ∧
    (∀ T : ℝ, 0 ≤ T → T ≤ 1 → SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) T →
      (∀ s : ℝ, 0 ≤ s → s < T → ¬ SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) s) →
      T ∈ transCandidates a0 b0 c0 v ∧
      ∀ t ∈ transCandidates a0 b0 c0 v, T ≤ t) := by
  have hcard : (transCandidates a0 b0 c0 v).card ≤ 7 := by
    unfold transCandidates
    have c1 := outerVertexCandidate_card a0 v
    have c2 := outerVertexCandidate_card b0 v
    have c3 := outerVertexCandidate_card c0 v
    have c4 := edgeCandidate_card a0 b0 v
    have c5 := edgeCandidate_card b0 c0 v
    have c6 := edgeCandidate_card c0 a0 v
    have c7 := faceCandidate_card a0 b0 c0 v
    have u1 := Finset.card_union_le (outerVertexCandidate a0 v) (outerVertexCandidate b0 v)
    have u2 := Finset.card_union_le (outerVertexCandidate a0 v ∪ outerVertexCandidate b0 v)
      (outerVertexCandidate c0 v)
    have u3 := Finset.card_union_le
      (outerVertexCandidate a0 v ∪ outerVertexCandidate b0 v ∪ outerVertexCandidate c0 v)
      (edgeCandidate a0 b0 v)
    have u4 := Finset.card_union_le
      (outerVertexCandidate a0 v ∪ outerVertexCandidate b0 v ∪ outerVertexCandidate c0 v ∪
        edgeCandidate a0 b0 v)
      (edgeCandidate b0 c0 v)
    have u5 := Finset.card_union_le
      (outerVertexCandidate a0 v ∪ outerVertexCandidate b0 v ∪ outerVertexCandidate c0 v ∪
        edgeCandidate a0 b0 v ∪ edgeCandidate b0 c0 v)
      (edgeCandidate c0 a0 v)
    have u6 := Finset.card_union_le
      (outerVertexCandidate a0 v ∪ outerVertexCandidate b0 v ∪ outerVertexCandidate c0 v ∪
        edgeCandidate a0 b0 v ∪ edgeCandidate b0 c0 v ∪ edgeCandidate c0 a0 v)
      (faceCandidate a0 b0 c0 v)
    omega
  have hsound : ∀ t ∈ transCandidates a0 b0 c0 v,
      0 ≤ t ∧ t ≤ 1 ∧ SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) t := by
    intro t ht
    unfold transCandidates at ht
    simp only [Finset.mem_union] at ht
    rcases ht with (((((h | h) | h) | h) | h) | h) | h
    · obtain ⟨h1, h2, h3⟩ := outerVertexCandidate_sound h
      refine ⟨h1, h2, a0 + t • v, ?_, h3⟩
      have hm := move_a_mem a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) t
      simpa [move] using hm
    · obtain ⟨h1, h2, h3⟩ := outerVertexCandidate_sound h
      refine ⟨h1, h2, b0 + t • v, ?_, h3⟩
      have hm := move_b_mem a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) t
      simpa [move] using hm
    · obtain ⟨h1, h2, h3⟩ := outerVertexCandidate_sound h
      refine ⟨h1, h2, c0 + t • v, ?_, h3⟩
      have hm := move_c_mem a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) t
      simpa [move] using hm
    · obtain ⟨h1, h2, s, hs0, hs1, h3⟩ := edgeCandidate_sound h
      refine ⟨h1, h2, ((1 - s) • a0 + s • b0) + t • v, ?_, h3⟩
      refine (mem_triSet a0 (a0 + v) b0 (b0 + v) c0 (c0 + v)).2
        ⟨s, 0, hs0, le_refl _, by linarith, ?_⟩
      rw [triangle_trans]; simp only [sub_zero, zero_smul, add_zero]
    · obtain ⟨h1, h2, s, hs0, hs1, h3⟩ := edgeCandidate_sound h
      refine ⟨h1, h2, ((1 - s) • b0 + s • c0) + t • v, ?_, h3⟩
      refine (mem_triSet a0 (a0 + v) b0 (b0 + v) c0 (c0 + v)).2
        ⟨1 - s, s, by linarith, hs0, by linarith, ?_⟩
      rw [triangle_trans]
      have : (1 - (1 - s) - s : ℝ) = 0 := by ring
      rw [this, zero_smul, zero_add]
    · obtain ⟨h1, h2, s, hs0, hs1, h3⟩ := edgeCandidate_sound h
      refine ⟨h1, h2, ((1 - s) • c0 + s • a0) + t • v, ?_, h3⟩
      refine (mem_triSet a0 (a0 + v) b0 (b0 + v) c0 (c0 + v)).2
        ⟨0, 1 - s, le_refl _, by linarith, by linarith, ?_⟩
      rw [triangle_trans]
      have : (1 - (0 : ℝ) - (1 - s)) = s := by ring
      rw [this, zero_smul, add_zero]
      congr 1; abel
    · exact faceCandidate_sound h
  have hfirst : ∀ T : ℝ, 0 ≤ T → T ≤ 1 → SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) T →
      (∀ s : ℝ, 0 ≤ s → s < T → ¬ SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) s) →
      T ∈ transCandidates a0 b0 c0 v ∧
      ∀ t ∈ transCandidates a0 b0 c0 v, T ≤ t := by
    intro T hT0 hT1 hscT hno
    have hmin : ∀ t ∈ transCandidates a0 b0 c0 v, T ≤ t := by
      intro t ht
      obtain ⟨ht0, _, hts⟩ := hsound t ht
      by_contra hlt
      push_neg at hlt
      exact hno t ht0 hlt hts
    refine ⟨?_, hmin⟩
    have hTpos : 0 < T := by
      rcases lt_or_eq_of_le hT0 with h | rfl
      · exact h
      · exfalso
        have := ((sphereContact_iff a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) 0).1 hscT).1
        linarith
    obtain ⟨hout_before, hout_T⟩ :=
      outside_before_first a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) hT0 hno h0
    have hminT_tri : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → u + w ≤ 1 →
        1 ≤ ‖((1 - u - w) • a0 + u • b0 + w • c0) + T • v‖ := by
      intro u w hu hw huw
      have hm : ((1 - u - w) • a0 + u • b0 + w • c0) + T • v ∈
          triSet a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) T :=
        (mem_triSet a0 (a0 + v) b0 (b0 + v) c0 (c0 + v)).2
          ⟨u, w, hu, hw, huw, triangle_trans a0 b0 c0 v T u w⟩
      exact hout_T _ hm
    have hbefore_tri : ∀ t : ℝ, 0 ≤ t → t < T → ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → u + w ≤ 1 →
        1 < ‖((1 - u - w) • a0 + u • b0 + w • c0) + t • v‖ := by
      intro t ht0 htT u w hu hw huw
      have hm : ((1 - u - w) • a0 + u • b0 + w • c0) + t • v ∈
          triSet a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) t :=
        (mem_triSet a0 (a0 + v) b0 (b0 + v) c0 (c0 + v)).2
          ⟨u, w, hu, hw, huw, triangle_trans a0 b0 c0 v t u w⟩
      exact hout_before t ht0 htT _ hm
    have hva : ‖a0 + T • v‖ = 1 → T ∈ transCandidates a0 b0 c0 v := by
      intro hn
      have hp : 1 < ‖a0‖ := by
        have := hbefore_tri 0 (le_refl _) hTpos 0 0 (le_refl _) (le_refl _) (by norm_num)
        simpa using this
      have hb : ∀ s : ℝ, 0 ≤ s → s < T → 1 < ‖a0 + s • v‖ := by
        intro s hs0 hsT
        have := hbefore_tri s hs0 hsT 0 0 (le_refl _) (le_refl _) (by norm_num)
        simpa using this
      have hm := outerVertexCandidate_mem_of_first hp hTpos hT1 hn hb
      unfold transCandidates; simp [hm]
    have hvb : ‖b0 + T • v‖ = 1 → T ∈ transCandidates a0 b0 c0 v := by
      intro hn
      have hp : 1 < ‖b0‖ := by
        have := hbefore_tri 0 (le_refl _) hTpos 1 0 zero_le_one (le_refl _) (by norm_num)
        simpa using this
      have hb : ∀ s : ℝ, 0 ≤ s → s < T → 1 < ‖b0 + s • v‖ := by
        intro s hs0 hsT
        have := hbefore_tri s hs0 hsT 1 0 zero_le_one (le_refl _) (by norm_num)
        simpa using this
      have hm := outerVertexCandidate_mem_of_first hp hTpos hT1 hn hb
      unfold transCandidates; simp [hm]
    have hvc : ‖c0 + T • v‖ = 1 → T ∈ transCandidates a0 b0 c0 v := by
      intro hn
      have hp : 1 < ‖c0‖ := by
        have := hbefore_tri 0 (le_refl _) hTpos 0 1 (le_refl _) zero_le_one (by norm_num)
        simpa using this
      have hb : ∀ s : ℝ, 0 ≤ s → s < T → 1 < ‖c0 + s • v‖ := by
        intro s hs0 hsT
        have := hbefore_tri s hs0 hsT 0 1 (le_refl _) zero_le_one (by norm_num)
        simpa using this
      have hm := outerVertexCandidate_mem_of_first hp hTpos hT1 hn hb
      unfold transCandidates; simp [hm]
    have he_ab : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖((1 - s) • a0 + s • b0) + T • v‖ = 1 →
        T ∈ transCandidates a0 b0 c0 v := by
      intro s hs0 hs1 hn
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · exact hva (by simpa using hn)
      · rcases eq_or_lt_of_le hs1 with rfl | hs_lt
        · exact hvb (by simpa using hn)
        · have hm := open_edge_contact_mem hs_pos hs_lt hTpos hT1 hn
            (fun r hr0 hr1 => by
              have := hminT_tri r 0 hr0 (le_refl _) (by linarith)
              simpa using this)
            (fun t ht0 htT r hr0 hr1 => by
              have := hbefore_tri t ht0 htT r 0 hr0 (le_refl _) (by linarith)
              simpa using this)
          unfold transCandidates
          simp only [Finset.mem_union] at hm ⊢
          rcases hm with h | h <;> simp [h]
    have he_bc : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖((1 - s) • b0 + s • c0) + T • v‖ = 1 →
        T ∈ transCandidates a0 b0 c0 v := by
      intro s hs0 hs1 hn
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · exact hvb (by simpa using hn)
      · rcases eq_or_lt_of_le hs1 with rfl | hs_lt
        · exact hvc (by simpa using hn)
        · have hm := open_edge_contact_mem hs_pos hs_lt hTpos hT1 hn
            (fun r hr0 hr1 => by
              have := hminT_tri (1 - r) r (by linarith) hr0 (by linarith)
              have h0' : (1 - (1 - r) - r : ℝ) = 0 := by ring
              rw [h0', zero_smul, zero_add] at this
              exact this)
            (fun t ht0 htT r hr0 hr1 => by
              have := hbefore_tri t ht0 htT (1 - r) r (by linarith) hr0 (by linarith)
              have h0' : (1 - (1 - r) - r : ℝ) = 0 := by ring
              rw [h0', zero_smul, zero_add] at this
              exact this)
          unfold transCandidates
          simp only [Finset.mem_union] at hm ⊢
          rcases hm with h | h <;> simp [h]
    have he_ca : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖((1 - s) • c0 + s • a0) + T • v‖ = 1 →
        T ∈ transCandidates a0 b0 c0 v := by
      intro s hs0 hs1 hn
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · exact hvc (by simpa using hn)
      · rcases eq_or_lt_of_le hs1 with rfl | hs_lt
        · exact hva (by simpa using hn)
        · have hm := open_edge_contact_mem hs_pos hs_lt hTpos hT1 hn
            (fun r hr0 hr1 => by
              have := hminT_tri 0 (1 - r) (le_refl _) (by linarith) (by linarith)
              have h0' : (1 - (0 : ℝ) - (1 - r)) = r := by ring
              rw [h0', zero_smul, add_zero] at this
              have hcomm : r • a0 + (1 - r) • c0 = (1 - r) • c0 + r • a0 := add_comm _ _
              rwa [hcomm] at this)
            (fun t ht0 htT r hr0 hr1 => by
              have := hbefore_tri t ht0 htT 0 (1 - r) (le_refl _) (by linarith) (by linarith)
              have h0' : (1 - (0 : ℝ) - (1 - r)) = r := by ring
              rw [h0', zero_smul, add_zero] at this
              have hcomm : r • a0 + (1 - r) • c0 = (1 - r) • c0 + r • a0 := add_comm _ _
              rwa [hcomm] at this)
          unfold transCandidates
          simp only [Finset.mem_union] at hm ⊢
          rcases hm with h | h <;> simp [h]
    obtain ⟨x, hx, hx1⟩ := hscT
    obtain ⟨u0, w0, hu0, hw0, huw0, rfl⟩ :=
      (mem_triSet a0 (a0 + v) b0 (b0 + v) c0 (c0 + v)).1 hx
    rw [triangle_trans] at hx1
    rcases eq_or_lt_of_le hw0 with rfl | hw_pos
    · exact he_ab u0 hu0 (by linarith) (by simpa using hx1)
    · rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · refine he_ca (1 - w0) (by linarith) (by linarith) ?_
        have hrew : (1 - (1 - w0)) • c0 + (1 - w0) • a0 =
            (1 - 0 - w0) • a0 + (0 : ℝ) • b0 + w0 • c0 := by
          module
        rw [hrew]; exact hx1
      · rcases eq_or_lt_of_le huw0 with huw_eq | huw_lt
        · refine he_bc w0 hw_pos.le (by linarith) ?_
          have hrew : (1 - w0) • b0 + w0 • c0 = (1 - u0 - w0) • a0 + u0 • b0 + w0 • c0 := by
            have h1 : 1 - u0 - w0 = 0 := by linarith
            have h2 : 1 - w0 = u0 := by linarith
            rw [h1, h2, zero_smul, zero_add]
          rw [hrew]; exact hx1
        · by_cases hcross : cross3 (b0 - a0) (c0 - a0) = 0
          · rcases collinear_mem_edge a0 b0 c0 u0 w0 hu_pos.le hw_pos.le huw_lt.le hcross with
              ⟨s, hs0, hs1, hseg⟩ | ⟨s, hs0, hs1, hseg⟩ | ⟨s, hs0, hs1, hseg⟩
            · exact he_ab s hs0 hs1 (by rw [← hseg]; exact hx1)
            · exact he_bc s hs0 hs1 (by rw [← hseg]; exact hx1)
            · exact he_ca s hs0 hs1 (by rw [← hseg]; exact hx1)
          · have hm := open_face_contact_mem hu_pos hw_pos huw_lt hTpos hT1 hcross
              hx1 hminT_tri hbefore_tri
            unfold transCandidates; simp [hm]
  refine ⟨hcard, hsound, ?_, hfirst⟩
  constructor
  · intro hex
    set L := maxSpeed a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) + 1
    have hL0 : 0 < L := by
      have : 0 ≤ maxSpeed a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) :=
        (norm_nonneg (a0 + v - a0)).trans (le_max_left _ _)
      linarith
    obtain ⟨_, _, _, hconv, _⟩ :=
      part1_main a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) L hL0 (by linarith)
    obtain ⟨T, hT0, hT1, hscT, hno, _, _, _⟩ := hconv hex
    exact ⟨T, (hfirst T hT0 hT1 hscT hno).1⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, hsound t ht⟩

end OMA.P_mo_334579_c3

open OMA.S_mo_334579_c3 OMA.P_mo_334579_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_334579_c3.main :=
  ⟨fun a0 a1 b0 b1 c0 c1 L hL hLb => part1_main a0 a1 b0 b1 c0 c1 L hL hLb,
   fun a0 a1 b0 b1 c0 c1 h0 => part2_main a0 a1 b0 b1 c0 c1 h0,
   fun a0 b0 c0 v h0 => part3_main a0 b0 c0 v h0⟩
