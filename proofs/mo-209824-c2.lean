import OMAStatements.S_mo_209824_c2

open OMA.S_mo_209824_c2 Set MeasureTheory

namespace OMA.P_mo_209824_c2

abbrev Plane := Fin 2 → ℝ

def wedge (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

def sweep (o u v : Plane) (x : Plane) : Plane := o + x 0 • u + x 1 • v

theorem sweep_volume (o u v : Plane) (s : Set Plane) :
    volume (sweep o u v '' s) = ENNReal.ofReal |wedge u v| * volume s := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![u 0, v 0; u 1, v 1]
  have hf : sweep o u v = (fun x => o + x) ∘ Matrix.toLin' M := by
    funext x i
    fin_cases i <;>
      simp [sweep, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, add_assoc] <;> ring
  rw [hf, Set.image_comp, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, LinearMap.det_toLin']
  simp [M, Matrix.det_fin_two, wedge, mul_comm]

theorem sweep_area (o u v : Plane) (s : Set Plane) :
    area (sweep o u v '' s) = |wedge u v| * area s := by
  simp [area, sweep_volume, ENNReal.toReal_mul]

def unitTri : Set Plane := Icc 0 1 ∩ {x | x 0 + x 1 ≤ 1}

theorem compact_tri : IsCompact unitTri := by
  apply isCompact_Icc.inter_right
  exact isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const

theorem half_le_tri : (1 : ℝ) / 2 ≤ area unitTri := by
  let e : Plane := ![1, 0]
  let f : Plane := ![0, 1]
  let R := sweep 1 (-e) (-f) '' unitTri
  have hR : area R = area unitTri := by
    rw [sweep_area]
    norm_num [wedge, e, f]
  have hsub : Icc (0 : Plane) 1 ⊆ unitTri ∪ R := by
    intro x hx
    have h0 := hx.1 (0 : Fin 2)
    have h1 := hx.1 (1 : Fin 2)
    have h2 := hx.2 (0 : Fin 2)
    have h3 := hx.2 (1 : Fin 2)
    by_cases h : x 0 + x 1 ≤ 1
    · exact Or.inl ⟨hx, h⟩
    · right
      refine ⟨1 - x, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i
        simpa using sub_nonneg.mpr (hx.2 i)
      · intro i
        change 1 - x i ≤ 1
        exact sub_le_self _ (hx.1 i)
      · change 1 - x 0 + (1 - x 1) ≤ 1
        linarith
      · ext i
        fin_cases i <;> simp [sweep, e, f, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hc : IsCompact R := compact_tri.image (by unfold sweep; fun_prop)
  have hfin : volume (unitTri ∪ R) ≠ ⊤ := (compact_tri.union hc).measure_ne_top
  have hle : area (Icc (0 : Plane) 1) ≤ area unitTri + area R :=
    (measureReal_mono hsub hfin).trans (measureReal_union_le _ _)
  rw [hR] at hle
  have hbox : area (Icc (0 : Plane) 1) = 1 := by
    simp [area, Real.volume_Icc_pi, Fin.prod_univ_two]
  linarith

theorem tri_subset {F : Set Plane} (hF : Convex ℝ F)
    {o p q : Plane} (ho : o ∈ F) (hp : p ∈ F) (hq : q ∈ F) :
    sweep o (p - o) (q - o) '' unitTri ⊆ F := by
  rintro _ ⟨x, hx, rfl⟩
  have h0 : 0 ≤ x 0 := hx.1.1 0
  have h1 : 0 ≤ x 1 := hx.1.1 1
  have ht : x 0 + x 1 ≤ 1 := hx.2
  let w : Fin 3 → ℝ := ![1 - x 0 - x 1, x 0, x 1]
  let z : Fin 3 → Plane := ![o, p, q]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ F := by
    intro i _
    fin_cases i <;> assumption
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · change 0 ≤ 1 - x 0 - x 1
      linarith
    · exact h0
    · exact h1
  have hs : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
  have hm := hF.sum_mem hw hs hz
  convert hm using 1
  ext i
  simp [sweep, w, z, Fin.sum_univ_succ]
  ring

theorem lower_area {F : Set Plane} (hF : Convex ℝ F) (hf : volume F ≠ ⊤)
    {o p c d : Plane} (ho : o ∈ F) (hp : p ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (hC : 0 ≤ wedge (p - o) (c - o)) (hD : wedge (p - o) (d - o) ≤ 0) :
    wedge (p - o) (c - d) / 2 ≤ area F := by
  let u := p - o
  let v := c - o
  let w := d - o
  let L := sweep o u v '' unitTri
  let R := sweep o u w '' unitTri
  have hL : L ⊆ F := tri_subset hF ho hp hc
  have hR : R ⊆ F := tri_subset hF ho hp hd
  have hLc : IsCompact L := compact_tri.image (by unfold sweep; fun_prop)
  have hRc : IsCompact R := compact_tri.image (by unfold sweep; fun_prop)
  change 0 ≤ wedge u v at hC
  change wedge u w ≤ 0 at hD
  have hW : wedge (p - o) (c - d) = wedge u v - wedge u w := by
    simp [u, v, w, wedge]
    ring
  have hLm : area L = wedge u v * area unitTri := by rw [sweep_area, abs_of_nonneg hC]
  have hRm : area R = -(wedge u w) * area unitTri := by rw [sweep_area, abs_of_nonpos hD]
  have hn : volume (L ∩ R) = 0 := by
    by_cases hv : wedge u v = 0
    · exact measure_mono_null inter_subset_left (by simp [L, sweep_volume, hv])
    apply measure_mono_null (t := sweep o u 0 '' univ) _ (by rw [sweep_volume]; simp [wedge])
    rintro y ⟨⟨x, hx, hxy⟩, ⟨z, hz, hzy⟩⟩
    have hid (a t : Plane) : wedge u (sweep o u a t - o) = t 1 * wedge u a := by
      simp [sweep, wedge]
      ring
    have he := congrArg (fun b => wedge u (b - o)) (hxy.trans hzy.symm)
    change wedge u (sweep o u v x - o) = wedge u (sweep o u w z - o) at he
    rw [hid, hid] at he
    have hx1 : 0 ≤ x 1 := hx.1.1 1
    have hz1 : 0 ≤ z 1 := hz.1.1 1
    have hzero : x 1 = 0 := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hz1 hD))
        (he ▸ mul_pos (lt_of_le_of_ne hx1 (Ne.symm h)) (lt_of_le_of_ne hC (Ne.symm hv)))
    exact ⟨x, mem_univ _, by simpa [sweep, hzero] using hxy⟩
  have hadd : area (L ∪ R) = area L + area R :=
    measureReal_union₀ hRc.isClosed.measurableSet.nullMeasurableSet hn
      hLc.measure_ne_top hRc.measure_ne_top
  have hle : area (L ∪ R) ≤ area F := measureReal_mono (union_subset hL hR) hf
  rw [hadd, hLm, hRm] at hle
  rw [hW]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hD.trans hC)) (sub_nonneg.mpr half_le_tri)]

theorem hull_upper {S : Set Plane} {x : Plane} (hx : x ∈ convexHull ℝ S)
    {g : Plane → ℝ} {m : ℝ}
    (hg : ∀ (a b : ℝ) (p q : Plane), a + b = 1 →
      g (a • p + b • q) = a * g p + b * g q)
    (h : ∀ y ∈ S, g y ≤ m) : g x ≤ m :=
  convexHull_min (t := {y | g y ≤ m}) h (by
    intro p hp q hq a b ha hb hab
    change g (a • p + b • q) ≤ m
    rw [hg _ _ _ _ hab]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)).trans
      (by rw [← add_mul, hab, one_mul])) hx

theorem wedge_swap (u v : Plane) : wedge u v = -(wedge v u) := by
  unfold wedge
  ring

theorem move_sub (a b : ℝ) (p q z : Plane) (h : a + b = 1) :
    a • p + b • q - z = a • (p - z) + b • (q - z) := by
  rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, h, one_smul]

theorem wedge_combo (a b : ℝ) (p q z : Plane) :
    wedge (a • p + b • q) z = a * wedge p z + b * wedge q z := by
  simp [wedge]
  ring

theorem extend_max {S : Set Plane} {m : ℝ}
    (h : ∀ p ∈ S, ∀ q ∈ S, ∀ c ∈ S, ∀ d ∈ S, wedge (p - q) (c - d) ≤ m)
    {p q c d : Plane} (hp : p ∈ convexHull ℝ S) (hq : q ∈ convexHull ℝ S)
    (hc : c ∈ convexHull ℝ S) (hd : d ∈ convexHull ℝ S) :
    wedge (p - q) (c - d) ≤ m := by
  have step (p q z : Plane) (a b : ℝ) (hab : a + b = 1) :
      wedge (z - (a • p + b • q)) (c - d) =
        a * wedge (z - p) (c - d) + b * wedge (z - q) (c - d) := by
    have he : z - (a • p + b • q) = a • (z - p) + b • (z - q) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [he, wedge_combo]
  refine hull_upper hp (g := fun x => wedge (x - q) (c - d)) ?_ ?_
  · intro a b y z hab
    rw [move_sub _ _ _ _ _ hab, wedge_combo]
  intro y hy
  refine hull_upper hq (g := fun x => wedge (y - x) (c - d)) ?_ ?_
  · intro a b p q hab
    exact step p q y a b hab
  intro z hz
  refine hull_upper hc (g := fun x => wedge (y - z) (x - d)) ?_ ?_
  · intro a b p q hab
    rw [move_sub _ _ _ _ _ hab, wedge_swap (y - z), wedge_combo,
      wedge_swap (p - d), wedge_swap (q - d)]
    ring
  intro e he
  refine hull_upper hd (g := fun x => wedge (y - z) (e - x)) ?_ (h y hy z hz e he)
  intro a b p q hab
  have heq : e - (a • p + b • q) = a • (e - p) + b • (e - q) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [heq, wedge_swap (y - z), wedge_combo, wedge_swap (e - p), wedge_swap (e - q)]
  ring

theorem pt_sub (a b : ℤ × ℤ) : latticePt (a - b) = latticePt a - latticePt b := by
  ext i
  fin_cases i <;> simp [latticePt]

theorem pt_add (a b : ℤ × ℤ) : latticePt (a + b) = latticePt a + latticePt b := by
  ext i
  fin_cases i <;> simp [latticePt]

end OMA.P_mo_209824_c2

open OMA.P_mo_209824_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_209824_c2.main := by
  intro F hF
  obtain ⟨S, rfl, hint⟩ := hF
  let K := latticePt '' (S : Set (ℤ × ℤ))
  let F := convexHull ℝ K
  change (interior F).Nonempty at hint
  have hs : S.Nonempty := by
    by_contra hs
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simpa [F, K, he, convexHull_empty] using hint
  let W := (S ×ˢ S) ×ˢ (S ×ˢ S)
  have hw : W.Nonempty := (hs.product hs).product (hs.product hs)
  obtain ⟨⟨⟨b, a⟩, ⟨c, d⟩⟩, hm, hmax⟩ := Finset.exists_max_image W
    (fun t => wedge (latticePt t.1.1 - latticePt t.1.2) (latticePt t.2.1 - latticePt t.2.2)) hw
  simp only [W, Finset.mem_product] at hm
  let A := latticePt a
  let B := latticePt b
  let C := latticePt c
  let D := latticePt d
  let U := B - A
  let V := C - D
  let M := wedge U V
  have hk {z : ℤ × ℤ} (hz : z ∈ S) : latticePt z ∈ F :=
    subset_convexHull ℝ K ⟨z, hz, rfl⟩
  have ha : A ∈ F := hk hm.1.2
  have hb : B ∈ F := hk hm.1.1
  have hc : C ∈ F := hk hm.2.1
  have hd : D ∈ F := hk hm.2.2
  have hbound {p q c d : Plane} (hp : p ∈ F) (hq : q ∈ F) (hc : c ∈ F) (hd : d ∈ F) :
      wedge (p - q) (c - d) ≤ M := by
    apply extend_max _ hp hq hc hd
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
    exact hmax ((p, q), (c, d)) (by exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, Finset.mem_product.mpr ⟨hc, hd⟩⟩)
  have hpos : 0 < M := by
    obtain ⟨o, ho⟩ := hint
    obtain ⟨r, hr, hrF⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
    have hpert (i : Fin 2) : o + (r / 2) • (Pi.single i (1 : ℝ) : Plane) ∈ F := by
      apply interior_subset
      apply hrF
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hr]
      intro j
      by_cases hij : j = i
      · subst j
        rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ r / 2)]
        linarith
      · simp [Pi.single_eq_of_ne hij, hr]
    have hh := hbound (hpert 0) (interior_subset ho) (hpert 1) (interior_subset ho)
    simp [wedge, add_sub_cancel_left, Pi.single_eq_of_ne] at hh
    exact (by positivity : 0 < r / 2 * (r / 2)).trans_le hh
  have hfin : volume F ≠ ⊤ :=
    ((S.finite_toSet.image latticePt).isCompact_convexHull ℝ).measure_ne_top
  have hC : 0 ≤ wedge U (C - A) := by
    have h := hbound hb ha ha hd
    change wedge U (A - D) ≤ M at h
    dsimp [M, V, wedge] at h ⊢
    linarith
  have hD : wedge U (D - A) ≤ 0 := by
    have h := hbound hb ha hc ha
    change wedge U (C - A) ≤ M at h
    dsimp [M, V, wedge] at h ⊢
    linarith
  have hlo : M / 2 ≤ area F := lower_area (convex_convexHull ℝ K) hfin ha hb hc hd hC hD
  let Q : Set Plane := Icc ![0, -1] ![1, 1]
  have hp : latticeParallelogram (a - (c - d)) (b - a) ((c - d) + (c - d)) =
      sweep A U V '' Q := by
    ext p
    change (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        p = latticePt (a - (c - d)) + s • latticePt (b - a) +
          t • latticePt ((c - d) + (c - d))) ↔ _
    simp only [pt_sub, pt_add]
    change (∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        p = A - V + s • U + t • (V + V)) ↔ _
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨![s, 2 * t - 1], ⟨?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i
        · exact hs.1
        · change -1 ≤ 2 * t - 1
          linarith [ht.1]
      · intro i
        fin_cases i
        · exact hs.2
        · change 2 * t - 1 ≤ 1
          linarith [ht.2]
      · ext i
        simp [sweep]
        ring
    · rintro ⟨x, hx, rfl⟩
      have hl : -1 ≤ x 1 := hx.1 1
      have hu : x 1 ≤ 1 := hx.2 1
      refine ⟨x 0, ⟨hx.1 0, hx.2 0⟩, (x 1 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      simp [sweep]
      ring
  refine ⟨a - (c - d), b - a, (c - d) + (c - d), ?_, ?_⟩
  · rw [hp]
    intro p hp
    have h0 := hbound hb hp hc hd
    have h1 := hbound hp ha hc hd
    have h2 := hbound hb ha hp ha
    have h3 := hbound hb ha ha hp
    let s := wedge (p - A) V / M
    let t := wedge U (p - A) / M
    have hs0 : 0 ≤ s := by
      apply div_nonneg _ hpos.le
      change wedge (B - p) V ≤ M at h0
      dsimp [M, U, wedge] at h0 ⊢
      linarith
    have hs1 : s ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using h1)
    have ht0 : -1 ≤ t := by
      apply (le_div_iff₀ hpos).2
      change wedge U (A - p) ≤ M at h3
      dsimp [wedge] at h3 ⊢
      linarith
    have ht1 : t ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using h2)
    refine ⟨![s, t], ⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact hs0
      · exact ht0
    · intro i
      fin_cases i
      · exact hs1
      · exact ht1
    · ext i
      fin_cases i <;> simp [sweep, s, t, wedge] <;>
        field_simp [hpos.ne'] <;> dsimp [M, wedge] <;> ring
  · rw [hp, sweep_area, abs_of_pos hpos]
    have hq : area Q = 2 := by
      norm_num [Q, area, Real.volume_Icc_pi, Fin.prod_univ_two]
    rw [hq]
    linarith
