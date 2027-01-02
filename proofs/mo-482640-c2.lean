import OMAStatements.S_mo_482640_c2

namespace OMA.P_mo_482640_c2

open OMA.S_mo_482640_c2 Filter Topology Set

/-! Section 1: Basic properties of piecewise linear degree-2 circle map lifts -/

lemma F_add_int {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (m : ℤ) (x : ℝ) :
    F (x + m) = F x + 2 * m := by
  induction m generalizing x with
  | zero => simp
  | succ k ih =>
    have h1 : x + (((k : ℤ) + 1 : ℤ) : ℝ) = (x + (k : ℤ)) + 1 := by push_cast; ring
    rw [h1, hF.2.1, ih]
    push_cast; ring
  | pred k ih =>
    have h1 : x + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = x + (-(k : ℤ) : ℤ) := by push_cast; ring
    have h2 := hF.2.1 (x + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    rw [h1, ih] at h2
    push_cast at h2 ⊢
    linarith

lemma F_iter_add_int {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (m : ℕ) (r : ℤ) (x : ℝ) :
    F^[m] (x + r) = F^[m] x + (2 : ℝ) ^ m * r := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have h1 : F^[m] x + (2 : ℝ) ^ m * (r : ℝ) = F^[m] x + ((2 ^ m * r : ℤ) : ℝ) := by
      push_cast; ring
    rw [h1, F_add_int hF]
    push_cast; ring

lemma F_slopes {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) :
    ∃ a b : ℝ, 1 < a ∧ 0 < b ∧ b < 1 ∧ a + b = 4 ∧
      (∀ x ∈ Icc (0 : ℝ) (1 / 2), F x = F 0 + a * x) ∧
      (∀ x ∈ Icc (1 / 2 : ℝ) 1, F x = F (1 / 2) + b * (x - 1 / 2)) := by
  rcases hF.2.2.2.2 with ⟨a, b, ha, hb0, hb1, hL, hR⟩
  have hhalf : F (1 / 2) = F 0 + a * (1 / 2) := hL (1 / 2) ⟨by norm_num, le_rfl⟩
  have hone : F 1 = F (1 / 2) + b * (1 - 1 / 2) := hR 1 ⟨by norm_num, le_rfl⟩
  have hdeg : F 1 = F 0 + 2 := by
    have := hF.2.1 0
    simpa using this
  refine ⟨a, b, ha, hb0, hb1, by linarith, hL, hR⟩

lemma F_affine_on_Icc_left {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {a : ℝ}
    (hL : ∀ x ∈ Icc (0 : ℝ) (1 / 2), F x = F 0 + a * x)
    (m : ℤ) {x : ℝ} (hx1 : (m : ℝ) ≤ x) (hx2 : x ≤ (m : ℝ) + 1 / 2) :
    F x = F 0 + 2 * m + a * (x - m) := by
  have ht : x - m ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have h1 : x = (x - m) + m := by ring
  rw [h1, F_add_int hF, hL (x - m) ht]
  ring

lemma F_affine_on_Icc_right {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {a b : ℝ}
    (hab : a + b = 4)
    (hL : ∀ x ∈ Icc (0 : ℝ) (1 / 2), F x = F 0 + a * x)
    (hR : ∀ x ∈ Icc (1 / 2 : ℝ) 1, F x = F (1 / 2) + b * (x - 1 / 2))
    (m : ℤ) {x : ℝ} (hx1 : (m : ℝ) + 1 / 2 ≤ x) (hx2 : x ≤ (m : ℝ) + 1) :
    F x = F 0 + 2 * m + 2 - b + b * (x - m) := by
  have ht : x - m ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhalf : F (1 / 2) = F 0 + a * (1 / 2) := hL (1 / 2) ⟨by norm_num, le_rfl⟩
  have h1 : x = (x - m) + m := by ring
  rw [h1, F_add_int hF, hR (x - m) ht, hhalf]
  linarith

lemma F_strictMono_unit {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (m : ℤ)
    {x y : ℝ} (hx1 : (m : ℝ) ≤ x) (hxy : x < y) (hy2 : y ≤ (m : ℝ) + 1) :
    F x < F y := by
  rcases F_slopes hF with ⟨a, b, ha, hb0, hb1, hab, hL, hR⟩
  by_cases hxm : x ≤ (m : ℝ) + 1 / 2
  · by_cases hym : y ≤ (m : ℝ) + 1 / 2
    · rw [F_affine_on_Icc_left hF hL m hx1 hxm, F_affine_on_Icc_left hF hL m (by linarith) hym]
      nlinarith
    · push_neg at hym
      have h1 : F x ≤ F ((m : ℝ) + 1 / 2) := by
        rw [F_affine_on_Icc_left hF hL m hx1 hxm,
            F_affine_on_Icc_left hF hL m (by linarith) le_rfl]
        nlinarith
      have h2 : F ((m : ℝ) + 1 / 2) < F y := by
        rw [F_affine_on_Icc_right hF hab hL hR m le_rfl (by linarith),
            F_affine_on_Icc_right hF hab hL hR m (by linarith) hy2]
        nlinarith
      linarith
  · push_neg at hxm
    rw [F_affine_on_Icc_right hF hab hL hR m (by linarith) (by linarith),
        F_affine_on_Icc_right hF hab hL hR m (by linarith) hy2]
    nlinarith

lemma F_strictMono {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) : StrictMono F := by
  intro x y hxy
  set mx : ℤ := ⌊x⌋
  set my : ℤ := ⌊y⌋
  have hmx1 : (mx : ℝ) ≤ x := Int.floor_le x
  have hmx2 : x < (mx : ℝ) + 1 := Int.lt_floor_add_one x
  have hmy1 : (my : ℝ) ≤ y := Int.floor_le y
  have hmy2 : y < (my : ℝ) + 1 := Int.lt_floor_add_one y
  have hle : mx ≤ my := Int.floor_mono hxy.le
  by_cases heq : mx = my
  · rw [← heq] at hmy2
    exact F_strictMono_unit hF mx hmx1 hxy hmy2.le
  · have hlt : mx + 1 ≤ my := by omega
    have h1 : F x < F ((mx : ℝ) + 1) := F_strictMono_unit hF mx hmx1 hmx2 le_rfl
    have h2 : F ((mx : ℝ) + 1) ≤ F (my : ℝ) := by
      have hm1 : F ((mx : ℝ) + 1) = F 0 + 2 * ((mx + 1 : ℤ) : ℝ) := by
        have := F_add_int hF (mx + 1) 0
        rw [zero_add] at this
        push_cast at this ⊢; exact this
      have hm2 : F (my : ℝ) = F 0 + 2 * (my : ℝ) := by
        have := F_add_int hF my 0
        simpa using this
      rw [hm1, hm2]
      have : ((mx + 1 : ℤ) : ℝ) ≤ (my : ℝ) := by exact_mod_cast hlt
      linarith
    have h3 : F (my : ℝ) ≤ F y := by
      rcases eq_or_lt_of_le hmy1 with heq' | hlt'
      · rw [heq']
      · exact (F_strictMono_unit hF my le_rfl hlt' hmy2.le).le
    linarith

lemma F_sub_two_mul_le {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (x : ℝ) :
    |F x - 2 * x| ≤ 3 := by
  set m : ℤ := ⌊x⌋
  set t : ℝ := x - m
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le x)
  have ht1 : t ≤ 1 := by
    have := Int.lt_floor_add_one x
    linarith
  have hx : x = t + m := by ring
  have hFt : F x - 2 * x = F t - 2 * t := by
    rw [hx, F_add_int hF]; ring
  rw [hFt]
  have hmono := (F_strictMono hF).monotone
  have hF0 : F 0 ≤ F t := hmono ht0
  have hFt1 : F t ≤ F 1 := hmono ht1
  have hF1 : F 1 = F 0 + 2 := by simpa using hF.2.1 0
  have hc0 : 0 ≤ F 0 := hF.2.2.1
  have hc1 : F 0 < 1 := hF.2.2.2.1
  rw [abs_le]
  constructor <;> linarith

lemma F_surjective {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) : Function.Surjective F := by
  intro z
  let u : ℝ := (z - 4) / 2
  let v : ℝ := (z + 4) / 2
  have huv : u ≤ v := by dsimp [u, v]; linarith
  have hFu : F u ≤ z := by
    have := (abs_le.mp (F_sub_two_mul_le hF u)).2
    dsimp [u] at this ⊢; linarith
  have hFv : z ≤ F v := by
    have := (abs_le.mp (F_sub_two_mul_le hF v)).1
    dsimp [v] at this ⊢; linarith
  have hmem : z ∈ Icc (F u) (F v) := ⟨hFu, hFv⟩
  have hsub := intermediate_value_Icc huv hF.1.continuousOn hmem
  rcases hsub with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

noncomputable def F_homeo {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective F (F_strictMono hF) (F_surjective hF)).toHomeomorph

lemma F_concave_on_Icc {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (m : ℤ) :
    ConcaveOn ℝ (Icc (m : ℝ) ((m : ℝ) + 1)) F := by
  rcases F_slopes hF with ⟨a, b, ha, hb0, hb1, hab, hL, hR⟩
  have hmin : ∀ x ∈ Icc (m : ℝ) ((m : ℝ) + 1),
      F x = min (F 0 + 2 * m + a * (x - m)) (F 0 + 2 * m + 2 - b + b * (x - m)) := by
    intro x ⟨hx1, hx2⟩
    by_cases hxm : x ≤ (m : ℝ) + 1 / 2
    · rw [F_affine_on_Icc_left hF hL m hx1 hxm, min_eq_left]
      nlinarith
    · push_neg at hxm
      rw [F_affine_on_Icc_right hF hab hL hR m hxm.le hx2, min_eq_right]
      nlinarith
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hxy : p * x + q * y ∈ Icc (m : ℝ) ((m : ℝ) + 1) :=
    convex_Icc (m : ℝ) ((m : ℝ) + 1) hx hy hp hq hpq
  simp only [smul_eq_mul]
  rw [hmin _ hxy, hmin _ hx, hmin _ hy, le_min_iff]
  constructor
  · have h1 : min (F 0 + 2 * m + a * (x - m)) (F 0 + 2 * m + 2 - b + b * (x - m)) ≤
        F 0 + 2 * m + a * (x - m) := min_le_left _ _
    have h2 : min (F 0 + 2 * m + a * (y - m)) (F 0 + 2 * m + 2 - b + b * (y - m)) ≤
        F 0 + 2 * m + a * (y - m) := min_le_left _ _
    have hlin : p * (F 0 + 2 * m + a * (x - m)) + q * (F 0 + 2 * m + a * (y - m)) =
        F 0 + 2 * m + a * (p * x + q * y - m) := by
      calc p * (F 0 + 2 * m + a * (x - m)) + q * (F 0 + 2 * m + a * (y - m))
          = (p + q) * (F 0 + 2 * m - a * m) + a * (p * x + q * y) := by ring
        _ = 1 * (F 0 + 2 * m - a * m) + a * (p * x + q * y) := by rw [hpq]
        _ = F 0 + 2 * m + a * (p * x + q * y - m) := by ring
    nlinarith
  · have h1 : min (F 0 + 2 * m + a * (x - m)) (F 0 + 2 * m + 2 - b + b * (x - m)) ≤
        F 0 + 2 * m + 2 - b + b * (x - m) := min_le_right _ _
    have h2 : min (F 0 + 2 * m + a * (y - m)) (F 0 + 2 * m + 2 - b + b * (y - m)) ≤
        F 0 + 2 * m + 2 - b + b * (y - m) := min_le_right _ _
    have hlin : p * (F 0 + 2 * m + 2 - b + b * (x - m)) +
        q * (F 0 + 2 * m + 2 - b + b * (y - m)) =
        F 0 + 2 * m + 2 - b + b * (p * x + q * y - m) := by
      calc p * (F 0 + 2 * m + 2 - b + b * (x - m)) +
            q * (F 0 + 2 * m + 2 - b + b * (y - m))
          = (p + q) * (F 0 + 2 * m + 2 - b - b * m) + b * (p * x + q * y) := by ring
        _ = 1 * (F 0 + 2 * m + 2 - b - b * m) + b * (p * x + q * y) := by rw [hpq]
        _ = F 0 + 2 * m + 2 - b + b * (p * x + q * y - m) := by ring
    nlinarith

lemma F_convex_on_Icc {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (m : ℤ) :
    ConvexOn ℝ (Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)) F := by
  rcases F_slopes hF with ⟨a, b, ha, hb0, hb1, hab, hL, hR⟩
  have hmax : ∀ x ∈ Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2),
      F x = max (F 0 + 2 * m + b * (x - m)) (F 0 + 2 * m + a * (x - m)) := by
    intro x ⟨hx1, hx2⟩
    by_cases hxm : x ≤ (m : ℝ)
    · have h1 : F x = F 0 + 2 * ((m - 1 : ℤ) : ℝ) + 2 - b + b * (x - ((m - 1 : ℤ) : ℝ)) :=
        F_affine_on_Icc_right hF hab hL hR (m - 1) (by push_cast; linarith) (by push_cast; linarith)
      have h2 : F x = F 0 + 2 * m + b * (x - m) := by push_cast at h1; linarith
      rw [h2, max_eq_left]
      nlinarith
    · push_neg at hxm
      rw [F_affine_on_Icc_left hF hL m hxm.le hx2, max_eq_right]
      nlinarith
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hxy : p * x + q * y ∈ Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) :=
    convex_Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) hx hy hp hq hpq
  simp only [smul_eq_mul]
  rw [hmax _ hxy, hmax _ hx, hmax _ hy, max_le_iff]
  constructor
  · have h1 : F 0 + 2 * m + b * (x - m) ≤
        max (F 0 + 2 * m + b * (x - m)) (F 0 + 2 * m + a * (x - m)) := le_max_left _ _
    have h2 : F 0 + 2 * m + b * (y - m) ≤
        max (F 0 + 2 * m + b * (y - m)) (F 0 + 2 * m + a * (y - m)) := le_max_left _ _
    have hlin : p * (F 0 + 2 * m + b * (x - m)) + q * (F 0 + 2 * m + b * (y - m)) =
        F 0 + 2 * m + b * (p * x + q * y - m) := by
      calc p * (F 0 + 2 * m + b * (x - m)) + q * (F 0 + 2 * m + b * (y - m))
          = (p + q) * (F 0 + 2 * m - b * m) + b * (p * x + q * y) := by ring
        _ = 1 * (F 0 + 2 * m - b * m) + b * (p * x + q * y) := by rw [hpq]
        _ = F 0 + 2 * m + b * (p * x + q * y - m) := by ring
    nlinarith
  · have h1 : F 0 + 2 * m + a * (x - m) ≤
        max (F 0 + 2 * m + b * (x - m)) (F 0 + 2 * m + a * (x - m)) := le_max_right _ _
    have h2 : F 0 + 2 * m + a * (y - m) ≤
        max (F 0 + 2 * m + b * (y - m)) (F 0 + 2 * m + a * (y - m)) := le_max_right _ _
    have hlin : p * (F 0 + 2 * m + a * (x - m)) + q * (F 0 + 2 * m + a * (y - m)) =
        F 0 + 2 * m + a * (p * x + q * y - m) := by
      calc p * (F 0 + 2 * m + a * (x - m)) + q * (F 0 + 2 * m + a * (y - m))
          = (p + q) * (F 0 + 2 * m - a * m) + a * (p * x + q * y) := by ring
        _ = 1 * (F 0 + 2 * m - a * m) + a * (p * x + q * y) := by rw [hpq]
        _ = F 0 + 2 * m + a * (p * x + q * y - m) := by ring
    nlinarith

lemma F_affine_on_Icc_avoiding_half {F : ℝ → ℝ} (hF : IsPLCircleMapLift F)
    {u v : ℝ} (huv : u < v)
    (havoid : ∀ k : ℤ, ¬ (u < (k : ℝ) / 2 ∧ (k : ℝ) / 2 < v)) :
    ∃ s : ℝ, 0 < s ∧ ∀ x ∈ Icc u v, F x = F u + s * (x - u) := by
  rcases F_slopes hF with ⟨a, b, ha, hb0, hb1, hab, hL, hR⟩
  set k : ℤ := ⌊2 * u⌋
  have hk1 : (k : ℝ) / 2 ≤ u := by
    have := Int.floor_le (2 * u)
    linarith
  have hk2 : u < ((k + 1 : ℤ) : ℝ) / 2 := by
    have := Int.lt_floor_add_one (2 * u)
    push_cast; linarith
  have hkv : v ≤ ((k + 1 : ℤ) : ℝ) / 2 := by
    by_contra h
    push_neg at h
    exact havoid (k + 1) ⟨hk2, h⟩
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨a, by linarith, ?_⟩
    intro x ⟨hux, hxv⟩
    have hxm1 : (m : ℝ) ≤ x := by
      have : (k : ℝ) = 2 * m := by exact_mod_cast (by omega : k = 2 * m)
      linarith
    have hxm2 : x ≤ (m : ℝ) + 1 / 2 := by
      have : ((k + 1 : ℤ) : ℝ) = 2 * m + 1 := by exact_mod_cast (by omega : k + 1 = 2 * m + 1)
      linarith
    have hum1 : (m : ℝ) ≤ u := by
      have : (k : ℝ) = 2 * m := by exact_mod_cast (by omega : k = 2 * m)
      linarith
    have hum2 : u ≤ (m : ℝ) + 1 / 2 := by linarith
    rw [F_affine_on_Icc_left hF hL m hxm1 hxm2, F_affine_on_Icc_left hF hL m hum1 hum2]
    ring
  · refine ⟨b, hb0, ?_⟩
    intro x ⟨hux, hxv⟩
    have hxm1 : (m : ℝ) + 1 / 2 ≤ x := by
      have : (k : ℝ) = 2 * m + 1 := by exact_mod_cast (by omega : k = 2 * m + 1)
      linarith
    have hxm2 : x ≤ (m : ℝ) + 1 := by
      have : ((k + 1 : ℤ) : ℝ) = 2 * m + 2 := by exact_mod_cast (by omega : k + 1 = 2 * m + 2)
      linarith
    have hum1 : (m : ℝ) + 1 / 2 ≤ u := by
      have : (k : ℝ) = 2 * m + 1 := by exact_mod_cast (by omega : k = 2 * m + 1)
      linarith
    have hum2 : u ≤ (m : ℝ) + 1 := by linarith
    rw [F_affine_on_Icc_right hF hab hL hR m hxm1 hxm2,
        F_affine_on_Icc_right hF hab hL hR m hum1 hum2]
    ring

/-! Section 2: The semiconjugacy to the doubling map and its fibers -/

lemma iter_div_two_cauchy_step {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (x : ℝ) (m : ℕ) :
    |F^[m + 1] x / (2 : ℝ) ^ (m + 1) - F^[m] x / (2 : ℝ) ^ m| ≤ 3 / (2 : ℝ) ^ (m + 1) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have h1 : F^[m + 1] x / (2 : ℝ) ^ (m + 1) - F^[m] x / (2 : ℝ) ^ m =
      (F (F^[m] x) - 2 * F^[m] x) / (2 : ℝ) ^ (m + 1) := by
    rw [Function.iterate_succ_apply', pow_succ]
    field_simp
  rw [h1, abs_div, abs_of_pos hpow]
  exact div_le_div_of_nonneg_right (F_sub_two_mul_le hF (F^[m] x)) hpow.le

lemma iter_div_two_cauchy_bound {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (x : ℝ) {m n : ℕ}
    (hmn : m ≤ n) :
    |F^[n] x / (2 : ℝ) ^ n - F^[m] x / (2 : ℝ) ^ m| ≤ 3 / (2 : ℝ) ^ m - 3 / (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp hmn
    subst hm; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have h1 := ih hmn'
      have h2 := iter_div_two_cauchy_step hF x n
      have htri : |F^[n + 1] x / (2 : ℝ) ^ (n + 1) - F^[m] x / (2 : ℝ) ^ m| ≤
          |F^[n + 1] x / (2 : ℝ) ^ (n + 1) - F^[n] x / (2 : ℝ) ^ n| +
          |F^[n] x / (2 : ℝ) ^ n - F^[m] x / (2 : ℝ) ^ m| :=
        abs_sub_le _ _ _
      have halg : 3 / (2 : ℝ) ^ (n + 1) + (3 / (2 : ℝ) ^ m - 3 / (2 : ℝ) ^ n) =
          3 / (2 : ℝ) ^ m - 3 / (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; ring
      linarith

lemma semiConj_exists {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (x : ℝ) :
    ∃ l : ℝ, Tendsto (fun m => F^[m] x / (2 : ℝ) ^ m) atTop (nhds l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (3 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun n : ℕ => (3 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (nhds (3 * 0)) :=
      h1.const_mul 3
    simp only [mul_zero] at h2
    refine h2.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [Metric.tendsto_atTop] at ht
  rcases ht ε hε with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  have hbound : (3 : ℝ) / (2 : ℝ) ^ N < ε := by
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
    exact this
  rcases le_total m n with hmn | hnm
  · have h1 := iter_div_two_cauchy_bound hF x hmn
    have h2 : (3 : ℝ) / (2 : ℝ) ^ m ≤ (3 : ℝ) / (2 : ℝ) ^ N :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hm)
    have h3 : (0 : ℝ) ≤ (3 : ℝ) / (2 : ℝ) ^ n := by positivity
    rw [abs_sub_comm]
    linarith
  · have h1 := iter_div_two_cauchy_bound hF x hnm
    have h2 : (3 : ℝ) / (2 : ℝ) ^ n ≤ (3 : ℝ) / (2 : ℝ) ^ N :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hn)
    have h3 : (0 : ℝ) ≤ (3 : ℝ) / (2 : ℝ) ^ m := by positivity
    linarith

noncomputable def semiConj {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (x : ℝ) : ℝ :=
  Classical.choose (semiConj_exists hF x)

lemma semiConj_tendsto {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (x : ℝ) :
    Tendsto (fun m => F^[m] x / (2 : ℝ) ^ m) atTop (nhds (semiConj hF x)) :=
  Classical.choose_spec (semiConj_exists hF x)

lemma semiConj_approx_bound {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (x : ℝ) (m : ℕ) :
    |semiConj hF x - F^[m] x / (2 : ℝ) ^ m| ≤ 3 / (2 : ℝ) ^ m := by
  have ht : Tendsto (fun n => |F^[n] x / (2 : ℝ) ^ n - F^[m] x / (2 : ℝ) ^ m|)
      atTop (nhds |semiConj hF x - F^[m] x / (2 : ℝ) ^ m|) :=
    ((semiConj_tendsto hF x).sub_const _).abs
  refine le_of_tendsto ht ?_
  rw [eventually_atTop]
  refine ⟨m, fun n hmn => ?_⟩
  have h1 := iter_div_two_cauchy_bound hF x hmn
  have h2 : (0 : ℝ) ≤ 3 / (2 : ℝ) ^ n := by positivity
  linarith

lemma semiConj_sub_le {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (x : ℝ) :
    |semiConj hF x - x| ≤ 3 := by
  simpa using semiConj_approx_bound hF x 0

lemma semiConj_continuous {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) :
    Continuous (semiConj hF) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have ht : Tendsto (fun n : ℕ => (3 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [one_div, inv_pow, div_eq_mul_inv] using h1.const_mul 3
  rw [Metric.tendsto_atTop] at ht
  rcases ht (ε / 3) (by linarith) with ⟨m, hm⟩
  have hm_lt : (3 : ℝ) / (2 : ℝ) ^ m < ε / 3 := by
    have := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
    exact this
  have hcont_m : Continuous (fun y => F^[m] y / (2 : ℝ) ^ m) :=
    (hF.1.iterate m).div_const _
  rw [Metric.continuous_iff] at hcont_m
  rcases hcont_m x (ε / 3) (by linarith) with ⟨δ, hδ, hδ_prop⟩
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 := semiConj_approx_bound hF y m
  have h2 := semiConj_approx_bound hF x m
  have h3 := hδ_prop y hy
  rw [Real.dist_eq] at h3
  have htri1 : |semiConj hF y - semiConj hF x| ≤
      |semiConj hF y - F^[m] y / (2 : ℝ) ^ m| + |F^[m] y / (2 : ℝ) ^ m - semiConj hF x| :=
    abs_sub_le _ _ _
  have htri2 : |F^[m] y / (2 : ℝ) ^ m - semiConj hF x| ≤
      |F^[m] y / (2 : ℝ) ^ m - F^[m] x / (2 : ℝ) ^ m| + |F^[m] x / (2 : ℝ) ^ m - semiConj hF x| :=
    abs_sub_le _ _ _
  rw [abs_sub_comm (F^[m] x / (2 : ℝ) ^ m)] at htri2
  linarith

lemma semiConj_monotone {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) :
    Monotone (semiConj hF) := by
  intro x y hxy
  refine le_of_tendsto_of_tendsto (semiConj_tendsto hF x) (semiConj_tendsto hF y) ?_
  refine Eventually.of_forall fun m => ?_
  exact div_le_div_of_nonneg_right (((F_strictMono hF).monotone.iterate m) hxy) (by positivity)

lemma semiConj_add_int {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (r : ℤ) (x : ℝ) :
    semiConj hF (x + r) = semiConj hF x + r := by
  have h1 : Tendsto (fun m => F^[m] (x + r) / (2 : ℝ) ^ m) atTop (nhds (semiConj hF x + r)) := by
    have h2 := (semiConj_tendsto hF x).add_const (r : ℝ)
    refine h2.congr fun m => ?_
    rw [F_iter_add_int hF m r x]
    have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  exact tendsto_nhds_unique (semiConj_tendsto hF (x + r)) h1

lemma semiConj_F {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (x : ℝ) :
    semiConj hF (F x) = 2 * semiConj hF x := by
  have h1 : Tendsto (fun m => F^[m] (F x) / (2 : ℝ) ^ m) atTop (nhds (2 * semiConj hF x)) := by
    have h2 : Tendsto (fun m => F^[m + 1] x / (2 : ℝ) ^ (m + 1)) atTop (nhds (semiConj hF x)) :=
      (semiConj_tendsto hF x).comp (tendsto_add_atTop_nat 1)
    have h3 := h2.const_mul 2
    refine h3.congr fun m => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  exact tendsto_nhds_unique (semiConj_tendsto hF (F x)) h1

lemma semiConj_F_iter {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (m : ℕ) (x : ℝ) :
    semiConj hF (F^[m] x) = (2 : ℝ) ^ m * semiConj hF x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', semiConj_F hF, ih, pow_succ]
    ring

lemma semiConj_surjective {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) :
    Function.Surjective (semiConj hF) := by
  intro y
  let u : ℝ := y - 4
  let v : ℝ := y + 4
  have hu : semiConj hF u ≤ y := by
    have := (abs_le.mp (semiConj_sub_le hF u)).2; dsimp [u] at this; linarith
  have hv : y ≤ semiConj hF v := by
    have := (abs_le.mp (semiConj_sub_le hF v)).1; dsimp [v] at this; linarith
  rcases intermediate_value_Icc (by dsimp [u, v]; linarith : u ≤ v)
      (semiConj_continuous hF).continuousOn ⟨hu, hv⟩ with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

noncomputable def fibMin {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) : ℝ :=
  sInf {x : ℝ | semiConj hF x = y}

noncomputable def fibMax {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) : ℝ :=
  sSup {x : ℝ | semiConj hF x = y}

lemma fib_nonempty {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) :
    {x : ℝ | semiConj hF x = y}.Nonempty :=
  let ⟨x, hx⟩ := semiConj_surjective hF y; ⟨x, hx⟩

lemma fib_bddBelow {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) :
    BddBelow {x : ℝ | semiConj hF x = y} :=
  ⟨y - 3, fun x hx => by
    have := (abs_le.mp (semiConj_sub_le hF x)).2
    linarith [show semiConj hF x = y from hx]⟩

lemma fib_bddAbove {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) :
    BddAbove {x : ℝ | semiConj hF x = y} :=
  ⟨y + 3, fun x hx => by
    have := (abs_le.mp (semiConj_sub_le hF x)).1
    linarith [show semiConj hF x = y from hx]⟩

lemma fib_isClosed {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) :
    IsClosed {x : ℝ | semiConj hF x = y} :=
  isClosed_eq (semiConj_continuous hF) continuous_const

lemma semiConj_fibMin {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) :
    semiConj hF (fibMin hF y) = y :=
  (fib_isClosed hF y).csInf_mem (fib_nonempty hF y) (fib_bddBelow hF y)

lemma semiConj_fibMax {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) :
    semiConj hF (fibMax hF y) = y :=
  (fib_isClosed hF y).csSup_mem (fib_nonempty hF y) (fib_bddAbove hF y)

lemma mem_fib_iff {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y x : ℝ) :
    semiConj hF x = y ↔ fibMin hF y ≤ x ∧ x ≤ fibMax hF y := by
  constructor
  · intro hx
    exact ⟨csInf_le (fib_bddBelow hF y) hx, le_csSup (fib_bddAbove hF y) hx⟩
  · rintro ⟨h1, h2⟩
    have hm := semiConj_monotone hF
    have ha := hm h1
    have hb := hm h2
    rw [semiConj_fibMin hF y] at ha
    rw [semiConj_fibMax hF y] at hb
    linarith

lemma fibMin_le_fibMax {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) :
    fibMin hF y ≤ fibMax hF y :=
  ((mem_fib_iff hF y (fibMax hF y)).mp (semiConj_fibMax hF y)).1

lemma fib_diam_lt_one {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) :
    fibMax hF y - fibMin hF y < 1 := by
  by_contra h
  push_neg at h
  have h1 : fibMin hF y + (1 : ℤ) ≤ fibMax hF y := by push_cast; linarith
  have h2 := semiConj_monotone hF h1
  rw [semiConj_add_int hF 1, semiConj_fibMin hF y, semiConj_fibMax hF y] at h2
  push_cast at h2
  linarith

lemma fibMin_add_int {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) (r : ℤ) :
    fibMin hF (y + r) = fibMin hF y + r := by
  apply le_antisymm
  · refine csInf_le (fib_bddBelow hF (y + r)) ?_
    show semiConj hF (fibMin hF y + r) = y + r
    rw [semiConj_add_int hF r, semiConj_fibMin hF y]
  · have h1 : fibMin hF y ≤ fibMin hF (y + r) + (-r : ℤ) := by
      refine csInf_le (fib_bddBelow hF y) ?_
      show semiConj hF (fibMin hF (y + r) + (-r : ℤ)) = y
      rw [semiConj_add_int hF (-r), semiConj_fibMin hF (y + r)]; push_cast; ring
    push_cast at h1; linarith

lemma fibMax_add_int {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) (r : ℤ) :
    fibMax hF (y + r) = fibMax hF y + r := by
  apply le_antisymm
  · have h1 : fibMax hF (y + r) + (-r : ℤ) ≤ fibMax hF y := by
      refine le_csSup (fib_bddAbove hF y) ?_
      show semiConj hF (fibMax hF (y + r) + (-r : ℤ)) = y
      rw [semiConj_add_int hF (-r), semiConj_fibMax hF (y + r)]; push_cast; ring
    push_cast at h1; linarith
  · refine le_csSup (fib_bddAbove hF (y + r)) ?_
    show semiConj hF (fibMax hF y + r) = y + r
    rw [semiConj_add_int hF r, semiConj_fibMax hF y]

lemma F_fibMin {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) :
    F (fibMin hF y) = fibMin hF (2 * y) := by
  apply le_antisymm
  · rcases F_surjective hF (fibMin hF (2 * y)) with ⟨u, hu⟩
    have hsu : semiConj hF u = y := by
      have h1 := semiConj_F hF u
      rw [hu, semiConj_fibMin hF (2 * y)] at h1
      linarith
    have hle : fibMin hF y ≤ u := ((mem_fib_iff hF y u).mp hsu).1
    rw [← hu]
    exact (F_strictMono hF).monotone hle
  · refine csInf_le (fib_bddBelow hF (2 * y)) ?_
    show semiConj hF (F (fibMin hF y)) = 2 * y
    rw [semiConj_F hF, semiConj_fibMin hF y]

lemma F_fibMax {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (y : ℝ) :
    F (fibMax hF y) = fibMax hF (2 * y) := by
  apply le_antisymm
  · refine le_csSup (fib_bddAbove hF (2 * y)) ?_
    show semiConj hF (F (fibMax hF y)) = 2 * y
    rw [semiConj_F hF, semiConj_fibMax hF y]
  · rcases F_surjective hF (fibMax hF (2 * y)) with ⟨u, hu⟩
    have hsu : semiConj hF u = y := by
      have h1 := semiConj_F hF u
      rw [hu, semiConj_fibMax hF (2 * y)] at h1
      linarith
    have hle : u ≤ fibMax hF y := ((mem_fib_iff hF y u).mp hsu).2
    rw [← hu]
    exact (F_strictMono hF).monotone hle

lemma F_iter_fibMin {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (m : ℕ) (y : ℝ) :
    F^[m] (fibMin hF y) = fibMin hF ((2 : ℝ) ^ m * y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, F_fibMin hF, pow_succ]
    congr 1; ring

lemma F_iter_fibMax {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (m : ℕ) (y : ℝ) :
    F^[m] (fibMax hF y) = fibMax hF ((2 : ℝ) ^ m * y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, F_fibMax hF, pow_succ]
    congr 1; ring

/-! Section 3: Immediate basin coincides with the fiber I_{y₀} -/

def geomSumInt (d m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, (2 : ℤ) ^ (i * d)

lemma geomSumInt_succ (d m : ℕ) :
    geomSumInt d (m + 1) = (2 : ℤ) ^ d * geomSumInt d m + 1 := by
  induction m with
  | zero => simp [geomSumInt]
  | succ m ih =>
    simp only [geomSumInt, Finset.sum_range_succ] at ih ⊢
    have h1 : (2 : ℤ) ^ ((m + 1) * d) = (2 : ℤ) ^ d * (2 : ℤ) ^ (m * d) := by
      rw [← pow_add]; congr 1; ring
    linarith

lemma geomSumInt_mul (d m : ℕ) :
    ((2 : ℤ) ^ d - 1) * geomSumInt d m = (2 : ℤ) ^ (m * d) - 1 := by
  induction m with
  | zero => simp [geomSumInt]
  | succ m ih =>
    rw [geomSumInt_succ]
    have h1 : (2 : ℤ) ^ ((m + 1) * d) = (2 : ℤ) ^ d * (2 : ℤ) ^ (m * d) := by
      rw [← pow_add]; congr 1; ring
    calc ((2 : ℤ) ^ d - 1) * ((2 : ℤ) ^ d * geomSumInt d m + 1)
        = (2 : ℤ) ^ d * (((2 : ℤ) ^ d - 1) * geomSumInt d m) + ((2 : ℤ) ^ d - 1) := by ring
      _ = (2 : ℤ) ^ d * ((2 : ℤ) ^ (m * d) - 1) + ((2 : ℤ) ^ d - 1) := by rw [ih]
      _ = (2 : ℤ) ^ ((m + 1) * d) - 1 := by rw [h1]; ring

lemma shift_iter_formula {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (d : ℕ) (r : ℤ) (m : ℕ) (x : ℝ) :
    (fun y => F^[d] y - r)^[m] x = F^[m * d] x - ((r * geomSumInt d m : ℤ) : ℝ) := by
  induction m with
  | zero => simp [geomSumInt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have hsub : F^[m * d] x - ((r * geomSumInt d m : ℤ) : ℝ) =
        F^[m * d] x + ((-(r * geomSumInt d m) : ℤ) : ℝ) := by push_cast; ring
    rw [hsub, F_iter_add_int hF d, ← Function.iterate_add_apply]
    have hadd : d + m * d = (m + 1) * d := by ring
    rw [hadd, geomSumInt_succ]
    push_cast; ring

lemma F_iter_periodic_mul {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ} {x₀ : ℝ}
    (hper : F^[n] x₀ = x₀ + k) (m : ℕ) :
    F^[m * n] x₀ = x₀ + ((k * geomSumInt n m : ℤ) : ℝ) := by
  have hfix : (fun y => F^[n] y - k)^[m] x₀ = x₀ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hper]; ring
  rw [shift_iter_formula hF n k m x₀] at hfix
  linarith

lemma strictMono_iterate {f : ℝ → ℝ} (hf : StrictMono f) (m : ℕ) : StrictMono (f^[m]) := by
  induction m with
  | zero => exact strictMono_id
  | succ m ih =>
    rw [Function.iterate_succ']
    exact hf.comp ih

lemma strictMono_fix_of_iter_fix {f : ℝ → ℝ} (hf : StrictMono f) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hfix : f^[n] x = x) : f x = x := by
  have hgt : ∀ y, y < f y → ∀ m : ℕ, y < f^[m + 1] y := by
    intro y hy m
    induction m with
    | zero => simpa using hy
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact lt_trans hy (hf ih)
  have hlt : ∀ y, f y < y → ∀ m : ℕ, f^[m + 1] y < y := by
    intro y hy m
    induction m with
    | zero => simpa using hy
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact lt_trans (hf ih) hy
  have hn' : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rcases lt_trichotomy (f x) x with h1 | h2 | h3
  · exfalso; exact ne_of_lt (by rw [← hn']; exact hlt x h1 (n - 1)) hfix
  · exact h2
  · exfalso; exact ne_of_gt (by rw [← hn']; exact hgt x h3 (n - 1)) hfix

lemma semiConj_periodic {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ} {x₀ : ℝ}
    (hn : 1 ≤ n) (hper : F^[n] x₀ = x₀ + k) :
    semiConj hF x₀ = (k : ℝ) / ((2 : ℝ) ^ n - 1) := by
  have h1 := semiConj_F_iter hF n x₀
  rw [hper, semiConj_add_int hF k] at h1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith
  field_simp [hpos.ne']
  linarith

lemma y0_minimal_period {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ} {x₀ : ℝ}
    (hP : IsAttractingPeriodic F n k x₀) :
    ∀ d : ℕ, 0 < d → d < n → ∀ r : ℤ,
      (2 : ℝ) ^ d * ((k : ℝ) / ((2 : ℝ) ^ n - 1)) ≠ (k : ℝ) / ((2 : ℝ) ^ n - 1) + r := by
  intro d hd0 hdn r heq
  set y₀ : ℝ := (k : ℝ) / ((2 : ℝ) ^ n - 1)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hP.1
    linarith
  have hr : (r : ℝ) = ((2 : ℝ) ^ d - 1) * y₀ := by linarith
  have hk : (k : ℝ) = ((2 : ℝ) ^ n - 1) * y₀ := by
    change (k : ℝ) = ((2 : ℝ) ^ n - 1) * ((k : ℝ) / ((2 : ℝ) ^ n - 1))
    field_simp [h2n.ne']
  have hC1 : ((2 : ℝ) ^ d - 1) * (geomSumInt d n : ℝ) = (2 : ℝ) ^ (n * d) - 1 := by
    exact_mod_cast geomSumInt_mul d n
  have hC2 : ((2 : ℝ) ^ n - 1) * (geomSumInt n d : ℝ) = (2 : ℝ) ^ (d * n) - 1 := by
    exact_mod_cast geomSumInt_mul n d
  have hmul_eq : ((r * geomSumInt d n : ℤ) : ℝ) = ((k * geomSumInt n d : ℤ) : ℝ) := by
    push_cast
    rw [hr, hk]
    have hcomm : (2 : ℝ) ^ (n * d) - 1 = (2 : ℝ) ^ (d * n) - 1 := by rw [Nat.mul_comm]
    calc ((2 : ℝ) ^ d - 1) * y₀ * (geomSumInt d n : ℝ)
        = (((2 : ℝ) ^ d - 1) * (geomSumInt d n : ℝ)) * y₀ := by ring
      _ = ((2 : ℝ) ^ (n * d) - 1) * y₀ := by rw [hC1]
      _ = ((2 : ℝ) ^ (d * n) - 1) * y₀ := by rw [hcomm]
      _ = (((2 : ℝ) ^ n - 1) * (geomSumInt n d : ℝ)) * y₀ := by rw [hC2]
      _ = ((2 : ℝ) ^ n - 1) * y₀ * (geomSumInt n d : ℝ) := by ring
  set S : ℝ → ℝ := fun y => F^[d] y - r
  have hS_strict : StrictMono S := fun a b hab => by
    dsimp [S]; linarith [strictMono_iterate (F_strictMono hF) d hab]
  have hSn : S^[n] x₀ = x₀ := by
    rw [shift_iter_formula hF d r n x₀, hmul_eq, Nat.mul_comm n d,
        F_iter_periodic_mul hF hP.2.1 d]
    ring
  have hSfix : S x₀ = x₀ := strictMono_fix_of_iter_fix hS_strict hP.1 hSn
  exact hP.2.2.1 d hd0 hdn r (by dsimp [S] at hSfix; linarith)

lemma y0_pow_mod_inj {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ} {x₀ : ℝ}
    (hP : IsAttractingPeriodic F n k x₀) {j₁ j₂ : ℕ} (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    {r : ℤ} (heq : (2 : ℝ) ^ j₁ * ((k : ℝ) / ((2 : ℝ) ^ n - 1)) -
        (2 : ℝ) ^ j₂ * ((k : ℝ) / ((2 : ℝ) ^ n - 1)) = r) : j₁ = j₂ := by
  set y₀ : ℝ := (k : ℝ) / ((2 : ℝ) ^ n - 1)
  have h2n : (2 : ℝ) ^ n * y₀ = y₀ + k := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hP.1
      linarith
    dsimp [y₀]; field_simp [hpos.ne']; ring
  have hstep : ∀ a b : ℕ, a < b → b < n → ∀ s : ℤ,
      (2 : ℝ) ^ b * y₀ - (2 : ℝ) ^ a * y₀ = s → False := by
    intro a b hab hbn s hs
    set d : ℕ := b - a
    have hd0 : 0 < d := Nat.sub_pos_of_lt hab
    have hdn : d < n := lt_of_le_of_lt (Nat.sub_le b a) hbn
    have hmul := congrArg (fun t => (2 : ℝ) ^ (n - a) * t) hs
    have ha_le : a ≤ n := le_of_lt (lt_trans hab hbn)
    have hpow1 : (2 : ℝ) ^ (n - a) * (2 : ℝ) ^ a = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel ha_le]
    have hpow2 : (2 : ℝ) ^ (n - a) * (2 : ℝ) ^ b = (2 : ℝ) ^ d * (2 : ℝ) ^ n := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h3 : (2 : ℝ) ^ d * (y₀ + k) - (y₀ + k) = (2 : ℝ) ^ (n - a) * s := by
      have : (2 : ℝ) ^ (n - a) * ((2 : ℝ) ^ b * y₀ - (2 : ℝ) ^ a * y₀) =
          (2 : ℝ) ^ d * ((2 : ℝ) ^ n * y₀) - (2 : ℝ) ^ n * y₀ := by
        calc (2 : ℝ) ^ (n - a) * ((2 : ℝ) ^ b * y₀ - (2 : ℝ) ^ a * y₀)
            = ((2 : ℝ) ^ (n - a) * (2 : ℝ) ^ b) * y₀ - ((2 : ℝ) ^ (n - a) * (2 : ℝ) ^ a) * y₀ := by ring
          _ = (2 : ℝ) ^ d * ((2 : ℝ) ^ n * y₀) - (2 : ℝ) ^ n * y₀ := by rw [hpow1, hpow2]; ring
      rw [this, h2n] at hmul
      exact hmul
    set r' : ℤ := (2 : ℤ) ^ (n - a) * s + k - (2 : ℤ) ^ d * k
    have h4 : (2 : ℝ) ^ d * y₀ = y₀ + (r' : ℝ) := by
      dsimp [r']; push_cast; linarith
    exact y0_minimal_period hF hP d hd0 hdn r' h4
  rcases lt_trichotomy j₁ j₂ with h1 | h2 | h3
  · exfalso; exact hstep j₁ j₂ h1 hj₂ (-r) (by push_cast; linarith)
  · exact h2
  · exfalso; exact hstep j₂ j₁ h3 hj₁ r heq

lemma concaveOn_comp_mono {f g : ℝ → ℝ} {s t : Set ℝ}
    (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ t g) (hgm : MonotoneOn g t)
    (hmaps : MapsTo f s t) : ConcaveOn ℝ s (g ∘ f) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 : a • f x + b • f y ≤ f (a • x + b • y) := hf.2 hx hy ha hb hab
  have hmem1 : a • f x + b • f y ∈ t := hg.1 (hmaps hx) (hmaps hy) ha hb hab
  have hmem2 : f (a • x + b • y) ∈ t := hmaps (hf.1 hx hy ha hb hab)
  exact le_trans (hg.2 (hmaps hx) (hmaps hy) ha hb hab) (hgm hmem1 hmem2 h1)

lemma convexOn_comp_mono {f g : ℝ → ℝ} {s t : Set ℝ}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g) (hgm : MonotoneOn g t)
    (hmaps : MapsTo f s t) : ConvexOn ℝ s (g ∘ f) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 : f (a • x + b • y) ≤ a • f x + b • f y := hf.2 hx hy ha hb hab
  have hmem1 : f (a • x + b • y) ∈ t := hmaps (hf.1 hx hy ha hb hab)
  have hmem2 : a • f x + b • f y ∈ t := hg.1 (hmaps hx) (hmaps hy) ha hb hab
  exact le_trans (hgm hmem1 hmem2 h1) (hg.2 (hmaps hx) (hmaps hy) ha hb hab)

lemma T_semiConj_eq {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) (n : ℕ) (k : ℤ) (x : ℝ) :
    semiConj hF (F^[n] x - k) = (2 : ℝ) ^ n * semiConj hF x - k := by
  have h1 : F^[n] x - k = F^[n] x + (-k : ℤ) := by push_cast; ring
  rw [h1, semiConj_add_int hF (-k), semiConj_F_iter hF n]
  push_cast; ring

lemma T_iter_tendsto_mem_fib {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ} {x₀ : ℝ}
    (hP : IsAttractingPeriodic F n k x₀) {x : ℝ}
    (ht : Tendsto (fun m => (fun y => F^[n] y - k)^[m] x) atTop (nhds x₀)) :
    semiConj hF x = (k : ℝ) / ((2 : ℝ) ^ n - 1) := by
  set y₀ : ℝ := (k : ℝ) / ((2 : ℝ) ^ n - 1)
  have hy₀ : semiConj hF x₀ = y₀ := semiConj_periodic hF hP.1 hP.2.1
  have h2n : (2 : ℝ) ^ n * y₀ - k = y₀ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hP.1
      linarith
    dsimp [y₀]; field_simp [hpos.ne']; ring
  have hiter : ∀ m : ℕ,
      semiConj hF ((fun y => F^[n] y - k)^[m] x) - y₀ =
        ((2 : ℝ) ^ n) ^ m * (semiConj hF x - y₀) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', T_semiConj_eq hF n k, pow_succ]
      calc (2 : ℝ) ^ n * semiConj hF ((fun y => F^[n] y - k)^[m] x) - ↑k - y₀
          = (2 : ℝ) ^ n * (semiConj hF ((fun y => F^[n] y - k)^[m] x) - y₀) +
              ((2 : ℝ) ^ n * y₀ - ↑k - y₀) := by ring
        _ = (2 : ℝ) ^ n * (((2 : ℝ) ^ n) ^ m * (semiConj hF x - y₀)) + 0 := by
              rw [ih, h2n, sub_self]
        _ = ((2 : ℝ) ^ n) ^ m * (2 : ℝ) ^ n * (semiConj hF x - y₀) := by ring
  have hlim : Tendsto (fun m => ((2 : ℝ) ^ n) ^ m * (semiConj hF x - y₀)) atTop (nhds 0) := by
    have h1 := ((semiConj_continuous hF).tendsto x₀).comp ht
    have h2 : Tendsto (fun m => semiConj hF ((fun y => F^[n] y - k)^[m] x) - y₀)
        atTop (nhds (y₀ - y₀)) := by
      simpa [hy₀] using h1.sub_const y₀
    rw [sub_self] at h2
    exact h2.congr hiter
  by_contra hne
  have hne' : semiConj hF x - y₀ ≠ 0 := sub_ne_zero.mpr hne
  have hdiv := hlim.div_const (semiConj hF x - y₀)
  simp only [zero_div] at hdiv
  have hdiv' : Tendsto (fun m : ℕ => ((2 : ℝ) ^ n) ^ m) atTop (nhds 0) :=
    hdiv.congr fun m => by field_simp [hne']
  have hge1 : ∀ m : ℕ, (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ m := fun m =>
    one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hdiv'
    (Eventually.of_forall hge1)
  linarith

lemma basin_endpoints {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ} {x₀ : ℝ}
    (hP : IsAttractingPeriodic F n k x₀) :
    let y₀ := (k : ℝ) / ((2 : ℝ) ^ n - 1)
    let T := fun y => F^[n] y - k
    ∃ a₀ b₀ : ℝ,
      fibMin hF y₀ ≤ a₀ ∧ a₀ < x₀ ∧ x₀ < b₀ ∧ b₀ ≤ fibMax hF y₀ ∧
      T (fibMin hF y₀) = fibMin hF y₀ ∧ T (fibMax hF y₀) = fibMax hF y₀ ∧
      T a₀ = a₀ ∧ T b₀ = b₀ ∧
      (∀ x ∈ Ioo a₀ x₀, x < T x) ∧ (∀ x ∈ Ioo x₀ b₀, T x < x) := by
  intro y₀ T
  have h2n_y0 : (2 : ℝ) ^ n * y₀ = y₀ + k := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hP.1
      linarith
    dsimp [y₀]; field_simp [hpos.ne']; ring
  have hT_cont : Continuous T := (hF.1.iterate n).sub continuous_const
  have hT_strict : StrictMono T := fun a b hab => by
    dsimp [T]; linarith [strictMono_iterate (F_strictMono hF) n hab]
  have hT_min : T (fibMin hF y₀) = fibMin hF y₀ := by
    dsimp [T]; rw [F_iter_fibMin hF n y₀, h2n_y0, fibMin_add_int hF y₀ k]; ring
  have hT_max : T (fibMax hF y₀) = fibMax hF y₀ := by
    dsimp [T]; rw [F_iter_fibMax hF n y₀, h2n_y0, fibMax_add_int hF y₀ k]; ring
  rcases hP.2.2.2 with ⟨ε, hε, hε_attr⟩
  have hmin_lt : fibMin hF y₀ < x₀ := by
    have h1 := T_iter_tendsto_mem_fib hF hP (hε_attr (x₀ - ε / 2)
      (by rw [show x₀ - ε / 2 - x₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith))
    have h2 := ((mem_fib_iff hF y₀ (x₀ - ε / 2)).mp h1).1
    linarith
  have hlt_max : x₀ < fibMax hF y₀ := by
    have h1 := T_iter_tendsto_mem_fib hF hP (hε_attr (x₀ + ε / 2)
      (by rw [show x₀ + ε / 2 - x₀ = ε / 2 by ring, abs_of_pos (by linarith)]; linarith))
    have h2 := ((mem_fib_iff hF y₀ (x₀ + ε / 2)).mp h1).2
    linarith
  set SL : Set ℝ := {x : ℝ | fibMin hF y₀ ≤ x ∧ x < x₀ ∧ T x = x}
  set SR : Set ℝ := {x : ℝ | x₀ < x ∧ x ≤ fibMax hF y₀ ∧ T x = x}
  have hSL_ne : SL.Nonempty := ⟨fibMin hF y₀, le_rfl, hmin_lt, hT_min⟩
  have hSR_ne : SR.Nonempty := ⟨fibMax hF y₀, hlt_max, le_rfl, hT_max⟩
  have hno_fix_near : ∀ x, |x - x₀| < ε → T x = x → x = x₀ := by
    intro x hx hfx
    have hconst : ∀ m, T^[m] x = x := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hfx]
    have ht1 : Tendsto (fun m => T^[m] x) atTop (nhds x) := by
      simpa [hconst] using tendsto_const_nhds (x := x) (f := atTop)
    exact tendsto_nhds_unique ht1 (hε_attr x hx)
  have hSL_bdd : BddAbove SL := ⟨x₀ - ε / 2, fun x ⟨_, hlt, hfx⟩ => by
    by_contra h; push_neg at h
    have habs : |x - x₀| < ε := by rw [abs_lt]; constructor <;> linarith
    exact ne_of_lt hlt (hno_fix_near x habs hfx)⟩
  have hSR_bdd : BddBelow SR := ⟨x₀ + ε / 2, fun x ⟨hlt, _, hfx⟩ => by
    by_contra h; push_neg at h
    have habs : |x - x₀| < ε := by rw [abs_lt]; constructor <;> linarith
    exact ne_of_gt hlt (hno_fix_near x habs hfx)⟩
  set a₀ : ℝ := sSup SL
  set b₀ : ℝ := sInf SR
  have ha0_ge : fibMin hF y₀ ≤ a₀ := le_csSup hSL_bdd ⟨le_rfl, hmin_lt, hT_min⟩
  have ha0_le_p : a₀ ≤ x₀ - ε / 2 := csSup_le hSL_ne fun u hu => by
    by_contra h; push_neg at h
    have habs : |u - x₀| < ε := by rw [abs_lt]; constructor <;> linarith [hu.2.1]
    exact ne_of_lt hu.2.1 (hno_fix_near u habs hu.2.2)
  have ha0_lt : a₀ < x₀ := lt_of_le_of_lt ha0_le_p (by linarith)
  have hb0_le : b₀ ≤ fibMax hF y₀ := csInf_le hSR_bdd ⟨hlt_max, le_rfl, hT_max⟩
  have hp_le_b0 : x₀ + ε / 2 ≤ b₀ := le_csInf hSR_ne fun u hu => by
    by_contra h; push_neg at h
    have habs : |u - x₀| < ε := by rw [abs_lt]; constructor <;> linarith [hu.1]
    exact ne_of_gt hu.1 (hno_fix_near u habs hu.2.2)
  have hb0_gt : x₀ < b₀ := lt_of_lt_of_le (by linarith) hp_le_b0
  have hSL_closed : IsClosed SL := by
    have heq : SL = (Ici (fibMin hF y₀) ∩ Iic (x₀ - ε / 2)) ∩ {x : ℝ | T x = x} := by
      ext x; simp only [SL, mem_setOf_eq, mem_inter_iff, mem_Ici, mem_Iic]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        by_contra h; push_neg at h
        have habs : |x - x₀| < ε := by rw [abs_lt]; constructor <;> linarith
        exact ne_of_lt h2 (hno_fix_near x habs h3)
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [heq]
    exact (isClosed_Ici.inter isClosed_Iic).inter (isClosed_eq hT_cont continuous_id)
  have hSR_closed : IsClosed SR := by
    have heq : SR = (Ici (x₀ + ε / 2) ∩ Iic (fibMax hF y₀)) ∩ {x : ℝ | T x = x} := by
      ext x; simp only [SR, mem_setOf_eq, mem_inter_iff, mem_Ici, mem_Iic]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨?_, h2⟩, h3⟩
        by_contra h; push_neg at h
        have habs : |x - x₀| < ε := by rw [abs_lt]; constructor <;> linarith
        exact ne_of_gt h1 (hno_fix_near x habs h3)
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, h2, h3⟩
    rw [heq]
    exact (isClosed_Ici.inter isClosed_Iic).inter (isClosed_eq hT_cont continuous_id)
  have hTa0 : T a₀ = a₀ := (hSL_closed.csSup_mem hSL_ne hSL_bdd).2.2
  have hTb0 : T b₀ = b₀ := (hSR_closed.csInf_mem hSR_ne hSR_bdd).2.2
  have hL_gt : ∀ x ∈ Ioo a₀ x₀, x < T x := by
    intro x ⟨hax, hxx0⟩
    have hne : ∀ u ∈ Ioo a₀ x₀, T u ≠ u := fun u ⟨hau, hux0⟩ hfu =>
      not_lt_of_ge (le_csSup hSL_bdd ⟨le_trans ha0_ge hau.le, hux0, hfu⟩) hau
    let p : ℝ := x₀ - ε / 2
    have hp_mem : p ∈ Ioo a₀ x₀ := by
      rcases eq_or_lt_of_le ha0_le_p with heq | hlt
      · exfalso
        have habs : |a₀ - x₀| < ε := by
          rw [heq, show x₀ - ε / 2 - x₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
          linarith
        exact ne_of_lt ha0_lt (hno_fix_near a₀ habs hTa0)
      · exact ⟨hlt, by dsimp [p]; linarith⟩
    have hp_gt : p < T p := by
      rcases lt_trichotomy p (T p) with h1 | h2 | h3
      · exact h1
      · exfalso; exact hne p hp_mem h2.symm
      · exfalso
        have hle_p : ∀ m, T^[m] p ≤ p := by
          intro m; induction m with
          | zero => exact le_rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            exact le_trans (hT_strict.monotone ih) h3.le
        have ht := hε_attr p (by dsimp [p]; rw [show x₀ - ε / 2 - x₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
        have hx0_le : x₀ ≤ p := le_of_tendsto ht (Eventually.of_forall hle_p)
        dsimp [p] at hx0_le; linarith
    by_contra hle; push_neg at hle
    have hlt : T x < x := lt_of_le_of_ne hle (hne x ⟨hax, hxx0⟩)
    have hcont_sub : Continuous (fun u => T u - u) := hT_cont.sub continuous_id
    rcases le_total x p with hxp | hpx
    · have h0 : (0 : ℝ) ∈ Icc (T x - x) (T p - p) := ⟨by linarith, by linarith⟩
      rcases intermediate_value_Icc hxp hcont_sub.continuousOn h0 with ⟨u, ⟨hxu, hup⟩, hu⟩
      exact hne u ⟨lt_of_lt_of_le hax hxu, lt_of_le_of_lt hup hp_mem.2⟩ (by linarith)
    · have h0 : (0 : ℝ) ∈ Icc (T x - x) (T p - p) := ⟨by linarith, by linarith⟩
      rcases intermediate_value_Icc' hpx hcont_sub.continuousOn h0 with ⟨u, ⟨hpu, hux⟩, hu⟩
      exact hne u ⟨lt_of_lt_of_le hp_mem.1 hpu, lt_of_le_of_lt hux hxx0⟩ (by linarith)
  have hR_lt : ∀ x ∈ Ioo x₀ b₀, T x < x := by
    intro x ⟨hx0x, hxb⟩
    have hne : ∀ u ∈ Ioo x₀ b₀, T u ≠ u := fun u ⟨hx0u, hub⟩ hfu =>
      not_lt_of_ge (csInf_le hSR_bdd ⟨hx0u, le_trans hub.le hb0_le, hfu⟩) hub
    let p : ℝ := x₀ + ε / 2
    have hp_mem : p ∈ Ioo x₀ b₀ := by
      rcases eq_or_lt_of_le hp_le_b0 with heq | hlt
      · exfalso
        have habs : |b₀ - x₀| < ε := by
          rw [← heq, show x₀ + ε / 2 - x₀ = ε / 2 by ring, abs_of_pos (by linarith)]
          linarith
        exact ne_of_gt hb0_gt (hno_fix_near b₀ habs hTb0)
      · exact ⟨by dsimp [p]; linarith, hlt⟩
    have hp_lt : T p < p := by
      rcases lt_trichotomy (T p) p with h1 | h2 | h3
      · exact h1
      · exfalso; exact hne p hp_mem h2
      · exfalso
        have hge_p : ∀ m, p ≤ T^[m] p := by
          intro m; induction m with
          | zero => exact le_rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            exact le_trans h3.le (hT_strict.monotone ih)
        have ht := hε_attr p (by dsimp [p]; rw [show x₀ + ε / 2 - x₀ = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
        have hp_le : p ≤ x₀ := ge_of_tendsto ht (Eventually.of_forall hge_p)
        dsimp [p] at hp_le; linarith
    by_contra hge; push_neg at hge
    have hgt : x < T x := lt_of_le_of_ne hge (hne x ⟨hx0x, hxb⟩).symm
    have hcont_sub : Continuous (fun u => T u - u) := hT_cont.sub continuous_id
    rcases le_total x p with hxp | hpx
    · have h0 : (0 : ℝ) ∈ Icc (T p - p) (T x - x) := ⟨by linarith, by linarith⟩
      rcases intermediate_value_Icc' hxp hcont_sub.continuousOn h0 with ⟨u, ⟨hxu, hup⟩, hu⟩
      exact hne u ⟨lt_of_lt_of_le hx0x hxu, lt_of_le_of_lt hup hp_mem.2⟩ (by linarith)
    · have h0 : (0 : ℝ) ∈ Icc (T p - p) (T x - x) := ⟨by linarith, by linarith⟩
      rcases intermediate_value_Icc hpx hcont_sub.continuousOn h0 with ⟨u, ⟨hpu, hux⟩, hu⟩
      exact hne u ⟨lt_of_lt_of_le hp_mem.1 hpu, lt_of_le_of_lt hux hxb⟩ (by linarith)
  exact ⟨a₀, b₀, ha0_ge, ha0_lt, hb0_gt, hb0_le, hT_min, hT_max, hTa0, hTb0, hL_gt, hR_lt⟩

lemma basin_kinks {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ} {x₀ a₀ b₀ : ℝ}
    (hper : F^[n] x₀ = x₀ + k) (ha0_lt : a₀ < x₀) (hb0_gt : x₀ < b₀)
    (hTa0 : F^[n] a₀ - k = a₀) (hTb0 : F^[n] b₀ - k = b₀)
    (hL_gt : ∀ x ∈ Ioo a₀ x₀, x < F^[n] x - k)
    (hR_lt : ∀ x ∈ Ioo x₀ b₀, F^[n] x - k < x) :
    (∃ z₀ ∈ Ioo x₀ b₀, ∃ j₀ < n, ∃ m₀ : ℤ, F^[j₀] z₀ = m₀) ∧
    (∃ w₀ ∈ Ioo a₀ x₀, ∃ j₁ < n, ∃ m₁ : ℤ, F^[j₁] w₀ = m₁ + 1 / 2) := by
  constructor
  · by_contra hno
    push_neg at hno
    have hconc : ∀ j ≤ n, ConcaveOn ℝ (Icc x₀ b₀) (F^[j]) := by
      intro j hj
      induction j with
      | zero => exact concaveOn_id (convex_Icc x₀ b₀)
      | succ j ih =>
        have hjn : j < n := Nat.lt_of_succ_le hj
        have hih := ih hjn.le
        set mj : ℤ := ⌊F^[j] x₀⌋
        have hmaps : MapsTo (F^[j]) (Icc x₀ b₀) (Icc (mj : ℝ) ((mj : ℝ) + 1)) := by
          intro x ⟨hx1, hx2⟩
          have h1 : (mj : ℝ) ≤ F^[j] x :=
            le_trans (Int.floor_le _) ((strictMono_iterate (F_strictMono hF) j).monotone hx1)
          have h2 : F^[j] x ≤ (mj : ℝ) + 1 := by
            by_contra hlt; push_neg at hlt
            have h3 : (mj : ℝ) + 1 ∈ Icc (F^[j] x₀) (F^[j] x) :=
              ⟨(Int.lt_floor_add_one _).le, hlt.le⟩
            rcases intermediate_value_Icc hx1 (hF.1.iterate j).continuousOn h3 with ⟨z, ⟨hz1, hz2⟩, hz⟩
            have hz_gt : x₀ < z := by
              rcases eq_or_lt_of_le hz1 with heq | hgt
              · exfalso; rw [← heq] at hz; linarith [Int.lt_floor_add_one (F^[j] x₀)]
              · exact hgt
            have hz_lt : z < b₀ := by
              rcases eq_or_lt_of_le (le_trans hz2 hx2) with heq | hlt'
              · exfalso
                have hfx : F^[j] x ≤ F^[j] b₀ := (strictMono_iterate (F_strictMono hF) j).monotone hx2
                rw [heq] at hz; linarith
              · exact hlt'
            exact hno z ⟨hz_gt, hz_lt⟩ j hjn (mj + 1) (by push_cast; exact hz)
          exact ⟨h1, h2⟩
        rw [Function.iterate_succ']
        exact concaveOn_comp_mono hih (F_concave_on_Icc hF mj)
          ((F_strictMono hF).monotone.monotoneOn _) hmaps
    have hFn_conc := hconc n le_rfl
    have hmid_ineq := hFn_conc.2 ⟨le_rfl, hb0_gt.le⟩ ⟨hb0_gt.le, le_rfl⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid_ineq
    let mid : ℝ := (x₀ + b₀) / 2
    have hmid_eq : (1 / 2 : ℝ) * x₀ + (1 / 2 : ℝ) * b₀ = mid := by dsimp [mid]; ring
    rw [hmid_eq] at hmid_ineq
    have hTmid_ge : mid ≤ F^[n] mid - k := by
      dsimp [mid] at hmid_ineq ⊢; linarith
    have hTmid_lt : F^[n] mid - k < mid := hR_lt mid ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    linarith
  · by_contra hno
    push_neg at hno
    have hconv : ∀ j ≤ n, ConvexOn ℝ (Icc a₀ x₀) (F^[j]) := by
      intro j hj
      induction j with
      | zero => exact convexOn_id (convex_Icc a₀ x₀)
      | succ j ih =>
        have hjn : j < n := Nat.lt_of_succ_le hj
        have hih := ih hjn.le
        set mj : ℤ := ⌊F^[j] a₀ + 1 / 2⌋
        have hmaps : MapsTo (F^[j]) (Icc a₀ x₀) (Icc ((mj : ℝ) - 1 / 2) ((mj : ℝ) + 1 / 2)) := by
          intro x ⟨hx1, hx2⟩
          have h1 : (mj : ℝ) - 1 / 2 ≤ F^[j] x := by
            have := Int.floor_le (F^[j] a₀ + 1 / 2)
            have := (strictMono_iterate (F_strictMono hF) j).monotone hx1
            linarith
          have h2 : F^[j] x ≤ (mj : ℝ) + 1 / 2 := by
            by_contra hlt; push_neg at hlt
            have h3 : (mj : ℝ) + 1 / 2 ∈ Icc (F^[j] a₀) (F^[j] x) := by
              have := Int.lt_floor_add_one (F^[j] a₀ + 1 / 2)
              exact ⟨by linarith, hlt.le⟩
            rcases intermediate_value_Icc hx1 (hF.1.iterate j).continuousOn h3 with ⟨w, ⟨hw1, hw2⟩, hw⟩
            have hw_gt : a₀ < w := by
              rcases eq_or_lt_of_le hw1 with heq | hgt
              · exfalso; rw [← heq] at hw; linarith [Int.lt_floor_add_one (F^[j] a₀ + 1 / 2)]
              · exact hgt
            have hw_lt : w < x₀ := by
              rcases eq_or_lt_of_le (le_trans hw2 hx2) with heq | hlt'
              · exfalso
                have hfx : F^[j] x ≤ F^[j] x₀ := (strictMono_iterate (F_strictMono hF) j).monotone hx2
                rw [heq] at hw; linarith
              · exact hlt'
            exact hno w ⟨hw_gt, hw_lt⟩ j hjn mj hw
          exact ⟨h1, h2⟩
        rw [Function.iterate_succ']
        exact convexOn_comp_mono hih (F_convex_on_Icc hF mj)
          ((F_strictMono hF).monotone.monotoneOn _) hmaps
    have hFn_conv := hconv n le_rfl
    have hmid_ineq := hFn_conv.2 ⟨le_rfl, ha0_lt.le⟩ ⟨ha0_lt.le, le_rfl⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid_ineq
    let mid : ℝ := (a₀ + x₀) / 2
    have hmid_eq : (1 / 2 : ℝ) * a₀ + (1 / 2 : ℝ) * x₀ = mid := by dsimp [mid]; ring
    rw [hmid_eq] at hmid_ineq
    have hTmid_le : F^[n] mid - k ≤ mid := by
      dsimp [mid] at hmid_ineq ⊢; linarith
    have hTmid_gt : mid < F^[n] mid - k := hL_gt mid ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    linarith

lemma basin_no_kink_outside {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ}
    {x₀ a₀ b₀ z₀ w₀ : ℝ} {j₀ j₁ : ℕ} {m₀ m₁ : ℤ}
    (hP : IsAttractingPeriodic F n k x₀)
    (ha0_ge : fibMin hF ((k : ℝ) / ((2 : ℝ) ^ n - 1)) ≤ a₀)
    (ha0_lt : a₀ < x₀) (hb0_gt : x₀ < b₀)
    (hb0_le : b₀ ≤ fibMax hF ((k : ℝ) / ((2 : ℝ) ^ n - 1)))
    (hz₀ : z₀ ∈ Ioo x₀ b₀) (hj₀ : j₀ < n) (hm₀ : F^[j₀] z₀ = m₀)
    (hw₀ : w₀ ∈ Ioo a₀ x₀) (hj₁ : j₁ < n) (hm₁ : F^[j₁] w₀ = m₁ + 1 / 2) :
    ∀ u ∈ Icc (fibMin hF ((k : ℝ) / ((2 : ℝ) ^ n - 1))) (fibMax hF ((k : ℝ) / ((2 : ℝ) ^ n - 1))),
      (u ≤ a₀ ∨ b₀ ≤ u) → ∀ j < n, ∀ q : ℤ, F^[j] u ≠ (q : ℝ) / 2 := by
  set y₀ : ℝ := (k : ℝ) / ((2 : ℝ) ^ n - 1)
  intro u hu hout j hj q heq
  have hsu : semiConj hF u = y₀ := (mem_fib_iff hF y₀ u).mpr hu
  have hsz : semiConj hF z₀ = y₀ := (mem_fib_iff hF y₀ z₀).mpr
    ⟨le_trans ha0_ge (le_trans ha0_lt.le hz₀.1.le), le_trans hz₀.2.le hb0_le⟩
  have hsw : semiConj hF w₀ = y₀ := (mem_fib_iff hF y₀ w₀).mpr
    ⟨le_trans ha0_ge hw₀.1.le, le_trans hw₀.2.le (le_trans hb0_gt.le hb0_le)⟩
  rcases Int.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hq : (q : ℝ) / 2 = (m : ℝ) := by
      have : (q : ℝ) = 2 * m := by exact_mod_cast (by omega : q = 2 * m)
      linarith
    rw [hq] at heq
    have h1 : (2 : ℝ) ^ j * y₀ = semiConj hF 0 + m := by
      have := semiConj_F_iter hF j u
      rw [heq, hsu] at this
      have h2 := semiConj_add_int hF m 0
      simp only [zero_add] at h2
      linarith
    have h2 : (2 : ℝ) ^ j₀ * y₀ = semiConj hF 0 + m₀ := by
      have := semiConj_F_iter hF j₀ z₀
      rw [hm₀, hsz] at this
      have h3 := semiConj_add_int hF m₀ 0
      simp only [zero_add] at h3
      linarith
    have hj_eq : j = j₀ := y0_pow_mod_inj hF hP hj hj₀ (r := m - m₀) (by push_cast; linarith)
    subst hj_eq
    have hmem1 : semiConj hF (m : ℝ) = (2 : ℝ) ^ j * y₀ := by
      rw [← heq, semiConj_F_iter hF j u, hsu]
    have hmem2 : semiConj hF (m₀ : ℝ) = (2 : ℝ) ^ j * y₀ := by
      rw [← hm₀, semiConj_F_iter hF j z₀, hsz]
    have h1' := (mem_fib_iff hF ((2 : ℝ) ^ j * y₀) m).mp hmem1
    have h2' := (mem_fib_iff hF ((2 : ℝ) ^ j * y₀) m₀).mp hmem2
    have hdiam := fib_diam_lt_one hF ((2 : ℝ) ^ j * y₀)
    have hm_eq : m = m₀ := by
      have hlt1 : ((m - m₀ : ℤ) : ℝ) < 1 := by push_cast; linarith
      have hgt1 : (-1 : ℝ) < ((m - m₀ : ℤ) : ℝ) := by push_cast; linarith
      have hlt1' : m - m₀ < 1 := by exact_mod_cast hlt1
      have hgt1' : -1 < m - m₀ := by exact_mod_cast hgt1
      omega
    have huz : u = z₀ := (strictMono_iterate (F_strictMono hF) j).injective (by rw [heq, hm₀, hm_eq])
    rcases hout with hle | hge <;> linarith [hz₀.1, hz₀.2]
  · have hq : (q : ℝ) / 2 = (m : ℝ) + 1 / 2 := by
      have : (q : ℝ) = 2 * m + 1 := by exact_mod_cast (by omega : q = 2 * m + 1)
      linarith
    rw [hq] at heq
    have h1 : (2 : ℝ) ^ j * y₀ = semiConj hF (1 / 2) + m := by
      have := semiConj_F_iter hF j u
      rw [heq, hsu] at this
      have h2 := semiConj_add_int hF m (1 / 2)
      rw [add_comm (1 / 2 : ℝ) (m : ℝ)] at h2
      linarith
    have h2 : (2 : ℝ) ^ j₁ * y₀ = semiConj hF (1 / 2) + m₁ := by
      have := semiConj_F_iter hF j₁ w₀
      rw [hm₁, hsw] at this
      have h3 := semiConj_add_int hF m₁ (1 / 2)
      rw [add_comm (1 / 2 : ℝ) (m₁ : ℝ)] at h3
      linarith
    have hj_eq : j = j₁ := y0_pow_mod_inj hF hP hj hj₁ (r := m - m₁) (by push_cast; linarith)
    subst hj_eq
    have hmem1 : semiConj hF ((m : ℝ) + 1 / 2) = (2 : ℝ) ^ j * y₀ := by
      rw [← heq, semiConj_F_iter hF j u, hsu]
    have hmem2 : semiConj hF ((m₁ : ℝ) + 1 / 2) = (2 : ℝ) ^ j * y₀ := by
      rw [← hm₁, semiConj_F_iter hF j w₀, hsw]
    have h1' := (mem_fib_iff hF ((2 : ℝ) ^ j * y₀) (m + 1 / 2)).mp hmem1
    have h2' := (mem_fib_iff hF ((2 : ℝ) ^ j * y₀) (m₁ + 1 / 2)).mp hmem2
    have hdiam := fib_diam_lt_one hF ((2 : ℝ) ^ j * y₀)
    have hm_eq : m = m₁ := by
      have hlt1 : ((m - m₁ : ℤ) : ℝ) < 1 := by push_cast; linarith
      have hgt1 : (-1 : ℝ) < ((m - m₁ : ℤ) : ℝ) := by push_cast; linarith
      have hlt1' : m - m₁ < 1 := by exact_mod_cast hlt1
      have hgt1' : -1 < m - m₁ := by exact_mod_cast hgt1
      omega
    have huw : u = w₀ := (strictMono_iterate (F_strictMono hF) j).injective (by rw [heq, hm₁, hm_eq])
    rcases hout with hle | hge <;> linarith [hw₀.1, hw₀.2]

lemma F_iter_affine_of_avoiding {F : ℝ → ℝ} (hF : IsPLCircleMapLift F)
    {u v : ℝ} (huv : u < v) (n : ℕ)
    (havoid : ∀ j < n, ∀ x ∈ Ioo u v, ∀ q : ℤ, F^[j] x ≠ (q : ℝ) / 2) :
    ∃ s > 0, ∀ x ∈ Icc u v, F^[n] x = F^[n] u + s * (x - u) := by
  have hrec : ∀ j ≤ n, ∃ s > 0, ∀ x ∈ Icc u v, F^[j] x = F^[j] u + s * (x - u) := by
    intro j hj
    induction j with
    | zero => exact ⟨1, by norm_num, fun x _ => by simp⟩
    | succ j ih =>
      have hjn : j < n := Nat.lt_of_succ_le hj
      rcases ih hjn.le with ⟨s, hs, hs_eq⟩
      have havoid_img : ∀ q : ℤ, ¬ (F^[j] u < (q : ℝ) / 2 ∧ (q : ℝ) / 2 < F^[j] v) := by
        rintro q ⟨h1, h2⟩
        rcases intermediate_value_Icc huv.le (hF.1.iterate j).continuousOn ⟨h1.le, h2.le⟩ with
          ⟨x, ⟨hx1, hx2⟩, hx⟩
        have hx_gt : u < x := by
          rcases eq_or_lt_of_le hx1 with heq | hgt
          · exfalso; rw [← heq] at hx; linarith
          · exact hgt
        have hx_lt : x < v := by
          rcases eq_or_lt_of_le hx2 with heq | hlt'
          · exfalso; rw [heq] at hx; linarith
          · exact hlt'
        exact havoid j hjn x ⟨hx_gt, hx_lt⟩ q hx
      have hlt_img : F^[j] u < F^[j] v := strictMono_iterate (F_strictMono hF) j huv
      rcases F_affine_on_Icc_avoiding_half hF hlt_img havoid_img with ⟨σ, hσ, hσ_eq⟩
      refine ⟨σ * s, mul_pos hσ hs, fun x hx => ?_⟩
      have hfx_mem : F^[j] x ∈ Icc (F^[j] u) (F^[j] v) :=
        ⟨(strictMono_iterate (F_strictMono hF) j).monotone hx.1,
         (strictMono_iterate (F_strictMono hF) j).monotone hx.2⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hσ_eq (F^[j] x) hfx_mem,
          hs_eq x hx]
      ring
  exact hrec n le_rfl

lemma avoiding_half_nbhd {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : ∀ j < n, ∀ q : ℤ, F^[j] c ≠ (q : ℝ) / 2) :
    ∃ δ > 0, ∀ j < n, ∀ x : ℝ, |x - c| ≤ δ → ∀ q : ℤ, F^[j] x ≠ (q : ℝ) / 2 := by
  have hnear : ∀ j : Fin n, ∃ δ > 0, ∀ x : ℝ, |x - c| ≤ δ → ∀ q : ℤ, F^[j.val] x ≠ (q : ℝ) / 2 := by
    intro j
    have hfc := hc j.val j.isLt
    set k0 : ℤ := ⌊2 * F^[j.val] c⌋
    have hk1 : (k0 : ℝ) / 2 < F^[j.val] c :=
      lt_of_le_of_ne (by linarith [Int.floor_le (2 * F^[j.val] c)]) (hfc k0).symm
    have hk2 : F^[j.val] c < ((k0 + 1 : ℤ) : ℝ) / 2 := by
      have := Int.lt_floor_add_one (2 * F^[j.val] c); push_cast; linarith
    set r0 : ℝ := min (F^[j.val] c - (k0 : ℝ) / 2) (((k0 + 1 : ℤ) : ℝ) / 2 - F^[j.val] c)
    have hr0 : 0 < r0 := lt_min (by linarith) (by linarith)
    rcases Metric.continuous_iff.mp (hF.1.iterate j.val) c r0 hr0 with ⟨δ, hδ, hδp⟩
    refine ⟨δ / 2, by linarith, fun x hx q heq => ?_⟩
    have hdist : |F^[j.val] x - F^[j.val] c| < r0 := by
      have := hδp x (by rw [Real.dist_eq]; linarith)
      rwa [Real.dist_eq] at this
    have hlo : (k0 : ℝ) / 2 < F^[j.val] x := by
      have := (abs_lt.mp hdist).1
      have := min_le_left (F^[j.val] c - (k0 : ℝ) / 2) (((k0 + 1 : ℤ) : ℝ) / 2 - F^[j.val] c)
      linarith
    have hhi : F^[j.val] x < ((k0 + 1 : ℤ) : ℝ) / 2 := by
      have := (abs_lt.mp hdist).2
      have := min_le_right (F^[j.val] c - (k0 : ℝ) / 2) (((k0 + 1 : ℤ) : ℝ) / 2 - F^[j.val] c)
      linarith
    rw [heq] at hlo hhi
    have hq1' : k0 < q := by exact_mod_cast (show (k0 : ℝ) < (q : ℝ) by linarith)
    have hq2' : q < k0 + 1 := by exact_mod_cast (show (q : ℝ) < ((k0 + 1 : ℤ) : ℝ) by linarith)
    omega
  choose δf hδf_pos hδf_prop using hnear
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hfin_ne δf, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff hfin_ne).mpr fun j _ => hδf_pos j
  · intro j hj x hx q
    have hle : Finset.univ.inf' hfin_ne δf ≤ δf ⟨j, hj⟩ := Finset.inf'_le _ (Finset.mem_univ _)
    exact hδf_prop ⟨j, hj⟩ x (le_trans hx hle) q

lemma basin_eq_fib_and_kinks {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ} {x₀ : ℝ}
    (hP : IsAttractingPeriodic F n k x₀) :
    let y₀ := (k : ℝ) / ((2 : ℝ) ^ n - 1)
    let T := fun y => F^[n] y - k
    fibMin hF y₀ < x₀ ∧ x₀ < fibMax hF y₀ ∧
    T (fibMin hF y₀) = fibMin hF y₀ ∧ T (fibMax hF y₀) = fibMax hF y₀ ∧
    (∀ x ∈ Ioo (fibMin hF y₀) x₀, x < T x) ∧
    (∀ x ∈ Ioo x₀ (fibMax hF y₀), T x < x) ∧
    (∃ z₀ ∈ Ioo (fibMin hF y₀) (fibMax hF y₀), ∃ j₀ < n, ∃ m₀ : ℤ, F^[j₀] z₀ = m₀) ∧
    (∃ w₀ ∈ Ioo (fibMin hF y₀) (fibMax hF y₀), ∃ j₁ < n, ∃ m₁ : ℤ, F^[j₁] w₀ = m₁ + 1 / 2) := by
  intro y₀ T
  rcases basin_endpoints hF hP with
    ⟨a₀, b₀, ha0_ge, ha0_lt, hb0_gt, hb0_le, hT_min, hT_max, hTa0, hTb0, hL_gt, hR_lt⟩
  rcases basin_kinks hF hP.2.1 ha0_lt hb0_gt hTa0 hTb0 hL_gt hR_lt with
    ⟨⟨z₀, hz₀, j₀, hj₀, m₀, hm₀⟩, ⟨w₀, hw₀, j₁, hj₁, m₁, hm₁⟩⟩
  have hno_out := basin_no_kink_outside hF hP ha0_ge ha0_lt hb0_gt hb0_le hz₀ hj₀ hm₀ hw₀ hj₁ hm₁
  have hmin_lt : fibMin hF y₀ < x₀ := lt_of_le_of_lt ha0_ge ha0_lt
  have hlt_max : x₀ < fibMax hF y₀ := lt_of_lt_of_le hb0_gt hb0_le
  have ha0_eq : a₀ = fibMin hF y₀ := by
    by_contra hne
    have hlt : fibMin hF y₀ < a₀ := lt_of_le_of_ne ha0_ge (Ne.symm hne)
    have ha0_avoid : ∀ j < n, ∀ q : ℤ, F^[j] a₀ ≠ (q : ℝ) / 2 :=
      hno_out a₀ ⟨ha0_ge, le_trans ha0_lt.le hlt_max.le⟩ (Or.inl le_rfl)
    rcases avoiding_half_nbhd hF hP.1 ha0_avoid with ⟨δ, hδ, hδp⟩
    set δ' : ℝ := min ((x₀ - a₀) / 2) δ
    have hδ'_pos : 0 < δ' := lt_min (by linarith) hδ
    have hδ'_le : δ' ≤ δ := min_le_right _ _
    have hδ'_lt : a₀ + δ' < x₀ := by have := min_le_left ((x₀ - a₀) / 2) δ; linarith
    have havoid : ∀ j < n, ∀ x ∈ Ioo (fibMin hF y₀) (a₀ + δ'), ∀ q : ℤ, F^[j] x ≠ (q : ℝ) / 2 := by
      intro j hj x ⟨hx1, hx2⟩ q
      by_cases hxa : x ≤ a₀
      · exact hno_out x ⟨hx1.le, le_trans hxa (le_trans ha0_lt.le hlt_max.le)⟩ (Or.inl hxa) j hj q
      · push_neg at hxa
        exact hδp j hj x (by rw [abs_of_pos (by linarith)]; linarith) q
    rcases F_iter_affine_of_avoiding hF (by linarith : fibMin hF y₀ < a₀ + δ') n havoid with
      ⟨s, hs, hs_eq⟩
    have h1 := hs_eq a₀ ⟨ha0_ge, by linarith⟩
    have h2 := hs_eq (a₀ + δ') ⟨by linarith, le_rfl⟩
    have hT1 : F^[n] a₀ = a₀ + k := by dsimp [T] at hTa0; linarith
    have hT2 : F^[n] (fibMin hF y₀) = fibMin hF y₀ + k := by dsimp [T] at hT_min; linarith
    have hs1 : s = 1 := by
      have : (s - 1) * (a₀ - fibMin hF y₀) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    have hT3 : T (a₀ + δ') = a₀ + δ' := by dsimp [T]; rw [h2, hs1]; linarith
    have hgt3 : a₀ + δ' < T (a₀ + δ') := hL_gt (a₀ + δ') ⟨by linarith, hδ'_lt⟩
    linarith
  have hb0_eq : b₀ = fibMax hF y₀ := by
    by_contra hne
    have hlt : b₀ < fibMax hF y₀ := lt_of_le_of_ne hb0_le hne
    have hb0_avoid : ∀ j < n, ∀ q : ℤ, F^[j] b₀ ≠ (q : ℝ) / 2 :=
      hno_out b₀ ⟨le_trans hmin_lt.le hb0_gt.le, hb0_le⟩ (Or.inr le_rfl)
    rcases avoiding_half_nbhd hF hP.1 hb0_avoid with ⟨δ, hδ, hδp⟩
    set δ' : ℝ := min ((b₀ - x₀) / 2) δ
    have hδ'_pos : 0 < δ' := lt_min (by linarith) hδ
    have hδ'_le : δ' ≤ δ := min_le_right _ _
    have hδ'_gt : x₀ < b₀ - δ' := by have := min_le_left ((b₀ - x₀) / 2) δ; linarith
    have havoid : ∀ j < n, ∀ x ∈ Ioo (b₀ - δ') (fibMax hF y₀), ∀ q : ℤ, F^[j] x ≠ (q : ℝ) / 2 := by
      intro j hj x ⟨hx1, hx2⟩ q
      by_cases hbx : b₀ ≤ x
      · exact hno_out x ⟨le_trans (le_trans hmin_lt.le hb0_gt.le) hbx, hx2.le⟩ (Or.inr hbx) j hj q
      · push_neg at hbx
        exact hδp j hj x (by rw [abs_of_neg (by linarith)]; linarith) q
    rcases F_iter_affine_of_avoiding hF (by linarith : b₀ - δ' < fibMax hF y₀) n havoid with
      ⟨s, hs, hs_eq⟩
    have h1 := hs_eq b₀ ⟨by linarith, hb0_le⟩
    have h2 := hs_eq (fibMax hF y₀) ⟨by linarith, le_rfl⟩
    have hTb : F^[n] b₀ = b₀ + k := by dsimp [T] at hTb0; linarith
    have hTmax : F^[n] (fibMax hF y₀) = fibMax hF y₀ + k := by dsimp [T] at hT_max; linarith
    have hs1 : s = 1 := by
      have : (s - 1) * (fibMax hF y₀ - b₀) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    have hT3 : T (b₀ - δ') = b₀ - δ' := by dsimp [T]; rw [hs1] at h1; linarith
    have hlt3 : T (b₀ - δ') < b₀ - δ' := hR_lt (b₀ - δ') ⟨hδ'_gt, by linarith⟩
    linarith
  rw [ha0_eq] at hL_gt hw₀
  rw [hb0_eq] at hR_lt hz₀
  exact ⟨hmin_lt, hlt_max, hT_min, hT_max, hL_gt, hR_lt,
    ⟨z₀, ⟨lt_trans hmin_lt hz₀.1, hz₀.2⟩, j₀, hj₀, m₀, hm₀⟩,
    ⟨w₀, ⟨hw₀.1, lt_trans hw₀.2 hlt_max⟩, j₁, hj₁, m₁, hm₁⟩⟩

/-! Section 4: Every fiber outside the grand orbit E is a singleton -/

def grandOrbit (y₀ : ℝ) : Set ℝ :=
  {y : ℝ | ∃ m : ℕ, ∃ r : ℤ, (2 : ℝ) ^ m * y = y₀ + r}

lemma not_mem_grandOrbit_two_pow {y₀ y : ℝ} (hy : y ∉ grandOrbit y₀) (m : ℕ) :
    (2 : ℝ) ^ m * y ∉ grandOrbit y₀ := by
  rintro ⟨m', r, h⟩
  apply hy
  refine ⟨m' + m, r, ?_⟩
  rw [pow_add, mul_assoc]
  exact h

lemma kink_mem_grandOrbit_nbhd {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ} {x₀ : ℝ}
    (hP : IsAttractingPeriodic F n k x₀) :
    ∃ δ > 0, ∀ x : ℝ, semiConj hF x ∉ grandOrbit ((k : ℝ) / ((2 : ℝ) ^ n - 1)) →
      ∀ q : ℤ, δ ≤ |x - (q : ℝ) / 2| := by
  set y₀ : ℝ := (k : ℝ) / ((2 : ℝ) ^ n - 1)
  have h2n : (2 : ℝ) ^ n * y₀ = y₀ + k := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hP.1
      linarith
    dsimp [y₀]; field_simp [hpos.ne']; ring
  have hmem_pow : ∀ j < n, ∀ r : ℤ, (2 : ℝ) ^ j * y₀ + r ∈ grandOrbit y₀ := by
    intro j hj r
    refine ⟨n - j, k + (2 : ℤ) ^ (n - j) * r, ?_⟩
    have hpow : (2 : ℝ) ^ (n - j) * (2 : ℝ) ^ j = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hj.le]
    push_cast
    calc (2 : ℝ) ^ (n - j) * ((2 : ℝ) ^ j * y₀ + r)
        = ((2 : ℝ) ^ (n - j) * (2 : ℝ) ^ j) * y₀ + (2 : ℝ) ^ (n - j) * r := by ring
      _ = (2 : ℝ) ^ n * y₀ + (2 : ℝ) ^ (n - j) * r := by rw [hpow]
      _ = y₀ + (k + (2 : ℝ) ^ (n - j) * r) := by linarith
  have hbas := basin_eq_fib_and_kinks hF hP
  rcases hbas.2.2.2.2.2.2.1 with ⟨z₀, ⟨hz1, hz2⟩, j₀, hj₀, m₀, hm₀⟩
  rcases hbas.2.2.2.2.2.2.2 with ⟨w₀, ⟨hw1, hw2⟩, j₁, hj₁, m₁, hm₁⟩
  have hm0_in : (m₀ : ℝ) ∈ Ioo (fibMin hF ((2 : ℝ) ^ j₀ * y₀)) (fibMax hF ((2 : ℝ) ^ j₀ * y₀)) := by
    rw [← hm₀, ← F_iter_fibMin hF j₀ y₀, ← F_iter_fibMax hF j₀ y₀]
    exact ⟨strictMono_iterate (F_strictMono hF) j₀ hz1,
           strictMono_iterate (F_strictMono hF) j₀ hz2⟩
  have hm1_in : (m₁ : ℝ) + 1 / 2 ∈ Ioo (fibMin hF ((2 : ℝ) ^ j₁ * y₀)) (fibMax hF ((2 : ℝ) ^ j₁ * y₀)) := by
    rw [← hm₁, ← F_iter_fibMin hF j₁ y₀, ← F_iter_fibMax hF j₁ y₀]
    exact ⟨strictMono_iterate (F_strictMono hF) j₁ hw1,
           strictMono_iterate (F_strictMono hF) j₁ hw2⟩
  set δ₀ : ℝ := min ((m₀ : ℝ) - fibMin hF ((2 : ℝ) ^ j₀ * y₀)) (fibMax hF ((2 : ℝ) ^ j₀ * y₀) - m₀)
  set δ₁ : ℝ := min ((m₁ : ℝ) + 1 / 2 - fibMin hF ((2 : ℝ) ^ j₁ * y₀))
      (fibMax hF ((2 : ℝ) ^ j₁ * y₀) - ((m₁ : ℝ) + 1 / 2))
  set δ : ℝ := min δ₀ δ₁
  have hδ0 : 0 < δ₀ := lt_min (by linarith [hm0_in.1]) (by linarith [hm0_in.2])
  have hδ1 : 0 < δ₁ := lt_min (by linarith [hm1_in.1]) (by linarith [hm1_in.2])
  refine ⟨δ, lt_min hδ0 hδ1, fun x hx q => ?_⟩
  by_contra hlt
  push_neg at hlt
  rcases Int.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hq : (q : ℝ) / 2 = (m : ℝ) := by
      have : (q : ℝ) = 2 * m := by exact_mod_cast (by omega : q = 2 * m)
      linarith
    rw [hq] at hlt
    have hshift : x + ((m₀ - m : ℤ) : ℝ) ∈
        Icc (fibMin hF ((2 : ℝ) ^ j₀ * y₀)) (fibMax hF ((2 : ℝ) ^ j₀ * y₀)) := by
      have h1 := (abs_lt.mp hlt).1
      have h2 := (abs_lt.mp hlt).2
      have h3 : δ ≤ δ₀ := min_le_left _ _
      have h4 : δ₀ ≤ (m₀ : ℝ) - fibMin hF ((2 : ℝ) ^ j₀ * y₀) := min_le_left _ _
      have h5 : δ₀ ≤ fibMax hF ((2 : ℝ) ^ j₀ * y₀) - m₀ := min_le_right _ _
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hsc := (mem_fib_iff hF ((2 : ℝ) ^ j₀ * y₀) (x + ((m₀ - m : ℤ) : ℝ))).mpr hshift
    rw [semiConj_add_int hF (m₀ - m) x] at hsc
    have hsc' : semiConj hF x = (2 : ℝ) ^ j₀ * y₀ + ((m - m₀ : ℤ) : ℝ) := by
      push_cast at hsc ⊢; linarith
    rw [hsc'] at hx
    exact hx (hmem_pow j₀ hj₀ (m - m₀))
  · have hq : (q : ℝ) / 2 = (m : ℝ) + 1 / 2 := by
      have : (q : ℝ) = 2 * m + 1 := by exact_mod_cast (by omega : q = 2 * m + 1)
      linarith
    rw [hq] at hlt
    have hshift : x + ((m₁ - m : ℤ) : ℝ) ∈
        Icc (fibMin hF ((2 : ℝ) ^ j₁ * y₀)) (fibMax hF ((2 : ℝ) ^ j₁ * y₀)) := by
      have h1 := (abs_lt.mp hlt).1
      have h2 := (abs_lt.mp hlt).2
      have h3 : δ ≤ δ₁ := min_le_right _ _
      have h4 : δ₁ ≤ (m₁ : ℝ) + 1 / 2 - fibMin hF ((2 : ℝ) ^ j₁ * y₀) := min_le_left _ _
      have h5 : δ₁ ≤ fibMax hF ((2 : ℝ) ^ j₁ * y₀) - ((m₁ : ℝ) + 1 / 2) := min_le_right _ _
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hsc := (mem_fib_iff hF ((2 : ℝ) ^ j₁ * y₀) (x + ((m₁ - m : ℤ) : ℝ))).mpr hshift
    rw [semiConj_add_int hF (m₁ - m) x] at hsc
    have hsc' : semiConj hF x = (2 : ℝ) ^ j₁ * y₀ + ((m - m₁ : ℤ) : ℝ) := by
      push_cast at hsc ⊢; linarith
    rw [hsc'] at hx
    exact hx (hmem_pow j₁ hj₁ (m - m₁))

lemma fib_singleton_outside {F : ℝ → ℝ} (hF : IsPLCircleMapLift F) {n : ℕ} {k : ℤ} {x₀ : ℝ}
    (hP : IsAttractingPeriodic F n k x₀) {y : ℝ}
    (hy : y ∉ grandOrbit ((k : ℝ) / ((2 : ℝ) ^ n - 1))) :
    fibMin hF y = fibMax hF y := by
  by_contra hne
  have hlt : fibMin hF y < fibMax hF y := lt_of_le_of_ne (fibMin_le_fibMax hF y) hne
  rcases kink_mem_grandOrbit_nbhd hF hP with ⟨δ, hδ, hδ_prop⟩
  set L : ℝ := fibMax hF y - fibMin hF y
  have hL_pos : 0 < L := sub_pos.mpr hlt
  have hL_lt1 : L < 1 := fib_diam_lt_one hF y
  set S : ℝ := 1 / L
  have hS_pos : 0 < S := one_div_pos.mpr hL_pos
  have hS_gt1 : 1 < S := by
    rw [one_lt_div hL_pos]; exact hL_lt1
  set r : ℝ := δ / (2 * S)
  have hr_pos : 0 < r := by positivity
  have hSr : S * r = δ / 2 := by
    dsimp [r]; field_simp [hS_pos.ne']
  have haff : ∀ m : ℕ, ∃ s : ℝ, 0 < s ∧ s ≤ S ∧
      ∀ x ∈ Icc (fibMin hF y - r) (fibMax hF y + r),
        F^[m] x = fibMin hF ((2 : ℝ) ^ m * y) + s * (x - fibMin hF y) := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, by norm_num, hS_gt1.le, fun x _ => by simp⟩
    | succ m ih =>
      rcases ih with ⟨s, hs_pos, hs_le, hs_eq⟩
      have hu_lt_v : fibMin hF ((2 : ℝ) ^ m * y) - s * r <
          fibMax hF ((2 : ℝ) ^ m * y) + s * r := by
        have := fibMin_le_fibMax hF ((2 : ℝ) ^ m * y)
        have : 0 < s * r := mul_pos hs_pos hr_pos
        linarith
      have havoid : ∀ q : ℤ, ¬ (fibMin hF ((2 : ℝ) ^ m * y) - s * r < (q : ℝ) / 2 ∧
          (q : ℝ) / 2 < fibMax hF ((2 : ℝ) ^ m * y) + s * r) := by
        rintro q ⟨hq1, hq2⟩
        have hsr_le : s * r ≤ δ / 2 := by nlinarith
        have hnotE : (2 : ℝ) ^ m * y ∉ grandOrbit ((k : ℝ) / ((2 : ℝ) ^ n - 1)) :=
          not_mem_grandOrbit_two_pow hy m
        by_cases h1 : (q : ℝ) / 2 < fibMin hF ((2 : ℝ) ^ m * y)
        · have hd := hδ_prop (fibMin hF ((2 : ℝ) ^ m * y)) (by rwa [semiConj_fibMin hF]) q
          rw [abs_of_pos (by linarith)] at hd; linarith
        · push_neg at h1
          by_cases h2 : fibMax hF ((2 : ℝ) ^ m * y) < (q : ℝ) / 2
          · have hd := hδ_prop (fibMax hF ((2 : ℝ) ^ m * y)) (by rwa [semiConj_fibMax hF]) q
            rw [abs_of_neg (by linarith)] at hd; linarith
          · push_neg at h2
            have hmem : semiConj hF ((q : ℝ) / 2) = (2 : ℝ) ^ m * y :=
              (mem_fib_iff hF _ _).mpr ⟨h1, h2⟩
            have hd := hδ_prop ((q : ℝ) / 2) (by rwa [hmem]) q
            simp at hd; linarith
      rcases F_affine_on_Icc_avoiding_half hF hu_lt_v havoid with ⟨σ, hσ_pos, hσ_eq⟩
      have hFm_max : F^[m] (fibMax hF y) = fibMax hF ((2 : ℝ) ^ m * y) := F_iter_fibMax hF m y
      have hFm_max_eq : fibMax hF ((2 : ℝ) ^ m * y) = fibMin hF ((2 : ℝ) ^ m * y) + s * L := by
        have := hs_eq (fibMax hF y) ⟨by linarith, by linarith⟩
        rw [hFm_max] at this; exact this
      have hnext_eq : ∀ x ∈ Icc (fibMin hF y - r) (fibMax hF y + r),
          F^[m + 1] x = fibMin hF ((2 : ℝ) ^ (m + 1) * y) + (σ * s) * (x - fibMin hF y) := by
        intro x hx
        have hfx_mem : F^[m] x ∈ Icc (fibMin hF ((2 : ℝ) ^ m * y) - s * r)
            (fibMax hF ((2 : ℝ) ^ m * y) + s * r) := by
          rw [hs_eq x hx, hFm_max_eq]
          exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
        have hmin_mem : fibMin hF ((2 : ℝ) ^ m * y) ∈
            Icc (fibMin hF ((2 : ℝ) ^ m * y) - s * r) (fibMax hF ((2 : ℝ) ^ m * y) + s * r) :=
          ⟨by nlinarith, by linarith [fibMin_le_fibMax hF ((2 : ℝ) ^ m * y), mul_pos hs_pos hr_pos]⟩
        rw [Function.iterate_succ_apply', hσ_eq (F^[m] x) hfx_mem]
        have h0 := hσ_eq (fibMin hF ((2 : ℝ) ^ m * y)) hmin_mem
        have hFmin : F (fibMin hF ((2 : ℝ) ^ m * y)) = fibMin hF ((2 : ℝ) ^ (m + 1) * y) := by
          rw [F_fibMin hF, pow_succ]; congr 1; ring
        rw [hs_eq x hx]
        linarith
      have hσs_le : σ * s ≤ S := by
        have h1 := hnext_eq (fibMax hF y) ⟨by linarith, by linarith⟩
        rw [F_iter_fibMax hF (m + 1) y] at h1
        have hdiam := fib_diam_lt_one hF ((2 : ℝ) ^ (m + 1) * y)
        have h2 : (σ * s) * L < 1 := by linarith
        rw [le_div_iff₀ hL_pos]; exact h2.le
      exact ⟨σ * s, mul_pos hσ_pos hs_pos, hσs_le, hnext_eq⟩
  have hbound : ∀ m : ℕ, F^[m] (fibMax hF y + r) - F^[m] (fibMin hF y) ≤ S * (L + r) := by
    intro m
    rcases haff m with ⟨s, hs_pos, hs_le, hs_eq⟩
    have h1 := hs_eq (fibMax hF y + r) ⟨by linarith, le_rfl⟩
    rw [F_iter_fibMin hF m y]
    have : fibMax hF y + r - fibMin hF y = L + r := by dsimp [L]; ring
    rw [this] at h1
    nlinarith
  have hdiff_tendsto : Tendsto (fun m => (F^[m] (fibMax hF y + r) - F^[m] (fibMin hF y)) / (2 : ℝ) ^ m)
      atTop (nhds (semiConj hF (fibMax hF y + r) - semiConj hF (fibMin hF y))) := by
    have h1 := (semiConj_tendsto hF (fibMax hF y + r)).sub (semiConj_tendsto hF (fibMin hF y))
    exact h1.congr fun m => by ring
  have hzero : Tendsto (fun m => (S * (L + r)) / (2 : ℝ) ^ m) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [one_div, inv_pow, div_eq_mul_inv] using h1.const_mul (S * (L + r))
  have hle0 : semiConj hF (fibMax hF y + r) - semiConj hF (fibMin hF y) ≤ 0 :=
    le_of_tendsto_of_tendsto hdiff_tendsto hzero
      (Eventually.of_forall fun m => div_le_div_of_nonneg_right (hbound m) (by positivity))
  have hge0 : 0 ≤ semiConj hF (fibMax hF y + r) - semiConj hF (fibMin hF y) :=
    sub_nonneg.mpr (semiConj_monotone hF (by linarith))
  have hsc_eq : semiConj hF (fibMax hF y + r) = y := by
    rw [semiConj_fibMin hF y] at hle0 hge0; linarith
  have hle_max := ((mem_fib_iff hF y (fibMax hF y + r)).mp hsc_eq).2
  linarith

/-! Section 5: Interval conjugacy and global topological conjugacy -/

def ziter (e : ℝ ≃ ℝ) : ℤ → ℝ → ℝ
  | Int.ofNat n => e^[n]
  | Int.negSucc n => e.symm^[n + 1]

lemma ziter_zero (e : ℝ ≃ ℝ) (x : ℝ) : ziter e 0 x = x := rfl

lemma ziter_one (e : ℝ ≃ ℝ) (x : ℝ) : ziter e 1 x = e x := rfl

lemma ziter_add_one (e : ℝ ≃ ℝ) (m : ℤ) (x : ℝ) :
    ziter e (m + 1) x = e (ziter e m x) := by
  cases m with
  | ofNat n =>
    change e^[n + 1] x = e (e^[n] x)
    exact Function.iterate_succ_apply' e n x
  | negSucc n =>
    cases n with
    | zero =>
      change x = e (e.symm x)
      exact (e.apply_symm_apply x).symm
    | succ k =>
      change e.symm^[k + 1] x = e (e.symm^[k + 2] x)
      rw [Function.iterate_succ_apply' e.symm (k + 1) x, e.apply_symm_apply]

lemma ziter_sub_one (e : ℝ ≃ ℝ) (m : ℤ) (x : ℝ) :
    ziter e (m - 1) x = e.symm (ziter e m x) := by
  have h := ziter_add_one e (m - 1) x
  rw [sub_add_cancel] at h
  rw [h, e.symm_apply_apply]

lemma ziter_add (e : ℝ ≃ ℝ) (m k : ℤ) (x : ℝ) :
    ziter e (m + k) x = ziter e m (ziter e k x) := by
  induction m with
  | zero => simp [ziter_zero]
  | succ m ih =>
    have h1 : ((m : ℤ) + 1) + k = ((m : ℤ) + k) + 1 := by ring
    rw [h1, ziter_add_one, ih, ziter_add_one]
  | pred m ih =>
    have h1 : (-(m : ℤ) - 1) + k = (-(m : ℤ) + k) - 1 := by ring
    rw [h1, ziter_sub_one, ih, ziter_sub_one]

lemma ziter_strictMono {e : ℝ ≃ ℝ} (he : StrictMono e) (m : ℤ) :
    StrictMono (ziter e m) := by
  have hsymm : StrictMono e.symm := fun a b hab => by
    by_contra h; push_neg at h
    have := he.monotone h
    rw [e.apply_symm_apply, e.apply_symm_apply] at this
    linarith
  cases m with
  | ofNat n => exact strictMono_iterate he n
  | negSucc n => exact strictMono_iterate hsymm (n + 1)

lemma ziter_mem_Ioo {e : ℝ ≃ ℝ} (he : StrictMono e) {u v : ℝ}
    (hu : e u = u) (hv : e v = v) {x : ℝ} (hx : x ∈ Ioo u v) (m : ℤ) :
    ziter e m x ∈ Ioo u v := by
  have hus : e.symm u = u := e.symm_apply_eq.mpr hu.symm
  have hvs : e.symm v = v := e.symm_apply_eq.mpr hv.symm
  have hfix : ∀ z, e z = z → e.symm z = z → ziter e m z = z := by
    intro z hz hzs
    cases m with
    | ofNat n =>
      change e^[n] z = z
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hz]
    | negSucc n =>
      change e.symm^[n + 1] z = z
      induction n with
      | zero => simpa using hzs
      | succ n ih => rw [Function.iterate_succ_apply', ih, hzs]
  rw [← hfix u hu hus, ← hfix v hv hvs]
  exact ⟨ziter_strictMono he m hx.1, ziter_strictMono he m hx.2⟩

lemma interval_conj_shrinking {e₁ e₂ : ℝ ≃ₜ ℝ}
    (he₁ : StrictMono e₁) (he₂ : StrictMono e₂)
    {u₁ v₁ u₂ v₂ : ℝ} (huv₁ : u₁ < v₁) (huv₂ : u₂ < v₂)
    (hu₁ : e₁ u₁ = u₁) (hv₁ : e₁ v₁ = v₁) (hshr₁ : ∀ x ∈ Ioo u₁ v₁, e₁ x < x)
    (hu₂ : e₂ u₂ = u₂) (hv₂ : e₂ v₂ = v₂) (hshr₂ : ∀ x ∈ Ioo u₂ v₂, e₂ x < x) :
    ∃ φ : ℝ → ℝ,
      StrictMonoOn φ (Ioo u₁ v₁) ∧
      MapsTo φ (Ioo u₁ v₁) (Ioo u₂ v₂) ∧
      (∀ y ∈ Ioo u₂ v₂, ∃ x ∈ Ioo u₁ v₁, φ x = y) ∧
      (∀ x ∈ Ioo u₁ v₁, φ (e₁ x) = e₂ (φ x)) := by
  set p₀ : ℝ := (u₁ + v₁) / 2
  set q₀ : ℝ := (u₂ + v₂) / 2
  have hp₀ : p₀ ∈ Ioo u₁ v₁ := ⟨by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩
  have hq₀ : q₀ ∈ Ioo u₂ v₂ := ⟨by dsimp [q₀]; linarith, by dsimp [q₀]; linarith⟩
  set p : ℤ → ℝ := fun m => ziter e₁.toEquiv m p₀
  set q : ℤ → ℝ := fun m => ziter e₂.toEquiv m q₀
  have hp_mem : ∀ m : ℤ, p m ∈ Ioo u₁ v₁ := fun m => ziter_mem_Ioo he₁ hu₁ hv₁ hp₀ m
  have hq_mem : ∀ m : ℤ, q m ∈ Ioo u₂ v₂ := fun m => ziter_mem_Ioo he₂ hu₂ hv₂ hq₀ m
  have hp_step : ∀ m : ℤ, p (m + 1) < p m := fun m => by
    dsimp [p]; rw [ziter_add_one]; exact hshr₁ _ (hp_mem m)
  have hq_step : ∀ m : ℤ, q (m + 1) < q m := fun m => by
    dsimp [q]; rw [ziter_add_one]; exact hshr₂ _ (hq_mem m)
  have hp_anti : StrictAnti p := by
    intro a b hab
    obtain ⟨d, hd⟩ := Int.exists_add_of_le (Int.add_one_le_iff.mpr hab)
    have hstep : ∀ d : ℕ, p (a + 1 + d) < p a := by
      intro d; induction d with
      | zero => simpa using hp_step a
      | succ d ih =>
        have h1 : a + 1 + ((d + 1 : ℕ) : ℤ) = (a + 1 + (d : ℤ)) + 1 := by push_cast; ring
        rw [h1]; exact lt_trans (hp_step _) ih
    rw [show b = a + 1 + (d : ℤ) by omega]
    exact hstep d
  have hq_anti : StrictAnti q := by
    intro a b hab
    obtain ⟨d, hd⟩ := Int.exists_add_of_le (Int.add_one_le_iff.mpr hab)
    have hstep : ∀ d : ℕ, q (a + 1 + d) < q a := by
      intro d; induction d with
      | zero => simpa using hq_step a
      | succ d ih =>
        have h1 : a + 1 + ((d + 1 : ℕ) : ℤ) = (a + 1 + (d : ℤ)) + 1 := by push_cast; ring
        rw [h1]; exact lt_trans (hq_step _) ih
    rw [show b = a + 1 + (d : ℤ) by omega]
    exact hstep d
  have tendsto_ends : ∀ (e : ℝ ≃ₜ ℝ) (he : StrictMono e) (u v : ℝ)
      (hu : e u = u) (hv : e v = v) (hshr : ∀ x ∈ Ioo u v, e x < x)
      (r₀ : ℝ) (hr₀ : r₀ ∈ Ioo u v),
      Tendsto (fun n : ℕ => ziter e.toEquiv n r₀) atTop (nhds u) ∧
      Tendsto (fun n : ℕ => ziter e.toEquiv (-(n : ℤ)) r₀) atTop (nhds v) := by
    intro e he u v hu hv hshr r₀ hr₀
    have hr_mem : ∀ m : ℤ, ziter e.toEquiv m r₀ ∈ Ioo u v :=
      fun m => ziter_mem_Ioo he hu hv hr₀ m
    have hr_step : ∀ m : ℤ, ziter e.toEquiv (m + 1) r₀ < ziter e.toEquiv m r₀ := fun m => by
      rw [ziter_add_one]; exact hshr _ (hr_mem m)
    constructor
    · have hanti : Antitone (fun n : ℕ => ziter e.toEquiv n r₀) :=
        antitone_nat_of_succ_le fun n => by
          have := hr_step n; push_cast at this ⊢; exact this.le
      have hbdd : BddBelow (range (fun n : ℕ => ziter e.toEquiv n r₀)) :=
        ⟨u, by rintro _ ⟨n, rfl⟩; exact (hr_mem n).1.le⟩
      have ht := tendsto_atTop_ciInf hanti hbdd
      set L := ⨅ n : ℕ, ziter e.toEquiv n r₀
      have hLu : u ≤ L := le_ciInf fun n => (hr_mem n).1.le
      have hLv : L < v := lt_of_le_of_lt (ciInf_le hbdd 0) hr₀.2
      have ht1 : Tendsto (fun n : ℕ => e (ziter e.toEquiv n r₀)) atTop (nhds (e L)) :=
        (e.continuous.tendsto L).comp ht
      have ht2 : Tendsto (fun n : ℕ => e (ziter e.toEquiv n r₀)) atTop (nhds L) := by
        have hshift := ht.comp (tendsto_add_atTop_nat 1)
        refine hshift.congr fun n => ?_
        change ziter e.toEquiv ((n + 1 : ℕ) : ℤ) r₀ = e (ziter e.toEquiv n r₀)
        push_cast; exact ziter_add_one e.toEquiv n r₀
      have hfixL : e L = L := tendsto_nhds_unique ht1 ht2
      have hL_eq : L = u := by
        rcases eq_or_lt_of_le hLu with rfl | hlt
        · rfl
        · exfalso; exact ne_of_lt (hshr L ⟨hlt, hLv⟩) hfixL
      rwa [hL_eq] at ht
    · have hmono : Monotone (fun n : ℕ => ziter e.toEquiv (-(n : ℤ)) r₀) :=
        monotone_nat_of_le_succ fun n => by
          have := hr_step (-((n + 1 : ℕ) : ℤ))
          have h1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
          rw [h1] at this; exact this.le
      have hbdd : BddAbove (range (fun n : ℕ => ziter e.toEquiv (-(n : ℤ)) r₀)) :=
        ⟨v, by rintro _ ⟨n, rfl⟩; exact (hr_mem _).2.le⟩
      have ht := tendsto_atTop_ciSup hmono hbdd
      set R := ⨆ n : ℕ, ziter e.toEquiv (-(n : ℤ)) r₀
      have hRu : u < R := lt_of_lt_of_le hr₀.1 (le_ciSup hbdd 0)
      have hRv : R ≤ v := ciSup_le fun n => (hr_mem _).2.le
      have ht1 : Tendsto (fun n : ℕ => e.symm (ziter e.toEquiv (-(n : ℤ)) r₀)) atTop (nhds (e.symm R)) :=
        (e.symm.continuous.tendsto R).comp ht
      have ht2 : Tendsto (fun n : ℕ => e.symm (ziter e.toEquiv (-(n : ℤ)) r₀)) atTop (nhds R) := by
        have hshift := ht.comp (tendsto_add_atTop_nat 1)
        refine hshift.congr fun n => ?_
        change ziter e.toEquiv (-((n + 1 : ℕ) : ℤ)) r₀ = e.symm (ziter e.toEquiv (-(n : ℤ)) r₀)
        have h1 : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by push_cast; ring
        rw [h1]; exact ziter_sub_one e.toEquiv (-(n : ℤ)) r₀
      have hfixR : e R = R := by
        have hs : e.symm R = R := tendsto_nhds_unique ht1 ht2
        have := congrArg e hs; simpa using this.symm
      have hR_eq : R = v := by
        rcases eq_or_lt_of_le hRv with rfl | hlt
        · rfl
        · exfalso; exact ne_of_lt (hshr R ⟨hRu, hlt⟩) hfixR
      rwa [hR_eq] at ht
  have hp_lim := tendsto_ends e₁ he₁ u₁ v₁ hu₁ hv₁ hshr₁ p₀ hp₀
  have hq_lim := tendsto_ends e₂ he₂ u₂ v₂ hu₂ hv₂ hshr₂ q₀ hq₀
  have hidx_exists : ∀ (f : ℤ → ℝ) (hf_anti : StrictAnti f) {u v : ℝ}
      (hl : Tendsto (fun n : ℕ => f n) atTop (nhds u))
      (hr : Tendsto (fun n : ℕ => f (-(n : ℤ))) atTop (nhds v))
      {x : ℝ} (hx : x ∈ Ioo u v), ∃! m : ℤ, f (m + 1) < x ∧ x ≤ f m := by
    intro f hf_anti u v hl hr x ⟨hux, hxv⟩
    have hlt_ev : ∀ᶠ n : ℕ in atTop, f n < x := hl.eventually (gt_mem_nhds hux)
    have hgt_ev : ∀ᶠ n : ℕ in atTop, x < f (-(n : ℤ)) := hr.eventually (lt_mem_nhds hxv)
    rcases eventually_atTop.mp hlt_ev with ⟨N₁, hN₁⟩
    rcases eventually_atTop.mp hgt_ev with ⟨N₂, hN₂⟩
    have hex : ∃ k : ℕ, f (-(N₂ : ℤ) + k) < x :=
      ⟨N₁ + N₂, by
        have : -(N₂ : ℤ) + ((N₁ + N₂ : ℕ) : ℤ) = (N₁ : ℤ) := by push_cast; ring
        rw [this]; exact hN₁ N₁ le_rfl⟩
    classical
    set k := Nat.find hex
    have hk_spec : f (-(N₂ : ℤ) + k) < x := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0] at hk_spec
      simp only [Nat.cast_zero, add_zero] at hk_spec
      linarith [hN₂ N₂ le_rfl]
    set m : ℤ := -(N₂ : ℤ) + ((k - 1 : ℕ) : ℤ)
    have hm1 : m + 1 = -(N₂ : ℤ) + (k : ℤ) := by dsimp [m]; omega
    have hm_le : x ≤ f m := by
      by_contra hlt; push_neg at hlt
      exact Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos) hlt
    refine ⟨m, ⟨by rwa [hm1], hm_le⟩, ?_⟩
    intro m' ⟨h1, h2⟩
    have hle1 : m' ≤ m := by
      have : f (m + 1) < f m' := lt_of_lt_of_le (by rwa [hm1]) h2
      have : m' < m + 1 := hf_anti.lt_iff_gt.mp this
      omega
    have hle2 : m ≤ m' := by
      have : f (m' + 1) < f m := lt_of_lt_of_le h1 hm_le
      have : m < m' + 1 := hf_anti.lt_iff_gt.mp this
      omega
    omega
  classical
  let idx (x : ℝ) : ℤ :=
    if hx : x ∈ Ioo u₁ v₁ then (hidx_exists p hp_anti hp_lim.1 hp_lim.2 hx).choose else 0
  have hidx_spec : ∀ {x : ℝ} (hx : x ∈ Ioo u₁ v₁),
      p (idx x + 1) < x ∧ x ≤ p (idx x) := by
    intro x hx
    simp only [idx, dif_pos hx]
    exact (hidx_exists p hp_anti hp_lim.1 hp_lim.2 hx).choose_spec.1
  have hidx_eq : ∀ {x : ℝ} (hx : x ∈ Ioo u₁ v₁) {m : ℤ},
      p (m + 1) < x → x ≤ p m → idx x = m := by
    intro x hx m h1 h2
    simp only [idx, dif_pos hx]
    exact ((hidx_exists p hp_anti hp_lim.1 hp_lim.2 hx).choose_spec.2 m ⟨h1, h2⟩).symm
  let lin (t : ℝ) : ℝ := q 1 + (t - p 1) / (p 0 - p 1) * (q 0 - q 1)
  have hp01 : 0 < p 0 - p 1 := sub_pos.mpr (hp_step 0)
  have hq01 : 0 < q 0 - q 1 := sub_pos.mpr (hq_step 0)
  let φ (x : ℝ) : ℝ := ziter e₂.toEquiv (idx x) (lin (ziter e₁.toEquiv (-idx x) x))
  have hlin_mem : ∀ {t : ℝ}, p 1 < t → t ≤ p 0 → q 1 < lin t ∧ lin t ≤ q 0 := by
    intro t h1 h2
    dsimp [lin]
    have hfrac1 : 0 < (t - p 1) / (p 0 - p 1) := div_pos (by linarith) hp01
    have hfrac2 : (t - p 1) / (p 0 - p 1) ≤ 1 := (div_le_one hp01).mpr (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩
  have hφ_in_dom : ∀ {x : ℝ} (hx : x ∈ Ioo u₁ v₁),
      q (idx x + 1) < φ x ∧ φ x ≤ q (idx x) := by
    intro x hx
    set m := idx x
    have hm := hidx_spec hx
    have ht1 : p 1 < ziter e₁.toEquiv (-m) x := by
      have h := ziter_strictMono he₁ (-m) hm.1
      have h1 : ziter e₁.toEquiv (-m) (p (m + 1)) = p 1 := by
        dsimp [p]; rw [← ziter_add]; congr 1; ring
      rwa [h1] at h
    have ht2 : ziter e₁.toEquiv (-m) x ≤ p 0 := by
      have h := (ziter_strictMono he₁ (-m)).monotone hm.2
      have h1 : ziter e₁.toEquiv (-m) (p m) = p 0 := by
        dsimp [p]; rw [← ziter_add]; simp
      rwa [h1] at h
    have hlin := hlin_mem ht1 ht2
    have h1 : q (m + 1) < φ x := by
      have h := ziter_strictMono he₂ m hlin.1
      have h2 : ziter e₂.toEquiv m (q 1) = q (m + 1) := by
        dsimp [q]; rw [← ziter_add]
      rwa [h2] at h
    have h2 : φ x ≤ q m := by
      have h := (ziter_strictMono he₂ m).monotone hlin.2
      have h3 : ziter e₂.toEquiv m (q 0) = q m := by
        dsimp [q]; rw [← ziter_add]; simp
      rwa [h3] at h
    exact ⟨h1, h2⟩
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ hlt
    set m₁ := idx x₁
    set m₂ := idx x₂
    have hm₁ := hidx_spec hx₁
    have hm₂ := hidx_spec hx₂
    have hle_m : m₂ ≤ m₁ := by
      have h1 : p (m₁ + 1) < p m₂ := lt_trans hm₁.1 (lt_of_lt_of_le hlt hm₂.2)
      have h2 : m₂ < m₁ + 1 := hp_anti.lt_iff_gt.mp h1
      omega
    rcases eq_or_lt_of_le hle_m with heq | hlt_m
    · dsimp [φ]
      change ziter e₂.toEquiv m₁ (lin (ziter e₁.toEquiv (-m₁) x₁)) <
        ziter e₂.toEquiv m₂ (lin (ziter e₁.toEquiv (-m₂) x₂))
      rw [← heq]
      apply ziter_strictMono he₂ m₂
      dsimp [lin]
      have h1 : ziter e₁.toEquiv (-m₂) x₁ < ziter e₁.toEquiv (-m₂) x₂ :=
        ziter_strictMono he₁ (-m₂) hlt
      have h2 : (ziter e₁.toEquiv (-m₂) x₁ - p 1) / (p 0 - p 1) <
          (ziter e₁.toEquiv (-m₂) x₂ - p 1) / (p 0 - p 1) :=
        div_lt_div_of_pos_right (by linarith) hp01
      nlinarith
    · have h1 := (hφ_in_dom hx₁).2
      have h2 := (hφ_in_dom hx₂).1
      have h3 : q m₁ ≤ q (m₂ + 1) := hq_anti.antitone (by omega)
      linarith
  · intro x hx
    have h := hφ_in_dom hx
    exact ⟨lt_trans (hq_mem _).1 h.1, lt_of_le_of_lt h.2 (hq_mem _).2⟩
  · intro y hy
    rcases hidx_exists q hq_anti hq_lim.1 hq_lim.2 hy with ⟨m, ⟨hy1, hy2⟩, _⟩
    set w : ℝ := ziter e₂.toEquiv (-m) y
    have hw1 : q 1 < w := by
      have h := ziter_strictMono he₂ (-m) hy1
      have h1 : ziter e₂.toEquiv (-m) (q (m + 1)) = q 1 := by
        dsimp [q]; rw [← ziter_add]; congr 1; ring
      rwa [h1] at h
    have hw2 : w ≤ q 0 := by
      have h := (ziter_strictMono he₂ (-m)).monotone hy2
      have h1 : ziter e₂.toEquiv (-m) (q m) = q 0 := by
        dsimp [q]; rw [← ziter_add]; simp
      rwa [h1] at h
    set t : ℝ := p 1 + (w - q 1) / (q 0 - q 1) * (p 0 - p 1)
    have ht1 : p 1 < t := by
      dsimp [t]
      have : 0 < (w - q 1) / (q 0 - q 1) := div_pos (by linarith) hq01
      nlinarith
    have ht2 : t ≤ p 0 := by
      dsimp [t]
      have : (w - q 1) / (q 0 - q 1) ≤ 1 := (div_le_one hq01).mpr (by linarith)
      nlinarith
    set x : ℝ := ziter e₁.toEquiv m t
    have hx1 : p (m + 1) < x := by
      have h := ziter_strictMono he₁ m ht1
      have h1 : ziter e₁.toEquiv m (p 1) = p (m + 1) := by dsimp [p]; rw [← ziter_add]
      rwa [h1] at h
    have hx2 : x ≤ p m := by
      have h := (ziter_strictMono he₁ m).monotone ht2
      have h1 : ziter e₁.toEquiv m (p 0) = p m := by dsimp [p]; rw [← ziter_add]; simp
      rwa [h1] at h
    have hx_mem : x ∈ Ioo u₁ v₁ := ⟨lt_trans (hp_mem _).1 hx1, lt_of_le_of_lt hx2 (hp_mem _).2⟩
    refine ⟨x, hx_mem, ?_⟩
    have hm_eq : idx x = m := hidx_eq hx_mem hx1 hx2
    dsimp [φ]
    rw [hm_eq]
    have hzx : ziter e₁.toEquiv (-m) x = t := by
      dsimp [x]; rw [← ziter_add]; simp [ziter_zero]
    rw [hzx]
    have hlint : lin t = w := by
      dsimp [lin, t]
      field_simp [hp01.ne', hq01.ne']
      ring
    rw [hlint]
    dsimp [w]; rw [← ziter_add]; simp [ziter_zero]
  · intro x hx
    have hex_mem : e₁ x ∈ Ioo u₁ v₁ := by
      rw [← hu₁, ← hv₁]; exact ⟨he₁ hx.1, he₁ hx.2⟩
    set m := idx x
    have hm := hidx_spec hx
    have h1 : p (m + 1 + 1) < e₁ x := by
      have h := he₁ hm.1
      have hp' : e₁ (p (m + 1)) = p (m + 1 + 1) := (ziter_add_one e₁.toEquiv (m + 1) p₀).symm
      rwa [hp'] at h
    have h2 : e₁ x ≤ p (m + 1) := by
      have h := he₁.monotone hm.2
      have hp' : e₁ (p m) = p (m + 1) := (ziter_add_one e₁.toEquiv m p₀).symm
      rwa [hp'] at h
    have hidx_e : idx (e₁ x) = m + 1 := hidx_eq hex_mem h1 h2
    dsimp [φ]
    rw [hidx_e]
    have hinv : ziter e₁.toEquiv (-(m + 1)) (e₁ x) = ziter e₁.toEquiv (-m) x := by
      have h3 : -(m + 1) = -m + (-1) := by ring
      rw [h3, ziter_add]
      have h4 : ziter e₁.toEquiv (-1) (e₁ x) = x := by
        change e₁.symm (e₁ x) = x; exact e₁.symm_apply_apply x
      rw [h4]
    rw [hinv, ziter_add_one]
    rfl

lemma fiber_conj {F G : ℝ → ℝ} (hF : IsPLCircleMapLift F) (hG : IsPLCircleMapLift G)
    {n : ℕ} {k : ℤ} {x_f x_g : ℝ}
    (hPf : IsAttractingPeriodic F n k x_f) (hPg : IsAttractingPeriodic G n k x_g) :
    let y₀ := (k : ℝ) / ((2 : ℝ) ^ n - 1)
    let TF := fun y => F^[n] y - k
    let TG := fun y => G^[n] y - k
    ∃ φ₀ : ℝ → ℝ,
      StrictMonoOn φ₀ (Icc (fibMin hF y₀) (fibMax hF y₀)) ∧
      MapsTo φ₀ (Icc (fibMin hF y₀) (fibMax hF y₀)) (Icc (fibMin hG y₀) (fibMax hG y₀)) ∧
      (∀ w ∈ Icc (fibMin hG y₀) (fibMax hG y₀),
        ∃ u ∈ Icc (fibMin hF y₀) (fibMax hF y₀), φ₀ u = w) ∧
      (∀ u ∈ Icc (fibMin hF y₀) (fibMax hF y₀), φ₀ (TF u) = TG (φ₀ u)) := by
  intro y₀ TF TG
  have hbf := basin_eq_fib_and_kinks hF hPf
  have hbg := basin_eq_fib_and_kinks hG hPg
  set AF := fibMin hF y₀
  set BF := fibMax hF y₀
  set AG := fibMin hG y₀
  set BG := fibMax hG y₀
  have hTF_strict : StrictMono TF := fun a b hab => by
    dsimp [TF]; linarith [strictMono_iterate (F_strictMono hF) n hab]
  have hTG_strict : StrictMono TG := fun a b hab => by
    dsimp [TG]; linarith [strictMono_iterate (F_strictMono hG) n hab]
  have hTF_surj : Function.Surjective TF := fun z => by
    rcases (F_surjective hF).iterate n (z + k) with ⟨x, hx⟩
    exact ⟨x, by dsimp [TF]; linarith⟩
  have hTG_surj : Function.Surjective TG := fun z => by
    rcases (F_surjective hG).iterate n (z + k) with ⟨x, hx⟩
    exact ⟨x, by dsimp [TG]; linarith⟩
  let eF : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective TF hTF_strict hTF_surj).toHomeomorph
  let eG : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective TG hTG_strict hTG_surj).toHomeomorph
  have heF_strict : StrictMono eF := hTF_strict
  have heG_strict : StrictMono eG := hTG_strict
  have heF_symm_strict : StrictMono eF.symm := fun a b hab => by
    by_contra h; push_neg at h
    have := heF_strict.monotone h; rw [eF.apply_symm_apply, eF.apply_symm_apply] at this; linarith
  have heG_symm_strict : StrictMono eG.symm := fun a b hab => by
    by_contra h; push_neg at h
    have := heG_strict.monotone h; rw [eG.apply_symm_apply, eG.apply_symm_apply] at this; linarith
  have hTFA : eF AF = AF := hbf.2.2.1
  have hTFB : eF BF = BF := hbf.2.2.2.1
  have hTF_xf : eF x_f = x_f := by change F^[n] x_f - k = x_f; linarith [hPf.2.1]
  have hTGA : eG AG = AG := hbg.2.2.1
  have hTGB : eG BG = BG := hbg.2.2.2.1
  have hTG_xg : eG x_g = x_g := by change G^[n] x_g - k = x_g; linarith [hPg.2.1]
  have hTFA_s : eF.symm AF = AF := eF.symm_apply_eq.mpr hTFA.symm
  have hTFX_s : eF.symm x_f = x_f := eF.symm_apply_eq.mpr hTF_xf.symm
  have hTGA_s : eG.symm AG = AG := eG.symm_apply_eq.mpr hTGA.symm
  have hTGX_s : eG.symm x_g = x_g := eG.symm_apply_eq.mpr hTG_xg.symm
  rcases interval_conj_shrinking heF_strict heG_strict hbf.2.1 hbg.2.1
      hTF_xf hTFB hbf.2.2.2.2.2.1 hTG_xg hTGB hbg.2.2.2.2.2.1 with
    ⟨φR, hφR_mono, hφR_maps, hφR_surj, hφR_conj⟩
  have hsymm_shr_F : ∀ x ∈ Ioo AF x_f, eF.symm x < x := by
    intro x hx
    have h1 : eF.symm x ∈ Ioo AF x_f := by
      rw [← hTFA_s, ← hTFX_s]; exact ⟨heF_symm_strict hx.1, heF_symm_strict hx.2⟩
    have h2 := hbf.2.2.2.2.1 (eF.symm x) h1
    change eF.symm x < eF (eF.symm x) at h2
    rwa [eF.apply_symm_apply] at h2
  have hsymm_shr_G : ∀ x ∈ Ioo AG x_g, eG.symm x < x := by
    intro x hx
    have h1 : eG.symm x ∈ Ioo AG x_g := by
      rw [← hTGA_s, ← hTGX_s]; exact ⟨heG_symm_strict hx.1, heG_symm_strict hx.2⟩
    have h2 := hbg.2.2.2.2.1 (eG.symm x) h1
    change eG.symm x < eG (eG.symm x) at h2
    rwa [eG.apply_symm_apply] at h2
  rcases interval_conj_shrinking heF_symm_strict heG_symm_strict hbf.1 hbg.1
      hTFA_s hTFX_s hsymm_shr_F hTGA_s hTGX_s hsymm_shr_G with
    ⟨φL, hφL_mono, hφL_maps, hφL_surj, hφL_conj⟩
  classical
  let φ₀ (x : ℝ) : ℝ :=
    if x ≤ AF then AG
    else if x < x_f then φL x
    else if x = x_f then x_g
    else if x < BF then φR x
    else BG
  have hφ₀_AF : φ₀ AF = AG := by simp [φ₀]
  have hφ₀_xf : φ₀ x_f = x_g := by
    simp only [φ₀, lt_irrefl, ↓reduceIte]
    rw [if_neg (not_le.mpr hbf.1)]
  have hφ₀_BF : φ₀ BF = BG := by
    have h1 : ¬ BF ≤ AF := not_le.mpr (lt_trans hbf.1 hbf.2.1)
    have h2 : ¬ BF < x_f := not_lt.mpr hbf.2.1.le
    have h3 : BF ≠ x_f := ne_of_gt hbf.2.1
    simp only [φ₀, h1, h2, h3, lt_irrefl, ↓reduceIte]
  have hφ₀_L : ∀ x ∈ Ioo AF x_f, φ₀ x = φL x := by
    intro x ⟨h1, h2⟩
    simp only [φ₀, not_le.mpr h1, h2, ↓reduceIte]
  have hφ₀_R : ∀ x ∈ Ioo x_f BF, φ₀ x = φR x := by
    intro x ⟨h1, h2⟩
    have ha : ¬ x ≤ AF := not_le.mpr (lt_trans hbf.1 h1)
    have hb : ¬ x < x_f := not_lt.mpr h1.le
    have hc : x ≠ x_f := ne_of_gt h1
    simp only [φ₀, ha, hb, hc, h2, ↓reduceIte]
  refine ⟨φ₀, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · rw [hφ₀_AF]
      rcases lt_trichotomy y x_f with hyL | rfl | hyR
      · rw [hφ₀_L y ⟨hxy, hyL⟩]; exact (hφL_maps ⟨hxy, hyL⟩).1
      · rw [hφ₀_xf]; exact hbg.1
      · rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
        · rw [hφ₀_BF]; exact lt_trans hbg.1 hbg.2.1
        · rw [hφ₀_R y ⟨hyR, hy_lt⟩]; exact lt_trans hbg.1 (hφR_maps ⟨hyR, hy_lt⟩).1
    · rcases lt_trichotomy x x_f with hxL | rfl | hxR
      · rw [hφ₀_L x ⟨hx_gt, hxL⟩]
        rcases lt_trichotomy y x_f with hyL | rfl | hyR
        · rw [hφ₀_L y ⟨lt_trans hx_gt hxy, hyL⟩]
          exact hφL_mono ⟨hx_gt, hxL⟩ ⟨lt_trans hx_gt hxy, hyL⟩ hxy
        · rw [hφ₀_xf]; exact (hφL_maps ⟨hx_gt, hxL⟩).2
        · rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
          · rw [hφ₀_BF]; exact lt_trans (hφL_maps ⟨hx_gt, hxL⟩).2 hbg.2.1
          · rw [hφ₀_R y ⟨hyR, hy_lt⟩]
            exact lt_trans (hφL_maps ⟨hx_gt, hxL⟩).2 (hφR_maps ⟨hyR, hy_lt⟩).1
      · rw [hφ₀_xf]
        rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
        · rw [hφ₀_BF]; exact hbg.2.1
        · rw [hφ₀_R y ⟨hxy, hy_lt⟩]; exact (hφR_maps ⟨hxy, hy_lt⟩).1
      · have hx_lt : x < BF := lt_of_lt_of_le hxy hy.2
        rw [hφ₀_R x ⟨hxR, hx_lt⟩]
        rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
        · rw [hφ₀_BF]; exact (hφR_maps ⟨hxR, hx_lt⟩).2
        · rw [hφ₀_R y ⟨lt_trans hxR hxy, hy_lt⟩]
          exact hφR_mono ⟨hxR, hx_lt⟩ ⟨lt_trans hxR hxy, hy_lt⟩ hxy
  · intro x ⟨hx1, hx2⟩
    rcases eq_or_lt_of_le hx1 with rfl | hx_gt
    · rw [hφ₀_AF]; exact ⟨le_rfl, (lt_trans hbg.1 hbg.2.1).le⟩
    · rcases lt_trichotomy x x_f with hxL | rfl | hxR
      · rw [hφ₀_L x ⟨hx_gt, hxL⟩]
        have h := hφL_maps ⟨hx_gt, hxL⟩
        exact ⟨h.1.le, le_trans h.2.le hbg.2.1.le⟩
      · rw [hφ₀_xf]; exact ⟨hbg.1.le, hbg.2.1.le⟩
      · rcases eq_or_lt_of_le hx2 with rfl | hx_lt
        · rw [hφ₀_BF]; exact ⟨(lt_trans hbg.1 hbg.2.1).le, le_rfl⟩
        · rw [hφ₀_R x ⟨hxR, hx_lt⟩]
          have h := hφR_maps ⟨hxR, hx_lt⟩
          exact ⟨le_trans hbg.1.le h.1.le, h.2.le⟩
  · intro w ⟨hw1, hw2⟩
    rcases eq_or_lt_of_le hw1 with rfl | hw_gt
    · exact ⟨AF, ⟨le_rfl, (lt_trans hbf.1 hbf.2.1).le⟩, hφ₀_AF⟩
    · rcases lt_trichotomy w x_g with hwL | rfl | hwR
      · rcases hφL_surj w ⟨hw_gt, hwL⟩ with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨hu.1.le, le_trans hu.2.le hbf.2.1.le⟩, hφ₀_L u hu⟩
      · exact ⟨x_f, ⟨hbf.1.le, hbf.2.1.le⟩, hφ₀_xf⟩
      · rcases eq_or_lt_of_le hw2 with rfl | hw_lt
        · exact ⟨BF, ⟨(lt_trans hbf.1 hbf.2.1).le, le_rfl⟩, hφ₀_BF⟩
        · rcases hφR_surj w ⟨hwR, hw_lt⟩ with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨le_trans hbf.1.le hu.1.le, hu.2.le⟩, hφ₀_R u hu⟩
  · intro u ⟨hu1, hu2⟩
    rcases eq_or_lt_of_le hu1 with rfl | hu_gt
    · change φ₀ (eF AF) = eG (φ₀ AF)
      rw [hTFA, hφ₀_AF, hTGA]
    · rcases lt_trichotomy u x_f with huL | heq | huR
      · have hTu_mem : TF u ∈ Ioo AF x_f := by
          have h1 : AF < TF u := by
            have hA : TF AF = AF := hTFA
            rw [← hA]; exact hTF_strict hu_gt
          have h2 : TF u < x_f := by
            have hX : TF x_f = x_f := hTF_xf
            rw [← hX]; exact hTF_strict huL
          exact ⟨h1, h2⟩
        rw [hφ₀_L (TF u) hTu_mem, hφ₀_L u ⟨hu_gt, huL⟩]
        have h := hφL_conj (TF u) hTu_mem
        change φL (eF.symm (eF u)) = eG.symm (φL (TF u)) at h
        rw [eF.symm_apply_apply] at h
        have h' := congrArg eG h
        rw [eG.apply_symm_apply] at h'
        exact h'.symm
      · rw [heq]
        change φ₀ (eF x_f) = eG (φ₀ x_f)
        rw [hTF_xf, hφ₀_xf, hTG_xg]
      · rcases eq_or_lt_of_le hu2 with rfl | hu_lt
        · change φ₀ (eF BF) = eG (φ₀ BF)
          rw [hTFB, hφ₀_BF, hTGB]
        · have hTu_mem : TF u ∈ Ioo x_f BF := by
            have h1 : x_f < TF u := by
              have hX : TF x_f = x_f := hTF_xf
              rw [← hX]; exact hTF_strict huR
            have h2 : TF u < BF := by
              have hB : TF BF = BF := hTFB
              rw [← hB]; exact hTF_strict hu_lt
            exact ⟨h1, h2⟩
          rw [hφ₀_R (TF u) hTu_mem, hφ₀_R u ⟨huR, hu_lt⟩]
          exact hφR_conj u ⟨huR, hu_lt⟩

lemma attracting_shift {G : ℝ → ℝ} (hG : IsPLCircleMapLift G) {n : ℕ} {k_f k_g : ℤ} {x_g : ℝ}
    (hPg : IsAttractingPeriodic G n k_g x_g) (q : ℤ)
    (hk : k_f - k_g = ((2 : ℤ) ^ n - 1) * q) :
    IsAttractingPeriodic G n k_f (x_g + q) := by
  have hk_eq : k_f = k_g + ((2 : ℤ) ^ n - 1) * q := by linarith
  refine ⟨hPg.1, ?_, ?_, ?_⟩
  · rw [F_iter_add_int hG n q x_g, hPg.2.1, hk_eq]
    push_cast; ring
  · intro j hj0 hjn m hEq
    rw [F_iter_add_int hG j q x_g] at hEq
    have h1 : G^[j] x_g = x_g + ((m + q - (2 : ℤ) ^ j * q : ℤ) : ℝ) := by
      push_cast; linarith
    exact hPg.2.2.1 j hj0 hjn (m + q - (2 : ℤ) ^ j * q) h1
  · rcases hPg.2.2.2 with ⟨ε, hε, hε_attr⟩
    refine ⟨ε, hε, fun x hx => ?_⟩
    have hshift_iter : ∀ m : ℕ,
        (fun y => G^[n] y - k_f)^[m] x = (fun y => G^[n] y - k_g)^[m] (x - q) + q := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            F_iter_add_int hG n q, hk_eq]
        push_cast; ring
    have h1 : |(x - q) - x_g| < ε := by
      have : (x - q) - x_g = x - (x_g + q) := by ring
      rwa [this]
    have h2 := (hε_attr (x - q) h1).add_const (q : ℝ)
    exact h2.congr fun m => (hshift_iter m).symm

lemma conjugacy_same_k {F G : ℝ → ℝ} (hF : IsPLCircleMapLift F) (hG : IsPLCircleMapLift G)
    {n : ℕ} {k : ℤ} {x_f x_g : ℝ}
    (hPf : IsAttractingPeriodic F n k x_f) (hPg : IsAttractingPeriodic G n k x_g) :
    ∃ h : ℝ ≃ₜ ℝ, (∀ x : ℝ, h (x + 1) = h x + 1) ∧ (∀ x : ℝ, h (F x) = G (h x)) := by
  set y₀ : ℝ := (k : ℝ) / ((2 : ℝ) ^ n - 1)
  set TF : ℝ → ℝ := fun y => F^[n] y - k
  set TG : ℝ → ℝ := fun y => G^[n] y - k
  have h2n_y0 : (2 : ℝ) ^ n * y₀ = y₀ + k := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hPf.1
      linarith
    dsimp [y₀]; field_simp [hpos.ne']; ring
  rcases fiber_conj hF hG hPf hPg with ⟨φ₀, hφ₀_mono, hφ₀_maps, hφ₀_surj, hφ₀_conj⟩
  have hφ₀_iter : ∀ q : ℕ, ∀ u ∈ Icc (fibMin hF y₀) (fibMax hF y₀),
      φ₀ (TF^[q] u) = TG^[q] (φ₀ u) := by
    intro q
    induction q with
    | zero => intro u _; simp
    | succ q ih =>
      intro u hu
      have hTF_maps : ∀ v ∈ Icc (fibMin hF y₀) (fibMax hF y₀),
          TF v ∈ Icc (fibMin hF y₀) (fibMax hF y₀) := by
        intro v hv
        have hsv : semiConj hF v = y₀ := (mem_fib_iff hF y₀ v).mpr hv
        have hst : semiConj hF (TF v) = y₀ := by
          dsimp [TF]; rw [T_semiConj_eq hF n k, hsv]; linarith
        exact (mem_fib_iff hF y₀ _).mp hst
      have hiter_mem : TF^[q] u ∈ Icc (fibMin hF y₀) (fibMax hF y₀) := by
        clear ih
        induction q with
        | zero => exact hu
        | succ q ih' => rw [Function.iterate_succ_apply']; exact hTF_maps _ ih'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          hφ₀_conj _ hiter_mem, ih u hu]
  let eF := F_homeo hF
  let eG := F_homeo hG
  have hG_inv_iter : ∀ m : ℕ, ∀ w : ℝ, G^[m] (eG.symm^[m] w) = w := by
    intro m w
    induction m generalizing w with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (eG.symm w)]
      exact eG.apply_symm_apply w
  have hG_inv_left : ∀ m : ℕ, ∀ w : ℝ, eG.symm^[m] (G^[m] w) = w := by
    intro m w
    induction m generalizing w with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (G w)]
      exact eG.symm_apply_apply w
  have hF_inv_iter : ∀ m : ℕ, ∀ w : ℝ, F^[m] (eF.symm^[m] w) = w := by
    intro m w
    induction m generalizing w with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (eF.symm w)]
      exact eF.apply_symm_apply w
  have hpull_indep : ∀ (x : ℝ) (m₁ m₂ : ℕ) (r₁ r₂ : ℤ),
      (2 : ℝ) ^ m₁ * semiConj hF x = y₀ + r₁ →
      (2 : ℝ) ^ m₂ * semiConj hF x = y₀ + r₂ →
      eG.symm^[m₁] (φ₀ (F^[m₁] x - r₁) + r₁) = eG.symm^[m₂] (φ₀ (F^[m₂] x - r₂) + r₂) := by
    have hle_case : ∀ (x : ℝ) (m₁ m₂ : ℕ) (r₁ r₂ : ℤ), m₁ ≤ m₂ →
        (2 : ℝ) ^ m₁ * semiConj hF x = y₀ + r₁ →
        (2 : ℝ) ^ m₂ * semiConj hF x = y₀ + r₂ →
        eG.symm^[m₁] (φ₀ (F^[m₁] x - r₁) + r₁) = eG.symm^[m₂] (φ₀ (F^[m₂] x - r₂) + r₂) := by
      intro x m₁ m₂ r₁ r₂ hle hm₁ hm₂
      set d : ℕ := m₂ - m₁
      have hm2_eq : m₂ = d + m₁ := by omega
      have hd_rel : (2 : ℝ) ^ d * y₀ - y₀ = ((r₂ - (2 : ℤ) ^ d * r₁ : ℤ) : ℝ) := by
        have h1 : (2 : ℝ) ^ m₂ * semiConj hF x = (2 : ℝ) ^ d * ((2 : ℝ) ^ m₁ * semiConj hF x) := by
          rw [hm2_eq, pow_add, mul_assoc]
        rw [hm₁, hm₂] at h1
        push_cast; linarith
      have hn_dvd : n ∣ d := by
        set q := d / n
        set rem := d % n
        have hrem_lt : rem < n := Nat.mod_lt d hPf.1
        have hd_div : d = q * n + rem := by rw [mul_comm]; exact (Nat.div_add_mod d n).symm
        have h2qn : (2 : ℝ) ^ (q * n) * y₀ = y₀ + ((k * geomSumInt n q : ℤ) : ℝ) := by
          have h1 : ((2 : ℝ) ^ n - 1) * (geomSumInt n q : ℝ) = (2 : ℝ) ^ (q * n) - 1 := by
            exact_mod_cast geomSumInt_mul n q
          have hk_eq : (k : ℝ) = ((2 : ℝ) ^ n - 1) * y₀ := by linarith
          push_cast
          calc (2 : ℝ) ^ (q * n) * y₀ = y₀ + ((2 : ℝ) ^ (q * n) - 1) * y₀ := by ring
            _ = y₀ + (((2 : ℝ) ^ n - 1) * (geomSumInt n q : ℝ)) * y₀ := by rw [h1]
            _ = y₀ + (((2 : ℝ) ^ n - 1) * y₀) * (geomSumInt n q : ℝ) := by ring
            _ = y₀ + k * (geomSumInt n q : ℝ) := by rw [hk_eq]
        have hrem_eq : (2 : ℝ) ^ rem * y₀ = y₀ +
            ((r₂ - (2 : ℤ) ^ d * r₁ - (2 : ℤ) ^ rem * (k * geomSumInt n q) : ℤ) : ℝ) := by
          have h1 : (2 : ℝ) ^ d * y₀ = (2 : ℝ) ^ rem * ((2 : ℝ) ^ (q * n) * y₀) := by
            rw [hd_div, pow_add]; ring
          rw [h2qn] at h1
          push_cast at h1 hd_rel ⊢; linarith
        by_cases hrem0 : rem = 0
        · exact Nat.dvd_of_mod_eq_zero hrem0
        · exfalso
          exact y0_minimal_period hF hPf rem (Nat.pos_of_ne_zero hrem0) hrem_lt _ hrem_eq
      rcases hn_dvd with ⟨q, hq⟩
      have hd_eq : d = q * n := by linarith
      have hr_rel : r₂ - (2 : ℤ) ^ (q * n) * r₁ = k * geomSumInt n q := by
        have h1 : ((2 : ℝ) ^ n - 1) * (geomSumInt n q : ℝ) = (2 : ℝ) ^ (q * n) - 1 := by
          exact_mod_cast geomSumInt_mul n q
        have hk_eq : (k : ℝ) = ((2 : ℝ) ^ n - 1) * y₀ := by linarith
        have h2 : (2 : ℝ) ^ (q * n) * y₀ - y₀ = ((k * geomSumInt n q : ℤ) : ℝ) := by
          push_cast
          calc (2 : ℝ) ^ (q * n) * y₀ - y₀ = ((2 : ℝ) ^ (q * n) - 1) * y₀ := by ring
            _ = (((2 : ℝ) ^ n - 1) * (geomSumInt n q : ℝ)) * y₀ := by rw [h1]
            _ = (((2 : ℝ) ^ n - 1) * y₀) * (geomSumInt n q : ℝ) := by ring
            _ = k * (geomSumInt n q : ℝ) := by rw [hk_eq]
        rw [hd_eq] at hd_rel
        have h3 : ((r₂ - (2 : ℤ) ^ (q * n) * r₁ : ℤ) : ℝ) = ((k * geomSumInt n q : ℤ) : ℝ) := by
          linarith
        exact_mod_cast h3
      apply (strictMono_iterate (F_strictMono hG) m₂).injective
      rw [hG_inv_iter m₂]
      have hLHS : G^[m₂] (eG.symm^[m₁] (φ₀ (F^[m₁] x - r₁) + r₁)) =
          G^[q * n] (φ₀ (F^[m₁] x - r₁) + r₁) := by
        rw [hm2_eq, hd_eq, Function.iterate_add_apply, hG_inv_iter m₁]
      rw [hLHS]
      set u : ℝ := F^[m₁] x - r₁
      have hu_mem : u ∈ Icc (fibMin hF y₀) (fibMax hF y₀) := by
        apply (mem_fib_iff hF y₀ u).mp
        dsimp [u]
        have h1 : F^[m₁] x - r₁ = F^[m₁] x + (-r₁ : ℤ) := by push_cast; ring
        rw [h1, semiConj_add_int hF (-r₁), semiConj_F_iter hF m₁]
        push_cast; linarith
      have hFm2 : F^[m₂] x - r₂ = TF^[q] u := by
        rw [shift_iter_formula hF n k q u]
        have h1 : F^[q * n] u = F^[m₂] x - (2 : ℝ) ^ (q * n) * r₁ := by
          have h2 : u = F^[m₁] x + (-r₁ : ℤ) := by dsimp [u]; push_cast; ring
          rw [h2, F_iter_add_int hF (q * n), ← Function.iterate_add_apply, ← hd_eq, ← hm2_eq]
          push_cast; ring
        rw [h1, ← hr_rel]; push_cast; ring
      rw [hFm2, hφ₀_iter q u hu_mem]
      rw [F_iter_add_int hG (q * n) r₁ (φ₀ u), shift_iter_formula hG n k q (φ₀ u), ← hr_rel]
      push_cast; ring
    intro x m₁ m₂ r₁ r₂ hm₁ hm₂
    rcases le_total m₁ m₂ with hle | hle
    · exact hle_case x m₁ m₂ r₁ r₂ hle hm₁ hm₂
    · exact (hle_case x m₂ m₁ r₂ r₁ hle hm₂ hm₁).symm
  classical
  let Φ (x : ℝ) : ℝ :=
    if hE : semiConj hF x ∈ grandOrbit y₀ then
      let m := hE.choose
      let r := hE.choose_spec.choose
      eG.symm^[m] (φ₀ (F^[m] x - r) + r)
    else
      fibMin hG (semiConj hF x)
  have hΦ_E : ∀ {x : ℝ} {m : ℕ} {r : ℤ},
      (2 : ℝ) ^ m * semiConj hF x = y₀ + r →
      Φ x = eG.symm^[m] (φ₀ (F^[m] x - r) + r) := by
    intro x m r hmr
    have hE : semiConj hF x ∈ grandOrbit y₀ := ⟨m, r, hmr⟩
    simp only [Φ, dif_pos hE]
    exact hpull_indep x hE.choose m hE.choose_spec.choose r hE.choose_spec.choose_spec hmr
  have hΦ_notE : ∀ {x : ℝ}, semiConj hF x ∉ grandOrbit y₀ →
      Φ x = fibMin hG (semiConj hF x) := by
    intro x hx; simp only [Φ, dif_neg hx]
  have hΦ_semi : ∀ x : ℝ, semiConj hG (Φ x) = semiConj hF x := by
    intro x
    by_cases hE : semiConj hF x ∈ grandOrbit y₀
    · rcases hE with ⟨m, r, hmr⟩
      rw [hΦ_E hmr]
      have hu_mem : F^[m] x - r ∈ Icc (fibMin hF y₀) (fibMax hF y₀) := by
        apply (mem_fib_iff hF y₀ _).mp
        have h1 : F^[m] x - r = F^[m] x + (-r : ℤ) := by push_cast; ring
        rw [h1, semiConj_add_int hF (-r), semiConj_F_iter hF m]
        push_cast; linarith
      have hφu : semiConj hG (φ₀ (F^[m] x - r)) = y₀ :=
        (mem_fib_iff hG y₀ _).mpr (hφ₀_maps hu_mem)
      have h1 : (2 : ℝ) ^ m * semiConj hG (eG.symm^[m] (φ₀ (F^[m] x - r) + r)) =
          (2 : ℝ) ^ m * semiConj hF x := by
        rw [← semiConj_F_iter hG m, hG_inv_iter m, semiConj_add_int hG r, hφu, hmr]
      have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
      exact mul_left_cancel₀ hpow h1
    · rw [hΦ_notE hE, semiConj_fibMin hG]
  have hΦ_strict : StrictMono Φ := by
    intro x₁ x₂ hlt
    have hle : semiConj hF x₁ ≤ semiConj hF x₂ := semiConj_monotone hF hlt.le
    rcases eq_or_lt_of_le hle with heq | hlt_y
    · have hE : semiConj hF x₁ ∈ grandOrbit y₀ := by
        by_contra hnotE
        have hsing := fib_singleton_outside hF hPf hnotE
        have h1 := (mem_fib_iff hF (semiConj hF x₁) x₁).mp rfl
        have h2 := (mem_fib_iff hF (semiConj hF x₁) x₂).mp heq.symm
        linarith
      rcases hE with ⟨m, r, hmr⟩
      have hmr₂ : (2 : ℝ) ^ m * semiConj hF x₂ = y₀ + r := by rw [← heq]; exact hmr
      rw [hΦ_E hmr, hΦ_E hmr₂]
      have heG_symm_strict : StrictMono (eG.symm^[m]) := by
        have hsymm : StrictMono eG.symm := fun a b hab => by
          by_contra h; push_neg at h
          have := (F_strictMono hG).monotone h
          change eG (eG.symm b) ≤ eG (eG.symm a) at this
          rw [eG.apply_symm_apply, eG.apply_symm_apply] at this; linarith
        exact strictMono_iterate hsymm m
      apply heG_symm_strict
      have hu₁ : F^[m] x₁ - r ∈ Icc (fibMin hF y₀) (fibMax hF y₀) := by
        apply (mem_fib_iff hF y₀ _).mp
        have h1 : F^[m] x₁ - r = F^[m] x₁ + (-r : ℤ) := by push_cast; ring
        rw [h1, semiConj_add_int hF (-r), semiConj_F_iter hF m]; push_cast; linarith
      have hu₂ : F^[m] x₂ - r ∈ Icc (fibMin hF y₀) (fibMax hF y₀) := by
        apply (mem_fib_iff hF y₀ _).mp
        have h1 : F^[m] x₂ - r = F^[m] x₂ + (-r : ℤ) := by push_cast; ring
        rw [h1, semiConj_add_int hF (-r), semiConj_F_iter hF m]; push_cast; linarith
      have hlt_u : F^[m] x₁ - r < F^[m] x₂ - r := by
        linarith [strictMono_iterate (F_strictMono hF) m hlt]
      linarith [hφ₀_mono hu₁ hu₂ hlt_u]
    · by_contra hge; push_neg at hge
      have h1 := semiConj_monotone hG hge
      rw [hΦ_semi x₁, hΦ_semi x₂] at h1
      linarith
  have hΦ_surj : Function.Surjective Φ := by
    intro w
    set y : ℝ := semiConj hG w
    by_cases hE : y ∈ grandOrbit y₀
    · rcases hE with ⟨m, r, hmr⟩
      have hGw_mem : G^[m] w - r ∈ Icc (fibMin hG y₀) (fibMax hG y₀) := by
        apply (mem_fib_iff hG y₀ _).mp
        have h1 : G^[m] w - r = G^[m] w + (-r : ℤ) := by push_cast; ring
        rw [h1, semiConj_add_int hG (-r), semiConj_F_iter hG m]; push_cast; linarith
      rcases hφ₀_surj (G^[m] w - r) hGw_mem with ⟨u, hu_mem, hφu⟩
      set x : ℝ := eF.symm^[m] (u + r)
      have hx_semi : semiConj hF x = y := by
        have hu_sc : semiConj hF u = y₀ := (mem_fib_iff hF y₀ u).mpr hu_mem
        have h1 : (2 : ℝ) ^ m * semiConj hF x = (2 : ℝ) ^ m * y := by
          rw [← semiConj_F_iter hF m, hF_inv_iter m, semiConj_add_int hF r, hu_sc, hmr]
        exact mul_left_cancel₀ (by positivity) h1
      refine ⟨x, ?_⟩
      rw [hΦ_E (m := m) (r := r) (by rw [hx_semi]; exact hmr)]
      have hFx : F^[m] x - r = u := by
        dsimp [x]; rw [hF_inv_iter m]; ring
      rw [hFx, hφu, sub_add_cancel, hG_inv_left m]
    · refine ⟨fibMin hF y, ?_⟩
      have h1 : semiConj hF (fibMin hF y) = y := semiConj_fibMin hF y
      rw [hΦ_notE (by rw [h1]; exact hE), h1]
      have hsing := fib_singleton_outside hG hPg hE
      have hw := (mem_fib_iff hG y w).mp rfl
      linarith
  have hΦ_add_one : ∀ x : ℝ, Φ (x + 1) = Φ x + 1 := by
    intro x
    by_cases hE : semiConj hF x ∈ grandOrbit y₀
    · rcases hE with ⟨m, r, hmr⟩
      have hmr1 : (2 : ℝ) ^ m * semiConj hF (x + 1) = y₀ + ((r + (2 : ℤ) ^ m : ℤ) : ℝ) := by
        have hsc : semiConj hF (x + 1) = semiConj hF x + 1 := by
          simpa using semiConj_add_int hF 1 x
        rw [hsc]; push_cast; linarith
      rw [hΦ_E hmr, hΦ_E hmr1]
      have hF1 : F^[m] (x + 1) - ((r + (2 : ℤ) ^ m : ℤ) : ℝ) = F^[m] x - r := by
        have := F_iter_add_int hF m 1 x
        push_cast at this ⊢; linarith
      rw [hF1]
      apply (strictMono_iterate (F_strictMono hG) m).injective
      rw [hG_inv_iter m]
      have := F_iter_add_int hG m 1 (eG.symm^[m] (φ₀ (F^[m] x - r) + r))
      push_cast at this ⊢
      rw [this, hG_inv_iter m]; ring
    · have hE1 : semiConj hF (x + 1) ∉ grandOrbit y₀ := by
        rintro ⟨m, r, h⟩
        apply hE
        refine ⟨m, r - (2 : ℤ) ^ m, ?_⟩
        have hsc : semiConj hF (x + 1) = semiConj hF x + 1 := by
          simpa using semiConj_add_int hF 1 x
        rw [hsc] at h; push_cast; linarith
      have hsc : semiConj hF (x + 1) = semiConj hF x + (1 : ℤ) := by
        simpa using semiConj_add_int hF 1 x
      rw [hΦ_notE hE, hΦ_notE hE1, hsc, fibMin_add_int hG _ 1]
      push_cast; rfl
  have hΦ_conj : ∀ x : ℝ, Φ (F x) = G (Φ x) := by
    intro x
    by_cases hE : semiConj hF (F x) ∈ grandOrbit y₀
    · rcases hE with ⟨m, r, hmr⟩
      have hmr_x : (2 : ℝ) ^ (m + 1) * semiConj hF x = y₀ + r := by
        rw [semiConj_F hF] at hmr
        rw [pow_succ]; linarith
      rw [hΦ_E hmr, hΦ_E hmr_x]
      have hiter_eq : F^[m + 1] x = F^[m] (F x) := Function.iterate_succ_apply F m x
      rw [hiter_eq]
      have hstep : G (eG.symm^[m + 1] (φ₀ (F^[m] (F x) - r) + r)) =
          eG.symm^[m] (φ₀ (F^[m] (F x) - r) + r) := by
        rw [Function.iterate_succ_apply']
        exact eG.apply_symm_apply _
      exact hstep.symm
    · have hE_x : semiConj hF x ∉ grandOrbit y₀ := by
        intro hx
        rcases hx with ⟨m, r, hmr⟩
        cases m with
        | zero =>
          apply hE
          refine ⟨n - 1, k + (2 : ℤ) ^ n * r, ?_⟩
          rw [semiConj_F hF]
          have hpow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
            rw [← pow_succ, Nat.sub_add_cancel hPf.1]
          simp only [pow_zero, one_mul] at hmr
          push_cast
          calc (2 : ℝ) ^ (n - 1) * (2 * semiConj hF x)
              = ((2 : ℝ) ^ (n - 1) * 2) * (y₀ + r) := by rw [hmr]; ring
            _ = (2 : ℝ) ^ n * y₀ + (2 : ℝ) ^ n * r := by rw [hpow]; ring
            _ = y₀ + (k + (2 : ℝ) ^ n * r) := by linarith
        | succ m =>
          apply hE
          refine ⟨m, r, ?_⟩
          rw [semiConj_F hF]
          rw [pow_succ] at hmr
          linarith
      rw [hΦ_notE hE, hΦ_notE hE_x, semiConj_F hF, F_fibMin hG]
  exact ⟨(StrictMono.orderIsoOfSurjective Φ hΦ_strict hΦ_surj).toHomeomorph, hΦ_add_one, hΦ_conj⟩

end OMA.P_mo_482640_c2

theorem OMA.solution : type_of% @OMA.S_mo_482640_c2.main := by
  intro F G hF hG n k_f k_g x_f x_g hPf hPg hdvd
  rcases hdvd with ⟨q, hq⟩
  have hPg' := OMA.P_mo_482640_c2.attracting_shift hG hPg q hq
  exact OMA.P_mo_482640_c2.conjugacy_same_k hF hG hPf hPg'
