import OMAStatements.S_mo_348620_c3

namespace OMA.P_mo_348620_c3
open OMA.S_mo_348620_c3 Set Filter MeasureTheory
open scoped Topology

lemma part1_birational (a x y : ℂ) (ha : a ^ 3 ≠ -1) (hd : a * x - y + 1 ≠ 0)
    (hc : x ^ 3 + y ^ 3 - 3 * a * x * y = 1) :
    let p := weierstrassP a x y
    let q := weierstrassQ a x y
    q ^ 2 = 4 * p ^ 3 - g₂ a * p - g₃ a ∧
    -(2 * p + a ^ 2 / 2) / (q + a * p - (a ^ 3 + 4) / 12) = x ∧
    (q - a * p + (a ^ 3 + 4) / 12) / (q + a * p - (a ^ 3 + 4) / 12) = y := by
  have ha1 : a ^ 3 + 1 ≠ 0 := by
    intro h
    exact ha (eq_neg_of_add_eq_zero_left h)
  have hden : weierstrassQ a x y + a * weierstrassP a x y - (a ^ 3 + 4) / 12 =
      -2 * (a ^ 3 + 1) / (3 * (a * x - y + 1)) := by
    unfold weierstrassP weierstrassQ
    field_simp [hd]
    ring
  have hden_ne : weierstrassQ a x y + a * weierstrassP a x y - (a ^ 3 + 4) / 12 ≠ 0 := by
    rw [hden]
    exact div_ne_zero (mul_ne_zero (by norm_num) ha1) (mul_ne_zero (by norm_num) hd)
  refine ⟨?_, ?_, ?_⟩
  · unfold weierstrassP weierstrassQ g₂ g₃
    have hdiff :
        (-((a ^ 3 + 1) * (y + 1)) / (3 * (a * x - y + 1))) ^ 2 -
          (4 * ((a ^ 3 + 1) * x / (3 * (a * x - y + 1)) - a ^ 2 / 4) ^ 3 -
            a * (a ^ 3 - 8) / 12 * ((a ^ 3 + 1) * x / (3 * (a * x - y + 1)) - a ^ 2 / 4) -
            (8 - 20 * a ^ 3 - a ^ 6) / 216) =
          -4 * (a ^ 3 + 1) ^ 2 * (x ^ 3 + y ^ 3 - 3 * a * x * y - 1) /
            (27 * (a * x - y + 1) ^ 3) := by
      field_simp [hd]
      ring
    rw [hc, sub_self, mul_zero, zero_div] at hdiff
    exact sub_eq_zero.mp hdiff
  · rw [div_eq_iff hden_ne, hden]
    unfold weierstrassP
    field_simp [hd]
    ring
  · rw [div_eq_iff hden_ne, hden]
    unfold weierstrassP weierstrassQ
    field_simp [hd]
    ring



lemma realCbrt_pow_three (x : ℝ) : (realCbrt x) ^ 3 = x := by
  unfold realCbrt
  split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  · have hnx : 0 ≤ -x := by linarith
    rw [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnx]
    norm_num

lemma odd_pow_three_inj {x y : ℝ} (h : x ^ 3 = y ^ 3) : x = y := by
  have h1 : (x - y) * ((x + y / 2) ^ 2 + 3 / 4 * y ^ 2) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h1 with hxy | hq
  · exact sub_eq_zero.mp hxy
  · have hy : y = 0 := by nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
    have hx : x = 0 := by nlinarith [sq_nonneg (x + y / 2), hy]
    rw [hx, hy]

lemma realCbrt_eq_iff {x y : ℝ} : realCbrt x = y ↔ y ^ 3 = x := by
  constructor
  · intro h; rw [← h, realCbrt_pow_three]
  · intro h; exact odd_pow_three_inj (by rw [realCbrt_pow_three, h])

lemma realCbrt_zero : realCbrt 0 = 0 :=
  realCbrt_eq_iff.mpr (by norm_num)

lemma realCbrt_one : realCbrt 1 = 1 :=
  realCbrt_eq_iff.mpr (by norm_num)

lemma realCbrt_mul (x y : ℝ) : realCbrt (x * y) = realCbrt x * realCbrt y :=
  realCbrt_eq_iff.mpr (by rw [mul_pow, realCbrt_pow_three, realCbrt_pow_three])

lemma continuous_realCbrt : Continuous realCbrt := by
  have h1 : Continuous (fun x : ℝ => x ^ ((1 : ℝ) / 3)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  have h2 : Continuous (fun x : ℝ => -((-x) ^ ((1 : ℝ) / 3))) :=
    ((continuous_neg.rpow_const (fun _ => Or.inr (by norm_num)))).neg
  refine Continuous.if_le h1 h2 continuous_const continuous_id ?_
  intro x hx
  have hx0 : x = 0 := hx.symm
  subst hx0
  simp

lemma dixonY_zero (a : ℝ) : dixonY a 0 = 1 := by
  unfold dixonY
  simp [realCbrt_one, realCbrt_zero]

lemma dixonY_curve (a z : ℝ) : z ^ 3 + (dixonY a z) ^ 3 - 3 * a * z * dixonY a z = 1 := by
  unfold dixonY
  dsimp only
  split_ifs with hΔ
  · set u := realCbrt ((1 - z ^ 3 + Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2)
    set v := realCbrt ((1 - z ^ 3 - Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2)
    have hu : u ^ 3 = (1 - z ^ 3 + Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2 :=
      realCbrt_pow_three _
    have hv : v ^ 3 = (1 - z ^ 3 - Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2 :=
      realCbrt_pow_three _
    have huv3 : (u * v) ^ 3 = (a * z) ^ 3 := by
      rw [mul_pow, hu, hv]
      have hs := Real.sq_sqrt hΔ
      linear_combination -hs / 4
    have huv : u * v = a * z := odd_pow_three_inj huv3
    linear_combination hu + hv + 3 * (u + v) * huv
  · have hΔ' : (1 - z ^ 3) ^ 2 < 4 * (a * z) ^ 3 := sub_lt_zero.mp (not_le.mp hΔ)
    have haz3 : 0 < 4 * (a * z) ^ 3 := lt_of_le_of_lt (sq_nonneg _) hΔ'
    have haz : 0 < a * z := by
      by_contra h
      have hle : a * z ≤ 0 := not_lt.mp h
      have : (a * z) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (a * z)]
      linarith
    set r := Real.sqrt (a * z)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr haz
    have hr2 : r ^ 2 = a * z := Real.sq_sqrt haz.le
    have hr6 : 4 * r ^ 6 = 4 * (a * z) ^ 3 := by
      calc 4 * r ^ 6 = 4 * (r ^ 2) ^ 3 := by ring
        _ = 4 * (a * z) ^ 3 := by rw [hr2]
    have harg_sq : ((1 - z ^ 3) / (2 * r ^ 3)) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity)]
      nlinarith [hr6]
    have harg_le : |(1 - z ^ 3) / (2 * r ^ 3)| ≤ 1 := by
      have h1 : ((1 - z ^ 3) / (2 * r ^ 3)) ^ 2 ≤ 1 ^ 2 := by nlinarith
      exact abs_le_of_sq_le_sq h1 (by norm_num)
    have harg_mem := abs_le.mp harg_le
    set θ := Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) / 3
    have hcos3 : Real.cos (3 * θ) = (1 - z ^ 3) / (2 * r ^ 3) := by
      rw [show 3 * θ = Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) by ring]
      exact Real.cos_arccos harg_mem.1 harg_mem.2
    have htri := Real.cos_three_mul θ
    have hval : 2 * r ^ 3 * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) = 1 - z ^ 3 := by
      rw [← htri, hcos3]
      field_simp [hr_pos.ne']
    calc z ^ 3 + (2 * r * Real.cos θ) ^ 3 - 3 * a * z * (2 * r * Real.cos θ)
        = z ^ 3 + 2 * r ^ 3 * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) +
            6 * r * Real.cos θ * (r ^ 2 - a * z) := by ring
      _ = z ^ 3 + (1 - z ^ 3) + 6 * r * Real.cos θ * 0 := by rw [hval, hr2, sub_self]
      _ = 1 := by ring

lemma dixonY_denom_nonneg (a z : ℝ) : 0 ≤ (dixonY a z) ^ 2 - a * z := by
  unfold dixonY
  dsimp only
  split_ifs with hΔ
  · set u := realCbrt ((1 - z ^ 3 + Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2)
    set v := realCbrt ((1 - z ^ 3 - Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2)
    have hu : u ^ 3 = (1 - z ^ 3 + Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2 :=
      realCbrt_pow_three _
    have hv : v ^ 3 = (1 - z ^ 3 - Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2 :=
      realCbrt_pow_three _
    have huv : u * v = a * z := odd_pow_three_inj (by
      rw [mul_pow, hu, hv]
      linear_combination -(Real.sq_sqrt hΔ) / 4)
    nlinarith [sq_nonneg (u + v / 2), sq_nonneg v, huv]
  · have hΔ' : (1 - z ^ 3) ^ 2 < 4 * (a * z) ^ 3 := sub_lt_zero.mp (not_le.mp hΔ)
    have haz : 0 < a * z := by
      by_contra h
      have hle : a * z ≤ 0 := not_lt.mp h
      have : (a * z) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (a * z)]
      nlinarith [sq_nonneg (1 - z ^ 3)]
    set r := Real.sqrt (a * z)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr haz
    have hr2 : r ^ 2 = a * z := Real.sq_sqrt haz.le
    have hr6 : 4 * r ^ 6 = 4 * (a * z) ^ 3 := by
      calc 4 * r ^ 6 = 4 * (r ^ 2) ^ 3 := by ring
        _ = 4 * (a * z) ^ 3 := by rw [hr2]
    have h2r3 : 0 < 2 * r ^ 3 := by positivity
    have harg_lt : -1 < (1 - z ^ 3) / (2 * r ^ 3) := by
      rw [lt_div_iff₀ h2r3]
      by_contra hle
      have h1 : 1 - z ^ 3 ≤ -(2 * r ^ 3) := by linarith [not_lt.mp hle]
      have h2 : (2 * r ^ 3) ^ 2 ≤ (1 - z ^ 3) ^ 2 := by nlinarith
      nlinarith [hr6]
    have harg_le1 : (1 - z ^ 3) / (2 * r ^ 3) ≤ 1 := by
      rw [div_le_one h2r3]
      by_contra hgt
      have h1 : 2 * r ^ 3 < 1 - z ^ 3 := not_le.mp hgt
      have h2 : (2 * r ^ 3) ^ 2 < (1 - z ^ 3) ^ 2 := by nlinarith
      nlinarith [hr6]
    have harccos_lt : Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) < Real.pi := by
      rw [← Real.arccos_neg_one]
      exact Real.arccos_lt_arccos (le_refl _) harg_lt harg_le1
    have hθ_nonneg : 0 ≤ Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) / 3 :=
      div_nonneg (Real.arccos_nonneg _) (by norm_num)
    have hθ_lt : Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) / 3 < Real.pi / 3 := by linarith
    have hcos_gt : (1 : ℝ) / 2 < Real.cos (Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) / 3) := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hθ_nonneg, by linarith [Real.pi_pos]⟩)
        (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) hθ_lt
    have hgt : r < 2 * r * Real.cos (Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) / 3) := by
      nlinarith [hr_pos, hcos_gt]
    nlinarith [hr2, hr_pos, hgt]

lemma dixonY_denom_pos (a z : ℝ) (h : ¬ (a = 0 ∧ z = 1)) : 0 < (dixonY a z) ^ 2 - a * z := by
  have hnn := dixonY_denom_nonneg a z
  rcases lt_or_eq_of_le hnn with hlt | heq
  · exact hlt
  · exfalso
    unfold dixonY at heq
    dsimp only at heq
    split_ifs at heq with hΔ
    · set u := realCbrt ((1 - z ^ 3 + Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2)
      set v := realCbrt ((1 - z ^ 3 - Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2)
      have hu : u ^ 3 = (1 - z ^ 3 + Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2 :=
        realCbrt_pow_three _
      have hv : v ^ 3 = (1 - z ^ 3 - Real.sqrt ((1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3)) / 2 :=
        realCbrt_pow_three _
      have huv : u * v = a * z := odd_pow_three_inj (by
        rw [mul_pow, hu, hv]
        linear_combination -(Real.sq_sqrt hΔ) / 4)
      have hv0 : v = 0 := by nlinarith [sq_nonneg (u + v / 2), sq_nonneg v, huv]
      have hu0 : u = 0 := by nlinarith [sq_nonneg (u + v / 2), hv0, huv]
      rw [hu0] at hu
      rw [hv0] at hv
      have hz1 : z = 1 := odd_pow_three_inj (by norm_num at hu hv; linarith)
      have ha0 : a = 0 := by
        have : a * 1 = 0 := by rw [← hz1, ← huv, hu0, zero_mul]
        linarith
      exact h ⟨ha0, hz1⟩
    · have hΔ' : (1 - z ^ 3) ^ 2 < 4 * (a * z) ^ 3 := sub_lt_zero.mp (not_le.mp hΔ)
      have haz : 0 < a * z := by
        by_contra hc
        have hle : a * z ≤ 0 := not_lt.mp hc
        have : (a * z) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (a * z)]
        nlinarith [sq_nonneg (1 - z ^ 3)]
      set r := Real.sqrt (a * z)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr haz
      have hr2 : r ^ 2 = a * z := Real.sq_sqrt haz.le
      have hr6 : 4 * r ^ 6 = 4 * (a * z) ^ 3 := by
        calc 4 * r ^ 6 = 4 * (r ^ 2) ^ 3 := by ring
          _ = 4 * (a * z) ^ 3 := by rw [hr2]
      have h2r3 : 0 < 2 * r ^ 3 := by positivity
      have harg_lt : -1 < (1 - z ^ 3) / (2 * r ^ 3) := by
        rw [lt_div_iff₀ h2r3]
        by_contra hle
        have h1 : 1 - z ^ 3 ≤ -(2 * r ^ 3) := by linarith [not_lt.mp hle]
        have h2 : (2 * r ^ 3) ^ 2 ≤ (1 - z ^ 3) ^ 2 := by nlinarith
        nlinarith [hr6]
      have harg_le1 : (1 - z ^ 3) / (2 * r ^ 3) ≤ 1 := by
        rw [div_le_one h2r3]
        by_contra hgt
        have h1 : 2 * r ^ 3 < 1 - z ^ 3 := not_le.mp hgt
        have h2 : (2 * r ^ 3) ^ 2 < (1 - z ^ 3) ^ 2 := by nlinarith
        nlinarith [hr6]
      have harccos_lt : Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) < Real.pi := by
        rw [← Real.arccos_neg_one]
        exact Real.arccos_lt_arccos (le_refl _) harg_lt harg_le1
      have hθ_nonneg : 0 ≤ Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) / 3 :=
        div_nonneg (Real.arccos_nonneg _) (by norm_num)
      have hθ_lt : Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) / 3 < Real.pi / 3 := by linarith
      have hcos_gt : (1 : ℝ) / 2 < Real.cos (Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) / 3) := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hθ_nonneg, by linarith [Real.pi_pos]⟩)
          (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) hθ_lt
      have hgt : r < 2 * r * Real.cos (Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) / 3) := by
        nlinarith [hr_pos, hcos_gt]
      nlinarith [hr2, hr_pos, hgt]

lemma dixonZMax_gt_one {a : ℝ} (ha : 0 < a) : 1 < dixonZMax a := by
  unfold dixonZMax
  have h1 : 1 < a ^ ((3 : ℝ) / 2) + Real.sqrt (a ^ 3 + 1) := by
    have hp : 0 < a ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos ha _
    have hs : 1 < Real.sqrt (a ^ 3 + 1) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith [pow_pos ha 3]
    linarith
  exact Real.one_lt_rpow h1 (by norm_num)

lemma one_sub_cube_pos_of_disc_eq_zero {a z : ℝ} (hdom : a ≤ 0 ∨ z < dixonZMax a)
    (ha : a ≠ 0) (hΔ : (1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3 = 0) :
    0 < 1 - z ^ 3 ∧ 0 < a * z := by
  have hsq : (1 - z ^ 3) ^ 2 = 4 * (a * z) ^ 3 := sub_eq_zero.mp hΔ
  have haz_nn : 0 ≤ a * z := by
    by_contra h
    have hlt : a * z < 0 := not_le.mp h
    have hsq_pos : 0 < (a * z) ^ 2 := sq_pos_of_neg hlt
    have : (a * z) ^ 3 < 0 := by nlinarith [hlt, hsq_pos]
    nlinarith [sq_nonneg (1 - z ^ 3)]
  have haz_pos : 0 < a * z := by
    rcases lt_or_eq_of_le haz_nn with hlt | heq
    · exact hlt
    · exfalso
      have hz0 : z = 0 := (mul_eq_zero.mp heq.symm).resolve_left ha
      rw [hz0] at hsq
      norm_num at hsq
  refine ⟨?_, haz_pos⟩
  rcases hdom with ha0 | hzmax
  · have hz_le : z ≤ 0 := by nlinarith
    have : z ^ 3 ≤ 0 := by nlinarith [sq_nonneg z]
    linarith
  · by_cases ha_pos : 0 < a
    · have hz_pos : 0 < z := by nlinarith
      set r := Real.sqrt (a * z)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr haz_pos
      have hr2 : r ^ 2 = a * z := Real.sq_sqrt haz_pos.le
      have h32 : z ^ ((3 : ℝ) / 2) < a ^ ((3 : ℝ) / 2) + Real.sqrt (a ^ 3 + 1) := by
        have hbase_nn : 0 ≤ a ^ ((3 : ℝ) / 2) + Real.sqrt (a ^ 3 + 1) := by positivity
        have hlt : z ^ ((3 : ℝ) / 2) < (dixonZMax a) ^ ((3 : ℝ) / 2) :=
          Real.rpow_lt_rpow hz_pos.le hzmax (by norm_num)
        unfold dixonZMax at hlt
        rw [← Real.rpow_mul hbase_nn] at hlt
        norm_num at hlt
        exact hlt
      have hz32_sq : (z ^ ((3 : ℝ) / 2)) ^ 2 = z ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
        norm_num
      have ha32_sq : (a ^ ((3 : ℝ) / 2)) ^ 2 = a ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]
        norm_num
      have hprod : a ^ ((3 : ℝ) / 2) * z ^ ((3 : ℝ) / 2) = r ^ 3 := by
        have h1 : (a ^ ((3 : ℝ) / 2) * z ^ ((3 : ℝ) / 2)) ^ 2 = (r ^ 3) ^ 2 := by
          rw [mul_pow, ha32_sq, hz32_sq, show (r ^ 3) ^ 2 = (r ^ 2) ^ 3 by ring, hr2, mul_pow]
        have hpos1 : 0 ≤ a ^ ((3 : ℝ) / 2) * z ^ ((3 : ℝ) / 2) := by positivity
        have hpos2 : 0 ≤ r ^ 3 := by positivity
        nlinarith [sq_nonneg (a ^ ((3 : ℝ) / 2) * z ^ ((3 : ℝ) / 2) - r ^ 3)]
      have hlt_main : z ^ 3 - 2 * r ^ 3 < 1 := by
        have hsq_lt : (z ^ ((3 : ℝ) / 2) - a ^ ((3 : ℝ) / 2)) ^ 2 < (Real.sqrt (a ^ 3 + 1)) ^ 2 := by
          have hs_pos : 0 < Real.sqrt (a ^ 3 + 1) := Real.sqrt_pos.mpr (by positivity)
          have hlo : -Real.sqrt (a ^ 3 + 1) < z ^ ((3 : ℝ) / 2) - a ^ ((3 : ℝ) / 2) := by
            have : a ^ ((3 : ℝ) / 2) < Real.sqrt (a ^ 3 + 1) := by
              rw [Real.lt_sqrt (by positivity), ha32_sq]
              linarith
            have : 0 < z ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hz_pos _
            linarith
          nlinarith
        rw [Real.sq_sqrt (by positivity)] at hsq_lt
        nlinarith [hz32_sq, ha32_sq, hprod]
      have hsq_r : (1 - z ^ 3) ^ 2 = (2 * r ^ 3) ^ 2 := by
        calc (1 - z ^ 3) ^ 2 = 4 * (a * z) ^ 3 := hsq
          _ = 4 * (r ^ 2) ^ 3 := by rw [hr2]
          _ = (2 * r ^ 3) ^ 2 := by ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_r with hpos | hneg
      · rw [hpos]; positivity
      · linarith
    · have hle : a ≤ 0 := not_lt.mp ha_pos
      have hz_le : z ≤ 0 := by nlinarith
      have : z ^ 3 ≤ 0 := by nlinarith [sq_nonneg z]
      linarith

lemma continuousAt_dixonY {a z : ℝ} (hdom : a ≤ 0 ∨ z < dixonZMax a) :
    ContinuousAt (dixonY a) z := by
  by_cases ha0 : a = 0
  · subst ha0
    have heq : dixonY 0 = fun x => realCbrt (1 - x ^ 3) := by
      ext x
      unfold dixonY
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, sq_nonneg, ↓reduceIte, Real.sqrt_sq_eq_abs]
      by_cases hx : 0 ≤ 1 - x ^ 3
      · rw [abs_of_nonneg hx]
        ring_nf
        simp [realCbrt_zero]
      · rw [abs_of_neg (lt_of_not_ge hx)]
        ring_nf
        simp [realCbrt_zero]
    rw [heq]
    exact (continuous_realCbrt.comp (continuous_const.sub (continuous_pow 3))).continuousAt
  · set Δ : ℝ → ℝ := fun x => (1 - x ^ 3) ^ 2 - 4 * (a * x) ^ 3
    set f₁ : ℝ → ℝ := fun x =>
      realCbrt ((1 - x ^ 3 + Real.sqrt (Δ x)) / 2) +
      realCbrt ((1 - x ^ 3 - Real.sqrt (Δ x)) / 2)
    set f₂ : ℝ → ℝ := fun x =>
      2 * Real.sqrt (a * x) *
        Real.cos (Real.arccos ((1 - x ^ 3) / (2 * (Real.sqrt (a * x)) ^ 3)) / 3)
    have hΔ_cont : Continuous Δ := by unfold Δ; fun_prop
    have hf₁_cont : Continuous f₁ := by
      unfold f₁
      exact (continuous_realCbrt.comp (by fun_prop)).add (continuous_realCbrt.comp (by fun_prop))
    have hdixon : dixonY a = fun x => if 0 ≤ Δ x then f₁ x else f₂ x := rfl
    rw [hdixon]
    rcases lt_trichotomy (Δ z) 0 with hlt | heq | hgt
    · have hev : ∀ᶠ x in 𝓝 z, (if 0 ≤ Δ x then f₁ x else f₂ x) = f₂ x := by
        filter_upwards [(hΔ_cont.continuousAt.eventually (Iio_mem_nhds hlt))] with x hx
        rw [if_neg (not_le.mpr hx)]
      have haz : 0 < a * z := by
        by_contra hc
        have hle : a * z ≤ 0 := not_lt.mp hc
        have : (a * z) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (a * z)]
        nlinarith [sq_nonneg (1 - z ^ 3)]
      have hf₂_cont : ContinuousAt f₂ z := by
        unfold f₂
        have hden : 2 * (Real.sqrt (a * z)) ^ 3 ≠ 0 := by
          have : 0 < Real.sqrt (a * z) := Real.sqrt_pos.mpr haz
          positivity
        fun_prop (disch := assumption)
      exact hf₂_cont.congr (hev.mono fun _ hx => hx.symm)
    · have ⟨h1z, haz⟩ := one_sub_cube_pos_of_disc_eq_zero hdom ha0 heq
      have hf₂_cont : ContinuousAt f₂ z := by
        unfold f₂
        have hden : 2 * (Real.sqrt (a * z)) ^ 3 ≠ 0 := by
          have : 0 < Real.sqrt (a * z) := Real.sqrt_pos.mpr haz
          positivity
        fun_prop (disch := assumption)
      have hagree : f₁ z = f₂ z := by
        set r := Real.sqrt (a * z)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr haz
        have hr2 : r ^ 2 = a * z := Real.sq_sqrt haz.le
        have h1eq : 1 - z ^ 3 = 2 * r ^ 3 := by
          have hsq : (1 - z ^ 3) ^ 2 = (2 * r ^ 3) ^ 2 := by
            have : (1 - z ^ 3) ^ 2 = 4 * (a * z) ^ 3 := sub_eq_zero.mp heq
            calc (1 - z ^ 3) ^ 2 = 4 * (a * z) ^ 3 := this
              _ = 4 * (r ^ 2) ^ 3 := by rw [hr2]
              _ = (2 * r ^ 3) ^ 2 := by ring
          nlinarith [h1z, pow_pos hr_pos 3]
        have hdiv : (1 - z ^ 3) / (2 * r ^ 3) = 1 := by
          rw [h1eq, div_self (by positivity)]
        have hcbrt : realCbrt (r ^ 3) = r := realCbrt_eq_iff.mpr rfl
        unfold f₁ f₂
        simp only [heq, Real.sqrt_zero, add_zero, sub_zero]
        change realCbrt ((1 - z ^ 3) / 2) + realCbrt ((1 - z ^ 3) / 2) =
          2 * r * Real.cos (Real.arccos ((1 - z ^ 3) / (2 * r ^ 3)) / 3)
        rw [hdiv, Real.arccos_one, zero_div, Real.cos_zero, mul_one, h1eq,
          show 2 * r ^ 3 / 2 = r ^ 3 by ring, hcbrt]
        ring
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hf₁_cont.continuousAt ε hε
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp hf₂_cont ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
      rw [if_pos (le_of_eq heq.symm)]
      split_ifs
      · exact h₁ (lt_of_lt_of_le hx (min_le_left _ _))
      · rw [hagree]
        exact h₂ (lt_of_lt_of_le hx (min_le_right _ _))
    · have hev : ∀ᶠ x in 𝓝 z, (if 0 ≤ Δ x then f₁ x else f₂ x) = f₁ x := by
        filter_upwards [(hΔ_cont.continuousAt.eventually (Ioi_mem_nhds hgt))] with x hx
        rw [if_pos hx.le]
      exact hf₁_cont.continuousAt.congr (hev.mono fun _ hx => hx.symm)

lemma dixonY_unique {a z : ℝ} (hdom : a ≤ 0 ∨ z < dixonZMax a)
    (y : ℝ → ℝ) (hy0 : y 0 = 1) (hyc : ContinuousOn y (uIcc 0 z))
    (hycur : ∀ x ∈ uIcc 0 z, x ^ 3 + (y x) ^ 3 - 3 * a * x * y x = 1) :
    ∀ x ∈ uIcc 0 z, y x = dixonY a x := by
  by_cases ha0 : a = 0
  · subst ha0
    intro x hx
    have h1 := hycur x hx
    have h2 := dixonY_curve 0 x
    apply odd_pow_three_inj
    linear_combination h1 - h2
  · have hcont_d : ContinuousOn (dixonY a) (uIcc 0 z) := by
      intro x hx
      refine (continuousAt_dixonY ?_).continuousWithinAt
      by_cases hap : 0 < a
      · right
        have hz : z < dixonZMax a := hdom.resolve_left (not_le.mpr hap)
        have h1 : 0 < dixonZMax a := by linarith [dixonZMax_gt_one hap]
        have hxle : x ≤ max 0 z := (Set.mem_uIcc.mp hx).elim (fun h => le_trans h.2 (le_max_right _ _))
          (fun h => le_trans h.2 (le_max_left _ _))
        exact lt_of_le_of_lt hxle (max_lt h1 hz)
      · exact Or.inl (not_lt.mp hap)
    let S := {x ∈ uIcc 0 z | y x = dixonY a x}
    let T := {x ∈ uIcc 0 z | y x ≠ dixonY a x}
    have hclosed_uIcc : IsClosed (uIcc (0 : ℝ) z) := isClosed_Icc
    have hS_closed : IsClosed S := by
      have h1 : S = uIcc 0 z ∩ {x | y x - dixonY a x = 0} := by
        ext x; simp [S, sub_eq_zero]
      rw [h1]
      exact (hyc.sub hcont_d).preimage_isClosed_of_isClosed hclosed_uIcc isClosed_singleton
    have hT_closed : IsClosed T := by
      let q : ℝ → ℝ := fun x => (y x) ^ 2 + y x * dixonY a x + (dixonY a x) ^ 2 - 3 * a * x
      have hq_cont : ContinuousOn q (uIcc 0 z) := by
        unfold q
        exact (((hyc.pow 2).add (hyc.mul hcont_d)).add (hcont_d.pow 2)).sub
          ((continuousOn_const.mul continuousOn_id))
      have hTeq : T = uIcc 0 z ∩ {x | q x = 0} := by
        ext x
        constructor
        · rintro ⟨hx, hne⟩
          refine ⟨hx, ?_⟩
          have h1 := hycur x hx
          have h2 := dixonY_curve a x
          have hfac : (y x - dixonY a x) * q x = 0 := by
            unfold q; linear_combination h1 - h2
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
        · rintro ⟨hx, hq0⟩
          refine ⟨hx, ?_⟩
          intro heq
          have hq0' : q x = 0 := hq0
          have hpos : 0 < (dixonY a x) ^ 2 - a * x :=
            dixonY_denom_pos a x (fun ⟨h, _⟩ => ha0 h)
          have hqval : q x = 3 * ((dixonY a x) ^ 2 - a * x) := by
            unfold q; rw [heq]; ring
          linarith
      rw [hTeq]
      exact hq_cont.preimage_isClosed_of_isClosed hclosed_uIcc isClosed_singleton
    have hsub : uIcc 0 z ⊆ S ∪ T := by
      intro x hx
      by_cases h : y x = dixonY a x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    have h0S : (0 : ℝ) ∈ S := ⟨Set.left_mem_uIcc, by rw [hy0, dixonY_zero]⟩
    intro x hx
    by_contra hne
    have hnonempty := isPreconnected_closed_iff.mp isPreconnected_uIcc S T hS_closed hT_closed hsub
      ⟨0, Set.left_mem_uIcc, h0S⟩ ⟨x, hx, hx, hne⟩
    obtain ⟨c, _, hcS, hcT⟩ := hnonempty
    exact hcT.2 hcS.2

lemma part2_explicit (a z : ℝ) (hdom : a ≤ 0 ∨ z < dixonZMax a) :
    dixonY a 0 = 1 ∧
    z ^ 3 + (dixonY a z) ^ 3 - 3 * a * z * dixonY a z = 1 ∧
    0 ≤ (dixonY a z) ^ 2 - a * z ∧
    (¬ (a = 0 ∧ z = 1) → 0 < (dixonY a z) ^ 2 - a * z) ∧
    (∀ y : ℝ → ℝ, y 0 = 1 → ContinuousOn y (uIcc 0 z) →
      (∀ x ∈ uIcc 0 z, x ^ 3 + (y x) ^ 3 - 3 * a * x * y x = 1) →
      ∀ x ∈ uIcc 0 z, y x = dixonY a x) :=
  ⟨dixonY_zero a, dixonY_curve a z, dixonY_denom_nonneg a z, dixonY_denom_pos a z,
    dixonY_unique hdom⟩



lemma dixonY_neg_one (x : ℝ) : dixonY (-1) x = 1 - x := by
  have h := dixonY_unique (a := -1) (z := x) (Or.inl (by norm_num)) (fun t => 1 - t)
    (by norm_num) (continuous_const.sub continuous_id).continuousOn
    (fun t _ => by ring) x Set.right_mem_uIcc
  exact h.symm

lemma part3_neg_one (z : ℝ) :
    (∫ x in (0 : ℝ)..z, 1 / ((dixonY (-1) x) ^ 2 - (-1) * x)) =
      2 / Real.sqrt 3 * (Real.arctan ((2 * z - 1) / Real.sqrt 3) + Real.pi / 6) := by
  have hcongr : (∫ x in (0 : ℝ)..z, 1 / ((dixonY (-1) x) ^ 2 - (-1) * x)) =
      ∫ x in (0 : ℝ)..z, 1 / (x ^ 2 - x + 1) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [dixonY_neg_one]
    ring_nf
  rw [hcongr]
  let F : ℝ → ℝ := fun x =>
    2 / Real.sqrt 3 * (Real.arctan ((2 * x - 1) / Real.sqrt 3) + Real.pi / 6)
  have hF0 : F 0 = 0 := by
    unfold F
    have h1 : (2 * (0 : ℝ) - 1) / Real.sqrt 3 = -((Real.sqrt 3)⁻¹) := by ring
    rw [h1, Real.arctan_neg, Real.arctan_inv_sqrt_three]
    ring
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) z, HasDerivAt F (1 / (x ^ 2 - x + 1)) x := by
    intro x _
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hlin : HasDerivAt (fun t : ℝ => (2 * t - 1) / Real.sqrt 3) (2 / Real.sqrt 3) x := by
      have h := (((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1).div_const (Real.sqrt 3)
      simpa using h
    have hatan := (Real.hasDerivAt_arctan ((2 * x - 1) / Real.sqrt 3)).comp x hlin
    have hF := (hatan.add_const (Real.pi / 6)).const_mul (2 / Real.sqrt 3)
    refine hF.congr_deriv ?_
    have hden1 : 1 + ((2 * x - 1) / Real.sqrt 3) ^ 2 = 4 * (x ^ 2 - x + 1) / 3 := by
      rw [div_pow, h3]; ring
    rw [hden1, one_div_div]
    have h1 : 2 / Real.sqrt 3 * (3 / (4 * (x ^ 2 - x + 1)) * (2 / Real.sqrt 3)) =
        4 * (Real.sqrt 3)⁻¹ ^ 2 * (3 * (4 * (x ^ 2 - x + 1))⁻¹) := by
      simp only [div_eq_mul_inv]
      ring
    rw [h1, inv_pow, h3, mul_inv_rev, div_eq_mul_inv]
    ring
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (x ^ 2 - x + 1)) volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (by fun_prop)
    intro x _
    nlinarith [sq_nonneg (x - 1 / 2)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hF0, sub_zero]

lemma dixonY_hasDerivAt {a x : ℝ} (hdom : a ≤ 0 ∨ x < dixonZMax a) (hreg : ¬ (a = 0 ∧ x = 1)) :
    HasDerivAt (dixonY a) (-((x ^ 2 - a * dixonY a x) / ((dixonY a x) ^ 2 - a * x))) x := by
  have hcont : ContinuousAt (dixonY a) x := continuousAt_dixonY hdom
  have hden_pos : 0 < (dixonY a x) ^ 2 - a * x := dixonY_denom_pos a x hreg
  have hden_ne : (dixonY a x) ^ 2 - a * x ≠ 0 := hden_pos.ne'
  rw [hasDerivAt_iff_tendsto_slope]
  let Q : ℝ → ℝ := fun t => (dixonY a t) ^ 2 + dixonY a t * dixonY a x + (dixonY a x) ^ 2 - 3 * a * t
  let P : ℝ → ℝ := fun t => -(t ^ 2 + t * x + x ^ 2 - 3 * a * dixonY a x)
  have hQ_tend : Tendsto Q (𝓝[≠] x) (𝓝 (3 * ((dixonY a x) ^ 2 - a * x))) := by
    have h1 : Tendsto (dixonY a) (𝓝[≠] x) (𝓝 (dixonY a x)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => t) (𝓝[≠] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h : Tendsto Q (𝓝[≠] x)
        (𝓝 ((dixonY a x) ^ 2 + dixonY a x * dixonY a x + (dixonY a x) ^ 2 - 3 * a * x)) :=
      (((h1.pow 2).add (h1.mul (tendsto_const_nhds (x := dixonY a x)))).add
        (tendsto_const_nhds (x := (dixonY a x) ^ 2))).sub (h2.const_mul (3 * a))
    convert h using 2
    ring
  have hP_tend : Tendsto P (𝓝[≠] x) (𝓝 (-(3 * (x ^ 2 - a * dixonY a x)))) := by
    have h2 : Tendsto (fun t : ℝ => t) (𝓝[≠] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h : Tendsto P (𝓝[≠] x) (𝓝 (-(x ^ 2 + x * x + x ^ 2 - 3 * a * dixonY a x))) :=
      ((((h2.pow 2).add (h2.mul (tendsto_const_nhds (x := x)))).add
        (tendsto_const_nhds (x := x ^ 2))).sub
        (tendsto_const_nhds (x := 3 * a * dixonY a x))).neg
    convert h using 2
    ring
  have hQ_ne : ∀ᶠ t in 𝓝[≠] x, Q t ≠ 0 := hQ_tend.eventually_ne (mul_ne_zero (by norm_num) hden_ne)
  have hdiv : Tendsto (fun t => P t / Q t) (𝓝[≠] x)
      (𝓝 (-(3 * (x ^ 2 - a * dixonY a x)) / (3 * ((dixonY a x) ^ 2 - a * x)))) :=
    hP_tend.div hQ_tend (mul_ne_zero (by norm_num) hden_ne)
  have heq_lim : -(3 * (x ^ 2 - a * dixonY a x)) / (3 * ((dixonY a x) ^ 2 - a * x)) =
      -((x ^ 2 - a * dixonY a x) / ((dixonY a x) ^ 2 - a * x)) := by
    field_simp [hden_ne]
  rw [heq_lim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hQ_ne, self_mem_nhdsWithin] with t hQt htne
  have hsub : t - x ≠ 0 := sub_ne_zero.mpr htne
  have hc1 := dixonY_curve a t
  have hc2 := dixonY_curve a x
  have hid : (dixonY a t - dixonY a x) * Q t = (t - x) * P t := by
    unfold Q P; linear_combination hc1 - hc2
  rw [slope_def_field]
  field_simp [hQt, hsub]
  linarith [hid]

lemma dixon_del_ne_zero {a x : ℝ} (ha : a ≠ -1) (hx : x ≠ 0) :
    a * x - dixonY a x + 1 ≠ 0 := by
  intro h
  have hy : dixonY a x = a * x + 1 := by linarith
  have hc := dixonY_curve a x
  rw [hy] at hc
  have hfac : (a ^ 3 + 1) * x ^ 3 = 0 := by linear_combination hc
  rcases mul_eq_zero.mp hfac with ha3 | hx3
  · have : a ^ 3 = (-1 : ℝ) ^ 3 := by linarith
    exact ha (odd_pow_three_inj this)
  · exact hx (eq_zero_of_pow_eq_zero hx3)

lemma dixonW_curve_sq {a x : ℝ} (ha : a ≠ -1) (hx : x ≠ 0) :
    (weierstrassQ a x (dixonY a x)) ^ 2 =
      4 * (dixonW a x) ^ 3 - g₂ a * dixonW a x - g₃ a := by
  have hd := dixon_del_ne_zero ha hx
  have hc := dixonY_curve a x
  have hdiff : (weierstrassQ a x (dixonY a x)) ^ 2 -
      (4 * (dixonW a x) ^ 3 - g₂ a * dixonW a x - g₃ a) =
      -4 * (a ^ 3 + 1) ^ 2 * (x ^ 3 + (dixonY a x) ^ 3 - 3 * a * x * dixonY a x - 1) /
        (27 * (a * x - dixonY a x + 1) ^ 3) := by
    unfold dixonW weierstrassP weierstrassQ g₂ g₃
    field_simp [hd]
    ring
  rw [hc, sub_self, mul_zero, zero_div] at hdiff
  exact sub_eq_zero.mp hdiff

lemma dixonW_hasDerivAt {a x : ℝ} (ha : a ≠ -1) (hx : x ≠ 0)
    (hdom : a ≤ 0 ∨ x < dixonZMax a) (hreg : ¬ (a = 0 ∧ x = 1)) :
    HasDerivAt (dixonW a) (weierstrassQ a x (dixonY a x) / ((dixonY a x) ^ 2 - a * x)) x := by
  have hd := dixon_del_ne_zero ha hx
  have hden_ne : (dixonY a x) ^ 2 - a * x ≠ 0 := (dixonY_denom_pos a x hreg).ne'
  have hy := dixonY_hasDerivAt hdom hreg
  have hnum : HasDerivAt (fun t => (a ^ 3 + 1) * t) (a ^ 3 + 1) x := by
    simpa using (hasDerivAt_id x).const_mul (a ^ 3 + 1)
  have hdm : HasDerivAt (fun t => 3 * (a * t - dixonY a t + 1))
      (3 * (a - -((x ^ 2 - a * dixonY a x) / ((dixonY a x) ^ 2 - a * x)))) x := by
    have h1 : HasDerivAt (fun t => a * t) a x := by simpa using (hasDerivAt_id x).const_mul a
    exact (((h1.sub hy).add_const 1).const_mul 3)
  have hw := (hnum.div hdm (mul_ne_zero (by norm_num) hd)).sub_const (a ^ 2 / 4)
  refine hw.congr_deriv ?_
  unfold weierstrassQ
  have hc := dixonY_curve a x
  field_simp [hd, hden_ne]
  linear_combination -(a ^ 3 + 1) * hc

lemma dixon_ratio_tendsto_one {a : ℝ} (ha : a ≠ -1) :
    Tendsto (fun x : ℝ => (a ^ 3 + 1) * x ^ 3 / (3 * (a * x - dixonY a x + 1))) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hdom0 : a ≤ 0 ∨ (0 : ℝ) < dixonZMax a := by
    by_cases hap : 0 < a
    · exact Or.inr (by linarith [dixonZMax_gt_one hap])
    · exact Or.inl (not_lt.mp hap)
  have hcy0 : Tendsto (dixonY a) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    rw [← dixonY_zero a]
    exact (continuousAt_dixonY hdom0).tendsto.mono_left nhdsWithin_le_nhds
  have hcx0 : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdel0 : Tendsto (fun x : ℝ => a * x - dixonY a x + 1) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := ((hcx0.const_mul a).sub hcy0).add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h
  let B : ℝ → ℝ := fun x =>
    3 * ((a * x + 1) ^ 2 - a * x) -
      3 * (a * x - dixonY a x + 1) * (a * x + 1) + (a * x - dixonY a x + 1) ^ 2
  have hB_tend : Tendsto B (𝓝[≠] (0 : ℝ)) (𝓝 3) := by
    have h1 : Tendsto (fun x : ℝ => a * x + 1) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      simpa using (hcx0.const_mul a).add tendsto_const_nhds
    have h2 : Tendsto (fun x : ℝ => a * x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using hcx0.const_mul a
    have h := ((((h1.pow 2).sub h2).const_mul 3).sub ((hdel0.const_mul 3).mul h1)).add (hdel0.pow 2)
    simpa [B] using h
  have hev : (fun x : ℝ => (a ^ 3 + 1) * x ^ 3 / (3 * (a * x - dixonY a x + 1))) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun x => B x / 3 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hdx := dixon_del_ne_zero ha hx
    have hcx := dixonY_curve a x
    have hid : (a ^ 3 + 1) * x ^ 3 = (a * x - dixonY a x + 1) * B x := by
      unfold B; linear_combination hcx
    rw [hid]
    field_simp [hdx]
  have hdiv : Tendsto (fun x => B x / 3) (𝓝[≠] (0 : ℝ)) (𝓝 (3 / 3)) := hB_tend.div_const 3
  simpa using hdiv.congr' hev.symm

lemma dixonW_tendsto_atTop {a : ℝ} (ha : a ≠ -1) :
    Tendsto (dixonW a) (𝓝[≠] (0 : ℝ)) atTop := by
  have hrat := dixon_ratio_tendsto_one ha
  have hx2 : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h0.pow 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sq_pos_of_ne_zero hx
  have hinv : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) (𝓝[≠] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hx2
  have hprod : Tendsto (fun x : ℝ =>
      ((a ^ 3 + 1) * x ^ 3 / (3 * (a * x - dixonY a x + 1))) * (x ^ 2)⁻¹) (𝓝[≠] (0 : ℝ)) atTop :=
    hrat.pos_mul_atTop (by norm_num) hinv
  have hsub : Tendsto (fun x : ℝ =>
      ((a ^ 3 + 1) * x ^ 3 / (3 * (a * x - dixonY a x + 1))) * (x ^ 2)⁻¹ - a ^ 2 / 4)
      (𝓝[≠] (0 : ℝ)) atTop :=
    hprod.atTop_add (tendsto_const_nhds (x := -(a ^ 2 / 4)))
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold dixonW weierstrassP
  field_simp [hx]

lemma dixonY_pos_of_nonpos (a : ℝ) {x : ℝ} (hx : x ≤ 0) : 0 < dixonY a x := by
  by_contra hle
  have hyle : dixonY a x ≤ 0 := not_lt.mp hle
  have hcont : ContinuousOn (dixonY a) (Icc x 0) := by
    intro t ht
    refine (continuousAt_dixonY ?_).continuousWithinAt
    by_cases hap : 0 < a
    · exact Or.inr (lt_of_le_of_lt ht.2 (by linarith [dixonZMax_gt_one hap]))
    · exact Or.inl (not_lt.mp hap)
  have h0mem : (0 : ℝ) ∈ Icc (dixonY a x) (dixonY a 0) := ⟨hyle, by rw [dixonY_zero]; norm_num⟩
  obtain ⟨c, hc, hcy0⟩ := intermediate_value_Icc hx hcont h0mem
  have hcur := dixonY_curve a c
  rw [hcy0] at hcur
  have hc3 : c ^ 3 = 1 := by linarith
  have hc1 : c = 1 := odd_pow_three_inj (by simpa using hc3)
  linarith [hc.2]

lemma dixonY_pos_of_pos_a {a x : ℝ} (ha : 0 < a) (hx : x < dixonZMax a) : 0 < dixonY a x := by
  by_cases hx0 : x ≤ 0
  · exact dixonY_pos_of_nonpos a hx0
  · have hxpos : 0 < x := not_le.mp hx0
    by_contra hle
    have hyle : dixonY a x ≤ 0 := not_lt.mp hle
    have hcont : ContinuousOn (dixonY a) (Icc 0 x) :=
      fun t ht => (continuousAt_dixonY (Or.inr (lt_of_le_of_lt ht.2 hx))).continuousWithinAt
    have h0mem : (0 : ℝ) ∈ Icc (dixonY a x) (dixonY a 0) := ⟨hyle, by rw [dixonY_zero]; norm_num⟩
    obtain ⟨c, hc, hcy0⟩ := intermediate_value_Icc' hxpos.le hcont h0mem
    have hcur := dixonY_curve a c
    rw [hcy0] at hcur
    have hc1 : c = 1 := odd_pow_three_inj (by linarith)
    rw [hc1] at hcy0
    
    have hpos1 : 0 < dixonY a 1 := by
      unfold dixonY
      have hΔ : ¬ (0 ≤ (1 - (1 : ℝ) ^ 3) ^ 2 - 4 * (a * 1) ^ 3) := by
        simp; nlinarith [pow_pos ha 3]
      rw [if_neg hΔ]
      have h0 : (1 - (1 : ℝ) ^ 3) / (2 * (Real.sqrt (a * 1)) ^ 3) = 0 := by simp
      rw [h0, Real.arccos_zero, show Real.pi / 2 / 3 = Real.pi / 6 by ring, Real.cos_pi_div_six]
      have : 0 < Real.sqrt (a * 1) := Real.sqrt_pos.mpr (by linarith)
      positivity
    linarith

lemma dixon_ratio_pos_of_pos {a x : ℝ} (ha : a ≠ -1) (hdom : a ≤ 0 ∨ x < dixonZMax a) (hx : 0 < x) :
    0 < (a ^ 3 + 1) / (3 * (a * x - dixonY a x + 1)) := by
  let f : ℝ → ℝ := fun t => (a ^ 3 + 1) / (3 * (a * t - dixonY a t + 1))
  have ha1 : a ^ 3 + 1 ≠ 0 := fun h => ha (odd_pow_three_inj (by linarith))
  have hf_ne : ∀ t ∈ Ioc (0 : ℝ) x, f t ≠ 0 := by
    intro t ht
    unfold f
    exact div_ne_zero ha1 (mul_ne_zero (by norm_num) (dixon_del_ne_zero ha ht.1.ne'))
  have hrat := dixon_ratio_tendsto_one ha
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
    have hle_ne : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne')
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (a ^ 3 + 1) * t ^ 3 / (3 * (a * t - dixonY a t + 1)) :=
      (hrat.mono_left hle_ne).eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    have ht3 : 0 < t ^ 3 := pow_pos htpos 3
    have hEq : (a ^ 3 + 1) * t ^ 3 / (3 * (a * t - dixonY a t + 1)) = f t * t ^ 3 := by
      unfold f; ring
    rw [hEq] at ht
    exact pos_of_mul_pos_left ht ht3.le
  obtain ⟨δ, hδ_pos, hδ_lt, hfδ⟩ : ∃ δ, 0 < δ ∧ δ < x ∧ 0 < f δ := by
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t ∧ t ∈ Ioo (0 : ℝ) x :=
      hev_pos.and (Ioo_mem_nhdsGT hx)
    obtain ⟨δ, h1, h2⟩ := hmem.exists
    exact ⟨δ, h2.1, h2.2, h1⟩
  by_contra hle
  have hf_le : f x ≤ 0 := not_lt.mp hle
  have hcont : ContinuousOn f (Icc δ x) := by
    intro t ht
    have hdom_t : a ≤ 0 ∨ t < dixonZMax a := by
      rcases hdom with ha0 | hxz
      · exact Or.inl ha0
      · exact Or.inr (lt_of_le_of_lt ht.2 hxz)
    have htpos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
    have hdt : 3 * (a * t - dixonY a t + 1) ≠ 0 := mul_ne_zero (by norm_num) (dixon_del_ne_zero ha htpos.ne')
    have hc : ContinuousAt (fun s => 3 * (a * s - dixonY a s + 1)) t :=
      (((continuousAt_const.mul continuousAt_id).sub (continuousAt_dixonY hdom_t)).add continuousAt_const).const_mul 3
    exact (continuousAt_const.div hc hdt).continuousWithinAt
  obtain ⟨c, hc, hfc0⟩ := intermediate_value_Icc' hδ_lt.le hcont ⟨hf_le, hfδ.le⟩
  exact hf_ne c ⟨lt_of_lt_of_le hδ_pos hc.1, hc.2⟩ hfc0

lemma dixon_ratio_neg_of_neg {a x : ℝ} (ha : a ≠ -1) (hx : x < 0) :
    (a ^ 3 + 1) / (3 * (a * x - dixonY a x + 1)) < 0 := by
  let f : ℝ → ℝ := fun t => (a ^ 3 + 1) / (3 * (a * t - dixonY a t + 1))
  have ha1 : a ^ 3 + 1 ≠ 0 := fun h => ha (odd_pow_three_inj (by linarith))
  have hf_ne : ∀ t ∈ Ico x (0 : ℝ), f t ≠ 0 := by
    intro t ht
    unfold f
    exact div_ne_zero ha1 (mul_ne_zero (by norm_num) (dixon_del_ne_zero ha ht.2.ne))
  have hrat := dixon_ratio_tendsto_one ha
  have hev_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), f t < 0 := by
    have hle_ne : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun t ht => ne_of_lt ht)
    have h1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < (a ^ 3 + 1) * t ^ 3 / (3 * (a * t - dixonY a t + 1)) :=
      (hrat.mono_left hle_ne).eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, self_mem_nhdsWithin] with t ht (htneg : t < 0)
    have ht2 : 0 < t ^ 2 := sq_pos_of_neg htneg
    have ht3 : t ^ 3 < 0 := by nlinarith [htneg, ht2]
    have hEq : (a ^ 3 + 1) * t ^ 3 / (3 * (a * t - dixonY a t + 1)) = f t * t ^ 3 := by
      unfold f; ring
    rw [hEq] at ht
    by_contra hge
    nlinarith [not_lt.mp hge]
  obtain ⟨δ, hδ_gt, hδ_neg, hfδ⟩ : ∃ δ, x < δ ∧ δ < 0 ∧ f δ < 0 := by
    have hmem : ∀ᶠ t in 𝓝[<] (0 : ℝ), f t < 0 ∧ t ∈ Ioo x (0 : ℝ) :=
      hev_neg.and (Ioo_mem_nhdsLT hx)
    obtain ⟨δ, h1, h2⟩ := hmem.exists
    exact ⟨δ, h2.1, h2.2, h1⟩
  by_contra hge
  have hf_ge : 0 ≤ f x := not_lt.mp hge
  have hcont : ContinuousOn f (Icc x δ) := by
    intro t ht
    have htneg : t < 0 := lt_of_le_of_lt ht.2 hδ_neg
    have hdom_t : a ≤ 0 ∨ t < dixonZMax a := by
      by_cases hap : 0 < a
      · exact Or.inr (lt_trans htneg (by linarith [dixonZMax_gt_one hap]))
      · exact Or.inl (not_lt.mp hap)
    have hdt : 3 * (a * t - dixonY a t + 1) ≠ 0 := mul_ne_zero (by norm_num) (dixon_del_ne_zero ha htneg.ne)
    have hc : ContinuousAt (fun s => 3 * (a * s - dixonY a s + 1)) t :=
      (((continuousAt_const.mul continuousAt_id).sub (continuousAt_dixonY hdom_t)).add continuousAt_const).const_mul 3
    exact (continuousAt_const.div hc hdt).continuousWithinAt
  obtain ⟨c, hc, hfc0⟩ := intermediate_value_Icc' hδ_gt.le hcont ⟨hfδ.le, hf_ge⟩
  exact hf_ne c ⟨hc.1, lt_of_le_of_lt hc.2 hδ_neg⟩ hfc0

lemma weierstrassQ_pos_of_neg {a x : ℝ} (ha : a ≠ -1) (hx : x < 0) :
    0 < weierstrassQ a x (dixonY a x) := by
  have hrat := dixon_ratio_neg_of_neg ha hx
  have hy := dixonY_pos_of_nonpos a hx.le
  have hEq : weierstrassQ a x (dixonY a x) =
      -((a ^ 3 + 1) / (3 * (a * x - dixonY a x + 1))) * (dixonY a x + 1) := by
    unfold weierstrassQ; ring
  rw [hEq]
  nlinarith

lemma weierstrassQ_neg_of_pos_gt {a x : ℝ} (ha : a ≠ -1) (hdom : a ≤ 0 ∨ x < dixonZMax a)
    (hx : 0 < x) (hy : -1 < dixonY a x) :
    weierstrassQ a x (dixonY a x) < 0 := by
  have hrat := dixon_ratio_pos_of_pos ha hdom hx
  have hEq : weierstrassQ a x (dixonY a x) =
      -((a ^ 3 + 1) / (3 * (a * x - dixonY a x + 1))) * (dixonY a x + 1) := by
    unfold weierstrassQ; ring
  rw [hEq]
  nlinarith

lemma weierstrassQ_pos_of_pos_lt {a x : ℝ} (ha : a ≠ -1) (hdom : a ≤ 0 ∨ x < dixonZMax a)
    (hx : 0 < x) (hy : dixonY a x < -1) :
    0 < weierstrassQ a x (dixonY a x) := by
  have hrat := dixon_ratio_pos_of_pos ha hdom hx
  have hEq : weierstrassQ a x (dixonY a x) =
      -((a ^ 3 + 1) / (3 * (a * x - dixonY a x + 1))) * (dixonY a x + 1) := by
    unfold weierstrassQ; ring
  rw [hEq]
  nlinarith

lemma dixonY_gt_neg_one_of_pos_a {a x : ℝ} (ha : 0 < a) (hx : x < dixonZMax a) :
    -1 < dixonY a x := by
  linarith [dixonY_pos_of_pos_a ha hx]

lemma dixonY_unique_crossing_neg_one {a : ℝ} (ha : a ≤ 0) :
    ∃ x₀ : ℝ, 1 < x₀ ∧ dixonY a x₀ = -1 ∧
      (∀ x, 0 < x → x < x₀ → -1 < dixonY a x) ∧
      (∀ x, x₀ < x → dixonY a x < -1) := by
  let f : ℝ → ℝ := fun x => x ^ 3 + 3 * a * x - 2
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_neg_le : ∀ x ∈ Icc (0 : ℝ) (Real.sqrt (-a)), f x < 0 := by
    intro x hx
    unfold f
    have hx2 : x ^ 2 ≤ -a := by
      have hsq : x ^ 2 ≤ (Real.sqrt (-a)) ^ 2 := by nlinarith [hx.1, hx.2]
      rwa [Real.sq_sqrt (by linarith)] at hsq
    have h1 : x * (x ^ 2 + 3 * a) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hx.1
      linarith
    linarith
  have hf_strictMono : StrictMonoOn f (Ici (Real.sqrt (-a))) := by
    intro x hx y hy hxy
    unfold f
    have hxa_le : Real.sqrt (-a) ≤ x := hx
    have hxa : -a ≤ x ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (-a) := Real.sqrt_nonneg _
      have hsq : (Real.sqrt (-a)) ^ 2 ≤ x ^ 2 := by nlinarith [hnn, hxa_le]
      rwa [Real.sq_sqrt (by linarith)] at hsq
    have hpos : 0 < x ^ 2 + x * y + y ^ 2 + 3 * a := by
      have h1 : 0 ≤ Real.sqrt (-a) := Real.sqrt_nonneg _
      have hx_nn : 0 ≤ x := le_trans h1 hxa_le
      have hy_gt : x < y := hxy
      have hxy_ge : x ^ 2 ≤ x * y := by nlinarith
      have hy2_gt : x ^ 2 < y ^ 2 := by nlinarith
      linarith
    have hdiff : f y - f x = (y - x) * (x ^ 2 + x * y + y ^ 2 + 3 * a) := by
      unfold f; ring
    have : 0 < (y - x) * (x ^ 2 + x * y + y ^ 2 + 3 * a) := mul_pos (sub_pos.mpr hxy) hpos
    linarith
  have hf_top : Tendsto f atTop atTop := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2 + 3 * a) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun x : ℝ => x * (x ^ 2 + 3 * a) - 2) atTop atTop :=
      (tendsto_id.atTop_mul_atTop₀ hsq).atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))
    have hEq : (fun x : ℝ => x * (x ^ 2 + 3 * a) - 2) = f := by ext x; unfold f; ring
    rwa [hEq] at h1
  obtain ⟨M, hM_gt, hM_pos⟩ : ∃ M : ℝ, max 1 (Real.sqrt (-a)) < M ∧ 0 < f M := by
    have hmem : ∀ᶠ x in atTop, 0 < f x ∧ max 1 (Real.sqrt (-a)) < x :=
      (hf_top.eventually (Ioi_mem_atTop (0 : ℝ))).and (Ioi_mem_atTop (max 1 (Real.sqrt (-a))))
    obtain ⟨M, h1, h2⟩ := hmem.exists
    exact ⟨M, h2, h1⟩
  have hf_s_neg : f (Real.sqrt (-a)) < 0 := hf_neg_le (Real.sqrt (-a)) ⟨Real.sqrt_nonneg _, le_refl _⟩
  have hs_le_M : Real.sqrt (-a) ≤ M := le_trans (le_max_right _ _) hM_gt.le
  obtain ⟨x₀, hx₀_mem, hfx₀⟩ := intermediate_value_Icc hs_le_M hf_cont.continuousOn ⟨hf_s_neg.le, hM_pos.le⟩
  have hx₀_gt_s : Real.sqrt (-a) < x₀ := lt_of_le_of_ne hx₀_mem.1 (fun h => by rw [← h] at hfx₀; linarith)
  have hx₀_gt_1 : 1 < x₀ := by
    by_contra hle
    have hx1 : x₀ ≤ 1 := not_lt.mp hle
    have hx0_nn : 0 ≤ x₀ := le_trans (Real.sqrt_nonneg _) hx₀_mem.1
    have : f x₀ < 0 := by
      unfold f
      have : x₀ ^ 3 ≤ 1 := by nlinarith [sq_nonneg x₀]
      have : 3 * a * x₀ ≤ 0 := by nlinarith
      linarith
    linarith
  have hy_eq_neg1_iff : ∀ x > 0, dixonY a x = -1 ↔ x = x₀ := by
    intro x hx
    constructor
    · intro hy
      have hc := dixonY_curve a x
      rw [hy] at hc
      have hfx : f x = 0 := by unfold f; linarith
      have hx_gt_s : Real.sqrt (-a) < x := by
        by_contra hle
        have := hf_neg_le x ⟨hx.le, not_lt.mp hle⟩
        linarith
      rcases lt_trichotomy x x₀ with hlt | heq | hgt
      · exfalso; have := hf_strictMono hx_gt_s.le hx₀_mem.1 hlt; linarith
      · exact heq
      · exfalso; have := hf_strictMono hx₀_mem.1 hx_gt_s.le hgt; linarith
    · intro hxx
      rw [hxx]
      have hc := dixonY_curve a x₀
      have hroot : x₀ ^ 3 + (-1 : ℝ) ^ 3 - 3 * a * x₀ * (-1) = 1 := by
        unfold f at hfx₀; linarith
      have hfac : (dixonY a x₀ - (-1)) * ((dixonY a x₀) ^ 2 - dixonY a x₀ + 1 - 3 * a * x₀) = 0 := by
        linear_combination hc - hroot
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · exfalso
        have hpos : 0 < (dixonY a x₀) ^ 2 - dixonY a x₀ + 1 - 3 * a * x₀ := by
          have : 0 ≤ -3 * a * x₀ := by nlinarith
          nlinarith [sq_nonneg (dixonY a x₀ - 1 / 2)]
        linarith
  have hcont_y : Continuous (dixonY a) :=
    continuous_iff_continuousAt.mpr (fun x => continuousAt_dixonY (Or.inl ha))
  refine ⟨x₀, hx₀_gt_1, (hy_eq_neg1_iff x₀ (by linarith)).mpr rfl, ?_, ?_⟩
  · intro x hx hxx₀
    by_contra hle
    have hyle : dixonY a x ≤ -1 := not_lt.mp hle
    obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc' hx.le hcont_y.continuousOn
      ⟨hyle, by rw [dixonY_zero]; norm_num⟩
    have hc_pos : 0 < c := lt_of_le_of_ne hc.1 (fun h => by rw [← h, dixonY_zero] at hcy; norm_num at hcy)
    have hcx₀ := (hy_eq_neg1_iff c hc_pos).mp hcy
    linarith [hc.2]
  · intro x hxx₀
    
    have hder := dixonY_hasDerivAt (a := a) (x := x₀) (Or.inl ha) (fun ⟨_, h1⟩ => by linarith)
    have hyx₀ : dixonY a x₀ = -1 := (hy_eq_neg1_iff x₀ (by linarith)).mpr rfl
    rw [hyx₀] at hder
    have hslope_neg : -((x₀ ^ 2 - a * -1) / ((-1 : ℝ) ^ 2 - a * x₀)) < 0 := by
      have hnum : 0 < x₀ ^ 2 + a := by
        have hsq : (Real.sqrt (-a)) ^ 2 < x₀ ^ 2 := by nlinarith [Real.sqrt_nonneg (-a), hx₀_gt_s]
        rw [Real.sq_sqrt (by linarith)] at hsq
        linarith
      have hden : 0 < 1 - a * x₀ := by nlinarith
      rw [neg_lt_zero]
      exact div_pos (by linarith) (by linarith)
    have hlt_right : ∃ δ, x₀ < δ ∧ δ < x ∧ dixonY a δ < -1 := by
      have htend := hder.tendsto_slope_zero_right
      have hev := htend.eventually (Iio_mem_nhds hslope_neg)
      have hmem : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          h⁻¹ • (dixonY a (x₀ + h) - dixonY a x₀) < 0 ∧ h ∈ Ioo (0 : ℝ) (x - x₀) :=
        hev.and (Ioo_mem_nhdsGT (sub_pos.mpr hxx₀))
      obtain ⟨h, h1, h2⟩ := hmem.exists
      refine ⟨x₀ + h, by linarith [h2.1], by linarith [h2.2], ?_⟩
      simp only [smul_eq_mul] at h1
      have hdiv_neg : (dixonY a (x₀ + h) - dixonY a x₀) / h < 0 := by
        simpa [div_eq_inv_mul] using h1
      have hnum_neg : dixonY a (x₀ + h) - dixonY a x₀ < 0 := by
        have := mul_neg_of_neg_of_pos hdiv_neg h2.1
        rwa [div_mul_cancel₀ _ h2.1.ne'] at this
      linarith [hyx₀]
    obtain ⟨δ, hδ_gt, hδ_lt, hyδ⟩ := hlt_right
    by_contra hge
    have hyge : -1 ≤ dixonY a x := not_lt.mp hge
    obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc hδ_lt.le hcont_y.continuousOn ⟨hyδ.le, hyge⟩
    have hcx₀ := (hy_eq_neg1_iff c (by linarith [hc.1])).mp hcy
    linarith [hc.1]



lemma dixon_integral_of_weierstrass_antideriv
    {a e₁ : ℝ} (ha : a ≠ -1)
    (he₁_root : 4 * e₁ ^ 3 - g₂ a * e₁ - g₃ a = 0)
    (he₁_pos : ∀ w > e₁, 0 < 4 * w ^ 3 - g₂ a * w - g₃ a)
    (hW_ge : ∀ z : ℝ, a ≤ 0 ∨ z < dixonZMax a → z ≠ 0 → e₁ ≤ dixonW a z)
    (Φ : ℝ → ℝ)
    (hΦ_deriv : ∀ w > e₁, HasDerivAt Φ (-1 / Real.sqrt (4 * w ^ 3 - g₂ a * w - g₃ a)) w)
    (hΦ_cont : ContinuousOn Φ (Ici e₁))
    (hΦ_top : Tendsto Φ atTop (𝓝 0)) :
    (∀ w ≥ e₁, weierstrassInv (g₂ a) (g₃ a) w = Φ w) ∧
    (∀ z : ℝ, a ≤ 0 ∨ z < dixonZMax a → z ≠ 0 →
      (z < 0 → (∫ x in (0 : ℝ)..z, 1 / ((dixonY a x) ^ 2 - a * x)) = -Φ (dixonW a z)) ∧
      (0 < z → -1 ≤ dixonY a z → (∫ x in (0 : ℝ)..z, 1 / ((dixonY a x) ^ 2 - a * x)) = Φ (dixonW a z)) ∧
      (0 < z → dixonY a z < -1 →
        (∫ x in (0 : ℝ)..z, 1 / ((dixonY a x) ^ 2 - a * x)) = 2 * Φ e₁ - Φ (dixonW a z))) := by
  have hWeier : ∀ w ≥ e₁, weierstrassInv (g₂ a) (g₃ a) w = Φ w := by
    intro w hw
    unfold weierstrassInv
    have h1 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg (a := w) (l := 0)
      (g := fun t => -Φ t) (g' := fun t => 1 / Real.sqrt (4 * t ^ 3 - g₂ a * t - g₃ a))
      (hΦ_cont.neg.mono (Ici_subset_Ici.mpr hw) w (le_refl w))
      (fun t ht => (hΦ_deriv t (lt_of_le_of_lt hw ht)).neg.congr_deriv (by ring))
      (fun t ht => by positivity)
      (by simpa using hΦ_top.neg)
    linarith
  have hW_gt_of_ne_neg1 : ∀ x : ℝ, a ≤ 0 ∨ x < dixonZMax a → x ≠ 0 → dixonY a x ≠ -1 → e₁ < dixonW a x := by
    intro x hdom hx hy
    have hge := hW_ge x hdom hx
    refine lt_of_le_of_ne hge ?_
    intro heq
    have hqsq := dixonW_curve_sq ha hx
    rw [← heq, he₁_root] at hqsq
    have hq0 : weierstrassQ a x (dixonY a x) = 0 := sq_eq_zero_iff.mp hqsq
    unfold weierstrassQ at hq0
    have ha1 : a ^ 3 + 1 ≠ 0 := fun h => ha (odd_pow_three_inj (by linarith))
    have hdel := dixon_del_ne_zero ha hx
    have hnum0 : -((a ^ 3 + 1) * (dixonY a x + 1)) = 0 := (div_eq_zero_iff.mp hq0).resolve_right (mul_ne_zero (by norm_num) hdel)
    have : dixonY a x + 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hnum0)).resolve_left ha1
    exact hy (by linarith)
  have hW_eq_of_eq_neg1 : ∀ x : ℝ, a ≤ 0 ∨ x < dixonZMax a → x ≠ 0 → dixonY a x = -1 → dixonW a x = e₁ := by
    intro x hdom hx hy
    have hge := hW_ge x hdom hx
    rcases lt_or_eq_of_le hge with hgt | heq
    · exfalso
      have hqsq := dixonW_curve_sq ha hx
      have hq0 : weierstrassQ a x (dixonY a x) = 0 := by unfold weierstrassQ; rw [hy]; ring
      rw [hq0] at hqsq
      have hpos := he₁_pos (dixonW a x) hgt
      linarith
    · exact heq.symm
  have hΦW_cont_ne : ∀ x : ℝ, a ≤ 0 ∨ x < dixonZMax a → x ≠ 0 →
      ContinuousAt (fun t => Φ (dixonW a t)) x := by
    intro x hdom hx
    have hdel := dixon_del_ne_zero ha hx
    have hW_cont : ContinuousAt (dixonW a) x := by
      unfold dixonW weierstrassP
      have hcy := continuousAt_dixonY hdom
      have hc_den : ContinuousAt (fun t => 3 * (a * t - dixonY a t + 1)) x :=
        (((continuousAt_const.mul continuousAt_id).sub hcy).add continuousAt_const).const_mul 3
      exact (((continuousAt_const.mul continuousAt_id).div hc_den (mul_ne_zero (by norm_num) hdel)).sub continuousAt_const)
    have hW_maps : ∀ᶠ t in 𝓝 x, dixonW a t ∈ Ici e₁ := by
      have hdom_ev : ∀ᶠ t in 𝓝 x, a ≤ 0 ∨ t < dixonZMax a := by
        rcases hdom with ha0 | hlt
        · exact Filter.Eventually.of_forall (fun _ => Or.inl ha0)
        · filter_upwards [Iio_mem_nhds hlt] with t ht; exact Or.inr ht
      filter_upwards [hdom_ev, eventually_ne_nhds hx] with t hdt htne
      exact hW_ge t hdt htne
    exact (hΦ_cont (dixonW a x) (hW_ge x hdom hx)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hW_cont.tendsto hW_maps)
  have hΦW_tend0 : Tendsto (fun t => Φ (dixonW a t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    hΦ_top.comp (dixonW_tendsto_atTop ha)
  have hΦW_deriv : ∀ x : ℝ, a ≤ 0 ∨ x < dixonZMax a → x ≠ 0 → ¬ (a = 0 ∧ x = 1) → dixonY a x ≠ -1 →
      HasDerivAt (fun t => Φ (dixonW a t))
        ((-weierstrassQ a x (dixonY a x) / |weierstrassQ a x (dixonY a x)|) *
          (1 / ((dixonY a x) ^ 2 - a * x))) x := by
    intro x hdom hx hreg hy
    have hWgt := hW_gt_of_ne_neg1 x hdom hx hy
    have hcomp := (hΦ_deriv (dixonW a x) hWgt).comp x (dixonW_hasDerivAt ha hx hdom hreg)
    refine hcomp.congr_deriv ?_
    rw [← dixonW_curve_sq ha hx, Real.sqrt_sq_eq_abs]
    ring
  
  have hftc_pos_int : ∀ (u v : ℝ) (g : ℝ → ℝ), u ≤ v →
      ContinuousOn g (Icc u v) →
      (∀ x ∈ Ioo u v, HasDerivAt g (1 / ((dixonY a x) ^ 2 - a * x)) x) →
      (∫ x in u..v, 1 / ((dixonY a x) ^ 2 - a * x)) = g v - g u := by
    intro u v g huv hg_cont hg_deriv
    have hnn : ∀ x ∈ Ioo u v, 0 ≤ 1 / ((dixonY a x) ^ 2 - a * x) :=
      fun x _ => div_nonneg (by norm_num) (dixonY_denom_nonneg a x)
    have hint_ioc : IntegrableOn (fun x => 1 / ((dixonY a x) ^ 2 - a * x)) (Ioc u v) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hg_cont hg_deriv hnn
    have hint : IntervalIntegrable (fun x => 1 / ((dixonY a x) ^ 2 - a * x)) volume u v :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr hint_ioc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hg_cont hg_deriv hint
  
  have hpos_ge : ∀ z : ℝ, a ≤ 0 ∨ z < dixonZMax a → 0 < z → -1 ≤ dixonY a z →
      (∫ x in (0 : ℝ)..z, 1 / ((dixonY a x) ^ 2 - a * x)) = Φ (dixonW a z) := by
    intro z hdom hz hyz
    let g : ℝ → ℝ := fun t => if t = 0 then 0 else Φ (dixonW a t)
    have hg_cont : ContinuousOn g (Icc (0 : ℝ) z) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
        have hle : 𝓝[Icc (0 : ℝ) z] 0 ≤ 𝓝[≠] 0 ⊔ pure 0 := by
          intro s hs
          rw [Filter.mem_sup, Filter.mem_pure] at hs
          rw [mem_nhdsWithin] at hs ⊢
          obtain ⟨u, huo, h0u, hus⟩ := hs.1
          refine ⟨u, huo, h0u, fun t ⟨htu, htI⟩ => ?_⟩
          by_cases ht0 : t = 0
          · subst ht0; exact hs.2
          · exact hus ⟨htu, ht0⟩
        have ht1 : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
          hΦW_tend0.congr' (by
            filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
            simp [g, ht])
        have ht2 : Tendsto g (pure (0 : ℝ)) (𝓝 0) := by
          rw [tendsto_pure_left]; intro s hs; simp [g]; exact mem_of_mem_nhds hs
        exact (ht1.sup ht2).mono_left hle
      · have hdom_x : a ≤ 0 ∨ x < dixonZMax a := by
          rcases hdom with ha0 | hlt
          · exact Or.inl ha0
          · exact Or.inr (lt_of_le_of_lt hx.2 hlt)
        have hc := hΦW_cont_ne x hdom_x hx0
        have hev : g =ᶠ[𝓝 x] fun t => Φ (dixonW a t) := by
          filter_upwards [eventually_ne_nhds hx0] with t ht; simp [g, ht]
        exact (hc.congr hev.symm).continuousWithinAt
    have hy_strict_gt : ∀ x ∈ Ioo (0 : ℝ) z, -1 < dixonY a x := by
      intro x hx
      by_cases ha_pos : 0 < a
      · rcases hdom with ha0 | hlt
        · linarith
        · exact dixonY_gt_neg_one_of_pos_a ha_pos (lt_trans hx.2 hlt)
      · obtain ⟨x₀, _, _, hlt, hgt⟩ := dixonY_unique_crossing_neg_one (not_lt.mp ha_pos)
        have hz_le : z ≤ x₀ := by
          by_contra h
          have := hgt z (not_le.mp h)
          linarith
        exact hlt x hx.1 (lt_of_lt_of_le hx.2 hz_le)
    have hg_deriv_reg : ∀ x ∈ Ioo (0 : ℝ) z, ¬ (a = 0 ∧ x = 1) →
        HasDerivAt g (1 / ((dixonY a x) ^ 2 - a * x)) x := by
      intro x hx hreg
      have hdom_x : a ≤ 0 ∨ x < dixonZMax a := by
        rcases hdom with ha0 | hlt
        · exact Or.inl ha0
        · exact Or.inr (lt_trans hx.2 hlt)
      have hq_neg := weierstrassQ_neg_of_pos_gt ha hdom_x hx.1 (hy_strict_gt x hx)
      have hd := hΦW_deriv x hdom_x hx.1.ne' hreg (hy_strict_gt x hx).ne'
      have hcoef : -weierstrassQ a x (dixonY a x) / |weierstrassQ a x (dixonY a x)| = 1 := by
        rw [abs_of_neg hq_neg, div_self (neg_ne_zero.mpr hq_neg.ne)]
      rw [hcoef, one_mul] at hd
      have hev : g =ᶠ[𝓝 x] fun t => Φ (dixonW a t) := by
        filter_upwards [eventually_ne_nhds hx.1.ne'] with t ht; simp [g, ht]
      exact hd.congr_of_eventuallyEq hev
    by_cases hsplit : a = 0 ∧ 1 < z
    · have ha0 := hsplit.1
      have h1z := hsplit.2
      have h1 : (∫ x in (0 : ℝ)..1, 1 / ((dixonY a x) ^ 2 - a * x)) = g 1 - g 0 :=
        hftc_pos_int 0 1 g (by norm_num) (hg_cont.mono (Icc_subset_Icc_right h1z.le))
          (fun x hx => hg_deriv_reg x ⟨hx.1, lt_trans hx.2 h1z⟩ (fun ⟨_, h1⟩ => hx.2.ne h1))
      have h2 : (∫ x in (1 : ℝ)..z, 1 / ((dixonY a x) ^ 2 - a * x)) = g z - g 1 :=
        hftc_pos_int 1 z g h1z.le (hg_cont.mono (Icc_subset_Icc_left (by norm_num)))
          (fun x hx => hg_deriv_reg x ⟨lt_trans (by norm_num) hx.1, hx.2⟩ (fun ⟨_, h1⟩ => hx.1.ne' h1))
      have hint1 : IntervalIntegrable (fun x => 1 / ((dixonY a x) ^ 2 - a * x)) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
          (intervalIntegral.integrableOn_deriv_of_nonneg (hg_cont.mono (Icc_subset_Icc_right h1z.le))
            (fun x hx => hg_deriv_reg x ⟨hx.1, lt_trans hx.2 h1z⟩ (fun ⟨_, h1⟩ => hx.2.ne h1))
            (fun x _ => div_nonneg (by norm_num) (dixonY_denom_nonneg a x)))
      have hint2 : IntervalIntegrable (fun x => 1 / ((dixonY a x) ^ 2 - a * x)) volume 1 z :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h1z.le).mpr
          (intervalIntegral.integrableOn_deriv_of_nonneg (hg_cont.mono (Icc_subset_Icc_left (by norm_num)))
            (fun x hx => hg_deriv_reg x ⟨lt_trans (by norm_num) hx.1, hx.2⟩ (fun ⟨_, h1⟩ => hx.1.ne' h1))
            (fun x _ => div_nonneg (by norm_num) (dixonY_denom_nonneg a x)))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]
      simp [g, hz.ne']
    · have h1 := hftc_pos_int 0 z g hz.le hg_cont (fun x hx => hg_deriv_reg x hx (by
        rintro ⟨ha0, hx1⟩; exact hsplit ⟨ha0, hx1 ▸ hx.2⟩))
      rw [h1]
      simp [g, hz.ne']
  refine ⟨hWeier, ?_⟩
  intro z hdom hzne
  refine ⟨?_, hpos_ge z hdom, ?_⟩
  · 
    intro hz
    let g : ℝ → ℝ := fun t => if t = 0 then 0 else -Φ (dixonW a t)
    have hg_cont : ContinuousOn g (Icc z (0 : ℝ)) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
        have hle : 𝓝[Icc z (0 : ℝ)] 0 ≤ 𝓝[≠] 0 ⊔ pure 0 := by
          intro s hs
          rw [Filter.mem_sup, Filter.mem_pure] at hs
          rw [mem_nhdsWithin] at hs ⊢
          obtain ⟨u, huo, h0u, hus⟩ := hs.1
          refine ⟨u, huo, h0u, fun t ⟨htu, _⟩ => ?_⟩
          by_cases ht0 : t = 0
          · subst ht0; exact hs.2
          · exact hus ⟨htu, ht0⟩
        have hneg : Tendsto (fun t => -Φ (dixonW a t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          simpa using hΦW_tend0.neg
        have ht1 : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
          hneg.congr'
            (by
              filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
              simp [g, ht])
        have ht2 : Tendsto g (pure (0 : ℝ)) (𝓝 0) := by
          rw [tendsto_pure_left]; intro s hs; simp [g]; exact mem_of_mem_nhds hs
        exact (ht1.sup ht2).mono_left hle
      · have hdom_x : a ≤ 0 ∨ x < dixonZMax a := by
          by_cases hap : 0 < a
          · exact Or.inr (lt_of_le_of_lt hx.2 (by linarith [dixonZMax_gt_one hap]))
          · exact Or.inl (not_lt.mp hap)
        have hc := (hΦW_cont_ne x hdom_x hx0).neg
        have hev : g =ᶠ[𝓝 x] fun t => -Φ (dixonW a t) := by
          filter_upwards [eventually_ne_nhds hx0] with t ht; simp [g, ht]
        exact (hc.congr hev.symm).continuousWithinAt
    have hg_deriv : ∀ x ∈ Ioo z (0 : ℝ), HasDerivAt g (1 / ((dixonY a x) ^ 2 - a * x)) x := by
      intro x hx
      have hdom_x : a ≤ 0 ∨ x < dixonZMax a := by
        by_cases hap : 0 < a
        · exact Or.inr (lt_trans hx.2 (by linarith [dixonZMax_gt_one hap]))
        · exact Or.inl (not_lt.mp hap)
      have hq_pos := weierstrassQ_pos_of_neg ha hx.2
      have hy_gt : dixonY a x ≠ -1 := by linarith [dixonY_pos_of_nonpos a hx.2.le]
      have hd := (hΦW_deriv x hdom_x hx.2.ne (fun ⟨_, h1⟩ => by linarith [hx.2]) hy_gt).neg
      have hcoef : -((-weierstrassQ a x (dixonY a x) / |weierstrassQ a x (dixonY a x)|) *
          (1 / ((dixonY a x) ^ 2 - a * x))) = 1 / ((dixonY a x) ^ 2 - a * x) := by
        rw [abs_of_pos hq_pos, neg_div, div_self hq_pos.ne']
        ring
      rw [hcoef] at hd
      have hev : g =ᶠ[𝓝 x] fun t => -Φ (dixonW a t) := by
        filter_upwards [eventually_ne_nhds hx.2.ne] with t ht; simp [g, ht]
      exact hd.congr_of_eventuallyEq hev
    rw [intervalIntegral.integral_symm, hftc_pos_int z 0 g hz.le hg_cont hg_deriv]
    simp [g, hz.ne]
  · 
    intro hz hyz
    have ha_le : a ≤ 0 := by
      by_contra h
      have hap : 0 < a := not_le.mp h
      rcases hdom with ha0 | hlt
      · linarith
      · linarith [dixonY_gt_neg_one_of_pos_a hap hlt]
    obtain ⟨x₀, hx₀_gt1, hyx₀, hlt_x₀, hgt⟩ := dixonY_unique_crossing_neg_one ha_le
    have hx₀_lt_z : x₀ < z := by
      by_contra hle
      have hzle : z ≤ x₀ := not_lt.mp hle
      rcases lt_or_eq_of_le hzle with hlt | heq
      · linarith [hlt_x₀ z hz hlt]
      · rw [heq, hyx₀] at hyz; exact lt_irrefl _ hyz
    have hI1 : (∫ x in (0 : ℝ)..x₀, 1 / ((dixonY a x) ^ 2 - a * x)) = Φ e₁ := by
      have h := hpos_ge x₀ (Or.inl ha_le) (by linarith) (by rw [hyx₀])
      rwa [hW_eq_of_eq_neg1 x₀ (Or.inl ha_le) (by linarith) hyx₀] at h
    have hint1 : IntervalIntegrable (fun x => 1 / ((dixonY a x) ^ 2 - a * x)) volume 0 x₀ := by
      have hcont_1 : ContinuousOn (fun x => 1 / ((dixonY a x) ^ 2 - a * x)) (Icc (0 : ℝ) x₀) →
          IntervalIntegrable (fun x => 1 / ((dixonY a x) ^ 2 - a * x)) volume 0 x₀ := fun hc => by
        rw [← uIcc_of_le (by linarith : (0 : ℝ) ≤ x₀)] at hc
        exact hc.intervalIntegrable
      by_cases ha0 : a = 0
      · let g : ℝ → ℝ := fun t => if t = 0 then 0 else Φ (dixonW a t)
        have hg_cont : ContinuousOn g (Icc (0 : ℝ) x₀) := by
          intro x hx
          by_cases hx0 : x = 0
          · subst hx0
            rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
            have hle : 𝓝[Icc (0 : ℝ) x₀] 0 ≤ 𝓝[≠] 0 ⊔ pure 0 := by
              intro s hs
              rw [Filter.mem_sup, Filter.mem_pure] at hs
              rw [mem_nhdsWithin] at hs ⊢
              obtain ⟨u, huo, h0u, hus⟩ := hs.1
              refine ⟨u, huo, h0u, fun t ⟨htu, _⟩ => ?_⟩
              by_cases ht0 : t = 0
              · subst ht0; exact hs.2
              · exact hus ⟨htu, ht0⟩
            have ht1 : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
              hΦW_tend0.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0); simp [g, ht])
            have ht2 : Tendsto g (pure (0 : ℝ)) (𝓝 0) := by
              rw [tendsto_pure_left]; intro s hs; simp [g]; exact mem_of_mem_nhds hs
            exact (ht1.sup ht2).mono_left hle
          · have hc := hΦW_cont_ne x (Or.inl ha_le) hx0
            have hev : g =ᶠ[𝓝 x] fun t => Φ (dixonW a t) := by
              filter_upwards [eventually_ne_nhds hx0] with t ht; simp [g, ht]
            exact (hc.congr hev.symm).continuousWithinAt
        have hder_g : ∀ x ∈ Ioo (0 : ℝ) x₀, x ≠ 1 → HasDerivAt g (1 / ((dixonY a x) ^ 2 - a * x)) x := by
          intro x hx hx1
          have hygt := hlt_x₀ x hx.1 hx.2
          have hq_neg := weierstrassQ_neg_of_pos_gt ha (Or.inl ha_le) hx.1 hygt
          have hd := hΦW_deriv x (Or.inl ha_le) hx.1.ne' (fun ⟨_, h1⟩ => hx1 h1) hygt.ne'
          have hcoef : -weierstrassQ a x (dixonY a x) / |weierstrassQ a x (dixonY a x)| = 1 := by
            rw [abs_of_neg hq_neg, div_self (neg_ne_zero.mpr hq_neg.ne)]
          rw [hcoef, one_mul] at hd
          have hev : g =ᶠ[𝓝 x] fun t => Φ (dixonW a t) := by
            filter_upwards [eventually_ne_nhds hx.1.ne'] with t ht; simp [g, ht]
          exact hd.congr_of_eventuallyEq hev
        have hi1 : IntervalIntegrable (fun x => 1 / ((dixonY a x) ^ 2 - a * x)) volume 0 1 :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
            (intervalIntegral.integrableOn_deriv_of_nonneg (hg_cont.mono (Icc_subset_Icc_right hx₀_gt1.le))
              (fun x hx => hder_g x ⟨hx.1, lt_trans hx.2 hx₀_gt1⟩ hx.2.ne)
              (fun x _ => div_nonneg (by norm_num) (dixonY_denom_nonneg a x)))
        have hi2 : IntervalIntegrable (fun x => 1 / ((dixonY a x) ^ 2 - a * x)) volume 1 x₀ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀_gt1.le).mpr
            (intervalIntegral.integrableOn_deriv_of_nonneg (hg_cont.mono (Icc_subset_Icc_left (by norm_num)))
              (fun x hx => hder_g x ⟨lt_trans (by norm_num) hx.1, hx.2⟩ hx.1.ne')
              (fun x _ => div_nonneg (by norm_num) (dixonY_denom_nonneg a x)))
        exact hi1.trans hi2
      · apply hcont_1
        apply continuousOn_const.div
        · exact ((continuous_iff_continuousAt.mpr (fun x => continuousAt_dixonY (Or.inl ha_le))).continuousOn.pow 2).sub
            (continuousOn_const.mul continuousOn_id)
        · intro x _
          exact (dixonY_denom_pos a x (fun ⟨h, _⟩ => ha0 h)).ne'
    have hg2_cont : ContinuousOn (fun t => -Φ (dixonW a t)) (Icc x₀ z) :=
      fun x hx => (hΦW_cont_ne x (Or.inl ha_le) (by linarith [hx.1])).neg.continuousWithinAt
    have hg2_deriv : ∀ x ∈ Ioo x₀ z, HasDerivAt (fun t => -Φ (dixonW a t)) (1 / ((dixonY a x) ^ 2 - a * x)) x := by
      intro x hx
      have hy_lt := hgt x hx.1
      have hq_pos := weierstrassQ_pos_of_pos_lt ha (Or.inl ha_le) (by linarith [hx.1]) hy_lt
      have hd := (hΦW_deriv x (Or.inl ha_le) (by linarith [hx.1]) (fun ⟨_, h1⟩ => by linarith [hx.1]) hy_lt.ne).neg
      have hcoef : -((-weierstrassQ a x (dixonY a x) / |weierstrassQ a x (dixonY a x)|) *
          (1 / ((dixonY a x) ^ 2 - a * x))) = 1 / ((dixonY a x) ^ 2 - a * x) := by
        rw [abs_of_pos hq_pos, neg_div, div_self hq_pos.ne']
        ring
      rwa [hcoef] at hd
    have hI2 : (∫ x in x₀..z, 1 / ((dixonY a x) ^ 2 - a * x)) = Φ e₁ - Φ (dixonW a z) := by
      have h := hftc_pos_int x₀ z (fun t => -Φ (dixonW a t)) hx₀_lt_z.le hg2_cont hg2_deriv
      rw [hW_eq_of_eq_neg1 x₀ (Or.inl ha_le) (by linarith) hyx₀] at h
      linarith
    have hint2 : IntervalIntegrable (fun x => 1 / ((dixonY a x) ^ 2 - a * x)) volume x₀ z :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀_lt_z.le).mpr
        (intervalIntegral.integrableOn_deriv_of_nonneg hg2_cont hg2_deriv
          (fun x _ => div_nonneg (by norm_num) (dixonY_denom_nonneg a x)))
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2]
    ring



lemma legendreF_integrand_cont {m : ℝ} (hm : m < 1) :
    Continuous (fun θ : ℝ => 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)) := by
  refine continuous_const.div (Real.continuous_sqrt.comp (by fun_prop)) ?_
  intro θ
  have hpos : 0 < 1 - m * Real.sin θ ^ 2 := by
    have h1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have h2 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    by_cases hm0 : 0 ≤ m
    · nlinarith
    · nlinarith
  exact (Real.sqrt_pos.mpr hpos).ne'

lemma legendreF_two_pi_sub (φ : ℝ) {m : ℝ} (hm : m < 1) :
    legendreF (2 * Real.pi - φ) m = 2 * legendreF Real.pi m - legendreF φ m := by
  unfold legendreF
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)) volume a b :=
    fun a b => (legendreF_integrand_cont hm).intervalIntegrable a b
  have hcont_sub : ∀ a b : ℝ,
      (∫ θ in a..b, 1 / Real.sqrt (1 - m * Real.sin (2 * Real.pi - θ) ^ 2)) =
        ∫ θ in a..b, 1 / Real.sqrt (1 - m * Real.sin θ ^ 2) := by
    intro a b
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [Real.sin_two_pi_sub, neg_sq]
  have h1 := intervalIntegral.integral_comp_sub_left
    (f := fun θ => 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)) (2 * Real.pi) (a := (0 : ℝ)) (b := φ)
  rw [sub_zero, hcont_sub] at h1
  have h2 := intervalIntegral.integral_comp_sub_left
    (f := fun θ => 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)) (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
  rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring, hcont_sub] at h2
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (2 * Real.pi - φ)) (hint (2 * Real.pi - φ) (2 * Real.pi))
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 Real.pi) (hint Real.pi (2 * Real.pi))
  linarith

lemma legendreF_pi_sub (φ : ℝ) {m : ℝ} (hm : m < 1) :
    legendreF (Real.pi - φ) m = 2 * legendreF (Real.pi / 2) m - legendreF φ m := by
  unfold legendreF
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)) volume a b :=
    fun a b => (legendreF_integrand_cont hm).intervalIntegrable a b
  have hcont_sub : ∀ a b : ℝ,
      (∫ θ in a..b, 1 / Real.sqrt (1 - m * Real.sin (Real.pi - θ) ^ 2)) =
        ∫ θ in a..b, 1 / Real.sqrt (1 - m * Real.sin θ ^ 2) := by
    intro a b
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [Real.sin_pi_sub]
  have h1 := intervalIntegral.integral_comp_sub_left
    (f := fun θ => 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)) Real.pi (a := (0 : ℝ)) (b := φ)
  rw [sub_zero, hcont_sub] at h1
  have h2 := intervalIntegral.integral_comp_sub_left
    (f := fun θ => 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
  rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, hcont_sub] at h2
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi - φ)) (hint (Real.pi - φ) Real.pi)
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2)) (hint (Real.pi / 2) Real.pi)
  linarith



lemma part4_gt_neg_one (a : ℝ) (ha : -1 < a) :
    (∃! e₁ : ℝ, 4 * e₁ ^ 3 - g₂ a * e₁ - g₃ a = 0) ∧
    ∀ e₁ : ℝ, 4 * e₁ ^ 3 - g₂ a * e₁ - g₃ a = 0 →
      let H := Real.sqrt (3 * e₁ ^ 2 - g₂ a / 4)
      let m := 1 / 2 - 3 * e₁ / (4 * H)
      0 < H ∧ 0 < m ∧ m < 1 ∧
      ∀ z : ℝ, a ≤ 0 ∨ z < dixonZMax a → z ≠ 0 →
        let φ₀ := Real.arccos ((dixonW a z - e₁ - H) / (dixonW a z - e₁ + H))
        let I := ∫ x in (0 : ℝ)..z, 1 / ((dixonY a x) ^ 2 - a * x)
        e₁ ≤ dixonW a z ∧
        (z < 0 →
          I = -weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
          I = -(legendreF φ₀ m / (2 * Real.sqrt H))) ∧
        (0 < z → -1 ≤ dixonY a z →
          I = weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
          I = legendreF φ₀ m / (2 * Real.sqrt H)) ∧
        (0 < z → dixonY a z < -1 →
          I = 2 * weierstrassInv (g₂ a) (g₃ a) e₁ - weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
          I = legendreF (2 * Real.pi - φ₀) m / (2 * Real.sqrt H)) := by
  have ha_ne : a ≠ -1 := ha.ne'
  have hdisc : g₂ a ^ 3 - 27 * g₃ a ^ 2 < 0 := by
    have hid : g₂ a ^ 3 - 27 * g₃ a ^ 2 = -(a ^ 3 + 1) ^ 3 / 27 := by
      unfold g₂ g₃; ring
    rw [hid]
    have ha3 : 0 < a ^ 3 + 1 := by
      have hfac : a ^ 3 + 1 = (a + 1) * ((a - 1 / 2) ^ 2 + 3 / 4) := by ring
      rw [hfac]
      exact mul_pos (by linarith) (by nlinarith [sq_nonneg (a - 1 / 2)])
    have : 0 < (a ^ 3 + 1) ^ 3 := pow_pos ha3 3
    linarith
  have hroot_prop : ∀ e₁ : ℝ, 4 * e₁ ^ 3 - g₂ a * e₁ - g₃ a = 0 →
      0 < 3 * e₁ ^ 2 - g₂ a ∧
      (∀ t : ℝ, 4 * t ^ 3 - g₂ a * t - g₃ a =
        4 * (t - e₁) * ((t + e₁ / 2) ^ 2 + (3 * e₁ ^ 2 - g₂ a) / 4)) := by
    intro e₁ he₁
    have hfac_disc : g₂ a ^ 3 - 27 * g₃ a ^ 2 =
        (g₂ a - 3 * e₁ ^ 2) * (g₂ a - 12 * e₁ ^ 2) ^ 2 := by
      linear_combination 27 * (4 * e₁ ^ 3 - g₂ a * e₁ + g₃ a) * he₁
    have hquad_pos : 0 < 3 * e₁ ^ 2 - g₂ a := by
      by_contra hle
      have hge : 0 ≤ g₂ a - 3 * e₁ ^ 2 := by linarith [not_lt.mp hle]
      have : 0 ≤ (g₂ a - 3 * e₁ ^ 2) * (g₂ a - 12 * e₁ ^ 2) ^ 2 :=
        mul_nonneg hge (sq_nonneg _)
      linarith
    refine ⟨hquad_pos, fun t => ?_⟩
    linear_combination he₁
  have hex_unique : ∃! e₁ : ℝ, 4 * e₁ ^ 3 - g₂ a * e₁ - g₃ a = 0 := by
    let P : ℝ → ℝ := fun t => 4 * t ^ 3 - g₂ a * t - g₃ a
    have hP_cont : Continuous P := by unfold P; fun_prop
    have hP_top : Tendsto P atTop atTop := by
      have hsq : Tendsto (fun t : ℝ => 4 * t ^ 2 - g₂ a) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
          (tendsto_const_nhds (x := -g₂ a))
      have h1 : Tendsto (fun t : ℝ => t * (4 * t ^ 2 - g₂ a) - g₃ a) atTop atTop :=
        (tendsto_id.atTop_mul_atTop₀ hsq).atTop_add (tendsto_const_nhds (x := -g₃ a))
      have hEq : (fun t : ℝ => t * (4 * t ^ 2 - g₂ a) - g₃ a) = P := by ext t; unfold P; ring
      rwa [hEq] at h1
    have hP_bot : Tendsto P atBot atBot := by
      have hneg : Tendsto (fun t : ℝ => -t) atBot atTop := tendsto_neg_atBot_atTop
      have hsq : Tendsto (fun t : ℝ => 4 * (-t) ^ 2 - g₂ a) atBot atTop :=
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hneg).const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
          (tendsto_const_nhds (x := -g₂ a))
      have h1 : Tendsto (fun t : ℝ => -((-t) * (4 * (-t) ^ 2 - g₂ a) + g₃ a)) atBot atBot :=
        tendsto_neg_atTop_atBot.comp ((hneg.atTop_mul_atTop₀ hsq).atTop_add (tendsto_const_nhds (x := g₃ a)))
      have hEq : (fun t : ℝ => -((-t) * (4 * (-t) ^ 2 - g₂ a) + g₃ a)) = P := by ext t; unfold P; ring
      rwa [hEq] at h1
    obtain ⟨c', hc'⟩ := (hP_bot.eventually (Iic_mem_atBot (0 : ℝ))).exists
    have hmem : ∀ᶠ x in atTop, 0 ≤ P x ∧ c' ≤ x :=
      (hP_top.eventually (Ici_mem_atTop (0 : ℝ))).and (Ici_mem_atTop c')
    obtain ⟨b', hb'1, hb'2⟩ := hmem.exists
    obtain ⟨e₁, _, he₁⟩ := intermediate_value_Icc hb'2 hP_cont.continuousOn ⟨hc', hb'1⟩
    refine ⟨e₁, he₁, fun t ht => ?_⟩
    have ⟨hqp, hfac⟩ := hroot_prop e₁ he₁
    have h0 := hfac t
    rw [ht] at h0
    have hsec : 0 < (t + e₁ / 2) ^ 2 + (3 * e₁ ^ 2 - g₂ a) / 4 := by nlinarith [sq_nonneg (t + e₁ / 2)]
    rcases mul_eq_zero.mp h0.symm with h1 | h2
    · linarith [(mul_eq_zero.mp h1).resolve_left (by norm_num)]
    · linarith
  refine ⟨hex_unique, ?_⟩
  intro e₁ he₁
  have ⟨hqp, hfac⟩ := hroot_prop e₁ he₁
  set H := Real.sqrt (3 * e₁ ^ 2 - g₂ a / 4) with hH_def
  set m := 1 / 2 - 3 * e₁ / (4 * H) with hm_def
  have hH2_arg : 0 < 3 * e₁ ^ 2 - g₂ a / 4 := by nlinarith [sq_nonneg e₁]
  have hH_pos : 0 < H := Real.sqrt_pos.mpr hH2_arg
  have hH_sq : H ^ 2 = 3 * e₁ ^ 2 - g₂ a / 4 := Real.sq_sqrt hH2_arg.le
  have h3e_lt : |3 * e₁| < 2 * H := by
    rw [abs_lt]
    have hsq : (3 * e₁) ^ 2 < (2 * H) ^ 2 := by nlinarith [hH_sq, hqp]
    constructor <;> nlinarith [hH_pos]
  have hm_pos : 0 < m := by
    rw [hm_def, sub_pos, div_lt_iff₀ (by positivity)]
    linarith [(abs_lt.mp h3e_lt).2]
  have hm_lt : m < 1 := by
    rw [hm_def, sub_lt_iff_lt_add, show (1 : ℝ) + 3 * e₁ / (4 * H) = 1 / 2 + (1 / 2 + 3 * e₁ / (4 * H)) by ring]
    have h1 : -(3 * e₁) < 2 * H := by linarith [(abs_lt.mp h3e_lt).1]
    have h2 : -(1 / 2 : ℝ) < 3 * e₁ / (4 * H) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have he₁_pos : ∀ w > e₁, 0 < 4 * w ^ 3 - g₂ a * w - g₃ a := by
    intro w hw
    rw [hfac w]
    have hsec : 0 < (w + e₁ / 2) ^ 2 + (3 * e₁ ^ 2 - g₂ a) / 4 := by nlinarith [sq_nonneg (w + e₁ / 2)]
    have : 0 < w - e₁ := sub_pos.mpr hw
    positivity
  have hW_ge : ∀ z : ℝ, a ≤ 0 ∨ z < dixonZMax a → z ≠ 0 → e₁ ≤ dixonW a z := by
    intro z _ hzne
    have hnn : 0 ≤ 4 * (dixonW a z) ^ 3 - g₂ a * dixonW a z - g₃ a := by
      rw [← dixonW_curve_sq ha_ne hzne]; exact sq_nonneg _
    rw [hfac (dixonW a z)] at hnn
    have hsec : 0 < (dixonW a z + e₁ / 2) ^ 2 + (3 * e₁ ^ 2 - g₂ a) / 4 := by
      nlinarith [sq_nonneg (dixonW a z + e₁ / 2)]
    by_contra hlt
    have : dixonW a z - e₁ < 0 := sub_neg.mpr (not_le.mp hlt)
    nlinarith
  let Φ : ℝ → ℝ := fun w =>
    legendreF (Real.arccos ((w - e₁ - H) / (w - e₁ + H))) m / (2 * Real.sqrt H)
  have hΦ_deriv : ∀ w > e₁, HasDerivAt Φ (-1 / Real.sqrt (4 * w ^ 3 - g₂ a * w - g₃ a)) w := by
    intro w hw
    have hwe : 0 < w - e₁ := sub_pos.mpr hw
    have hden : 0 < w - e₁ + H := by linarith
    set u := (w - e₁ - H) / (w - e₁ + H) with hu_def
    have hu_gt : -1 < u := by
      rw [hu_def, lt_div_iff₀ hden]; linarith
    have hu_lt : u < 1 := by
      rw [hu_def, div_lt_one hden]; linarith
    have h1mu2 : 1 - u ^ 2 = 4 * H * (w - e₁) / (w - e₁ + H) ^ 2 := by
      rw [hu_def]; field_simp [hden.ne']; ring
    have hdu : HasDerivAt (fun t : ℝ => (t - e₁ - H) / (t - e₁ + H)) (2 * H / (w - e₁ + H) ^ 2) w := by
      have h1 : HasDerivAt (fun t : ℝ => t - e₁ - H) 1 w :=
        ((hasDerivAt_id w).sub_const e₁).sub_const H
      have h2 : HasDerivAt (fun t : ℝ => t - e₁ + H) 1 w :=
        ((hasDerivAt_id w).sub_const e₁).add_const H
      exact (h1.div h2 hden.ne').congr_deriv (by ring)
    have harc := (Real.hasDerivAt_arccos hu_gt.ne' hu_lt.ne).comp w hdu
    have hleg : HasDerivAt (fun φ : ℝ => legendreF φ m)
        (1 / Real.sqrt (1 - m * Real.sin (Real.arccos u) ^ 2)) (Real.arccos u) :=
      intervalIntegral.integral_hasDerivAt_right
        ((legendreF_integrand_cont hm_lt).intervalIntegrable 0 (Real.arccos u))
        ((legendreF_integrand_cont hm_lt).stronglyMeasurableAtFilter volume (𝓝 (Real.arccos u)))
        (legendreF_integrand_cont hm_lt).continuousAt
    have hcomp := (hleg.comp w harc).div_const (2 * Real.sqrt H)
    refine hcomp.congr_deriv ?_
    have hsin2 : Real.sin (Real.arccos u) ^ 2 = 4 * H * (w - e₁) / (w - e₁ + H) ^ 2 := by
      rw [Real.sin_arccos, Real.sq_sqrt (by rw [h1mu2]; positivity), h1mu2]
    have hrad1 : Real.sqrt (1 - u ^ 2) = 2 * Real.sqrt H * Real.sqrt (w - e₁) / (w - e₁ + H) := by
      rw [h1mu2, Real.sqrt_div (by positivity), Real.sqrt_sq hden.le,
        show 4 * H * (w - e₁) = (2 ^ 2 * H) * (w - e₁) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hq_quad : 0 < (w + e₁ / 2) ^ 2 + (3 * e₁ ^ 2 - g₂ a) / 4 := by
      nlinarith [sq_nonneg (w + e₁ / 2)]
    have h1m : 1 - m * Real.sin (Real.arccos u) ^ 2 =
        ((w + e₁ / 2) ^ 2 + (3 * e₁ ^ 2 - g₂ a) / 4) / (w - e₁ + H) ^ 2 := by
      rw [hsin2, hm_def]
      field_simp [hden.ne', hH_pos.ne']
      nlinarith [hH_sq]
    have hrad2 : Real.sqrt (1 - m * Real.sin (Real.arccos u) ^ 2) =
        Real.sqrt ((w + e₁ / 2) ^ 2 + (3 * e₁ ^ 2 - g₂ a) / 4) / (w - e₁ + H) := by
      rw [h1m, Real.sqrt_div hq_quad.le, Real.sqrt_sq hden.le]
    have hrad3 : Real.sqrt (4 * w ^ 3 - g₂ a * w - g₃ a) =
        2 * Real.sqrt (w - e₁) * Real.sqrt ((w + e₁ / 2) ^ 2 + (3 * e₁ ^ 2 - g₂ a) / 4) := by
      rw [hfac w, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrad1, hrad2, hrad3]
    have hsqH_ne : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH_pos).ne'
    have hsqw_ne : Real.sqrt (w - e₁) ≠ 0 := (Real.sqrt_pos.mpr hwe).ne'
    have hsqq_ne : Real.sqrt ((w + e₁ / 2) ^ 2 + (3 * e₁ ^ 2 - g₂ a) / 4) ≠ 0 :=
      (Real.sqrt_pos.mpr hq_quad).ne'
    have hH_eq : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH_pos.le
    rw [show 2 * H = 2 * Real.sqrt H ^ 2 by rw [hH_eq]]
    field_simp [hden.ne', hsqH_ne, hsqw_ne, hsqq_ne]
  have hΦ_cont : ContinuousOn Φ (Ici e₁) := by
    have hleg_cont : Continuous (fun φ : ℝ => legendreF φ m) := by
      rw [continuous_iff_continuousAt]
      intro φ
      exact (intervalIntegral.integral_hasDerivAt_right
        ((legendreF_integrand_cont hm_lt).intervalIntegrable 0 φ)
        ((legendreF_integrand_cont hm_lt).stronglyMeasurableAtFilter volume (𝓝 φ))
        (legendreF_integrand_cont hm_lt).continuousAt).continuousAt
    intro w hw
    have hden : w - e₁ + H ≠ 0 := by linarith [Set.mem_Ici.mp hw]
    have hc_rat : ContinuousWithinAt (fun t : ℝ => (t - e₁ - H) / (t - e₁ + H)) (Ici e₁) w :=
      ((continuousWithinAt_id.sub continuousWithinAt_const).sub continuousWithinAt_const).div
        ((continuousWithinAt_id.sub continuousWithinAt_const).add continuousWithinAt_const) hden
    exact ((hleg_cont.comp Real.continuous_arccos).continuousAt.comp_continuousWithinAt hc_rat).div_const _
  have hΦ_top : Tendsto Φ atTop (𝓝 0) := by
    have hrat_top : Tendsto (fun w : ℝ => (w - e₁ - H) / (w - e₁ + H)) atTop (𝓝 1) := by
      have hden_top : Tendsto (fun w : ℝ => w - e₁ + H) atTop atTop := by
        have h : Tendsto (fun w : ℝ => w + (H - e₁)) atTop atTop :=
          tendsto_id.atTop_add (tendsto_const_nhds (x := H - e₁))
        have hEq : (fun w : ℝ => w + (H - e₁)) = fun w : ℝ => w - e₁ + H := by ext w; ring
        rwa [hEq] at h
      have h1 : Tendsto (fun w : ℝ => 1 - 2 * H * (w - e₁ + H)⁻¹) atTop (𝓝 (1 - 2 * H * 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := 2 * H)).mul (tendsto_inv_atTop_zero.comp hden_top))
      rw [mul_zero, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Ioi_mem_atTop (e₁ - H)] with w (hw : e₁ - H < w)
      have hd : w - e₁ + H ≠ 0 := by linarith
      field_simp [hd]; ring
    have hleg_cont : Continuous (fun φ : ℝ => legendreF φ m) := by
      rw [continuous_iff_continuousAt]
      intro φ
      exact (intervalIntegral.integral_hasDerivAt_right
        ((legendreF_integrand_cont hm_lt).intervalIntegrable 0 φ)
        ((legendreF_integrand_cont hm_lt).stronglyMeasurableAtFilter volume (𝓝 φ))
        (legendreF_integrand_cont hm_lt).continuousAt).continuousAt
    have h0 : legendreF (Real.arccos 1) m / (2 * Real.sqrt H) = 0 := by
      rw [Real.arccos_one]; simp [legendreF]
    rw [← h0]
    exact (((hleg_cont.comp Real.continuous_arccos).div_const _).continuousAt.tendsto).comp hrat_top
  have ⟨hWeier, hInt⟩ := dixon_integral_of_weierstrass_antideriv ha_ne he₁ he₁_pos hW_ge Φ hΦ_deriv hΦ_cont hΦ_top
  have hΦ_e1 : Φ e₁ = legendreF Real.pi m / (2 * Real.sqrt H) := by
    unfold Φ
    have : (e₁ - e₁ - H) / (e₁ - e₁ + H) = -1 := by field_simp [hH_pos.ne']; ring
    rw [this, Real.arccos_neg_one]
  refine ⟨hH_pos, hm_pos, hm_lt, ?_⟩
  intro z hdom hzne
  have hWgez := hW_ge z hdom hzne
  have ⟨hneg, hpos1, hpos2⟩ := hInt z hdom hzne
  refine ⟨hWgez, ?_, ?_, ?_⟩
  · intro hz
    have h1 := hneg hz
    exact ⟨by rw [h1, hWeier _ hWgez], h1⟩
  · intro hz hyz
    have h1 := hpos1 hz hyz
    exact ⟨by rw [h1, hWeier _ hWgez], h1⟩
  · intro hz hyz
    have h1 := hpos2 hz hyz
    refine ⟨by rw [h1, hWeier _ (le_refl e₁), hWeier _ hWgez], ?_⟩
    rw [h1, hΦ_e1]
    unfold Φ
    rw [legendreF_two_pi_sub _ hm_lt]
    ring



lemma part5_lt_neg_one (a : ℝ) (ha : a < -1) :
    (∃ e₁ e₂ e₃ : ℝ, e₃ < e₂ ∧ e₂ < e₁ ∧
      ∀ t : ℝ, 4 * t ^ 3 - g₂ a * t - g₃ a = 4 * (t - e₁) * (t - e₂) * (t - e₃)) ∧
    ∀ e₁ e₂ e₃ : ℝ, e₃ < e₂ → e₂ < e₁ →
      (∀ t : ℝ, 4 * t ^ 3 - g₂ a * t - g₃ a = 4 * (t - e₁) * (t - e₂) * (t - e₃)) →
      let m := (e₂ - e₃) / (e₁ - e₃)
      0 < m ∧ m < 1 ∧
      ∀ z : ℝ, z ≠ 0 →
        let φ₀ := Real.arcsin (Real.sqrt ((e₁ - e₃) / (dixonW a z - e₃)))
        let I := ∫ x in (0 : ℝ)..z, 1 / ((dixonY a x) ^ 2 - a * x)
        e₁ ≤ dixonW a z ∧
        (z < 0 →
          I = -weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
          I = -(legendreF φ₀ m / Real.sqrt (e₁ - e₃))) ∧
        (0 < z → -1 ≤ dixonY a z →
          I = weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
          I = legendreF φ₀ m / Real.sqrt (e₁ - e₃)) ∧
        (0 < z → dixonY a z < -1 →
          I = 2 * weierstrassInv (g₂ a) (g₃ a) e₁ - weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
          I = legendreF (Real.pi - φ₀) m / Real.sqrt (e₁ - e₃)) := by
  have ha_ne : a ≠ -1 := ha.ne
  have ha_le : a ≤ 0 := by linarith
  have hex_roots : ∃ e₁ e₂ e₃ : ℝ, e₃ < e₂ ∧ e₂ < e₁ ∧
      ∀ t : ℝ, 4 * t ^ 3 - g₂ a * t - g₃ a = 4 * (t - e₁) * (t - e₂) * (t - e₃) := by
    have ha3_neg : a ^ 3 + 1 < 0 := by
      have hfac : a ^ 3 + 1 = (a + 1) * ((a - 1 / 2) ^ 2 + 3 / 4) := by ring
      rw [hfac]
      exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith [sq_nonneg (a - 1 / 2)])
    have hg2_pos : 0 < g₂ a := by
      unfold g₂
      nlinarith
    have hdisc : 0 < g₂ a ^ 3 - 27 * g₃ a ^ 2 := by
      have hid : g₂ a ^ 3 - 27 * g₃ a ^ 2 = -(a ^ 3 + 1) ^ 3 / 27 := by unfold g₂ g₃; ring
      rw [hid]
      have hsq : 0 < (a ^ 3 + 1) ^ 2 := sq_pos_of_neg ha3_neg
      have : (a ^ 3 + 1) ^ 3 < 0 := by nlinarith [ha3_neg, hsq]
      linarith
    set r := Real.sqrt (g₂ a / 3) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr2 : r ^ 2 = g₂ a / 3 := Real.sq_sqrt (by linarith)
    have hr6 : 27 * r ^ 6 = g₂ a ^ 3 := by
      calc 27 * r ^ 6 = 27 * (r ^ 2) ^ 3 := by ring
        _ = 27 * (g₂ a / 3) ^ 3 := by rw [hr2]
        _ = g₂ a ^ 3 := by ring
    have harg_sq : (g₃ a / r ^ 3) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity)]
      nlinarith [hr6]
    have harg_gt : -1 < g₃ a / r ^ 3 := by
      have : |g₃ a / r ^ 3| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]; exact harg_sq
      exact (abs_lt.mp this).1
    have harg_lt : g₃ a / r ^ 3 < 1 := by
      have : |g₃ a / r ^ 3| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]; exact harg_sq
      exact (abs_lt.mp this).2
    set θ := Real.arccos (g₃ a / r ^ 3) / 3 with hθ_def
    have hθ_pos : 0 < θ := by
      rw [hθ_def]
      have h1 : 0 < Real.arccos (g₃ a / r ^ 3) := by
        rw [← Real.arccos_one]
        exact Real.arccos_lt_arccos harg_gt.le harg_lt (le_refl 1)
      linarith
    have hθ_lt : θ < Real.pi / 3 := by
      rw [hθ_def]
      have h1 : Real.arccos (g₃ a / r ^ 3) < Real.pi := by
        rw [← Real.arccos_neg_one]
        exact Real.arccos_lt_arccos (le_refl (-1)) harg_gt harg_lt.le
      linarith
    let e₁ := r * Real.cos θ
    let e₂ := r * Real.cos (θ - 2 * Real.pi / 3)
    let e₃ := r * Real.cos (θ + 2 * Real.pi / 3)
    have hcos3 : Real.cos (3 * θ) = g₃ a / r ^ 3 := by
      rw [hθ_def, show 3 * (Real.arccos (g₃ a / r ^ 3) / 3) = Real.arccos (g₃ a / r ^ 3) by ring]
      exact Real.cos_arccos harg_gt.le harg_lt.le
    have hroot_of_cos3 : ∀ α : ℝ, Real.cos (3 * α) = g₃ a / r ^ 3 →
        4 * (r * Real.cos α) ^ 3 - g₂ a * (r * Real.cos α) - g₃ a = 0 := by
      intro α hα
      have htri := Real.cos_three_mul α
      have h1 : r ^ 3 * (4 * Real.cos α ^ 3 - 3 * Real.cos α) = g₃ a := by
        rw [← htri, hα]; field_simp [hr_pos.ne']
      calc 4 * (r * Real.cos α) ^ 3 - g₂ a * (r * Real.cos α) - g₃ a
          = r ^ 3 * (4 * Real.cos α ^ 3 - 3 * Real.cos α) - g₃ a + (3 * r ^ 2 - g₂ a) * r * Real.cos α := by ring
        _ = 0 + 0 * r * Real.cos α := by rw [h1, sub_self, hr2]; ring
        _ = 0 := by ring
    have he₁ : 4 * e₁ ^ 3 - g₂ a * e₁ - g₃ a = 0 := hroot_of_cos3 θ hcos3
    have he₂ : 4 * e₂ ^ 3 - g₂ a * e₂ - g₃ a = 0 := hroot_of_cos3 (θ - 2 * Real.pi / 3) (by
      rw [show 3 * (θ - 2 * Real.pi / 3) = 3 * θ - 2 * Real.pi by ring, Real.cos_sub_two_pi, hcos3])
    have he₃ : 4 * e₃ ^ 3 - g₂ a * e₃ - g₃ a = 0 := hroot_of_cos3 (θ + 2 * Real.pi / 3) (by
      rw [show 3 * (θ + 2 * Real.pi / 3) = 3 * θ + 2 * Real.pi by ring, Real.cos_add_two_pi, hcos3])
    have hlt1 : e₂ < e₁ := by
      show r * Real.cos (θ - 2 * Real.pi / 3) < r * Real.cos θ
      apply mul_lt_mul_of_pos_left _ hr_pos
      rw [show Real.cos (θ - 2 * Real.pi / 3) = Real.cos (2 * Real.pi / 3 - θ) by
        rw [← Real.cos_neg]; congr 1; ring]
      exact Real.strictAntiOn_cos ⟨hθ_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hlt2 : e₃ < e₂ := by
      show r * Real.cos (θ + 2 * Real.pi / 3) < r * Real.cos (θ - 2 * Real.pi / 3)
      apply mul_lt_mul_of_pos_left _ hr_pos
      rw [show Real.cos (θ - 2 * Real.pi / 3) = Real.cos (2 * Real.pi / 3 - θ) by
        rw [← Real.cos_neg]; congr 1; ring]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    refine ⟨e₁, e₂, e₃, hlt2, hlt1, fun t => ?_⟩
    
    have h12 : e₁ ≠ e₂ := hlt1.ne'
    have h13 : e₁ ≠ e₃ := (lt_trans hlt2 hlt1).ne'
    have h23 : e₂ ≠ e₃ := hlt2.ne'
    have hq12 : 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂ a = 0 := by
      have h : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂ a) = 0 := by
        linear_combination he₁ - he₂
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h12)
    have hq13 : 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂ a = 0 := by
      have h : (e₁ - e₃) * (4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂ a) = 0 := by
        linear_combination he₁ - he₃
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h13)
    have hsum : e₁ + e₂ + e₃ = 0 := by
      have h : 4 * (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination hq12 - hq13
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h23))
    linear_combination he₁ + (t - e₁) * hq12 + 4 * (t - e₁) * (t - e₂) * hsum
  refine ⟨hex_roots, ?_⟩
  intro e₁ e₂ e₃ h32 h21 hfac
  have h31 : e₃ < e₁ := lt_trans h32 h21
  have he₁_root : 4 * e₁ ^ 3 - g₂ a * e₁ - g₃ a = 0 := by rw [hfac e₁]; ring
  set m := (e₂ - e₃) / (e₁ - e₃) with hm_def
  have hm_pos : 0 < m := div_pos (sub_pos.mpr h32) (sub_pos.mpr h31)
  have hm_lt : m < 1 := (div_lt_one (sub_pos.mpr h31)).mpr (by linarith)
  have he₁_pos : ∀ w > e₁, 0 < 4 * w ^ 3 - g₂ a * w - g₃ a := by
    intro w hw
    rw [hfac w]
    have h1 : 0 < w - e₁ := sub_pos.mpr hw
    have h2 : 0 < w - e₂ := by linarith
    have h3 : 0 < w - e₃ := by linarith
    positivity
  
  have hW_ge : ∀ z : ℝ, a ≤ 0 ∨ z < dixonZMax a → z ≠ 0 → e₁ ≤ dixonW a z := by
    intro z _ hzne
    have hW_cont_pos : ContinuousOn (dixonW a) (Ioi (0 : ℝ)) := by
      intro x hx
      have hd := dixon_del_ne_zero ha_ne hx.ne'
      unfold dixonW weierstrassP
      have hcy := continuousAt_dixonY (Or.inl ha_le) (z := x)
      have hcd : ContinuousAt (fun t => 3 * (a * t - dixonY a t + 1)) x :=
        (((continuousAt_const.mul continuousAt_id).sub hcy).add continuousAt_const).const_mul 3
      exact (((continuousAt_const.mul continuousAt_id).div hcd (mul_ne_zero (by norm_num) hd)).sub continuousAt_const).continuousWithinAt
    have hW_cont_neg : ContinuousOn (dixonW a) (Iio (0 : ℝ)) := by
      intro x hx
      have hd := dixon_del_ne_zero ha_ne hx.ne
      unfold dixonW weierstrassP
      have hcy := continuousAt_dixonY (Or.inl ha_le) (z := x)
      have hcd : ContinuousAt (fun t => 3 * (a * t - dixonY a t + 1)) x :=
        (((continuousAt_const.mul continuousAt_id).sub hcy).add continuousAt_const).const_mul 3
      exact (((continuousAt_const.mul continuousAt_id).div hcd (mul_ne_zero (by norm_num) hd)).sub continuousAt_const).continuousWithinAt
    have hnot_mid : ∀ x : ℝ, x ≠ 0 → ¬ (e₂ < dixonW a x ∧ dixonW a x < e₁) := by
      intro x hx ⟨h1, h2⟩
      have hnn : 0 ≤ 4 * (dixonW a x) ^ 3 - g₂ a * dixonW a x - g₃ a := by
        rw [← dixonW_curve_sq ha_ne hx]; exact sq_nonneg _
      rw [hfac (dixonW a x)] at hnn
      have h1' : dixonW a x - e₁ < 0 := sub_neg.mpr h2
      have h2' : 0 < dixonW a x - e₂ := sub_pos.mpr h1
      have h3' : 0 < dixonW a x - e₃ := by linarith
      have hneg : 4 * (dixonW a x - e₁) * (dixonW a x - e₂) * (dixonW a x - e₃) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h1') h2') h3'
      linarith
    by_contra hlt
    have hWlt : dixonW a z < e₁ := not_le.mp hlt
    have hWle2 : dixonW a z ≤ e₂ := by
      by_contra h; exact hnot_mid z hzne ⟨not_le.mp h, hWlt⟩
    rcases lt_or_gt_of_ne hzne with hzneg | hzpos
    · have hle_ne : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun t ht => ne_of_lt ht)
      have hmem : ∀ᶠ t in 𝓝[<] (0 : ℝ), e₁ < dixonW a t ∧ t ∈ Ioo z (0 : ℝ) :=
        (((dixonW_tendsto_atTop ha_ne).mono_left hle_ne).eventually (Ioi_mem_atTop e₁)).and
          (Ioo_mem_nhdsLT hzneg)
      obtain ⟨δ, hWδ, hδ_gt, hδ_neg⟩ := hmem.exists
      have hcont_seg : ContinuousOn (dixonW a) (Icc z δ) :=
        hW_cont_neg.mono (fun x hx => lt_of_le_of_lt hx.2 hδ_neg)
      obtain ⟨c, hc, hWc⟩ := intermediate_value_Icc hδ_gt.le hcont_seg
        (show (e₁ + e₂) / 2 ∈ Icc (dixonW a z) (dixonW a δ) from ⟨by linarith, by linarith⟩)
      exact hnot_mid c (lt_of_le_of_lt hc.2 hδ_neg).ne ⟨by linarith, by linarith⟩
    · have hle_ne : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne')
      have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), e₁ < dixonW a t ∧ t ∈ Ioo (0 : ℝ) z :=
        (((dixonW_tendsto_atTop ha_ne).mono_left hle_ne).eventually (Ioi_mem_atTop e₁)).and
          (Ioo_mem_nhdsGT hzpos)
      obtain ⟨δ, hWδ, hδ_pos, hδ_lt⟩ := hmem.exists
      have hcont_seg : ContinuousOn (dixonW a) (Icc δ z) :=
        hW_cont_pos.mono (fun x hx => lt_of_lt_of_le hδ_pos hx.1)
      obtain ⟨c, hc, hWc⟩ := intermediate_value_Icc' hδ_lt.le hcont_seg
        (show (e₁ + e₂) / 2 ∈ Icc (dixonW a z) (dixonW a δ) from ⟨by linarith, by linarith⟩)
      exact hnot_mid c (lt_of_lt_of_le hδ_pos hc.1).ne' ⟨by linarith, by linarith⟩
  let Ψ : ℝ → ℝ := fun w =>
    legendreF (Real.arcsin (Real.sqrt ((e₁ - e₃) / (w - e₃)))) m / Real.sqrt (e₁ - e₃)
  have hΨ_deriv : ∀ w > e₁, HasDerivAt Ψ (-1 / Real.sqrt (4 * w ^ 3 - g₂ a * w - g₃ a)) w := by
    intro w hw
    have hw1 : 0 < w - e₁ := sub_pos.mpr hw
    have hw2 : 0 < w - e₂ := by linarith
    have hw3 : 0 < w - e₃ := by linarith
    have he13 : 0 < e₁ - e₃ := sub_pos.mpr h31
    set s := Real.sqrt ((e₁ - e₃) / (w - e₃)) with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos he13 hw3)
    have hs_sq : s ^ 2 = (e₁ - e₃) / (w - e₃) := Real.sq_sqrt (div_pos he13 hw3).le
    have hs_lt1 : s < 1 := by
      rw [hs_def, Real.sqrt_lt' (by norm_num), one_pow, div_lt_one hw3]
      linarith
    have h1ms2 : 1 - s ^ 2 = (w - e₁) / (w - e₃) := by
      rw [hs_sq]; field_simp [hw3.ne']; ring
    have hq_deriv : HasDerivAt (fun t : ℝ => (e₁ - e₃) / (t - e₃)) (-(e₁ - e₃) / (w - e₃) ^ 2) w :=
      ((hasDerivAt_const w (e₁ - e₃)).div ((hasDerivAt_id w).sub_const e₃) hw3.ne').congr_deriv
        (by simp only [id_eq]; ring)
    have hsqrt_d : HasDerivAt (fun t : ℝ => Real.sqrt ((e₁ - e₃) / (t - e₃)))
        ((-(e₁ - e₃) / (w - e₃) ^ 2) / (2 * s)) w :=
      hq_deriv.sqrt (div_pos he13 hw3).ne'
    have harcsin_d := (Real.hasDerivAt_arcsin (by linarith) hs_lt1.ne).comp w hsqrt_d
    have hleg : HasDerivAt (fun φ : ℝ => legendreF φ m)
        (1 / Real.sqrt (1 - m * Real.sin (Real.arcsin s) ^ 2)) (Real.arcsin s) :=
      intervalIntegral.integral_hasDerivAt_right
        ((legendreF_integrand_cont hm_lt).intervalIntegrable 0 (Real.arcsin s))
        ((legendreF_integrand_cont hm_lt).stronglyMeasurableAtFilter volume (𝓝 (Real.arcsin s)))
        (legendreF_integrand_cont hm_lt).continuousAt
    have hcomp := (hleg.comp w harcsin_d).div_const (Real.sqrt (e₁ - e₃))
    refine hcomp.congr_deriv ?_
    have hsin2 : Real.sin (Real.arcsin s) ^ 2 = (e₁ - e₃) / (w - e₃) := by
      rw [Real.sin_arcsin (by linarith) hs_lt1.le, hs_sq]
    have h1m : 1 - m * Real.sin (Real.arcsin s) ^ 2 = (w - e₂) / (w - e₃) := by
      rw [hsin2, hm_def]; field_simp [he13.ne', hw3.ne']; ring
    have hrad1 : Real.sqrt (1 - s ^ 2) = Real.sqrt (w - e₁) / Real.sqrt (w - e₃) := by
      rw [h1ms2, Real.sqrt_div hw1.le]
    have hrad2 : Real.sqrt (1 - m * Real.sin (Real.arcsin s) ^ 2) =
        Real.sqrt (w - e₂) / Real.sqrt (w - e₃) := by
      rw [h1m, Real.sqrt_div hw2.le]
    have hs_eq : s = Real.sqrt (e₁ - e₃) / Real.sqrt (w - e₃) := by
      rw [hs_def, Real.sqrt_div he13.le]
    have hrad3 : Real.sqrt (4 * w ^ 3 - g₂ a * w - g₃ a) =
        2 * Real.sqrt (w - e₁) * Real.sqrt (w - e₂) * Real.sqrt (w - e₃) := by
      rw [hfac w, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrad1, hrad2, hs_eq, hrad3]
    have hne1 : Real.sqrt (w - e₁) ≠ 0 := (Real.sqrt_pos.mpr hw1).ne'
    have hne2 : Real.sqrt (w - e₂) ≠ 0 := (Real.sqrt_pos.mpr hw2).ne'
    have hne3 : Real.sqrt (w - e₃) ≠ 0 := (Real.sqrt_pos.mpr hw3).ne'
    have hnee : Real.sqrt (e₁ - e₃) ≠ 0 := (Real.sqrt_pos.mpr he13).ne'
    have hsq3 : Real.sqrt (w - e₃) ^ 2 = w - e₃ := Real.sq_sqrt hw3.le
    have hsqe : Real.sqrt (e₁ - e₃) ^ 2 = e₁ - e₃ := Real.sq_sqrt he13.le
    field_simp [hw3.ne', hne1, hne2, hne3, hnee]
    rw [show Real.sqrt (w - e₃) ^ 4 = (Real.sqrt (w - e₃) ^ 2) ^ 2 by ring, hsq3, hsqe]
  have hΨ_cont : ContinuousOn Ψ (Ici e₁) := by
    have hleg_cont : Continuous (fun φ : ℝ => legendreF φ m) := by
      rw [continuous_iff_continuousAt]
      intro φ
      exact (intervalIntegral.integral_hasDerivAt_right
        ((legendreF_integrand_cont hm_lt).intervalIntegrable 0 φ)
        ((legendreF_integrand_cont hm_lt).stronglyMeasurableAtFilter volume (𝓝 φ))
        (legendreF_integrand_cont hm_lt).continuousAt).continuousAt
    intro w hw
    have hw3 : w - e₃ ≠ 0 := by linarith [Set.mem_Ici.mp hw]
    have hc_rat : ContinuousWithinAt (fun t : ℝ => (e₁ - e₃) / (t - e₃)) (Ici e₁) w :=
      continuousWithinAt_const.div (continuousWithinAt_id.sub continuousWithinAt_const) hw3
    exact (((hleg_cont.comp Real.continuous_arcsin).comp Real.continuous_sqrt).continuousAt.comp_continuousWithinAt hc_rat).div_const _
  have hΨ_top : Tendsto Ψ atTop (𝓝 0) := by
    have hrat_top : Tendsto (fun w : ℝ => (e₁ - e₃) / (w - e₃)) atTop (𝓝 0) := by
      have hden : Tendsto (fun w : ℝ => w - e₃) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -e₃))
      have h : Tendsto (fun w : ℝ => (e₁ - e₃) * (w - e₃)⁻¹) atTop (𝓝 ((e₁ - e₃) * 0)) :=
        (tendsto_inv_atTop_zero.comp hden).const_mul (e₁ - e₃)
      simpa [div_eq_mul_inv] using h
    have hleg_cont : Continuous (fun φ : ℝ => legendreF φ m) := by
      rw [continuous_iff_continuousAt]
      intro φ
      exact (intervalIntegral.integral_hasDerivAt_right
        ((legendreF_integrand_cont hm_lt).intervalIntegrable 0 φ)
        ((legendreF_integrand_cont hm_lt).stronglyMeasurableAtFilter volume (𝓝 φ))
        (legendreF_integrand_cont hm_lt).continuousAt).continuousAt
    have h0 : legendreF (Real.arcsin (Real.sqrt 0)) m / Real.sqrt (e₁ - e₃) = 0 := by
      simp [legendreF]
    rw [← h0]
    exact ((((hleg_cont.comp Real.continuous_arcsin).comp Real.continuous_sqrt).div_const _).continuousAt.tendsto).comp hrat_top
  have ⟨hWeier, hInt⟩ := dixon_integral_of_weierstrass_antideriv ha_ne he₁_root he₁_pos hW_ge Ψ hΨ_deriv hΨ_cont hΨ_top
  have hΨ_e1 : Ψ e₁ = legendreF (Real.pi / 2) m / Real.sqrt (e₁ - e₃) := by
    unfold Ψ
    rw [div_self (sub_pos.mpr h31).ne', Real.sqrt_one, Real.arcsin_one]
  refine ⟨hm_pos, hm_lt, ?_⟩
  intro z hzne
  have hWgez := hW_ge z (Or.inl ha_le) hzne
  have ⟨hneg, hpos1, hpos2⟩ := hInt z (Or.inl ha_le) hzne
  refine ⟨hWgez, ?_, ?_, ?_⟩
  · intro hz
    have h1 := hneg hz
    exact ⟨by rw [h1, hWeier _ hWgez], h1⟩
  · intro hz hyz
    have h1 := hpos1 hz hyz
    exact ⟨by rw [h1, hWeier _ hWgez], h1⟩
  · intro hz hyz
    have h1 := hpos2 hz hyz
    refine ⟨by rw [h1, hWeier _ (le_refl e₁), hWeier _ hWgez], ?_⟩
    rw [h1, hΨ_e1]
    unfold Ψ
    rw [legendreF_pi_sub _ hm_lt]
    ring

lemma norm_pochhammer_half_div_fact_le_one (m : ℕ) :
    ‖pochhammer (1 / 2 : ℂ) m / (m.factorial : ℂ)‖ ≤ 1 := by
  induction m with
  | zero => simp [pochhammer]
  | succ m ih =>
    have hstep : pochhammer (1 / 2 : ℂ) (m + 1) / ((m + 1).factorial : ℂ) =
        (pochhammer (1 / 2 : ℂ) m / (m.factorial : ℂ)) *
          ((1 / 2 + (m : ℂ)) / ((m : ℂ) + 1)) := by
      simp only [pochhammer, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      field_simp [hm1, hmf]
    rw [hstep, norm_mul]
    have hfac : ‖(1 / 2 + (m : ℂ)) / ((m : ℂ) + 1)‖ ≤ 1 := by
      have h1 : (1 / 2 + (m : ℂ)) / ((m : ℂ) + 1) = (((1 / 2 : ℝ) + m) / (m + 1) : ℝ) := by
        push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      linarith
    calc ‖pochhammer (1 / 2 : ℂ) m / (m.factorial : ℂ)‖ * ‖(1 / 2 + (m : ℂ)) / ((m : ℂ) + 1)‖
        ≤ 1 * 1 := mul_le_mul ih hfac (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1

lemma pochhammer_half_div_three_halves (k : ℕ) :
    pochhammer (1 / 2 : ℂ) k / pochhammer (3 / 2 : ℂ) k = 1 / (2 * (k : ℂ) + 1) := by
  induction k with
  | zero => simp [pochhammer]
  | succ k ih =>
    have hne1 : (2 * (k : ℂ) + 1) ≠ 0 := by
      have h : (2 * (k : ℂ) + 1) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [h]; exact_mod_cast Nat.succ_ne_zero (2 * k)
    have hne2 : (2 * ((k + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
      have h : (2 * ((k + 1 : ℕ) : ℂ) + 1) = ((2 * (k + 1) + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [h]; exact_mod_cast Nat.succ_ne_zero (2 * (k + 1))
    have hne3 : (3 / 2 : ℂ) + (k : ℂ) ≠ 0 := by
      have h : (3 / 2 : ℂ) + (k : ℂ) = (2 * ((k + 1 : ℕ) : ℂ) + 1) / 2 := by push_cast; ring
      rw [h]; exact div_ne_zero hne2 (by norm_num)
    simp only [pochhammer]
    rw [mul_div_mul_comm, ih]
    have hne1' : (2 * (k : ℂ) + 1) ≠ 0 := hne1
    have hne2' : (2 * ((k : ℂ) + 1) + 1) ≠ 0 := by simpa using hne2
    push_cast
    rw [div_mul_div_comm, one_mul, div_eq_div_iff (mul_ne_zero hne1' hne3) hne2']
    ring

lemma binomial_neg_half_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => pochhammer (1 / 2 : ℂ) m / (m.factorial : ℂ) * z ^ m)
      ((1 - z) ^ (-(1 / 2 : ℂ))) := by
  let c : ℕ → ℂ := fun m => pochhammer (1 / 2 : ℂ) m / (m.factorial : ℂ)
  have hc_norm : ∀ m, ‖c m‖ ≤ 1 := norm_pochhammer_half_div_fact_le_one
  have hsum_z : Summable (fun m : ℕ => c m * z ^ m) := by
    refine Summable.of_norm_bounded (g := fun m => ‖z‖ ^ m) (summable_geometric_of_lt_one (norm_nonneg _) hz) ?_
    intro m
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) m) (hc_norm m)
  suffices hval : (∑' m : ℕ, c m * z ^ m) = (1 - z) ^ (-(1 / 2 : ℂ)) by
    rw [← hval]
    exact hsum_z.hasSum
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : (∑' m : ℕ, c m * (0 : ℂ) ^ m) = 1 := by
      rw [tsum_eq_single 0]
      · simp [c, pochhammer]
      · intro m hm; simp [zero_pow hm]
    simp [h0]
  · set r : ℝ := (1 + ‖z‖) / 2 with hr_def
    have hr_lt : r < 1 := by linarith
    have hr_gt : ‖z‖ < r := by linarith
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr_gt
    set R : ℝ := r / ‖z‖ with hR_def
    have hR_gt : 1 < R := (one_lt_div (norm_pos_iff.mpr hz0)).mpr hr_gt
    let S : ℝ → ℂ := fun t => ∑' m : ℕ, c m * ((t : ℂ) * z) ^ m
    let g : ℕ → ℝ → ℂ := fun m t => c m * ((t : ℂ) * z) ^ m
    let g' : ℕ → ℝ → ℂ := fun m t => c m * (m : ℂ) * ((t : ℂ) * z) ^ (m - 1) * z
    have hsum_u : Summable (fun m : ℕ => (m : ℝ) * r ^ (m - 1) * ‖z‖) := by
      have h1 : Summable (fun m : ℕ => (m : ℝ) ^ 1 * r ^ m) :=
        summable_pow_mul_geometric_of_norm_lt_one (r := r) 1
          (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
      have h2 : Summable (fun m : ℕ => ((m : ℝ) ^ 1 * r ^ m) * (‖z‖ / r)) := h1.mul_right (‖z‖ / r)
      refine Summable.of_nonneg_of_le (fun m => by positivity) ?_ h2
      intro m
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ, pow_zero, one_mul]
        have hrne : r ≠ 0 := hr_pos.ne'
        have hEq : ((m + 1 : ℕ) : ℝ) * r ^ m * ‖z‖ = ((m + 1 : ℕ) : ℝ) * (r ^ m * r) * (‖z‖ / r) := by
          field_simp [hrne]
        exact le_of_eq hEq
    have hS_deriv : ∀ t ∈ Ioo (-R) R, HasDerivAt S (∑' m : ℕ, g' m t) t := by
      intro t ht
      refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-R) R) (y₀ := (0 : ℝ)) hsum_u
        isOpen_Ioo isPreconnected_Ioo ?_ ?_ (by exact ⟨by linarith, by linarith⟩) ?_ ht
      · intro m s _
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z s := by
          have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
          simpa using this
        have hpow := hlin.pow m
        have hmul := hpow.const_mul (c m)
        refine hmul.congr_deriv ?_
        unfold g'
        ring
      · intro m s hs
        unfold g'
        have hs_abs : |s| < R := abs_lt.mpr hs
        have hsz : ‖(s : ℂ) * z‖ ≤ r := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have : |s| * ‖z‖ ≤ R * ‖z‖ := mul_le_mul_of_nonneg_right hs_abs.le (norm_nonneg z)
          rwa [show R * ‖z‖ = r by unfold R; field_simp [norm_ne_zero_iff.mpr hz0]] at this
        calc ‖c m * (m : ℂ) * ((s : ℂ) * z) ^ (m - 1) * z‖
            = ‖c m‖ * ‖(m : ℂ)‖ * ‖(s : ℂ) * z‖ ^ (m - 1) * ‖z‖ := by simp [norm_pow]
          _ ≤ 1 * (m : ℝ) * r ^ (m - 1) * ‖z‖ := by
              rw [Complex.norm_natCast]
              have h1 := hc_norm m
              have h2 : ‖(s : ℂ) * z‖ ^ (m - 1) ≤ r ^ (m - 1) :=
                pow_le_pow_left₀ (norm_nonneg _) hsz _
              have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
              have h3 : ‖c m‖ * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right h1 hm_nn
              have h4 : ‖c m‖ * (m : ℝ) * ‖(s : ℂ) * z‖ ^ (m - 1) ≤ 1 * (m : ℝ) * r ^ (m - 1) :=
                mul_le_mul h3 h2 (pow_nonneg (norm_nonneg _) _) (by positivity)
              exact mul_le_mul_of_nonneg_right h4 (norm_nonneg z)
          _ = (m : ℝ) * r ^ (m - 1) * ‖z‖ := by ring
      · have : (fun m : ℕ => g m 0) = fun m => if m = 0 then 1 else 0 := by
          ext m; cases m <;> simp [g, c, pochhammer]
        rw [this]
        exact summable_of_ne_finset_zero (s := {0}) (fun m hm => by simp at hm; simp [hm])
    have hODE : ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - (t : ℂ) * z) * (∑' m : ℕ, g' m t) = (1 / 2 : ℂ) * z * S t := by
      intro t ht
      have htz_lt : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg z]
      have hsum_t : Summable (fun m : ℕ => c m * ((t : ℂ) * z) ^ m) := by
        refine Summable.of_norm_bounded (g := fun m => ‖(t : ℂ) * z‖ ^ m)
          (summable_geometric_of_lt_one (norm_nonneg _) htz_lt) ?_
        intro m
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) m) (hc_norm m)
      have hsum_g' : Summable (fun m : ℕ => g' m t) := by
        refine Summable.of_norm_bounded hsum_u ?_
        intro m
        have htz_le : ‖(t : ℂ) * z‖ ≤ r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          nlinarith [ht.2, hr_gt, norm_nonneg z]
        unfold g'
        calc ‖c m * (m : ℂ) * ((t : ℂ) * z) ^ (m - 1) * z‖
            = ‖c m‖ * (m : ℝ) * ‖(t : ℂ) * z‖ ^ (m - 1) * ‖z‖ := by
              simp [norm_pow]
          _ ≤ 1 * (m : ℝ) * r ^ (m - 1) * ‖z‖ := by
              have h1 := hc_norm m
              have h2 : ‖(t : ℂ) * z‖ ^ (m - 1) ≤ r ^ (m - 1) :=
                pow_le_pow_left₀ (norm_nonneg _) htz_le _
              have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
              have h3 : ‖c m‖ * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right h1 hm_nn
              have h4 : ‖c m‖ * (m : ℝ) * ‖(t : ℂ) * z‖ ^ (m - 1) ≤ 1 * (m : ℝ) * r ^ (m - 1) :=
                mul_le_mul h3 h2 (pow_nonneg (norm_nonneg _) _) (by positivity)
              exact mul_le_mul_of_nonneg_right h4 (norm_nonneg z)
          _ = (m : ℝ) * r ^ (m - 1) * ‖z‖ := by ring
      have hshift : (∑' m : ℕ, g' m t) = ∑' m : ℕ, g' (m + 1) t := by
        rw [hsum_g'.tsum_eq_zero_add]
        simp [g']
      have hrec : ∀ m : ℕ, g' (m + 1) t - (t : ℂ) * z * g' m t =
          (1 / 2 : ℂ) * z * (c m * ((t : ℂ) * z) ^ m) := by
        intro m
        unfold g'
        have hc_step : c (m + 1) * ((m + 1 : ℕ) : ℂ) = c m * (1 / 2 + (m : ℂ)) := by
          unfold c
          simp only [pochhammer, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
          field_simp [hm1, hmf]
        cases m with
        | zero =>
          simp only [Nat.zero_add, Nat.cast_zero, mul_zero, zero_mul, sub_zero, pow_zero, mul_one,
            Nat.sub_self]
          have : c 1 * (1 : ℂ) = c 0 * (1 / 2 + 0) := by simpa using hc_step
          simp only [mul_one, add_zero] at this
          rw [this]
          ring
        | succ m =>
          simp only [Nat.add_sub_cancel]
          calc c (m + 1 + 1) * ((m + 1 + 1 : ℕ) : ℂ) * ((t : ℂ) * z) ^ (m + 1) * z -
                (t : ℂ) * z * (c (m + 1) * ((m + 1 : ℕ) : ℂ) * ((t : ℂ) * z) ^ m * z)
              = (c (m + 1) * (1 / 2 + ((m + 1 : ℕ) : ℂ))) * ((t : ℂ) * z) ^ (m + 1) * z -
                c (m + 1) * ((m + 1 : ℕ) : ℂ) * ((t : ℂ) * z) ^ (m + 1) * z := by
                rw [hc_step]; ring
            _ = (1 / 2 : ℂ) * z * (c (m + 1) * ((t : ℂ) * z) ^ (m + 1)) := by ring
      have hsum_shift : Summable (fun m : ℕ => g' (m + 1) t) :=
        hsum_g'.comp_injective Nat.succ_injective
      calc (1 - (t : ℂ) * z) * (∑' m : ℕ, g' m t)
          = (∑' m : ℕ, g' (m + 1) t) - (∑' m : ℕ, (t : ℂ) * z * g' m t) := by
            rw [sub_mul, one_mul, ← tsum_mul_left]
            congr 1
        _ = ∑' m : ℕ, (g' (m + 1) t - (t : ℂ) * z * g' m t) := (hsum_shift.tsum_sub (hsum_g'.mul_left _)).symm
        _ = ∑' m : ℕ, (1 / 2 : ℂ) * z * (c m * ((t : ℂ) * z) ^ m) := by simp_rw [hrec]
        _ = (1 / 2 : ℂ) * z * S t := by rw [tsum_mul_left]
    let Φ : ℝ → ℂ := fun t => (1 - (t : ℂ) * z) ^ ((1 / 2 : ℂ)) * S t
    have hΦ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Φ 0 t := by
      intro t ht
      have htz_lt : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg z]
      have hslit : 1 - (t : ℂ) * z ∈ Complex.slitPlane := by
        left
        have hre : ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have hne : 1 - (t : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hlin : HasDerivAt (fun x : ℝ => 1 - (x : ℂ) * z) (-z) t := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
        exact ((hasDerivAt_const t (1 : ℂ)).sub h1).congr_deriv (by ring)
      have hcpow : HasDerivAt (fun x : ℝ => (1 - (x : ℂ) * z) ^ ((1 / 2 : ℂ)))
          (((1 / 2 : ℂ) * (1 - (t : ℂ) * z) ^ ((1 / 2 : ℂ) - 1)) * (-z)) t := by
        have hc : HasDerivAt (fun w : ℂ => w ^ ((1 / 2 : ℂ)))
            ((1 / 2 : ℂ) * (1 - (t : ℂ) * z) ^ ((1 / 2 : ℂ) - 1) * 1) (1 - (t : ℂ) * z) :=
          (hasDerivAt_id (1 - (t : ℂ) * z)).cpow_const hslit
        have hf := (hc.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt
        exact hf.hasDerivAt.congr_deriv (by simp [mul_comm])
      have ht_mem : t ∈ Ioo (-R) R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmul := hcpow.mul (hS_deriv t ht_mem)
      refine hmul.congr_deriv ?_
      have hpow_rel : (1 - (t : ℂ) * z) ^ ((1 / 2 : ℂ)) =
          (1 - (t : ℂ) * z) * (1 - (t : ℂ) * z) ^ ((1 / 2 : ℂ) - 1) := by
        conv_lhs => rw [show (1 / 2 : ℂ) = 1 + ((1 / 2 : ℂ) - 1) by ring]
        rw [Complex.cpow_add _ _ hne, Complex.cpow_one]
      rw [hpow_rel]
      linear_combination (1 - (t : ℂ) * z) ^ ((1 / 2 : ℂ) - 1) * hODE t ht
    have hΦ10 : Φ 1 = Φ 0 := by
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := Φ) (f' := fun _ => (0 : ℂ))
        (fun t ht => by rw [uIcc_of_le (by norm_num)] at ht; exact hΦ_deriv t ht)
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at h0
      exact sub_eq_zero.mp h0.symm
    have hΦ0 : Φ 0 = 1 := by
      unfold Φ S
      have hS0 : (∑' m : ℕ, c m * ((0 : ℝ) : ℂ) ^ m * z ^ m) = 1 := by
        rw [tsum_eq_single 0]
        · simp [c, pochhammer]
        · intro m hm; simp [zero_pow hm]
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.one_cpow, one_mul]
      rw [tsum_eq_single 0]
      · simp [c, pochhammer]
      · intro m hm; simp [zero_pow hm]
    have hΦ1 : (1 - z) ^ ((1 / 2 : ℂ)) * (∑' m : ℕ, c m * z ^ m) = 1 := by
      have := hΦ10.trans hΦ0
      simpa [Φ, S] using this
    have h1z_ne : 1 - z ≠ 0 := by
      intro h
      have : z = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hz
      exact lt_irrefl 1 hz
    calc (∑' m : ℕ, c m * z ^ m)
        = (1 - z) ^ (-(1 / 2 : ℂ)) * ((1 - z) ^ ((1 / 2 : ℂ)) * (∑' m : ℕ, c m * z ^ m)) := by
          rw [← mul_assoc, ← Complex.cpow_add _ _ h1z_ne, neg_add_cancel, Complex.cpow_zero, one_mul]
      _ = (1 - z) ^ (-(1 / 2 : ℂ)) := by rw [hΦ1, mul_one]

lemma part7_appell_series (ξ η : ℂ) (hξ : ‖ξ‖ < 1) (hη : ‖η‖ < 1) :
    appellF1Half ξ η = appellF1Series (1 / 2) (1 / 2) (1 / 2) (3 / 2) ξ η := by
  let c : ℕ → ℂ := fun m => pochhammer (1 / 2 : ℂ) m / (m.factorial : ℂ)
  have hc_norm : ∀ m, ‖c m‖ ≤ 1 := norm_pochhammer_half_div_fact_le_one
  let F : ℕ × ℕ → ℝ → ℂ := fun p u =>
    c p.1 * c p.2 * ξ ^ p.1 * η ^ p.2 * (u : ℂ) ^ (2 * (p.1 + p.2))
  have hsum_prod : Summable (fun p : ℕ × ℕ => ‖ξ‖ ^ p.1 * ‖η‖ ^ p.2) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hξ).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg _) hη)
      (fun _ => pow_nonneg (norm_nonneg _) _) (fun _ => pow_nonneg (norm_nonneg _) _)
  have hF_pointwise : ∀ u ∈ Ioc (0 : ℝ) 1,
      (1 - ξ * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) * (1 - η * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) =
        ∑' p : ℕ × ℕ, F p u := by
    intro u hu
    have hu_le : ‖(u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hu.1.le]; exact hu.2
    have hξu : ‖ξ * (u : ℂ) ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow]
      have : ‖(u : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u : ℂ)]
      nlinarith [norm_nonneg ξ]
    have hηu : ‖η * (u : ℂ) ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow]
      have : ‖(u : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u : ℂ)]
      nlinarith [norm_nonneg η]
    have hs1 := binomial_neg_half_hasSum hξu
    have hs2 := binomial_neg_half_hasSum hηu
    have hnorm1 : Summable (fun m : ℕ => ‖c m * (ξ * (u : ℂ) ^ 2) ^ m‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        (summable_geometric_of_lt_one (norm_nonneg _) hξu)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) m) (hc_norm m)
    have hnorm2 : Summable (fun n : ℕ => ‖c n * (η * (u : ℂ) ^ 2) ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (summable_geometric_of_lt_one (norm_nonneg _) hηu)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) n) (hc_norm n)
    rw [← hs1.tsum_eq, ← hs2.tsum_eq]
    have hmul := Summable.tsum_mul_tsum (f := fun m => c m * (ξ * (u : ℂ) ^ 2) ^ m)
      (g := fun n => c n * (η * (u : ℂ) ^ 2) ^ n) hnorm1.of_norm hnorm2.of_norm
      (by
        have h12 := hnorm1.mul_of_nonneg hnorm2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        refine Summable.of_norm_bounded h12 (fun p => ?_)
        rw [norm_mul])
    rw [hmul]
    congr 1
    ext p
    unfold F
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  unfold appellF1Half
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hF_pointwise]
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro p
    exact (Continuous.continuousOn (by unfold F; fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_sum : Summable (fun p : ℕ × ℕ => ∫ u in Ioc (0 : ℝ) 1, ‖F p u‖) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg (fun _ => norm_nonneg _)) ?_ hsum_prod
    intro p
    calc ∫ u in Ioc (0 : ℝ) 1, ‖F p u‖
        ≤ ∫ _ in Ioc (0 : ℝ) 1, (‖ξ‖ ^ p.1 * ‖η‖ ^ p.2) := by
          refine setIntegral_mono_on (hF_int p).norm (integrableOn_const (by simp)) measurableSet_Ioc ?_
          intro u hu
          unfold F
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hu.1.le]
          have h1 : ‖c p.1‖ * ‖c p.2‖ ≤ 1 := by
            calc ‖c p.1‖ * ‖c p.2‖ ≤ 1 * 1 := mul_le_mul (hc_norm p.1) (hc_norm p.2) (norm_nonneg _) (by norm_num)
              _ = 1 := one_mul 1
          have h2 : u ^ (2 * (p.1 + p.2)) ≤ 1 := pow_le_one₀ hu.1.le hu.2
          have h3 : ‖c p.1‖ * ‖c p.2‖ * ‖ξ‖ ^ p.1 * ‖η‖ ^ p.2 ≤ 1 * ‖ξ‖ ^ p.1 * ‖η‖ ^ p.2 := by
            have := mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg ξ) p.1)
            exact mul_le_mul_of_nonneg_right this (pow_nonneg (norm_nonneg η) p.2)
          have h4 : ‖c p.1‖ * ‖c p.2‖ * ‖ξ‖ ^ p.1 * ‖η‖ ^ p.2 * u ^ (2 * (p.1 + p.2)) ≤
              (1 * ‖ξ‖ ^ p.1 * ‖η‖ ^ p.2) * 1 :=
            mul_le_mul h3 h2 (pow_nonneg hu.1.le _) (by positivity)
          linarith
      _ = ‖ξ‖ ^ p.1 * ‖η‖ ^ p.2 := by simp
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  unfold appellF1Series
  congr 1
  ext p
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint_pow : (∫ u in (0 : ℝ)..1, (u : ℂ) ^ (2 * (p.1 + p.2))) =
      1 / (2 * ((p.1 + p.2 : ℕ) : ℂ) + 1) := by
    have h1 := intervalIntegral.integral_ofReal (a := (0 : ℝ)) (b := 1) (μ := volume)
      (f := fun u : ℝ => u ^ (2 * (p.1 + p.2)))
    have h2 : (∫ u in (0 : ℝ)..1, (u : ℂ) ^ (2 * (p.1 + p.2))) =
        Complex.ofReal (∫ u in (0 : ℝ)..1, u ^ (2 * (p.1 + p.2))) := by
      simpa only [Complex.ofReal_pow] using h1
    rw [h2, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  unfold F
  rw [intervalIntegral.integral_const_mul, hint_pow, ← pochhammer_half_div_three_halves (p.1 + p.2)]
  unfold c
  ring



lemma hasDerivAt_appellF1_scaled (e₁ e₂ e₃ w₀ : ℂ)
    (hw₀ : w₀ - e₁ ∈ Complex.slitPlane)
    (hξ₀ : ∀ u ∈ Icc (0 : ℝ) 1, 1 - (e₂ - e₁) / (w₀ - e₁) * (u : ℂ) ^ 2 ∈ Complex.slitPlane)
    (hη₀ : ∀ u ∈ Icc (0 : ℝ) 1, 1 - (e₃ - e₁) / (w₀ - e₁) * (u : ℂ) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt
      (fun w : ℂ => (w - e₁) ^ (-(1 / 2 : ℂ)) * appellF1Half ((e₂ - e₁) / (w - e₁)) ((e₃ - e₁) / (w - e₁)))
      (-1 / (2 * (w₀ - e₁) ^ ((3 : ℂ) / 2) *
        (1 - (e₂ - e₁) / (w₀ - e₁)) ^ ((1 : ℂ) / 2) *
        (1 - (e₃ - e₁) / (w₀ - e₁)) ^ ((1 : ℂ) / 2))) w₀ := by
  let F : ℂ → ℝ → ℂ := fun w u =>
    (w - e₁) ^ (-(1 / 2 : ℂ)) *
      ((1 - (e₂ - e₁) / (w - e₁) * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) *
       (1 - (e₃ - e₁) / (w - e₁) * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun w u =>
    -(1 / (2 * (w - e₁))) * F w u *
      (1 + ((e₂ - e₁) / (w - e₁) * (u : ℂ) ^ 2) / (1 - (e₂ - e₁) / (w - e₁) * (u : ℂ) ^ 2) +
           ((e₃ - e₁) / (w - e₁) * (u : ℂ) ^ 2) / (1 - (e₃ - e₁) / (w - e₁) * (u : ℂ) ^ 2))
  have hFeq : (fun w : ℂ => (w - e₁) ^ (-(1 / 2 : ℂ)) *
      appellF1Half ((e₂ - e₁) / (w - e₁)) ((e₃ - e₁) / (w - e₁))) =
      fun w => ∫ u in (0 : ℝ)..1, F w u := by
    ext w
    unfold appellF1Half F
    rw [intervalIntegral.integral_const_mul]
  rw [hFeq]
  
  have hU_open : IsOpen {p : ℂ × ℝ | p.1 - e₁ ∈ Complex.slitPlane ∧
      1 - (e₂ - e₁) / (p.1 - e₁) * (p.2 : ℂ) ^ 2 ∈ Complex.slitPlane ∧
      1 - (e₃ - e₁) / (p.1 - e₁) * (p.2 : ℂ) ^ 2 ∈ Complex.slitPlane} := by
    have h1 : IsOpen {p : ℂ × ℝ | p.1 - e₁ ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_fst.sub continuous_const)
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hp1, hp2, hp3⟩
    have hne : p.1 - e₁ ≠ 0 := Complex.slitPlane_ne_zero hp1
    have hc1 : ContinuousAt (fun q : ℂ × ℝ => q.1 - e₁) p := (continuous_fst.sub continuous_const).continuousAt
    have hc2 : ContinuousAt (fun q : ℂ × ℝ => 1 - (e₂ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) p := by
      have hd : ContinuousAt (fun q : ℂ × ℝ => (e₂ - e₁) / (q.1 - e₁)) p :=
        continuousAt_const.div hc1 hne
      exact continuousAt_const.sub (hd.mul ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.pow 2))
    have hc3 : ContinuousAt (fun q : ℂ × ℝ => 1 - (e₃ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) p := by
      have hd : ContinuousAt (fun q : ℂ × ℝ => (e₃ - e₁) / (q.1 - e₁)) p :=
        continuousAt_const.div hc1 hne
      exact continuousAt_const.sub (hd.mul ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.pow 2))
    exact Filter.inter_mem (hc1.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hp1))
      (Filter.inter_mem (hc2.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hp2))
        (hc3.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hp3)))
  have htube : ∀ u ∈ Icc (0 : ℝ) 1, (w₀, u) ∈ {p : ℂ × ℝ | p.1 - e₁ ∈ Complex.slitPlane ∧
      1 - (e₂ - e₁) / (p.1 - e₁) * (p.2 : ℂ) ^ 2 ∈ Complex.slitPlane ∧
      1 - (e₃ - e₁) / (p.1 - e₁) * (p.2 : ℂ) ^ 2 ∈ Complex.slitPlane} :=
    fun u hu => ⟨hw₀, hξ₀ u hu, hη₀ u hu⟩
  obtain ⟨V, W, hV_open, _, hw₀V, hIccW, hVW_sub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := w₀)) (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hU_open
      (by rintro ⟨w, u⟩ ⟨hw, hu⟩; simp only [Set.mem_singleton_iff] at hw; subst hw; exact htube u hu)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV_open w₀ (hw₀V (Set.mem_singleton w₀))
  have hcb_sub : Metric.closedBall w₀ (r / 2) ×ˢ Icc (0 : ℝ) 1 ⊆
      {p : ℂ × ℝ | p.1 - e₁ ∈ Complex.slitPlane ∧
        1 - (e₂ - e₁) / (p.1 - e₁) * (p.2 : ℂ) ^ 2 ∈ Complex.slitPlane ∧
        1 - (e₃ - e₁) / (p.1 - e₁) * (p.2 : ℂ) ^ 2 ∈ Complex.slitPlane} := by
    rintro ⟨w, u⟩ ⟨hw, hu⟩
    exact hVW_sub ⟨hr_ball (Metric.closedBall_subset_ball (by linarith) hw), hIccW hu⟩
  have hF_cont : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (Metric.closedBall w₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) := by
    intro p hp
    have ⟨hp1, hp2, hp3⟩ := hcb_sub hp
    have hne : p.1 - e₁ ≠ 0 := Complex.slitPlane_ne_zero hp1
    have hc1 : ContinuousAt (fun q : ℂ × ℝ => q.1 - e₁) p := (continuous_fst.sub continuous_const).continuousAt
    have hc2 : ContinuousAt (fun q : ℂ × ℝ => 1 - (e₂ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) p :=
      continuousAt_const.sub ((continuousAt_const.div hc1 hne).mul
        ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.pow 2))
    have hc3 : ContinuousAt (fun q : ℂ × ℝ => 1 - (e₃ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) p :=
      continuousAt_const.sub ((continuousAt_const.div hc1 hne).mul
        ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.pow 2))
    have hf1 : ContinuousAt (fun q : ℂ × ℝ => (q.1 - e₁) ^ (-(1 / 2 : ℂ))) p :=
      ContinuousAt.comp (f := fun q : ℂ × ℝ => q.1 - e₁) (g := fun z : ℂ => z ^ (-(1 / 2 : ℂ)))
        (continuousAt_cpow_const hp1) hc1
    have hf2 : ContinuousAt (fun q : ℂ × ℝ => (1 - (e₂ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) p :=
      ContinuousAt.comp (f := fun q : ℂ × ℝ => 1 - (e₂ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2)
        (g := fun z : ℂ => z ^ (-(1 / 2 : ℂ))) (continuousAt_cpow_const hp2) hc2
    have hf3 : ContinuousAt (fun q : ℂ × ℝ => (1 - (e₃ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) p :=
      ContinuousAt.comp (f := fun q : ℂ × ℝ => 1 - (e₃ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2)
        (g := fun z : ℂ => z ^ (-(1 / 2 : ℂ))) (continuousAt_cpow_const hp3) hc3
    exact (hf1.mul (hf2.mul hf3)).continuousWithinAt
  have hF'_cont : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) (Metric.closedBall w₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) := by
    intro p hp
    have ⟨hp1, hp2, hp3⟩ := hcb_sub hp
    have hne1 : p.1 - e₁ ≠ 0 := Complex.slitPlane_ne_zero hp1
    have hne2 : 1 - (e₂ - e₁) / (p.1 - e₁) * (p.2 : ℂ) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hp2
    have hne3 : 1 - (e₃ - e₁) / (p.1 - e₁) * (p.2 : ℂ) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hp3
    have hc1 : ContinuousAt (fun q : ℂ × ℝ => q.1 - e₁) p := (continuous_fst.sub continuous_const).continuousAt
    have hxi : ContinuousAt (fun q : ℂ × ℝ => (e₂ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) p :=
      (continuousAt_const.div hc1 hne1).mul ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.pow 2)
    have heta : ContinuousAt (fun q : ℂ × ℝ => (e₃ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) p :=
      (continuousAt_const.div hc1 hne1).mul ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.pow 2)
    have hf_at : ContinuousAt (fun q : ℂ × ℝ => F q.1 q.2) p := by
      have hf1 : ContinuousAt (fun q : ℂ × ℝ => (q.1 - e₁) ^ (-(1 / 2 : ℂ))) p :=
        ContinuousAt.comp (f := fun q : ℂ × ℝ => q.1 - e₁) (g := fun z : ℂ => z ^ (-(1 / 2 : ℂ)))
          (continuousAt_cpow_const hp1) hc1
      have hf2 : ContinuousAt (fun q : ℂ × ℝ => (1 - (e₂ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) p :=
        ContinuousAt.comp (f := fun q : ℂ × ℝ => 1 - (e₂ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2)
          (g := fun z : ℂ => z ^ (-(1 / 2 : ℂ))) (continuousAt_cpow_const hp2)
          (continuousAt_const.sub hxi)
      have hf3 : ContinuousAt (fun q : ℂ × ℝ => (1 - (e₃ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) p :=
        ContinuousAt.comp (f := fun q : ℂ × ℝ => 1 - (e₃ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2)
          (g := fun z : ℂ => z ^ (-(1 / 2 : ℂ))) (continuousAt_cpow_const hp3)
          (continuousAt_const.sub heta)
      exact hf1.mul (hf2.mul hf3)
    have hpre : ContinuousAt (fun q : ℂ × ℝ => -(1 / (2 * (q.1 - e₁)))) p :=
      (continuousAt_const.div (continuousAt_const.mul hc1) (mul_ne_zero (by norm_num) hne1)).neg
    have hbr : ContinuousAt (fun q : ℂ × ℝ =>
        1 + ((e₂ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) / (1 - (e₂ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) +
            ((e₃ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2) / (1 - (e₃ - e₁) / (q.1 - e₁) * (q.2 : ℂ) ^ 2)) p :=
      ((continuousAt_const.add (hxi.div (continuousAt_const.sub hxi) hne2)).add
        (heta.div (continuousAt_const.sub heta) hne3))
    exact ((hpre.mul hf_at).mul hbr).continuousWithinAt
  have hcomp : IsCompact (Metric.closedBall w₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall w₀ (r / 2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'_cont
  have hdiff_w : ∀ w ∈ Metric.ball w₀ (r / 2), ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun z => F z u) (F' w u) w := by
    intro w hw u hu
    have ⟨hp1, hp2, hp3⟩ := hcb_sub
      (show (w, u) ∈ Metric.closedBall w₀ (r / 2) ×ˢ Icc (0 : ℝ) 1 from
        ⟨Metric.ball_subset_closedBall hw, hu⟩)
    have hne1 : w - e₁ ≠ 0 := Complex.slitPlane_ne_zero hp1
    have hne2 : 1 - (e₂ - e₁) / (w - e₁) * (u : ℂ) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hp2
    have hne3 : 1 - (e₃ - e₁) / (w - e₁) * (u : ℂ) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hp3
    have hd1 : HasDerivAt (fun z => (z - e₁) ^ (-(1 / 2 : ℂ)))
        ((-(1 / 2 : ℂ)) * (w - e₁) ^ (-(1 / 2 : ℂ) - 1) * 1) w :=
      ((hasDerivAt_id w).sub_const e₁).cpow_const hp1
    have hd_arg2 : HasDerivAt (fun z => 1 - (e₂ - e₁) / (z - e₁) * (u : ℂ) ^ 2)
        ((e₂ - e₁) / (w - e₁) ^ 2 * (u : ℂ) ^ 2) w := by
      have hdiv := (hasDerivAt_const w (e₂ - e₁)).div ((hasDerivAt_id w).sub_const e₁) hne1
      refine ((hasDerivAt_const w (1 : ℂ)).sub (hdiv.mul_const ((u : ℂ) ^ 2))).congr_deriv ?_
      simp only [id_eq]
      field_simp [hne1]
      ring
    have hd_arg3 : HasDerivAt (fun z => 1 - (e₃ - e₁) / (z - e₁) * (u : ℂ) ^ 2)
        ((e₃ - e₁) / (w - e₁) ^ 2 * (u : ℂ) ^ 2) w := by
      have hdiv := (hasDerivAt_const w (e₃ - e₁)).div ((hasDerivAt_id w).sub_const e₁) hne1
      refine ((hasDerivAt_const w (1 : ℂ)).sub (hdiv.mul_const ((u : ℂ) ^ 2))).congr_deriv ?_
      simp only [id_eq]
      field_simp [hne1]
      ring
    have hd2 := hd_arg2.cpow_const (c := -(1 / 2 : ℂ)) hp2
    have hd3 := hd_arg3.cpow_const (c := -(1 / 2 : ℂ)) hp3
    refine (hd1.mul (hd2.mul hd3)).congr_deriv ?_
    have hstep : ∀ (z : ℂ), z ≠ 0 → z ^ (-(1 / 2 : ℂ) - 1) = z ^ (-(1 / 2 : ℂ)) / z := by
      intro z hz
      rw [Complex.cpow_sub _ _ hz, Complex.cpow_one]
    rw [hstep _ hne1, hstep _ hne2, hstep _ hne3]
    unfold F' F
    have hX' : (e₂ - e₁) / (w - e₁) ^ 2 * (u : ℂ) ^ 2 = ((e₂ - e₁) / (w - e₁) * (u : ℂ) ^ 2) / (w - e₁) := by
      field_simp [hne1]
    have hY' : (e₃ - e₁) / (w - e₁) ^ 2 * (u : ℂ) ^ 2 = ((e₃ - e₁) / (w - e₁) * (u : ℂ) ^ 2) / (w - e₁) := by
      field_simp [hne1]
    rw [hX', hY']
    have halg : ∀ (W X Y P1 P2 P3 : ℂ), W ≠ 0 → 1 - X ≠ 0 → 1 - Y ≠ 0 →
        -(1 / 2) * (P1 / W) * 1 * (P2 * P3) +
          P1 * (-(1 / 2) * (P2 / (1 - X)) * (X / W) * P3 +
            P2 * (-(1 / 2) * (P3 / (1 - Y)) * (Y / W))) =
        -(1 / (2 * W)) * (P1 * (P2 * P3)) * (1 + X / (1 - X) + Y / (1 - Y)) := by
      intro W X Y P1 P2 P3 hW hX hY
      field_simp [hW, hX, hY]
      ring
    exact halg (w - e₁) ((e₂ - e₁) / (w - e₁) * (u : ℂ) ^ 2) ((e₃ - e₁) / (w - e₁) * (u : ℂ) ^ 2)
      ((w - e₁) ^ (-(1 / 2 : ℂ)))
      ((1 - (e₂ - e₁) / (w - e₁) * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))
      ((1 - (e₃ - e₁) / (w - e₁) * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) hne1 hne2 hne3
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := 1) (μ := volume) (x₀ := w₀) (s := Metric.ball w₀ (r / 2))
    (F := F) (F' := F') (bound := fun _ => C)
    (Metric.ball_mem_nhds w₀ (half_pos hr_pos))
    (by
      filter_upwards [Metric.ball_mem_nhds w₀ (half_pos hr_pos)] with w hw
      have hcw : ContinuousOn (F w) (Icc (0 : ℝ) 1) :=
        hF_cont.comp (f := fun u : ℝ => (w, u)) (continuous_const.prodMk continuous_id).continuousOn
          (fun u hu => ⟨Metric.ball_subset_closedBall hw, hu⟩)
      exact (hcw.mono (by rw [uIoc_of_le (by norm_num)]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (by
      have hcw : ContinuousOn (F w₀) (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le (by norm_num)]
        exact hF_cont.comp (f := fun u : ℝ => (w₀, u)) (continuous_const.prodMk continuous_id).continuousOn
          (fun u hu => ⟨Metric.mem_closedBall_self (half_pos hr_pos).le, hu⟩)
      exact hcw.intervalIntegrable)
    (by
      have hcw : ContinuousOn (F' w₀) (Icc (0 : ℝ) 1) :=
        hF'_cont.comp (f := fun u : ℝ => (w₀, u)) (continuous_const.prodMk continuous_id).continuousOn
          (fun u hu => ⟨Metric.mem_closedBall_self (half_pos hr_pos).le, hu⟩)
      exact (hcw.mono (by rw [uIoc_of_le (by norm_num)]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (Filter.Eventually.of_forall fun u hu w hw => by
      rw [uIoc_of_le (by norm_num)] at hu
      exact hC (w, u) ⟨Metric.ball_subset_closedBall hw, Ioc_subset_Icc_self hu⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u hu w hw => by
      rw [uIoc_of_le (by norm_num)] at hu
      exact hdiff_w w hw u (Ioc_subset_Icc_self hu))
  
  have hFTC : (∫ u in (0 : ℝ)..1, F' w₀ u) =
      -1 / (2 * (w₀ - e₁) ^ ((3 : ℂ) / 2) *
        (1 - (e₂ - e₁) / (w₀ - e₁)) ^ ((1 : ℂ) / 2) *
        (1 - (e₃ - e₁) / (w₀ - e₁)) ^ ((1 : ℂ) / 2)) := by
    let Φ : ℝ → ℂ := fun u => -(1 / (2 * (w₀ - e₁))) * ((u : ℂ) * F w₀ u)
    have hΦ_deriv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ (F' w₀ u) u := by
      intro u hu
      rw [uIcc_of_le (by norm_num)] at hu
      have hp1 := hw₀
      have hp2 := hξ₀ u hu
      have hp3 := hη₀ u hu
      have hne1 : w₀ - e₁ ≠ 0 := Complex.slitPlane_ne_zero hp1
      have hne2 : 1 - (e₂ - e₁) / (w₀ - e₁) * (u : ℂ) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hp2
      have hne3 : 1 - (e₃ - e₁) / (w₀ - e₁) * (u : ℂ) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hp3
      have hdu : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have hdu2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (u : ℂ)) u :=
        (hdu.pow 2).congr_deriv (by ring)
      have hda2 : HasDerivAt (fun x : ℝ => 1 - (e₂ - e₁) / (w₀ - e₁) * (x : ℂ) ^ 2)
          (-((e₂ - e₁) / (w₀ - e₁) * (2 * (u : ℂ)))) u :=
        ((hasDerivAt_const u (1 : ℂ)).sub (hdu2.const_mul ((e₂ - e₁) / (w₀ - e₁)))).congr_deriv (by ring)
      have hda3 : HasDerivAt (fun x : ℝ => 1 - (e₃ - e₁) / (w₀ - e₁) * (x : ℂ) ^ 2)
          (-((e₃ - e₁) / (w₀ - e₁) * (2 * (u : ℂ)))) u :=
        ((hasDerivAt_const u (1 : ℂ)).sub (hdu2.const_mul ((e₃ - e₁) / (w₀ - e₁)))).congr_deriv (by ring)
      have hc2 : HasDerivAt (fun x : ℝ => (1 - (e₂ - e₁) / (w₀ - e₁) * (x : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))
          ((-(1 / 2 : ℂ) * (1 - (e₂ - e₁) / (w₀ - e₁) * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ) - 1)) *
            (-((e₂ - e₁) / (w₀ - e₁) * (2 * (u : ℂ))))) u := by
        have hc := (hasDerivAt_id (1 - (e₂ - e₁) / (w₀ - e₁) * (u : ℂ) ^ 2)).cpow_const (c := -(1 / 2 : ℂ)) hp2
        refine ((hc.hasFDerivAt.restrictScalars ℝ).comp u hda2.hasFDerivAt).hasDerivAt.congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, one_smul, id_eq, smul_eq_mul]
        ring
      have hc3 : HasDerivAt (fun x : ℝ => (1 - (e₃ - e₁) / (w₀ - e₁) * (x : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))
          ((-(1 / 2 : ℂ) * (1 - (e₃ - e₁) / (w₀ - e₁) * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ) - 1)) *
            (-((e₃ - e₁) / (w₀ - e₁) * (2 * (u : ℂ))))) u := by
        have hc := (hasDerivAt_id (1 - (e₃ - e₁) / (w₀ - e₁) * (u : ℂ) ^ 2)).cpow_const (c := -(1 / 2 : ℂ)) hp3
        refine ((hc.hasFDerivAt.restrictScalars ℝ).comp u hda3.hasFDerivAt).hasDerivAt.congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, one_smul, id_eq, smul_eq_mul]
        ring
      have hdF := (hc2.mul hc3).const_mul ((w₀ - e₁) ^ (-(1 / 2 : ℂ)))
      have hdΦ := (hdu.mul hdF).const_mul (-(1 / (2 * (w₀ - e₁))))
      refine hdΦ.congr_deriv ?_
      have hstep : ∀ (z : ℂ), z ≠ 0 → z ^ (-(1 / 2 : ℂ) - 1) = z ^ (-(1 / 2 : ℂ)) / z := by
        intro z hz; rw [Complex.cpow_sub _ _ hz, Complex.cpow_one]
      rw [hstep _ hne2, hstep _ hne3]
      unfold F' F
      have halg : ∀ (W a2 a3 U P1 P2 P3 : ℂ), W ≠ 0 → 1 - a2 * U ^ 2 ≠ 0 → 1 - a3 * U ^ 2 ≠ 0 →
          -(1 / (2 * W)) * (1 * (P1 * (P2 * P3)) + U * (P1 *
            ((-(1 / 2 : ℂ) * (P2 / (1 - a2 * U ^ 2)) * -(a2 * (2 * U))) * P3 +
              P2 * (-(1 / 2 : ℂ) * (P3 / (1 - a3 * U ^ 2)) * -(a3 * (2 * U)))))) =
          -(1 / (2 * W)) * (P1 * (P2 * P3)) *
            (1 + a2 * U ^ 2 / (1 - a2 * U ^ 2) + a3 * U ^ 2 / (1 - a3 * U ^ 2)) := by
        intro W a2 a3 U P1 P2 P3 hW hX hY
        field_simp [hW, hX, hY]
        ring
      exact halg (w₀ - e₁) ((e₂ - e₁) / (w₀ - e₁)) ((e₃ - e₁) / (w₀ - e₁)) (u : ℂ)
        ((w₀ - e₁) ^ (-(1 / 2 : ℂ)))
        ((1 - (e₂ - e₁) / (w₀ - e₁) * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))
        ((1 - (e₃ - e₁) / (w₀ - e₁) * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) hne1 hne2 hne3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hleib.1]
    unfold Φ F
    simp only [Complex.ofReal_one, one_pow, mul_one, one_mul, Complex.ofReal_zero, zero_mul]
    have hne1 : w₀ - e₁ ≠ 0 := Complex.slitPlane_ne_zero hw₀
    have hne2 : 1 - (e₂ - e₁) / (w₀ - e₁) ≠ 0 := by
      simpa using Complex.slitPlane_ne_zero (hξ₀ 1 (by simp))
    have hne3 : 1 - (e₃ - e₁) / (w₀ - e₁) ≠ 0 := by
      simpa using Complex.slitPlane_ne_zero (hη₀ 1 (by simp))
    have hp1 : (w₀ - e₁) * (w₀ - e₁) ^ ((1 / 2 : ℂ)) = (w₀ - e₁) ^ ((3 : ℂ) / 2) := by
      rw [show (3 : ℂ) / 2 = 1 + (1 / 2 : ℂ) by ring, Complex.cpow_add _ _ hne1, Complex.cpow_one]
    have hinv : ∀ (z : ℂ), z ≠ 0 → z ^ (-(1 / 2 : ℂ)) = (z ^ ((1 / 2 : ℂ)))⁻¹ := fun z _ =>
      Complex.cpow_neg z (1 / 2 : ℂ)
    rw [hinv _ hne1, hinv _ hne2, hinv _ hne3]
    have h1ne : (w₀ - e₁) ^ ((1 : ℂ) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hne1 h.1
    have h2ne : (1 - (e₂ - e₁) / (w₀ - e₁)) ^ ((1 : ℂ) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hne2 h.1
    have h3ne : (1 - (e₃ - e₁) / (w₀ - e₁)) ^ ((1 : ℂ) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hne3 h.1
    rw [← hp1]
    field_simp [hne1, h1ne, h2ne, h3ne]
    ring
  rw [← hFTC]
  exact hleib.2

lemma cpow_mul_pos_real (z : ℂ) {r : ℝ} (hr : 0 < r) (p : ℂ) :
    (z * (r : ℂ)) ^ p = z ^ p * (r : ℂ) ^ p := by
  by_cases hz : z = 0
  · subst hz
    by_cases hp : p = 0
    · subst hp; simp
    · simp [Complex.zero_cpow hp]
  · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hzr : z * (r : ℂ) ≠ 0 := mul_ne_zero hz hr_ne
    rw [Complex.cpow_def_of_ne_zero hzr, Complex.cpow_def_of_ne_zero hz,
      Complex.cpow_def_of_ne_zero hr_ne, ← Complex.exp_add, ← add_mul]
    congr 2
    rw [Complex.log_mul hz hr_ne]
    simp [Complex.arg_ofReal_of_nonneg hr.le, Complex.neg_pi_lt_arg, Complex.arg_le_pi]

lemma inv_sq_slitPlane_and_cpow {c : ℂ} (hc : 0 < c.re) :
    (c ^ 2)⁻¹ ∈ Complex.slitPlane ∧ ((c ^ 2)⁻¹) ^ ((3 : ℂ) / 2) = (c ^ 3)⁻¹ := by
  have hc_ne : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have harg_abs : |c.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hc)
  have harg_lo : -(Real.pi / 2) < c.arg := (abs_lt.mp harg_abs).1
  have harg_hi : c.arg < Real.pi / 2 := (abs_lt.mp harg_abs).2
  have hlog_sq : Complex.log (c ^ 2) = 2 * Complex.log c := by
    rw [sq, Complex.log_mul hc_ne hc_ne ⟨by linarith, by linarith⟩]
    ring
  have harg_sq : (c ^ 2).arg = 2 * c.arg := by
    have h := congrArg Complex.im hlog_sq
    simpa [Complex.log_im] using h
  have harg_sq_ne : (c ^ 2).arg ≠ Real.pi := by linarith
  have hsq_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  have hslit : (c ^ 2)⁻¹ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro hle
    have hre : ((c ^ 2)⁻¹).re ≤ 0 := hle.1
    have him : ((c ^ 2)⁻¹).im = 0 := hle.2
    have harg_inv : ((c ^ 2)⁻¹).arg = Real.pi := by
      have hne : (c ^ 2)⁻¹ ≠ 0 := inv_ne_zero hsq_ne
      have hlt : ((c ^ 2)⁻¹).re < 0 := lt_of_le_of_ne hre (fun h0 => hne (Complex.ext h0 him))
      exact Complex.arg_eq_pi_iff.mpr ⟨hlt, him⟩
    have hlog_inv := Complex.log_inv (c ^ 2) harg_sq_ne
    have him_eq := congrArg Complex.im hlog_inv
    simp only [Complex.log_im, Complex.neg_im] at him_eq
    linarith
  refine ⟨hslit, ?_⟩
  rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hsq_ne), Complex.log_inv (c ^ 2) harg_sq_ne, hlog_sq]
  have hexp : -(2 * Complex.log c) * ((3 : ℂ) / 2) = -(3 * Complex.log c) := by ring
  rw [hexp, Complex.exp_neg, show (3 : ℂ) * Complex.log c = (3 : ℕ) * Complex.log c by norm_num,
    Complex.exp_nat_mul, Complex.exp_log hc_ne]

lemma part6_complex_appell (a e₁ e₂ e₃ : ℂ) (γx γy dx dy : ℝ → ℂ)
    (ha : a ^ 3 ≠ -1)
    (hfac : ∀ t : ℂ, 4 * t ^ 3 - g₂ a * t - g₃ a = 4 * (t - e₁) * (t - e₂) * (t - e₃))
    (hx0 : γx 0 = 0) (hy0 : γy 0 = 1) (hdx0 : dx 0 ≠ 0)
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γx (dx s) s ∧ HasDerivAt γy (dy s) s)
    (hcdx : ContinuousOn dx (Icc (0 : ℝ) 1)) (_hcdy : ContinuousOn dy (Icc (0 : ℝ) 1))
    (hcur : ∀ s ∈ Icc (0 : ℝ) 1, (γx s) ^ 3 + (γy s) ^ 3 - 3 * a * γx s * γy s = 1)
    (hden : ∀ s ∈ Icc (0 : ℝ) 1, (γy s) ^ 2 - a * γx s ≠ 0)
    (hdel : ∀ s ∈ Ioc (0 : ℝ) 1, a * γx s - γy s + 1 ≠ 0)
    (hslit : ∀ s ∈ Ioc (0 : ℝ) 1,
      let w := weierstrassP a (γx s) (γy s)
      w - e₁ ∈ Complex.slitPlane ∧
      (∀ u ∈ Icc (0 : ℝ) 1, 1 - (e₂ - e₁) / (w - e₁) * (u : ℂ) ^ 2 ∈ Complex.slitPlane) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, 1 - (e₃ - e₁) / (w - e₁) * (u : ℂ) ^ 2 ∈ Complex.slitPlane)) :
    let w₁ := weierstrassP a (γx 1) (γy 1)
    let q₁ := weierstrassQ a (γx 1) (γy 1)
    let ξ₁ := (e₂ - e₁) / (w₁ - e₁)
    let η₁ := (e₃ - e₁) / (w₁ - e₁)
    let σ := -q₁ / (2 * (w₁ - e₁) ^ ((3 : ℂ) / 2) * (1 - ξ₁) ^ ((1 : ℂ) / 2) * (1 - η₁) ^ ((1 : ℂ) / 2))
    σ ^ 2 = 1 ∧
    (0 < (dx 0).re → σ = 1) ∧
    ((dx 0).re < 0 → σ = -1) ∧
    (∫ s in (0 : ℝ)..1, dx s / ((γy s) ^ 2 - a * γx s)) =
      σ * (w₁ - e₁) ^ (-(1 / 2 : ℂ)) * appellF1Half ξ₁ η₁ := by
  let w : ℝ → ℂ := fun s => weierstrassP a (γx s) (γy s)
  let q : ℝ → ℂ := fun s => weierstrassQ a (γx s) (γy s)
  let ξ : ℝ → ℂ := fun s => (e₂ - e₁) / (w s - e₁)
  let η : ℝ → ℂ := fun s => (e₃ - e₁) / (w s - e₁)
  let D : ℝ → ℂ := fun s =>
    2 * (w s - e₁) ^ ((3 : ℂ) / 2) * (1 - ξ s) ^ ((1 : ℂ) / 2) * (1 - η s) ^ ((1 : ℂ) / 2)
  let ρ : ℝ → ℂ := fun s => -q s / D s
  let A : ℂ → ℂ := fun z =>
    (z - e₁) ^ (-(1 / 2 : ℂ)) * appellF1Half ((e₂ - e₁) / (z - e₁)) ((e₃ - e₁) / (z - e₁))
  have ha1 : a ^ 3 + 1 ≠ 0 := fun h => ha (eq_neg_of_add_eq_zero_left h)
  have hcx : ContinuousOn γx (Icc (0 : ℝ) 1) :=
    fun s hs => (hderiv s hs).1.continuousAt.continuousWithinAt
  have hcy : ContinuousOn γy (Icc (0 : ℝ) 1) :=
    fun s hs => (hderiv s hs).2.continuousAt.continuousWithinAt
  have hq_sq : ∀ s ∈ Ioc (0 : ℝ) 1, (q s) ^ 2 = 4 * (w s) ^ 3 - g₂ a * w s - g₃ a := by
    intro s hs
    have hd := hdel s hs
    have hc := hcur s (Ioc_subset_Icc_self hs)
    have hdiff : (q s) ^ 2 - (4 * (w s) ^ 3 - g₂ a * w s - g₃ a) =
        -4 * (a ^ 3 + 1) ^ 2 * ((γx s) ^ 3 + (γy s) ^ 3 - 3 * a * γx s * γy s - 1) /
          (27 * (a * γx s - γy s + 1) ^ 3) := by
      unfold q w weierstrassP weierstrassQ g₂ g₃
      field_simp [hd]
      ring
    rw [hc, sub_self, mul_zero, zero_div] at hdiff
    exact sub_eq_zero.mp hdiff
  have hD_ne : ∀ s ∈ Ioc (0 : ℝ) 1, D s ≠ 0 := by
    intro s hs
    have ⟨h1, h2, h3⟩ := hslit s hs
    have hn1 : w s - e₁ ≠ 0 := Complex.slitPlane_ne_zero h1
    have hn2 : 1 - ξ s ≠ 0 := by simpa [ξ] using Complex.slitPlane_ne_zero (h2 1 (by simp))
    have hn3 : 1 - η s ≠ 0 := by simpa [η] using Complex.slitPlane_ne_zero (h3 1 (by simp))
    have hp1 : (w s - e₁) ^ ((3 : ℂ) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hn1 h.1
    have hp2 : (1 - ξ s) ^ ((1 : ℂ) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hn2 h.1
    have hp3 : (1 - η s) ^ ((1 : ℂ) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hn3 h.1
    unfold D
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp1) hp2) hp3
  have hD_sq : ∀ s ∈ Ioc (0 : ℝ) 1, (D s) ^ 2 = (q s) ^ 2 := by
    intro s hs
    have ⟨h1, h2, h3⟩ := hslit s hs
    have hn1 : w s - e₁ ≠ 0 := Complex.slitPlane_ne_zero h1
    have hn2 : 1 - ξ s ≠ 0 := by simpa [ξ] using Complex.slitPlane_ne_zero (h2 1 (by simp))
    have hn3 : 1 - η s ≠ 0 := by simpa [η] using Complex.slitPlane_ne_zero (h3 1 (by simp))
    have hp1 : ((w s - e₁) ^ ((3 : ℂ) / 2)) ^ 2 = (w s - e₁) ^ 3 := by
      rw [sq, ← Complex.cpow_add _ _ hn1]
      norm_num
    have hp2 : ((1 - ξ s) ^ ((1 : ℂ) / 2)) ^ 2 = 1 - ξ s := by
      rw [sq, ← Complex.cpow_add _ _ hn2]
      norm_num
    have hp3 : ((1 - η s) ^ ((1 : ℂ) / 2)) ^ 2 = 1 - η s := by
      rw [sq, ← Complex.cpow_add _ _ hn3]
      norm_num
    rw [hq_sq s hs, hfac (w s)]
    unfold D
    rw [mul_pow, mul_pow, mul_pow, hp1, hp2, hp3]
    unfold ξ η
    field_simp [hn1]
    ring
  have hρ_sq : ∀ s ∈ Ioc (0 : ℝ) 1, (ρ s) ^ 2 = 1 := by
    intro s hs
    unfold ρ
    rw [div_pow, neg_sq, ← hD_sq s hs, div_self (pow_ne_zero 2 (hD_ne s hs))]
  have hcw : ContinuousOn w (Ioc (0 : ℝ) 1) := by
    unfold w weierstrassP
    have h1 := hcx.mono Ioc_subset_Icc_self
    have h2 := hcy.mono Ioc_subset_Icc_self
    refine ((continuousOn_const.mul h1).div (continuousOn_const.mul ((continuousOn_const.mul h1).sub h2 |>.add continuousOn_const))
      (fun s hs => mul_ne_zero (by norm_num) (hdel s hs))).sub continuousOn_const
  have hcq : ContinuousOn q (Ioc (0 : ℝ) 1) := by
    unfold q weierstrassQ
    have h1 := hcx.mono Ioc_subset_Icc_self
    have h2 := hcy.mono Ioc_subset_Icc_self
    refine ((continuousOn_const.mul (h2.add continuousOn_const)).neg).div
      (continuousOn_const.mul ((continuousOn_const.mul h1).sub h2 |>.add continuousOn_const))
      (fun s hs => mul_ne_zero (by norm_num) (hdel s hs))
  have hcD : ContinuousOn D (Ioc (0 : ℝ) 1) := by
    intro s hs
    have ⟨h1, h2, h3⟩ := hslit s hs
    have hn1 : w s - e₁ ≠ 0 := Complex.slitPlane_ne_zero h1
    have hcw_s : ContinuousWithinAt (fun t => w t - e₁) (Ioc (0 : ℝ) 1) s :=
      (hcw s hs).sub continuousWithinAt_const
    have hc1 : ContinuousWithinAt (fun t => (w t - e₁) ^ ((3 : ℂ) / 2)) (Ioc (0 : ℝ) 1) s :=
      ContinuousAt.comp_continuousWithinAt (g := fun z : ℂ => z ^ ((3 : ℂ) / 2))
        (continuousAt_cpow_const h1) hcw_s
    have h2_1 : 1 - ξ s ∈ Complex.slitPlane := by simpa [ξ] using h2 1 (by simp)
    have h3_1 : 1 - η s ∈ Complex.slitPlane := by simpa [η] using h3 1 (by simp)
    have hcξ : ContinuousWithinAt (fun t => 1 - ξ t) (Ioc (0 : ℝ) 1) s :=
      continuousWithinAt_const.sub (continuousWithinAt_const.div hcw_s hn1)
    have hcη : ContinuousWithinAt (fun t => 1 - η t) (Ioc (0 : ℝ) 1) s :=
      continuousWithinAt_const.sub (continuousWithinAt_const.div hcw_s hn1)
    have hc2 : ContinuousWithinAt (fun t => (1 - ξ t) ^ ((1 : ℂ) / 2)) (Ioc (0 : ℝ) 1) s :=
      ContinuousAt.comp_continuousWithinAt (g := fun z : ℂ => z ^ ((1 : ℂ) / 2))
        (continuousAt_cpow_const h2_1) hcξ
    have hc3 : ContinuousWithinAt (fun t => (1 - η t) ^ ((1 : ℂ) / 2)) (Ioc (0 : ℝ) 1) s :=
      ContinuousAt.comp_continuousWithinAt (g := fun z : ℂ => z ^ ((1 : ℂ) / 2))
        (continuousAt_cpow_const h3_1) hcη
    exact ((continuousWithinAt_const.mul hc1).mul hc2).mul hc3
  have hcρ : ContinuousOn ρ (Ioc (0 : ℝ) 1) :=
    hcq.neg.div hcD hD_ne
  
  have hρ_const : ∀ s ∈ Ioc (0 : ℝ) 1, ρ s = ρ 1 := by
    let U₁ := {z : ℂ | ‖z - 1‖ < 1}
    let U₂ := {z : ℂ | ‖z + 1‖ < 1}
    have hU₁ : IsOpen U₁ := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hU₂ : IsOpen U₂ := isOpen_lt (continuous_id.add continuous_const).norm continuous_const
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro z h1 h2
      have h1' : ‖z - 1‖ < 1 := h1
      have h2' : ‖z + 1‖ < 1 := h2
      have htri : ‖(2 : ℂ)‖ ≤ ‖z + 1‖ + ‖z - 1‖ := by
        calc ‖(2 : ℂ)‖ = ‖(z + 1) - (z - 1)‖ := by congr 1; ring
          _ ≤ ‖z + 1‖ + ‖z - 1‖ := norm_sub_le _ _
      have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith
    have hpc : IsPreconnected (ρ '' Ioc (0 : ℝ) 1) := isPreconnected_Ioc.image ρ hcρ
    have hsub : ρ '' Ioc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
      rintro _ ⟨s, hs, rfl⟩
      rcases sq_eq_one_iff.mp (hρ_sq s hs) with h1 | hm1
      · left; simp [U₁, h1]
      · right; simp [U₂, hm1]
    have h1mem : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, le_refl 1⟩
    rcases sq_eq_one_iff.mp (hρ_sq 1 h1mem) with h1 | hm1
    · have hsub1 := hpc.subset_left_of_subset_union hU₁ hU₂ hdisj hsub
        ⟨ρ 1, ⟨1, h1mem, rfl⟩, by simp [U₁, h1]⟩
      intro s hs
      have hmem := hsub1 ⟨s, hs, rfl⟩
      rcases sq_eq_one_iff.mp (hρ_sq s hs) with h | h
      · rw [h, h1]
      · exfalso; rw [h] at hmem; simp [U₁] at hmem; norm_num at hmem
    · have hsub2 := hpc.subset_right_of_subset_union hU₁ hU₂ hdisj hsub
        ⟨ρ 1, ⟨1, h1mem, rfl⟩, by simp [U₂, hm1]⟩
      intro s hs
      have hmem := hsub2 ⟨s, hs, rfl⟩
      rcases sq_eq_one_iff.mp (hρ_sq s hs) with h | h
      · exfalso; rw [h] at hmem; simp [U₂] at hmem; norm_num at hmem
      · rw [h, hm1]
  
  have hcur_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      ((γy s) ^ 2 - a * γx s) * dy s = -((γx s) ^ 2 - a * γy s) * dx s := by
    intro s hs
    have hd := (((hderiv s hs).1.pow 3).add ((hderiv s hs).2.pow 3)).sub
      ((((hderiv s hs).1.const_mul (3 * a)).mul (hderiv s hs).2))
    have hd_within : HasDerivWithinAt (fun t => (γx t) ^ 3 + (γy t) ^ 3 - 3 * a * γx t * γy t)
        (3 * (γx s) ^ 2 * dx s + 3 * (γy s) ^ 2 * dy s -
          (3 * a * dx s * γy s + 3 * a * γx s * dy s)) (Icc (0 : ℝ) 1) s :=
      (hd.congr_deriv (by ring)).hasDerivWithinAt
    have hconst_within : HasDerivWithinAt (fun t => (γx t) ^ 3 + (γy t) ^ 3 - 3 * a * γx t * γy t)
        0 (Icc (0 : ℝ) 1) s :=
      (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (1 : ℂ)).congr (fun t ht => hcur t ht) (hcur s hs)
    have hzero : 3 * (γx s) ^ 2 * dx s + 3 * (γy s) ^ 2 * dy s -
          (3 * a * dx s * γy s + 3 * a * γx s * dy s) = 0 := by
      have heq := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs).eq hd_within hconst_within
      have h1 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) heq
      simpa using h1
    linear_combination hzero / 3
  have hw_deriv : ∀ s ∈ Ioc (0 : ℝ) 1,
      HasDerivAt w (q s * (dx s / ((γy s) ^ 2 - a * γx s))) s := by
    intro s hs
    have hs_icc := Ioc_subset_Icc_self hs
    have hdx := (hderiv s hs_icc).1
    have hdy := (hderiv s hs_icc).2
    have hdel_s := hdel s hs
    have hden_s := hden s hs_icc
    have hnum : HasDerivAt (fun t => (a ^ 3 + 1) * γx t) ((a ^ 3 + 1) * dx s) s :=
      hdx.const_mul (a ^ 3 + 1)
    have hdm : HasDerivAt (fun t => 3 * (a * γx t - γy t + 1)) (3 * (a * dx s - dy s)) s :=
      (((hdx.const_mul a).sub hdy).add_const 1).const_mul 3
    have hw_d := (hnum.div hdm (mul_ne_zero (by norm_num) hdel_s)).sub_const (a ^ 2 / 4)
    refine hw_d.congr_deriv ?_
    unfold q weierstrassQ
    have hcd := hcur_deriv s hs_icc
    have hc := hcur s hs_icc
    have hdy_eq : dy s = -((γx s) ^ 2 - a * γy s) * dx s / ((γy s) ^ 2 - a * γx s) :=
      eq_div_of_mul_eq hden_s (by rw [mul_comm]; exact hcd)
    rw [hdy_eq]
    field_simp [hdel_s, hden_s]
    linear_combination -dx s * hc
  
  have hσ_sq : (ρ 1) ^ 2 = 1 := hρ_sq 1 ⟨by norm_num, le_refl 1⟩
  have hcomp_deriv : ∀ s ∈ Ioc (0 : ℝ) 1,
      HasDerivAt (fun t => ρ 1 * A (w t)) (dx s / ((γy s) ^ 2 - a * γx s)) s := by
    intro s hs
    have ⟨h1, h2, h3⟩ := hslit s hs
    have hAd := hasDerivAt_appellF1_scaled e₁ e₂ e₃ (w s) h1 h2 h3
    have hcomp := (hAd.comp s (hw_deriv s hs)).const_mul (ρ 1)
    refine hcomp.congr_deriv ?_
    have hρs : ρ s = ρ 1 := hρ_const s hs
    have hmul : ρ 1 * (-1 / D s * q s) = 1 := by
      have : -1 / D s * q s = ρ s := by unfold ρ; ring
      rw [this, hρs, ← sq, hσ_sq]
    calc ρ 1 * (-1 / D s * (q s * (dx s / ((γy s) ^ 2 - a * γx s))))
        = (ρ 1 * (-1 / D s * q s)) * (dx s / ((γy s) ^ 2 - a * γx s)) := by ring
      _ = dx s / ((γy s) ^ 2 - a * γx s) := by rw [hmul, one_mul]
  
  have hγx_tend : Tendsto γx (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc0 : ContinuousAt γx 0 := (hderiv 0 ⟨le_refl 0, by norm_num⟩).1.continuousAt
    rw [← hx0]
    exact hc0.tendsto.mono_left nhdsWithin_le_nhds
  have hγy_tend : Tendsto γy (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc0 : ContinuousAt γy 0 := (hderiv 0 ⟨le_refl 0, by norm_num⟩).2.continuousAt
    rw [← hy0]
    exact hc0.tendsto.mono_left nhdsWithin_le_nhds
  have hdel_tend : Tendsto (fun s => a * γx s - γy s + 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((hγx_tend.const_mul a).sub hγy_tend).add (tendsto_const_nhds (x := (1 : ℂ)))
    simpa using h
  have hslope_tend : Tendsto (fun s : ℝ => γx s / (s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (dx 0)) := by
    have hd0 := (hderiv 0 ⟨le_refl 0, by norm_num⟩).1
    have h1 := hd0.tendsto_slope_zero_right
    have heq : (fun s : ℝ => s⁻¹ • (γx (0 + s) - γx 0)) =ᶠ[𝓝[>] (0 : ℝ)] fun s : ℝ => γx s / (s : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [zero_add, hx0, sub_zero, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    exact h1.congr' heq
  have hratio_tend : Tendsto (fun s => (a ^ 3 + 1) * (γx s) ^ 3 / (3 * (a * γx s - γy s + 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    let B : ℝ → ℂ := fun s =>
      3 * ((a * γx s + 1) ^ 2 - a * γx s) -
        3 * (a * γx s - γy s + 1) * (a * γx s + 1) + (a * γx s - γy s + 1) ^ 2
    have hB_tend : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 3) := by
      have h1 : Tendsto (fun s => a * γx s + 1) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (hγx_tend.const_mul a).add tendsto_const_nhds
      have h2 : Tendsto (fun s => a * γx s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hγx_tend.const_mul a
      have h := ((((h1.pow 2).sub h2).const_mul 3).sub ((hdel_tend.const_mul 3).mul h1)).add (hdel_tend.pow 2)
      simpa [B] using h
    have hev : (fun s => (a ^ 3 + 1) * (γx s) ^ 3 / (3 * (a * γx s - γy s + 1))) =ᶠ[𝓝[>] (0 : ℝ)]
        fun s => B s / 3 := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      have hds := hdel s hs
      have hcs := hcur s (Ioc_subset_Icc_self hs)
      have hid : (a ^ 3 + 1) * (γx s) ^ 3 = (a * γx s - γy s + 1) * B s := by
        unfold B; linear_combination hcs
      rw [hid]
      field_simp [hds]
    have hdiv : Tendsto (fun s => B s / 3) (𝓝[>] (0 : ℝ)) (𝓝 (3 / 3)) := hB_tend.div_const 3
    simpa using hdiv.congr' hev.symm
  have hw_asymp : Tendsto (fun s => (w s - e₁) * (γx s) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have heq : (fun s => (w s - e₁) * (γx s) ^ 2) =
        fun s => (a ^ 3 + 1) * (γx s) ^ 3 / (3 * (a * γx s - γy s + 1)) - (a ^ 2 / 4 + e₁) * (γx s) ^ 2 := by
      ext s; unfold w weierstrassP; ring
    rw [heq]
    simpa using hratio_tend.sub ((hγx_tend.pow 2).const_mul (a ^ 2 / 4 + e₁))
  have hq_asymp : Tendsto (fun s => q s * (γx s) ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (-2)) := by
    have heq : (fun s => q s * (γx s) ^ 3) =
        fun s => -((a ^ 3 + 1) * (γx s) ^ 3 / (3 * (a * γx s - γy s + 1))) * (γy s + 1) := by
      ext s; unfold q weierstrassQ; ring
    rw [heq]
    have h := hratio_tend.neg.mul (hγy_tend.add (tendsto_const_nhds (x := (1 : ℂ))))
    simpa [show -(1 : ℂ) * (1 + 1) = -2 by norm_num] using h
  have hw_inv_tend : Tendsto (fun s => (w s - e₁)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s => (γx s) ^ 2 / ((w s - e₁) * (γx s) ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun s => (γx s) ^ 2 / ((w s - e₁) * (γx s) ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℂ) ^ 2 / 1)) :=
        (hγx_tend.pow 2).div hw_asymp one_ne_zero
      rwa [zero_pow (by norm_num), zero_div] at h
    have hev : (fun s => (γx s) ^ 2 / ((w s - e₁) * (γx s) ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun s => (w s - e₁)⁻¹ := by
      have hne0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γx s / (s : ℂ) ≠ 0 :=
        hslope_tend.eventually_ne hdx0
      filter_upwards [hne0, self_mem_nhdsWithin] with s hs hpos
      have hxne : γx s ≠ 0 := fun h => by rw [h, zero_div] at hs; exact hs rfl
      field_simp [pow_ne_zero 2 hxne]
    exact h1.congr' hev
  have hξ_tend : Tendsto ξ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : ξ = fun s => (e₂ - e₁) * (w s - e₁)⁻¹ := by ext s; unfold ξ; ring
    rw [heq]; simpa using hw_inv_tend.const_mul (e₂ - e₁)
  have hη_tend : Tendsto η (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : η = fun s => (e₃ - e₁) * (w s - e₁)⁻¹ := by ext s; unfold η; ring
    rw [heq]; simpa using hw_inv_tend.const_mul (e₃ - e₁)
  
  have hA_tend : Tendsto (fun s => A (w s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow_tend : Tendsto (fun s => (w s - e₁) ^ (-(1 / 2 : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_inv : Tendsto (fun s => ‖(w s - e₁)⁻¹‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hw_inv_tend
      have hsqrt : Tendsto (fun s => Real.sqrt ‖(w s - e₁)⁻¹‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h : Tendsto (Real.sqrt ∘ fun s => ‖(w s - e₁)⁻¹‖) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_inv
        rwa [Real.sqrt_zero] at h
      refine squeeze_zero_norm' ?_ (by simpa using hsqrt.const_mul (Real.exp (Real.pi / 2)))
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      have hne : w s - e₁ ≠ 0 := Complex.slitPlane_ne_zero (hslit s hs).1
      rw [Real.norm_of_nonneg (norm_nonneg _), Complex.norm_cpow_of_ne_zero hne]
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_im,
        Complex.div_ofNat_im, Complex.one_im, zero_div, neg_zero, mul_zero, Real.exp_zero, div_one]
      rw [Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← norm_inv]
      have hexp1 : (1 : ℝ) ≤ Real.exp (Real.pi / 2) := Real.one_le_exp (by positivity)
      nlinarith [Real.sqrt_nonneg ‖(w s - e₁)⁻¹‖]
    have hF1_bdd : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖appellF1Half (ξ s) (η s)‖ ≤ 4 := by
      have hξ_sm : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖ξ s‖ ≤ 1 / 2 :=
        (tendsto_zero_iff_norm_tendsto_zero.mp hξ_tend).eventually (Iic_mem_nhds (by norm_num))
      have hη_sm : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖η s‖ ≤ 1 / 2 :=
        (tendsto_zero_iff_norm_tendsto_zero.mp hη_tend).eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [hξ_sm, hη_sm] with s hξs hηs
      unfold appellF1Half
      calc ‖∫ u in (0 : ℝ)..1, (1 - ξ s * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) *
              (1 - η s * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))‖
          ≤ 4 * |(1 : ℝ) - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
            rw [uIoc_of_le (by norm_num)] at hu
            have hbound_one : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
                ‖(1 - z * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤ 2 := by
              intro z hz
              have hzu : ‖z * (u : ℂ) ^ 2‖ ≤ 1 / 2 := by
                rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
                have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
                nlinarith [norm_nonneg z]
              have hnorm_lo : (1 : ℝ) / 2 ≤ ‖1 - z * (u : ℂ) ^ 2‖ := by
                have h := norm_sub_norm_le (1 : ℂ) (z * (u : ℂ) ^ 2)
                rw [norm_one] at h
                linarith
              have hne : 1 - z * (u : ℂ) ^ 2 ≠ 0 := by
                intro h0; rw [h0, norm_zero] at hnorm_lo; linarith
              rw [Complex.norm_cpow_of_ne_zero hne]
              simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_im,
                Complex.div_ofNat_im, Complex.one_im, zero_div, neg_zero, mul_zero,
                Real.exp_zero, div_one]
              rw [Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow]
              have hsq : (1 : ℝ) / 2 ≤ Real.sqrt ‖1 - z * (u : ℂ) ^ 2‖ := by
                rw [Real.le_sqrt (by norm_num) (by linarith)]
                linarith
              rw [inv_le_comm₀ (by linarith) (by norm_num)]
              linarith
            rw [norm_mul]
            calc ‖(1 - ξ s * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))‖ * ‖(1 - η s * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))‖
                ≤ 2 * 2 := mul_le_mul (hbound_one (ξ s) hξs) (hbound_one (η s) hηs) (norm_nonneg _) (by norm_num)
              _ = 4 := by norm_num
        _ = 4 := by norm_num
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hpow_tend).mul_const 4)
    filter_upwards [hF1_bdd] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hA_eq : A (w s) = (w s - e₁) ^ (-(1 / 2 : ℂ)) * appellF1Half (ξ s) (η s) := rfl
    rw [hA_eq, norm_mul]
    have hpow_eq : -(1 / 2 : ℂ) = -(2⁻¹ : ℂ) := by ring
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  
  have hint_cont : ContinuousOn (fun s => dx s / ((γy s) ^ 2 - a * γx s)) (Icc (0 : ℝ) 1) :=
    hcdx.div ((hcy.pow 2).sub (continuousOn_const.mul hcx)) hden
  have hInt_eq : (∫ s in (0 : ℝ)..1, dx s / ((γy s) ^ 2 - a * γx s)) = ρ 1 * A (w 1) := by
    have hftc : ∀ δ ∈ Ioo (0 : ℝ) 1,
        (∫ s in δ..1, dx s / ((γy s) ^ 2 - a * γx s)) = ρ 1 * A (w 1) - ρ 1 * A (w δ) := by
      intro δ hδ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ρ 1 * A (w t))
        (fun s hs => by
          rw [uIcc_of_le hδ.2.le] at hs
          exact hcomp_deriv s ⟨lt_of_lt_of_le hδ.1 hs.1, hs.2⟩)
        (by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hδ.2.le]
          exact hint_cont.mono (fun s hs => ⟨le_trans hδ.1.le hs.1, hs.2⟩))
    have hL : Tendsto (fun δ : ℝ => ∫ s in δ..1, dx s / ((γy s) ^ 2 - a * γx s))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in (0 : ℝ)..1, dx s / ((γy s) ^ 2 - a * γx s))) := by
      have hcont_I : ContinuousOn (fun δ : ℝ => ∫ s in δ..1, dx s / ((γy s) ^ 2 - a * γx s)) (Icc (0 : ℝ) 1) := by
        have h1 : ∀ δ ∈ Icc (0 : ℝ) 1,
            (∫ s in δ..1, dx s / ((γy s) ^ 2 - a * γx s)) =
              (∫ s in (0 : ℝ)..1, dx s / ((γy s) ^ 2 - a * γx s)) -
                (∫ s in (0 : ℝ)..δ, dx s / ((γy s) ^ 2 - a * γx s)) := by
          intro δ hδ
          have hi1 : IntervalIntegrable (fun s => dx s / ((γy s) ^ 2 - a * γx s)) volume 0 δ :=
            (hint_cont.mono (by rw [uIcc_of_le hδ.1]; exact fun s hs => ⟨hs.1, le_trans hs.2 hδ.2⟩)).intervalIntegrable
          have hi2 : IntervalIntegrable (fun s => dx s / ((γy s) ^ 2 - a * γx s)) volume δ 1 :=
            (hint_cont.mono (by rw [uIcc_of_le hδ.2]; exact fun s hs => ⟨le_trans hδ.1 hs.1, hs.2⟩)).intervalIntegrable
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          linear_combination hadd
        have hint01 : IntervalIntegrable (fun s => dx s / ((γy s) ^ 2 - a * γx s)) volume 0 1 := by
          apply ContinuousOn.intervalIntegrable
          rwa [uIcc_of_le (by norm_num)]
        have hprim : ContinuousOn (fun δ : ℝ => ∫ s in (0 : ℝ)..δ, dx s / ((γy s) ^ 2 - a * γx s)) (Icc (0 : ℝ) 1) := by
          have h := intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) (b₁ := (0 : ℝ)) (b₂ := 1)
            hint01 (by simp)
          rwa [uIcc_of_le (by norm_num)] at h
        exact (continuousOn_const.sub hprim).congr h1
      exact (hcont_I 0 (by simp)).mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) Ioo_subset_Icc_self))
    have hR : Tendsto (fun δ : ℝ => ρ 1 * A (w 1) - ρ 1 * A (w δ))
        (𝓝[>] (0 : ℝ)) (𝓝 (ρ 1 * A (w 1))) := by
      simpa using tendsto_const_nhds.sub (hA_tend.const_mul (ρ 1))
    have hev : (fun δ : ℝ => ∫ s in δ..1, dx s / ((γy s) ^ 2 - a * γx s)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun δ => ρ 1 * A (w 1) - ρ 1 * A (w δ) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
      exact hftc δ hδ
    exact tendsto_nhds_unique hL (hR.congr' hev.symm)
  
  have hsign : ∀ (c : ℂ) (ε : ℂ), 0 < c.re → c ^ 2 = (dx 0) ^ 2 → c ^ 3 = ε * (dx 0) ^ 3 →
      ρ 1 = ε := by
    intro c ε hc_re hcsq hccub
    have ⟨hslit_c, hcpow_c⟩ := inv_sq_slitPlane_and_cpow hc_re
    have hws2 : Tendsto (fun s : ℝ => (w s - e₁) * (s : ℂ) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 ((c ^ 2)⁻¹)) := by
      have h1 : Tendsto (fun s : ℝ => ((w s - e₁) * (γx s) ^ 2) / (γx s / (s : ℂ)) ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 ((c ^ 2)⁻¹)) := by
        rw [hcsq, ← one_div]
        exact hw_asymp.div (hslope_tend.pow 2) (pow_ne_zero 2 hdx0)
      have hev : (fun s : ℝ => ((w s - e₁) * (γx s) ^ 2) / (γx s / (s : ℂ)) ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
          fun s : ℝ => (w s - e₁) * (s : ℂ) ^ 2 := by
        filter_upwards [hslope_tend.eventually_ne hdx0, self_mem_nhdsWithin] with s hs hpos
        have hxne : γx s ≠ 0 := fun h => by rw [h, zero_div] at hs; exact hs rfl
        have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        field_simp [hxne, hsne]
      exact h1.congr' hev
    have hqs3 : Tendsto (fun s : ℝ => q s * (s : ℂ) ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (-2 / (dx 0) ^ 3)) := by
      have h1 : Tendsto (fun s : ℝ => (q s * (γx s) ^ 3) / (γx s / (s : ℂ)) ^ 3)
          (𝓝[>] (0 : ℝ)) (𝓝 (-2 / (dx 0) ^ 3)) :=
        hq_asymp.div (hslope_tend.pow 3) (pow_ne_zero 3 hdx0)
      have hev : (fun s : ℝ => (q s * (γx s) ^ 3) / (γx s / (s : ℂ)) ^ 3) =ᶠ[𝓝[>] (0 : ℝ)]
          fun s : ℝ => q s * (s : ℂ) ^ 3 := by
        filter_upwards [hslope_tend.eventually_ne hdx0, self_mem_nhdsWithin] with s hs hpos
        have hxne : γx s ≠ 0 := fun h => by rw [h, zero_div] at hs; exact hs rfl
        have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        field_simp [hxne, hsne]
      exact h1.congr' hev
    have hcp1 : Tendsto (fun s : ℝ => ((w s - e₁) * (s : ℂ) ^ 2) ^ ((3 : ℂ) / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 ((c ^ 3)⁻¹)) := by
      rw [← hcpow_c]
      exact (continuousAt_cpow_const (b := (3 : ℂ) / 2) hslit_c).tendsto.comp hws2
    have hcp2 : Tendsto (fun s : ℝ => (1 - ξ s) ^ ((1 : ℂ) / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1slit : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
      have hsub : Tendsto (fun s => 1 - ξ s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hξ_tend
      have h : Tendsto ((fun z : ℂ => z ^ ((1 : ℂ) / 2)) ∘ fun s => 1 - ξ s) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℂ) ^ ((1 : ℂ) / 2))) :=
        (continuousAt_cpow_const (b := (1 : ℂ) / 2) h1slit).tendsto.comp hsub
      rwa [Complex.one_cpow] at h
    have hcp3 : Tendsto (fun s : ℝ => (1 - η s) ^ ((1 : ℂ) / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1slit : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
      have hsub : Tendsto (fun s => 1 - η s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hη_tend
      have h : Tendsto ((fun z : ℂ => z ^ ((1 : ℂ) / 2)) ∘ fun s => 1 - η s) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℂ) ^ ((1 : ℂ) / 2))) :=
        (continuousAt_cpow_const (b := (1 : ℂ) / 2) h1slit).tendsto.comp hsub
      rwa [Complex.one_cpow] at h
    have hden_tend : Tendsto (fun s : ℝ =>
        2 * ((w s - e₁) * (s : ℂ) ^ 2) ^ ((3 : ℂ) / 2) * (1 - ξ s) ^ ((1 : ℂ) / 2) * (1 - η s) ^ ((1 : ℂ) / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * (c ^ 3)⁻¹)) := by
      simpa using ((hcp1.const_mul 2).mul hcp2).mul hcp3
    have hc_ne : c ≠ 0 := by intro h; rw [h] at hc_re; simp at hc_re
    have hρ_tend : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 ε) := by
      have hq_div := hqs3.neg.div hden_tend (mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 3 hc_ne)))
      have hval : -(-2 / (dx 0) ^ 3) / (2 * (c ^ 3)⁻¹) = ε := by
        rw [hccub]
        field_simp [pow_ne_zero 3 hdx0]
      rw [hval] at hq_div
      have hev : (fun s : ℝ => -(q s * (s : ℂ) ^ 3) /
          (2 * ((w s - e₁) * (s : ℂ) ^ 2) ^ ((3 : ℂ) / 2) * (1 - ξ s) ^ ((1 : ℂ) / 2) *
            (1 - η s) ^ ((1 : ℂ) / 2))) =ᶠ[𝓝[>] (0 : ℝ)] ρ := by
        filter_upwards [self_mem_nhdsWithin] with s (hpos : 0 < s)
        have hs2 : 0 < s ^ 2 := sq_pos_of_pos hpos
        have hs_cp : ((s ^ 2 : ℝ) : ℂ) ^ ((3 : ℂ) / 2) = (s : ℂ) ^ 3 := by
          rw [show ((3 : ℂ) / 2) = (((3 : ℝ) / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hs2.le]
          rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hpos.le]
          norm_num
        have hmul_s : ((w s - e₁) * (s : ℂ) ^ 2) ^ ((3 : ℂ) / 2) =
            (w s - e₁) ^ ((3 : ℂ) / 2) * (s : ℂ) ^ 3 := by
          have : (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, cpow_mul_pos_real (w s - e₁) hs2 ((3 : ℂ) / 2), hs_cp]
        rw [hmul_s]
        unfold ρ D
        have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        field_simp [hs_ne]
      exact hq_div.congr' hev
    have hρ_const_tend : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 (ρ 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact (hρ_const s hs).symm
    exact tendsto_nhds_unique hρ_const_tend hρ_tend
  refine ⟨hσ_sq, ?_, ?_, ?_⟩
  · intro hpos
    exact hsign (dx 0) 1 hpos rfl (by ring)
  · intro hneg
    exact hsign (-dx 0) (-1) (by simpa using hneg) (by ring) (by ring)
  · simpa [A, w, ξ, η, ρ, D, mul_assoc] using hInt_eq

end OMA.P_mo_348620_c3

theorem OMA.solution : type_of% @OMA.S_mo_348620_c3.main :=
  ⟨OMA.P_mo_348620_c3.part1_birational,
   OMA.P_mo_348620_c3.part2_explicit,
   OMA.P_mo_348620_c3.part3_neg_one,
   OMA.P_mo_348620_c3.part4_gt_neg_one,
   OMA.P_mo_348620_c3.part5_lt_neg_one,
   OMA.P_mo_348620_c3.part6_complex_appell,
   OMA.P_mo_348620_c3.part7_appell_series⟩
