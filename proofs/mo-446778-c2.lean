import OMAStatements.S_mo_446778_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_446778_c2

namespace OMA.P_mo_446778_c2

open Filter Topology

noncomputable def series (s : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, s n * x ^ n

lemma ofScalars_sum_eq_series (s : ℕ → ℝ) :
    (FormalMultilinearSeries.ofScalars ℝ s).sum = series s := by
  ext x
  exact tsum_congr fun n => by simp [mul_comm]

lemma summable_abs_of_enorm_lt_radius {s : ℕ → ℝ} {x : ℝ}
    (hx : ‖x‖ₑ < (FormalMultilinearSeries.ofScalars ℝ s).radius) :
    Summable (fun n : ℕ => |s n| * |x| ^ n) := by
  have h := (FormalMultilinearSeries.ofScalars ℝ s).summable_norm_apply (x := x) (by
    simpa [Metric.mem_eball, edist_zero_right] using hx)
  refine h.congr fun n => ?_
  simp [mul_comm]

lemma summable_nat_mul_abs_of_enorm_lt_radius {s : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ENNReal.ofReal ρ < (FormalMultilinearSeries.ofScalars ℝ s).radius) :
    Summable (fun n : ℕ => (n : ℝ) * |s n| * ρ ^ n) := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hρ
  have hrtop : r ≠ ⊤ := ne_top_of_lt hr2
  have hpos : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have hof : ENNReal.ofReal r.toReal = r := ENNReal.ofReal_toReal hrtop
  have hρr : ρ < r.toReal := by
    rw [← hof] at hr1
    exact (ENNReal.ofReal_lt_ofReal_iff (by
      by_contra h
      push Not at h
      have : r.toReal = 0 := le_antisymm h hpos
      rw [this, ENNReal.ofReal_zero] at hr1
      exact not_lt_bot hr1)).mp hr1
  have hrpos : 0 < r.toReal := lt_of_le_of_lt hρ0 hρr
  have hsr : Summable (fun n : ℕ => |s n| * r.toReal ^ n) := by
    have hrad : ‖r.toReal‖ₑ < (FormalMultilinearSeries.ofScalars ℝ s).radius := by
      rwa [Real.enorm_eq_ofReal (le_of_lt hrpos), hof]
    exact (summable_abs_of_enorm_lt_radius hrad).congr fun n => by rw [abs_of_pos hrpos]
  obtain ⟨C, hC⟩ := hsr.tendsto_atTop_zero.isBoundedUnder_le
  have hC' : ∃ M : ℝ, ∀ n : ℕ, |s n| * r.toReal ^ n ≤ M := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
    exact ⟨max C (∑ i ∈ Finset.range (N + 1), |s i| * r.toReal ^ i), fun n => by
      by_cases hn : N ≤ n
      · exact le_trans (hN n hn) (le_max_left _ _)
      · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        exact le_trans (Finset.single_le_sum (f := fun i => |s i| * r.toReal ^ i) (fun i _ =>
          mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hrpos) _)) hmem) (le_max_right _ _)⟩
  obtain ⟨M, hM⟩ := hC'
  have hq0 : 0 ≤ ρ / r.toReal := div_nonneg hρ0 (le_of_lt hrpos)
  have hq1 : ‖ρ / r.toReal‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0, div_lt_one hrpos]
    exact hρr
  have hgeom : Summable (fun n : ℕ => M * ((n : ℝ) * (ρ / r.toReal) ^ n)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq1).congr fun n => by simp).mul_left M
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hpow : ρ ^ n = r.toReal ^ n * (ρ / r.toReal) ^ n := by
    rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hrpos)]
  calc (n : ℝ) * |s n| * ρ ^ n
      = (|s n| * r.toReal ^ n) * ((n : ℝ) * (ρ / r.toReal) ^ n) := by rw [hpow]; ring
    _ ≤ M * ((n : ℝ) * (ρ / r.toReal) ^ n) := mul_le_mul_of_nonneg_right (hM n) (by positivity)

lemma hasDerivAt_series {s : ℕ → ℝ} {x : ℝ}
    (hx : ‖x‖ₑ < (FormalMultilinearSeries.ofScalars ℝ s).radius) :
    HasDerivAt (series s) (∑' n : ℕ, s n * (n : ℝ) * x ^ (n - 1)) x := by
  have hx_lt : ENNReal.ofReal |x| < (FormalMultilinearSeries.ofScalars ℝ s).radius := by
    simpa [Real.enorm_eq_ofReal_abs] using hx
  obtain ⟨r, hr1, hr2⟩ := exists_between hx_lt
  have hrtop : r ≠ ⊤ := ne_top_of_lt hr2
  set ρ : ℝ := r.toReal
  have hρ_of : ENNReal.ofReal ρ = r := ENNReal.ofReal_toReal hrtop
  have hxρ : |x| < ρ := by
    have hpos : 0 ≤ ρ := ENNReal.toReal_nonneg
    rw [← hρ_of] at hr1
    exact (ENNReal.ofReal_lt_ofReal_iff (by
      by_contra h
      push Not at h
      have : ρ = 0 := le_antisymm h hpos
      rw [this, ENNReal.ofReal_zero] at hr1
      exact not_lt_bot hr1)).mp hr1
  have hρpos : 0 < ρ := lt_of_le_of_lt (abs_nonneg x) hxρ
  have hρrad : ENNReal.ofReal ρ < (FormalMultilinearSeries.ofScalars ℝ s).radius := by
    rwa [hρ_of]
  have hu : Summable (fun n : ℕ => (n : ℝ) * |s n| * ρ ^ (n - 1)) := by
    have h := (summable_nat_mul_abs_of_enorm_lt_radius (le_of_lt hρpos) hρrad).mul_right ρ⁻¹
    refine h.congr fun n => ?_
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [ne_of_gt hρpos]
  have hsum0 : Summable (fun n : ℕ => s n * (0 : ℝ) ^ n) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  exact hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-ρ) ρ) (y₀ := (0 : ℝ))
    (g := fun n y => s n * y ^ n) (g' := fun n y => s n * (n : ℝ) * y ^ (n - 1))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by
      simpa [mul_assoc] using (hasDerivAt_pow n y).const_mul (s n))
    (fun n y hy => by
      have hyρ : |y| ≤ ρ := le_of_lt (abs_lt.mpr hy)
      have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
      simp only [Real.norm_eq_abs, abs_mul, hn_abs, abs_pow]
      have hpow : |y| ^ (n - 1) ≤ ρ ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg y) hyρ _
      calc |s n| * (n : ℝ) * |y| ^ (n - 1)
          = (n : ℝ) * |s n| * |y| ^ (n - 1) := by ring
        _ ≤ (n : ℝ) * |s n| * ρ ^ (n - 1) := mul_le_mul_of_nonneg_left hpow (by positivity))
    ⟨by linarith, hρpos⟩ hsum0 (abs_lt.mp hxρ)

lemma hasSum_weighted_of_inside {s : ℕ → ℝ} {x A B : ℝ}
    (hx : ‖x‖ₑ < (FormalMultilinearSeries.ofScalars ℝ s).radius) :
    HasSum (fun n : ℕ => s n * (A * n + B) * x ^ n)
      (A * (x * deriv (series s) x) + B * series s x) := by
  have hd : HasDerivAt (series s) (∑' n : ℕ, s n * (n : ℝ) * x ^ (n - 1)) x :=
    hasDerivAt_series hx
  have hsum_s : Summable (fun n : ℕ => s n * x ^ n) := by
    refine Summable.of_norm ?_
    refine (summable_abs_of_enorm_lt_radius hx).congr fun n => ?_
    simp [Real.norm_eq_abs]
  have hsum_ns : Summable (fun n : ℕ => s n * (n : ℝ) * x ^ n) := by
    have hρ : ENNReal.ofReal |x| < (FormalMultilinearSeries.ofScalars ℝ s).radius := by
      simpa [Real.enorm_eq_ofReal_abs] using hx
    refine Summable.of_norm ?_
    refine (summable_nat_mul_abs_of_enorm_lt_radius (abs_nonneg x) hρ).congr fun n => ?_
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, hn_abs]
    ring
  have hderiv_mul : x * deriv (series s) x = ∑' n : ℕ, s n * (n : ℝ) * x ^ n := by
    rw [hd.deriv, ← tsum_mul_left]
    congr 1; ext n
    cases n with
    | zero => simp
    | succ k => simp [pow_succ]; ring
  rw [hderiv_mul, series]
  have h1 := hsum_ns.hasSum.mul_left A
  have h2 := hsum_s.hasSum.mul_left B
  exact (h1.add h2).congr_fun fun n => by ring

lemma analyticOnNhd_series (s : ℕ → ℝ) :
    AnalyticOnNhd ℝ (series s) {x : ℝ | ‖x‖ₑ < (FormalMultilinearSeries.ofScalars ℝ s).radius} := by
  intro x hx
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℝ s).radius :=
    lt_of_le_of_lt zero_le hx
  have hfp := (FormalMultilinearSeries.ofScalars ℝ s).hasFPowerSeriesOnBall hrad
  rw [ofScalars_sum_eq_series] at hfp
  exact hfp.analyticOnNhd x (by simpa [Metric.mem_eball, edist_zero_right] using hx)

lemma series_transform_eq_near_zero {p : ℕ} (hp : 0 < p) {r : ℝ} {s : ℕ → ℝ} {y : ℝ}
    (hry : |r * y| < 1)
    (hy : ENNReal.ofReal ((|y| / (1 - |r * y|) ^ 2) ^ p) <
      (FormalMultilinearSeries.ofScalars ℝ s).radius) :
    series (transform p r s) y =
      1 / (1 + r * y) * series s ((y / (1 + r * y) ^ 2) ^ p) := by
  set f : ℕ → ℕ → ℝ := fun m n =>
    if p * n ≤ m then
      (-r) ^ (m - p * n) * (Nat.choose (m + p * n) (m - p * n) : ℝ) * s n * y ^ m
    else 0
  have h1sub_pos : 0 < 1 - |r * y| := by linarith
  have h1add_pos : 0 < 1 + r * y := by linarith [(abs_lt.mp hry).1]
  have hrow : ∀ m : ℕ, ∑' n : ℕ, f m n = transform p r s m * y ^ m := by
    intro m
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · simp only [transform, Finset.sum_mul, f]
      refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      have hnot : ¬ p * n ≤ m := by
        have hle : n ≤ p * n := Nat.le_mul_of_pos_left n hp
        omega
      simp [f, hnot]
  have hcol_abs : ∀ n : ℕ, HasSum (fun m : ℕ => |f m n|)
      (1 / (1 - |r * y|) * (|s n| * ((|y| / (1 - |r * y|) ^ 2) ^ p) ^ n)) := by
    intro n
    rw [← hasSum_nat_add_iff' (p * n)]
    have hzero : ∑ i ∈ Finset.range (p * n), |f i n| = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlt : i < p * n := Finset.mem_range.mp hi
      simp [f, not_le.mpr hlt]
    rw [hzero, sub_zero]
    have hnorm : ‖|r * y|‖ < 1 := by rwa [Real.norm_eq_abs, abs_abs]
    have hg := (hasSum_choose_mul_geometric_of_norm_lt_one (2 * (p * n)) hnorm).mul_left
      (|s n| * |y| ^ (p * n))
    have hval : |s n| * |y| ^ (p * n) * (1 / (1 - |r * y|) ^ (2 * (p * n) + 1)) =
        1 / (1 - |r * y|) * (|s n| * ((|y| / (1 - |r * y|) ^ 2) ^ p) ^ n) := by
      rw [← pow_mul, div_pow, ← pow_mul, pow_succ]
      have hmul : 2 * (p * n) = (p * n) * 2 := by ring
      rw [hmul, pow_mul]
      field_simp [ne_of_gt h1sub_pos]
    rw [hval] at hg
    refine hg.congr_fun fun k => ?_
    have hle : p * n ≤ k + p * n := Nat.le_add_left _ _
    simp only [f, hle, ↓reduceIte, Nat.add_sub_cancel]
    have hch : Nat.choose (k + p * n + p * n) k = Nat.choose (k + 2 * (p * n)) (2 * (p * n)) := by
      rw [show k + p * n + p * n = k + 2 * (p * n) by ring,
          Nat.choose_symm_add]
    rw [hch]
    have hch_abs : |(Nat.choose (k + 2 * (p * n)) (2 * (p * n)) : ℝ)| =
        (Nat.choose (k + 2 * (p * n)) (2 * (p * n)) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    simp only [abs_mul, abs_pow, abs_neg, pow_add, hch_abs]
    ring
  have hcol : ∀ n : ℕ, HasSum (fun m : ℕ => f m n)
      (1 / (1 + r * y) * (s n * ((y / (1 + r * y) ^ 2) ^ p) ^ n)) := by
    intro n
    rw [← hasSum_nat_add_iff' (p * n)]
    have hzero : ∑ i ∈ Finset.range (p * n), f i n = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlt : i < p * n := Finset.mem_range.mp hi
      simp [f, not_le.mpr hlt]
    rw [hzero, sub_zero]
    have hnorm : ‖-r * y‖ < 1 := by
      rw [Real.norm_eq_abs, neg_mul, abs_neg]
      exact hry
    have hg := (hasSum_choose_mul_geometric_of_norm_lt_one (2 * (p * n)) hnorm).mul_left
      (s n * y ^ (p * n))
    have h1sub : 1 - -r * y = 1 + r * y := by ring
    rw [h1sub] at hg
    have hval : s n * y ^ (p * n) * (1 / (1 + r * y) ^ (2 * (p * n) + 1)) =
        1 / (1 + r * y) * (s n * ((y / (1 + r * y) ^ 2) ^ p) ^ n) := by
      rw [← pow_mul, div_pow, ← pow_mul, pow_succ]
      have hmul : 2 * (p * n) = (p * n) * 2 := by ring
      rw [hmul, pow_mul]
      field_simp [ne_of_gt h1add_pos]
    rw [hval] at hg
    refine hg.congr_fun fun k => ?_
    have hle : p * n ≤ k + p * n := Nat.le_add_left _ _
    simp only [f, hle, ↓reduceIte, Nat.add_sub_cancel]
    have hch : Nat.choose (k + p * n + p * n) k = Nat.choose (k + 2 * (p * n)) (2 * (p * n)) := by
      rw [show k + p * n + p * n = k + 2 * (p * n) by ring,
          Nat.choose_symm_add]
    rw [hch, pow_add, neg_mul]
    rw [show (-(r * y)) ^ k = (-r) ^ k * y ^ k by rw [show -(r * y) = (-r) * y by ring, mul_pow]]
    ring
  have hrad_y : ‖(|y| / (1 - |r * y|) ^ 2) ^ p‖ₑ <
      (FormalMultilinearSeries.ofScalars ℝ s).radius := by
    have hnn : 0 ≤ (|y| / (1 - |r * y|) ^ 2) ^ p := by positivity
    rwa [Real.enorm_eq_ofReal hnn]
  have hs_outer : Summable (fun n : ℕ =>
      1 / (1 - |r * y|) * (|s n| * ((|y| / (1 - |r * y|) ^ 2) ^ p) ^ n)) := by
    have hnn : 0 ≤ (|y| / (1 - |r * y|) ^ 2) ^ p := by positivity
    have h := (summable_abs_of_enorm_lt_radius hrad_y).mul_left (1 / (1 - |r * y|))
    rwa [abs_of_nonneg hnn] at h
  have hprod_abs : Summable (fun q : ℕ × ℕ => |f q.2 q.1|) := by
    rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
    refine ⟨fun n => (hcol_abs n).summable, ?_⟩
    exact hs_outer.congr fun n => ((hcol_abs n).tsum_eq).symm
  have hprod_abs' : Summable (fun q : ℕ × ℕ => |f q.1 q.2|) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod_abs
  have hprod : Summable (Function.uncurry fun m n => f m n) :=
    hprod_abs'.of_norm_bounded fun q => by simp [Real.norm_eq_abs, Function.uncurry]
  calc series (transform p r s) y
      = ∑' m : ℕ, transform p r s m * y ^ m := rfl
    _ = ∑' m : ℕ, ∑' n : ℕ, f m n := tsum_congr fun m => (hrow m).symm
    _ = ∑' n : ℕ, ∑' m : ℕ, f m n := hprod.tsum_comm.symm
    _ = ∑' n : ℕ, 1 / (1 + r * y) * (s n * ((y / (1 + r * y) ^ 2) ^ p) ^ n) :=
        tsum_congr fun n => (hcol n).tsum_eq
    _ = 1 / (1 + r * y) * series s ((y / (1 + r * y) ^ 2) ^ p) := by
        rw [series, tsum_mul_left]

lemma part1 :
    ∀ (p : ℕ) (r α A B : ℝ) (s : ℕ → ℝ), 0 < p → |r| < |α| →
    let c := (α + r) ^ 2 / α
    let C := c ^ p
    let D := r * (A / p - 2 * B) / (α + r)
    let t := transform p r s
    Inside s (1 / C) → Inside t (1 / α) →
    ∃ L R : ℝ,
      HasSum (fun n : ℕ => s n * (A * n + B) / C ^ n) L ∧
      HasSum (fun m : ℕ => t m * (A / p * m + B + D) / α ^ m) R ∧
      L = c / (α - r) * R := by
  intro p r α A B s hp hrα
  dsimp only
  intro hs ht
  set c : ℝ := (α + r) ^ 2 / α
  set C : ℝ := c ^ p
  set D : ℝ := r * (A / p - 2 * B) / (α + r)
  set t : ℕ → ℝ := transform p r s
  set Rs : ENNReal := (FormalMultilinearSeries.ofScalars ℝ s).radius
  set Rt : ENNReal := (FormalMultilinearSeries.ofScalars ℝ t).radius
  have hα_ne : α ≠ 0 := by
    intro h; subst h; simp at hrα; linarith [abs_nonneg r]
  have hα_pos_abs : 0 < |α| := abs_pos.mpr hα_ne
  have hαr_add_ne : α + r ≠ 0 := by
    intro h
    have : r = -α := by linarith
    rw [this, abs_neg] at hrα
    exact lt_irrefl _ hrα
  have hαr_sub_ne : α - r ≠ 0 := by
    intro h
    have : r = α := by linarith
    rw [this] at hrα
    exact lt_irrefl _ hrα
  have hc_ne : c ≠ 0 := div_ne_zero (pow_ne_zero 2 hαr_add_ne) hα_ne
  have hC_ne : C ≠ 0 := pow_ne_zero p hc_ne
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have h1rα_ne : 1 + r * (1 / α) ≠ 0 := by
    have : 1 + r * (1 / α) = (α + r) / α := by field_simp [hα_ne]
    rw [this]; exact div_ne_zero hαr_add_ne hα_ne
  have h1rα_sub_ne : 1 - r * (1 / α) ≠ 0 := by
    have : 1 - r * (1 / α) = (α - r) / α := by field_simp [hα_ne]
    rw [this]; exact div_ne_zero hαr_sub_ne hα_ne
  set u : ℝ → ℝ := fun y => (y / (1 + r * y) ^ 2) ^ p
  set g : ℝ → ℝ := fun y => 1 / (1 + r * y) * series s (u y)
  have hu_at : u (1 / α) = 1 / C := by
    simp only [u, C, c]
    have : (1 / α) / (1 + r * (1 / α)) ^ 2 = α / (α + r) ^ 2 := by
      field_simp [hα_ne, hαr_add_ne]
    rw [this, one_div, ← inv_pow, inv_div]
  set U : Set ℝ := {y : ℝ | ‖y‖ₑ < Rt ∧ |r * y| < 1 ∧ ‖u y‖ₑ < Rs}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have h1y_ne : 1 + r * y ≠ 0 := by linarith [(abs_lt.mp hy.2.1).1]
    have hcont_u : ContinuousAt u y := by
      have hc1 : ContinuousAt (fun z => z / (1 + r * z) ^ 2) y :=
        continuousAt_id.div ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
          (pow_ne_zero 2 h1y_ne)
      exact hc1.pow p
    have h1 : {z : ℝ | ‖z‖ₑ < Rt} ∈ 𝓝 y :=
      (isOpen_lt continuous_enorm continuous_const).mem_nhds hy.1
    have h2 : {z : ℝ | |r * z| < 1} ∈ 𝓝 y :=
      (isOpen_lt (continuous_const.mul continuous_id).abs continuous_const).mem_nhds hy.2.1
    have h3 : {z : ℝ | ‖u z‖ₑ < Rs} ∈ 𝓝 y :=
      (continuous_enorm.continuousAt.comp hcont_u).preimage_mem_nhds (isOpen_Iio.mem_nhds hy.2.2)
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  set a : ℝ := min 0 (1 / α)
  set b : ℝ := max 0 (1 / α)
  have hIcc_sub : Set.Icc a b ⊆ U := by
    intro y hy
    set θ : ℝ := y * α
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hα_ne with hαn | hαp
      · have h1α_neg : 1 / α < 0 := one_div_neg.mpr hαn
        have ha : a = 1 / α := min_eq_right (le_of_lt h1α_neg)
        have hb : b = 0 := max_eq_left (le_of_lt h1α_neg)
        rw [ha, hb] at hy
        exact ⟨mul_nonneg_of_nonpos_of_nonpos hy.2 (le_of_lt hαn), by
          have := mul_le_mul_of_nonpos_right hy.1 (le_of_lt hαn)
          rwa [one_div_mul_cancel hα_ne] at this⟩
      · have h1α_pos : 0 < 1 / α := one_div_pos.mpr hαp
        have ha : a = 0 := min_eq_left (le_of_lt h1α_pos)
        have hb : b = 1 / α := max_eq_right (le_of_lt h1α_pos)
        rw [ha, hb] at hy
        exact ⟨mul_nonneg hy.1 (le_of_lt hαp), by
          have := mul_le_mul_of_nonneg_right hy.2 (le_of_lt hαp)
          rwa [one_div_mul_cancel hα_ne] at this⟩
    have hy_eq : y = θ / α := by simp [θ, mul_div_cancel_right₀ _ hα_ne]
    have h1 : ‖y‖ₑ < Rt := by
      have hle : |y| ≤ |1 / α| := by
        rw [hy_eq, abs_div, abs_of_nonneg hθ.1, one_div, abs_inv]
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg α)) hθ.2
      have hle' : ‖y‖ₑ ≤ ‖1 / α‖ₑ := by
        simpa [Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hle
      exact lt_of_le_of_lt hle' ht
    set q : ℝ := r / α
    have hq_abs : |q| < 1 := by
      rw [abs_div, div_lt_one hα_pos_abs]; exact hrα
    have h2 : |r * y| < 1 := by
      have : r * y = q * θ := by rw [hy_eq]; ring
      rw [this, abs_mul, abs_of_nonneg hθ.1]
      calc |q| * θ ≤ |q| * 1 := mul_le_mul_of_nonneg_left hθ.2 (abs_nonneg q)
        _ = |q| := mul_one _
        _ < 1 := hq_abs
    have h3 : ‖u y‖ₑ < Rs := by
      have h1q_pos : 0 < 1 + q := by linarith [(abs_lt.mp hq_abs).1]
      have h1qθ_pos : 0 < 1 + q * θ := by
        have hqθ : |q * θ| < 1 := by
          rw [abs_mul, abs_of_nonneg hθ.1]
          calc |q| * θ ≤ |q| * 1 := mul_le_mul_of_nonneg_left hθ.2 (abs_nonneg q)
            _ < 1 := by linarith
        linarith [(abs_lt.mp hqθ).1]
      have hfrac : θ / (1 + q * θ) ^ 2 ≤ 1 / (1 + q) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos h1qθ_pos 2) (pow_pos h1q_pos 2)]
        have hdiff : (1 + q * θ) ^ 2 - θ * (1 + q) ^ 2 = (1 - θ) * (1 - q ^ 2 * θ) := by ring
        have hq2 : q ^ 2 < 1 := by nlinarith [sq_abs q, abs_lt.mp hq_abs]
        have hnonneg : 0 ≤ (1 - θ) * (1 - q ^ 2 * θ) :=
          mul_nonneg (by linarith [hθ.2]) (by nlinarith [hθ.1, hθ.2, hq2])
        linarith
      have hbase_le : |y / (1 + r * y) ^ 2| ≤ |(1 / α) / (1 + r * (1 / α)) ^ 2| := by
        have heq1 : r * y = q * θ := by rw [hy_eq]; ring
        have heq2 : r * (1 / α) = q := by simp [q, div_eq_mul_inv]
        rw [heq1, heq2, hy_eq, abs_div, abs_div, abs_div, abs_of_nonneg hθ.1,
            abs_pow, abs_of_pos h1qθ_pos, abs_pow, abs_of_pos h1q_pos,
            abs_one_div]
        have : θ / |α| / (1 + q * θ) ^ 2 = (θ / (1 + q * θ) ^ 2) / |α| := by ring
        have : (1 / |α|) / (1 + q) ^ 2 = (1 / (1 + q) ^ 2) / |α| := by ring
        rw [‹θ / |α| / (1 + q * θ) ^ 2 = _›, ‹(1 / |α|) / (1 + q) ^ 2 = _›]
        exact div_le_div_of_nonneg_right hfrac (le_of_lt hα_pos_abs)
      have hu_le : |u y| ≤ |1 / C| := by
        rw [← hu_at]
        simp only [u, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hbase_le p
      have hu_le' : ‖u y‖ₑ ≤ ‖1 / C‖ₑ := by
        simpa [Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hu_le
      exact lt_of_le_of_lt hu_le' hs
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := isCompact_Icc.exists_cthickening_subset_open hU_open hIcc_sub
  set V : Set ℝ := Set.Ioo (a - δ) (b + δ)
  have hV_sub : V ⊆ U := by
    intro y hy
    apply hδ_sub
    by_cases h1 : y < a
    · exact Metric.mem_cthickening_of_dist_le y a δ (Set.Icc a b) ⟨le_rfl, min_le_max⟩ (by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hy.1])
    · by_cases h2 : b < y
      · exact Metric.mem_cthickening_of_dist_le y b δ (Set.Icc a b) ⟨min_le_max, le_rfl⟩ (by
          rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hy.2])
      · exact Metric.mem_cthickening_of_dist_le y y δ (Set.Icc a b) ⟨le_of_not_gt h1, le_of_not_gt h2⟩ (by
          simp [le_of_lt hδ_pos])
  have h0_mem : (0 : ℝ) ∈ V := ⟨by linarith [min_le_left (0 : ℝ) (1 / α)],
                                by linarith [le_max_left (0 : ℝ) (1 / α)]⟩
  have h1α_mem : 1 / α ∈ V := ⟨by linarith [min_le_right (0 : ℝ) (1 / α)],
                               by linarith [le_max_right (0 : ℝ) (1 / α)]⟩
  have h0_Rs : 0 < Rs := lt_of_le_of_lt zero_le hs
  have hev_eq : series t =ᶠ[𝓝 0] g := by
    have hcont : ContinuousAt (fun y : ℝ => (|y| / (1 - |r * y|) ^ 2) ^ p) 0 := by
      have hc1 : ContinuousAt (fun y : ℝ => 1 - |r * y|) 0 :=
        continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).abs)
      have hne : 1 - |r * (0 : ℝ)| ≠ 0 := by simp
      exact (continuousAt_id.abs.div (hc1.pow 2) (pow_ne_zero 2 hne)).pow p
    have h1 : {y : ℝ | |r * y| < 1} ∈ 𝓝 0 :=
      (isOpen_lt (continuous_const.mul continuous_id).abs continuous_const).mem_nhds (by simp)
    have h2 : {y : ℝ | ENNReal.ofReal ((|y| / (1 - |r * y|) ^ 2) ^ p) < Rs} ∈ 𝓝 0 := by
      have h0val : ENNReal.ofReal ((|(0 : ℝ)| / (1 - |r * (0 : ℝ)|) ^ 2) ^ p) < Rs := by
        simpa [zero_pow (Nat.ne_of_gt hp)] using h0_Rs
      exact ((ENNReal.continuous_ofReal.continuousAt.comp hcont).preimage_mem_nhds
        (isOpen_Iio.mem_nhds h0val))
    filter_upwards [h1, h2] with y hy1 hy2
    exact series_transform_eq_near_zero hp hy1 hy2
  have han_t : AnalyticOnNhd ℝ (series t) V :=
    (analyticOnNhd_series t).mono fun y hy => (hV_sub hy).1
  have han_g : AnalyticOnNhd ℝ g V := by
    intro y hy
    have hU := hV_sub hy
    have h1y_ne : 1 + r * y ≠ 0 := by linarith [(abs_lt.mp hU.2.1).1]
    have hlin : AnalyticAt ℝ (fun z : ℝ => 1 + r * z) y :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hinv : AnalyticAt ℝ (fun z : ℝ => 1 / (1 + r * z)) y := by
      have h := AnalyticAt.inv (𝕜 := ℝ) hlin h1y_ne
      have hfun : (fun z : ℝ => 1 / (1 + r * z)) = fun z : ℝ => (1 + r * z)⁻¹ := by
        funext z; exact one_div _
      rw [hfun]
      exact h
    have hu_an : AnalyticAt ℝ u y :=
      (analyticAt_id.div (hlin.pow 2) (pow_ne_zero 2 h1y_ne)).pow p
    have hs_an : AnalyticAt ℝ (series s) (u y) := analyticOnNhd_series s (u y) hU.2.2
    exact hinv.mul (hs_an.comp hu_an)
  have heq_V : Set.EqOn (series t) g V :=
    han_t.eqOn_of_preconnected_of_eventuallyEq han_g isPreconnected_Ioo h0_mem hev_eq
  have hev_1α : series t =ᶠ[𝓝 (1 / α)] g :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h1α_mem) heq_V
  have hd_s : HasDerivAt (series s) (deriv (series s) (1 / C)) (1 / C) :=
    (hasDerivAt_series hs).differentiableAt.hasDerivAt
  have hd_s' : HasDerivAt (series s) (deriv (series s) (1 / C)) (u (1 / α)) := by
    rwa [hu_at]
  have hd_t : HasDerivAt (series t) (deriv (series t) (1 / α)) (1 / α) :=
    (hasDerivAt_series ht).differentiableAt.hasDerivAt
  set y0 : ℝ := 1 / α
  have hlin_d : HasDerivAt (fun z : ℝ => 1 + r * z) r y0 := by
    simpa using (hasDerivAt_id y0 |>.const_mul r).const_add 1
  have hinv_d : HasDerivAt (fun z : ℝ => 1 / (1 + r * z)) (-r / (1 + r * y0) ^ 2) y0 := by
    have h := (hlin_d.inv h1rα_ne).congr_deriv (by ring : -r / (1 + r * y0) ^ 2 = -r / (1 + r * y0) ^ 2)
    have hfun : (fun z : ℝ => 1 / (1 + r * z)) = fun z : ℝ => (1 + r * z)⁻¹ := by
      funext z; exact one_div _
    rw [hfun]
    exact h
  have hbase_d : HasDerivAt (fun z : ℝ => z / (1 + r * z) ^ 2)
      ((1 - r * y0) / (1 + r * y0) ^ 3) y0 := by
    have hsq_d : HasDerivAt (fun z : ℝ => (1 + r * z) ^ 2) (2 * (1 + r * y0) * r) y0 :=
      (hlin_d.pow 2).congr_deriv (by push_cast; ring)
    exact ((hasDerivAt_id y0).div hsq_d (pow_ne_zero 2 h1rα_ne)).congr_deriv
      (by field_simp [h1rα_ne]; dsimp only [id]; ring)
  have hu_d : HasDerivAt u
      ((p : ℝ) * (y0 / (1 + r * y0) ^ 2) ^ (p - 1) * ((1 - r * y0) / (1 + r * y0) ^ 3)) y0 :=
    (hbase_d.pow p).congr_deriv (by ring)
  have hsu_d : HasDerivAt (fun z => series s (u z))
      (deriv (series s) (1 / C) *
        ((p : ℝ) * (y0 / (1 + r * y0) ^ 2) ^ (p - 1) * ((1 - r * y0) / (1 + r * y0) ^ 3))) y0 :=
    hd_s'.comp y0 hu_d
  have hg_d : HasDerivAt g
      ((-r / (1 + r * y0) ^ 2) * series s (1 / C) +
       1 / (1 + r * y0) * (deriv (series s) (1 / C) *
        ((p : ℝ) * (y0 / (1 + r * y0) ^ 2) ^ (p - 1) * ((1 - r * y0) / (1 + r * y0) ^ 3)))) y0 :=
    (hinv_d.mul hsu_d).congr_deriv (by rw [hu_at])
  have hval_eq : series t y0 = 1 / (1 + r * y0) * series s (1 / C) := by
    simpa [g, hu_at] using hev_1α.eq_of_nhds
  have hder_eq : deriv (series t) y0 =
      (-r / (1 + r * y0) ^ 2) * series s (1 / C) +
      1 / (1 + r * y0) * (deriv (series s) (1 / C) *
        ((p : ℝ) * (y0 / (1 + r * y0) ^ 2) ^ (p - 1) * ((1 - r * y0) / (1 + r * y0) ^ 3))) := by
    rw [hev_1α.deriv_eq, hg_d.deriv]
  set L : ℝ := A * ((1 / C) * deriv (series s) (1 / C)) + B * series s (1 / C)
  set R : ℝ := A / p * (y0 * deriv (series t) y0) + (B + D) * series t y0
  refine ⟨L, R, ?_, ?_, ?_⟩
  · refine (hasSum_weighted_of_inside hs (A := A) (B := B)).congr_fun fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  · refine (hasSum_weighted_of_inside ht (A := A / p) (B := B + D)).congr_fun fun m => ?_
    simp only [y0]; rw [one_div, inv_pow, div_eq_mul_inv]; ring
  · have hpow_rel : y0 * (y0 / (1 + r * y0) ^ 2) ^ (p - 1) = (1 + r * y0) ^ 2 * (1 / C) := by
      have h1 : y0 / (1 + r * y0) ^ 2 * (y0 / (1 + r * y0) ^ 2) ^ (p - 1) =
          (y0 / (1 + r * y0) ^ 2) ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel hp]
      have h2 : (y0 / (1 + r * y0) ^ 2) ^ p = 1 / C := hu_at
      calc y0 * (y0 / (1 + r * y0) ^ 2) ^ (p - 1)
          = (1 + r * y0) ^ 2 * (y0 / (1 + r * y0) ^ 2) * (y0 / (1 + r * y0) ^ 2) ^ (p - 1) := by
            rw [mul_div_cancel₀ _ (pow_ne_zero 2 h1rα_ne)]
        _ = (1 + r * y0) ^ 2 * (y0 / (1 + r * y0) ^ 2 * (y0 / (1 + r * y0) ^ 2) ^ (p - 1)) := by
            ring
        _ = (1 + r * y0) ^ 2 * (1 / C) := by rw [h1, h2]
    have hD_eq : D = r * y0 / (1 + r * y0) * (A / p - 2 * B) := by
      simp only [D, y0]
      field_simp [hα_ne, hαr_add_ne]
    have hcoef_eq : c / (α - r) = (1 + r * y0) ^ 2 / (1 - r * y0) := by
      simp only [c, y0]
      field_simp [hα_ne, hαr_sub_ne]
    rw [show R = A / p * (y0 * deriv (series t) y0) + (B + D) * series t y0 from rfl,
        hval_eq, hder_eq, hD_eq, hcoef_eq]
    have hmul_s : y0 * (1 / (1 + r * y0) * (deriv (series s) (1 / C) *
        ((p : ℝ) * (y0 / (1 + r * y0) ^ 2) ^ (p - 1) * ((1 - r * y0) / (1 + r * y0) ^ 3)))) =
        (p : ℝ) * (1 - r * y0) / (1 + r * y0) ^ 2 * ((1 / C) * deriv (series s) (1 / C)) := by
      calc _ = (p : ℝ) * (1 - r * y0) / (1 + r * y0) ^ 4 *
              (y0 * (y0 / (1 + r * y0) ^ 2) ^ (p - 1)) * deriv (series s) (1 / C) := by
              field_simp [h1rα_ne]
        _ = (p : ℝ) * (1 - r * y0) / (1 + r * y0) ^ 4 *
              ((1 + r * y0) ^ 2 * (1 / C)) * deriv (series s) (1 / C) := by rw [hpow_rel]
        _ = (p : ℝ) * (1 - r * y0) / (1 + r * y0) ^ 2 * ((1 / C) * deriv (series s) (1 / C)) := by
              field_simp [h1rα_ne]
    have hdist : y0 * ((-r / (1 + r * y0) ^ 2) * series s (1 / C) +
        1 / (1 + r * y0) * (deriv (series s) (1 / C) *
          ((p : ℝ) * (y0 / (1 + r * y0) ^ 2) ^ (p - 1) * ((1 - r * y0) / (1 + r * y0) ^ 3)))) =
        -r * y0 / (1 + r * y0) ^ 2 * series s (1 / C) +
        (p : ℝ) * (1 - r * y0) / (1 + r * y0) ^ 2 * ((1 / C) * deriv (series s) (1 / C)) := by
      rw [mul_add, hmul_s]; ring
    rw [hdist]
    change A * ((1 / C) * deriv (series s) (1 / C)) + B * series s (1 / C) = _
    field_simp [h1rα_ne, h1rα_sub_ne, hp_ne]
    ring

lemma catalan_succ_mul (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 := succ_mul_catalan_eq_centralBinom k
  have hcb : (k + 1) * Nat.centralBinom (k + 1) = 2 * (2 * k + 1) * Nat.centralBinom k := by
    have := Nat.succ_mul_centralBinom_succ k
    linarith
  have hmul : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (2 * (2 * k + 1) * catalan k) := by
    calc (k + 1) * ((k + 2) * catalan (k + 1))
        = (k + 1) * Nat.centralBinom (k + 1) := by rw [h1]
      _ = 2 * (2 * k + 1) * Nat.centralBinom k := hcb
      _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [h2]
      _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

lemma ring_choose_half_succ (k : ℕ) :
    Ring.choose (1 / 2 : ℝ) (k + 1) * (-4 : ℝ) ^ (k + 1) = -2 * (catalan k : ℝ) := by
  induction k with
  | zero =>
    norm_num [Ring.choose_one_right, catalan_zero]
  | succ k ih =>
    have hstep : Ring.choose (1 / 2 : ℝ) (k + 2) =
        Ring.choose (1 / 2 : ℝ) (k + 1) * (1 / 2 - (k + 1 : ℝ)) / (k + 2 : ℝ) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul]
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast, Nat.factorial_succ]
      simp only [smul_eq_mul, npow_one, npow_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                 nsmul_eq_mul, mul_one]
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hk1, hk2]
      ring
    rw [hstep, pow_succ]
    have hcat : ((k + 2 : ℝ) * (catalan (k + 1) : ℝ)) = 2 * (2 * (k : ℝ) + 1) * (catalan k : ℝ) := by
      exact_mod_cast catalan_succ_mul k
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    calc Ring.choose (1 / 2 : ℝ) (k + 1) * (1 / 2 - (k + 1 : ℝ)) / (k + 2 : ℝ) *
            ((-4 : ℝ) ^ (k + 1) * (-4))
        = (Ring.choose (1 / 2 : ℝ) (k + 1) * (-4 : ℝ) ^ (k + 1)) *
            (2 * (2 * (k : ℝ) + 1) / (k + 2 : ℝ)) := by field_simp [hk2]; ring
      _ = (-2 * (catalan k : ℝ)) * (2 * (2 * (k : ℝ) + 1) / (k + 2 : ℝ)) := by rw [ih]
      _ = -2 * (2 * (2 * (k : ℝ) + 1) * (catalan k : ℝ)) / (k + 2 : ℝ) := by ring
      _ = -2 * ((k + 2 : ℝ) * (catalan (k + 1) : ℝ)) / (k + 2 : ℝ) := by rw [← hcat]
      _ = -2 * (catalan (k + 1) : ℝ) := by field_simp [hk2]

lemma catalan_hasSum {x : ℝ} (hx : |x| < 1 / 4) (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ => (catalan n : ℝ) * x ^ n) ((1 - Real.sqrt (1 - 4 * x)) / (2 * x)) := by
  have hmem : (-4 * x) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have : 4 * |x| < 1 := by linarith
    simpa using ENNReal.ofReal_lt_one.mpr this
  have hfp := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ)) |>.hasSum hmem
  have hsqrt : (1 + (-4 * x)) ^ (1 / 2 : ℝ) = Real.sqrt (1 - 4 * x) := by
    rw [← Real.sqrt_eq_rpow]; ring_nf
  rw [zero_add, hsqrt] at hfp
  have hfp' : HasSum (fun n : ℕ => Ring.choose (1 / 2 : ℝ) n * (-4 * x) ^ n)
      (Real.sqrt (1 - 4 * x)) := by
    refine hfp.congr_fun fun n => ?_
    simp [binomialSeries, smul_eq_mul, mul_comm]
  have hshift := (hasSum_nat_add_iff' 1).mpr hfp'
  simp only [Finset.range_one, Finset.sum_singleton, Ring.choose_zero_right, pow_zero, mul_one] at hshift
  have hdiv := hshift.mul_left (-1 / (2 * x))
  have hval : -1 / (2 * x) * (Real.sqrt (1 - 4 * x) - 1) = (1 - Real.sqrt (1 - 4 * x)) / (2 * x) := by
    field_simp [hx0]; ring
  rw [hval] at hdiv
  refine hdiv.congr_fun fun k => ?_
  symm
  calc -1 / (2 * x) * (Ring.choose (1 / 2 : ℝ) (k + 1) * (-4 * x) ^ (k + 1))
      = -1 / (2 * x) * ((Ring.choose (1 / 2 : ℝ) (k + 1) * (-4 : ℝ) ^ (k + 1)) * x ^ (k + 1)) := by
        rw [mul_pow]; ring
    _ = -1 / (2 * x) * ((-2 * (catalan k : ℝ)) * x ^ (k + 1)) := by
        rw [ring_choose_half_succ k]
    _ = (catalan k : ℝ) * x ^ k := by
        rw [pow_succ]; field_simp [hx0]

lemma catalan_le_four_pow (n : ℕ) : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by
  have h1 : catalan n ≤ Nat.centralBinom n := by
    rw [← succ_mul_catalan_eq_centralBinom]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have h2 : Nat.centralBinom n ≤ 4 ^ n := Nat.centralBinom_le_four_pow n
  exact_mod_cast le_trans h1 h2

lemma catalan_inside : Inside (fun n => (catalan n : ℝ)) (2 / 9) := by
  have hrad : ((1 / 4 : NNReal) : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℝ (fun n => (catalan n : ℝ))).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ 1 (r := 1 / 4) fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg _), show ((1 / 4 : NNReal) : ℝ) = (1 / 4 : ℝ) by norm_num]
    calc (catalan n : ℝ) * (1 / 4 : ℝ) ^ n
        ≤ (4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by
          gcongr; exact catalan_le_four_pow n
      _ = 1 := by rw [← mul_pow]; norm_num
  have hlt : ‖(2 / 9 : ℝ)‖ₑ < ((1 / 4 : NNReal) : ENNReal) := by
    rw [Real.enorm_eq_ofReal (by norm_num),
        show ((1 / 4 : NNReal) : ENNReal) = ENNReal.ofReal (1 / 4 : ℝ) by
          rw [← ENNReal.ofReal_coe_nnreal]; norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact lt_of_lt_of_le hlt hrad

lemma catalan_transform_eq :
    transform 1 1 (fun n => (catalan n : ℝ)) = fun m => if m = 0 then 1 else 0 := by
  set s : ℕ → ℝ := fun n => (catalan n : ℝ)
  set t : ℕ → ℝ := transform 1 1 s
  have hs_rad : ((1 / 4 : NNReal) : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ s).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ 1 (r := 1 / 4) fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg _), show ((1 / 4 : NNReal) : ℝ) = (1 / 4 : ℝ) by norm_num]
    calc (catalan n : ℝ) * (1 / 4 : ℝ) ^ n
        ≤ (4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by gcongr; exact catalan_le_four_pow n
      _ = 1 := by rw [← mul_pow]; norm_num
  have ht_bound : ∀ m : ℕ, |t m| ≤ (32 : ℝ) ^ m := by
    intro m
    calc |t m|
        ≤ ∑ n ∈ Finset.range (m + 1),
            |if 1 * n ≤ m then (-1 : ℝ) ^ (m - 1 * n) * (Nat.choose (m + 1 * n) (m - 1 * n) : ℝ) * s n else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (m + 1), (4 : ℝ) ^ m * (4 : ℝ) ^ m := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          simp only [one_mul, hnm, ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_one, one_pow]
          have hch_abs : |(Nat.choose (m + n) (m - n) : ℝ)| ≤ (4 : ℝ) ^ m := by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]
            have hch : (Nat.choose (m + n) (m - n) : ℝ) ≤ (2 : ℝ) ^ (m + n) := by
              exact_mod_cast Nat.choose_le_two_pow (m + n) (m - n)
            have hch' : (2 : ℝ) ^ (m + n) ≤ (4 : ℝ) ^ m := by
              have : m + n ≤ 2 * m := by omega
              calc (2 : ℝ) ^ (m + n) ≤ (2 : ℝ) ^ (2 * m) := by gcongr; norm_num
                _ = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
            exact le_trans hch hch'
          have hsn : |s n| ≤ (4 : ℝ) ^ m := by
            change |(catalan n : ℝ)| ≤ (4 : ℝ) ^ m
            rw [abs_of_nonneg (Nat.cast_nonneg _)]
            calc (catalan n : ℝ) ≤ (4 : ℝ) ^ n := catalan_le_four_pow n
              _ ≤ (4 : ℝ) ^ m := by gcongr; norm_num
          exact mul_le_mul hch_abs hsn (abs_nonneg _) (by positivity)
      _ = (m + 1 : ℝ) * (4 : ℝ) ^ m * (4 : ℝ) ^ m := by
          simp [Finset.sum_const, Finset.card_range]; ring
      _ ≤ (32 : ℝ) ^ m := by
          have hm : (m + 1 : ℝ) ≤ (2 : ℝ) ^ m := by
            exact_mod_cast Nat.lt_two_pow_self (n := m)
          calc (m + 1 : ℝ) * (4 : ℝ) ^ m * (4 : ℝ) ^ m
              ≤ (2 : ℝ) ^ m * (4 : ℝ) ^ m * (4 : ℝ) ^ m := by gcongr
            _ = (32 : ℝ) ^ m := by rw [← mul_pow, ← mul_pow]; norm_num
  have ht_rad : 0 < (FormalMultilinearSeries.ofScalars ℝ t).radius := by
    refine lt_of_lt_of_le (by norm_num : (0 : ENNReal) < ((1 / 32 : NNReal) : ENNReal)) ?_
    refine FormalMultilinearSeries.le_radius_of_bound _ 1 (r := 1 / 32) fun m => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    have hcoe : ((1 / 32 : NNReal) : ℝ) = (1 / 32 : ℝ) := by norm_num
    rw [hcoe]
    calc |t m| * (1 / 32 : ℝ) ^ m
        ≤ (32 : ℝ) ^ m * (1 / 32 : ℝ) ^ m := by gcongr; exact ht_bound m
      _ = 1 := by rw [← mul_pow]; norm_num
  have hev : series t =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
    have hball : Metric.ball (0 : ℝ) (1 / 16) ∈ 𝓝 0 := Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hball] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    by_cases hy0 : y = 0
    · subst hy0
      simp only [series]
      rw [tsum_eq_single 0 (fun m hm => by simp [zero_pow hm])]
      simp [t, transform, s, catalan_zero]
    · have hry : |1 * y| < 1 := by rw [one_mul]; linarith
      have hu_lt : |y| / (1 - |1 * y|) ^ 2 < 1 / 4 := by
        rw [one_mul]
        have hpos : 0 < 1 - |y| := by linarith
        rw [div_lt_iff₀ (pow_pos hpos 2)]
        nlinarith [abs_nonneg y]
      have hrad_y : ENNReal.ofReal ((|y| / (1 - |1 * y|) ^ 2) ^ 1) <
          (FormalMultilinearSeries.ofScalars ℝ s).radius := by
        refine lt_of_lt_of_le ?_ hs_rad
        rw [pow_one, show ((1 / 4 : NNReal) : ENNReal) = ENNReal.ofReal (1 / 4 : ℝ) by
          rw [← ENNReal.ofReal_coe_nnreal]; norm_num]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hu_lt
      rw [series_transform_eq_near_zero (by norm_num) hry hrad_y, pow_one]
      have h1y_pos : 0 < 1 + y := by linarith [(abs_lt.mp hy).1]
      have h1my_pos : 0 < 1 - y := by linarith [(abs_lt.mp hy).2]
      have hu_abs : |y / (1 + y) ^ 2| < 1 / 4 := by
        rw [abs_div, abs_pow, abs_of_pos h1y_pos, div_lt_iff₀ (pow_pos h1y_pos 2)]
        have : 1 - |y| ≤ 1 + y := by linarith [neg_abs_le y]
        nlinarith [abs_nonneg y]
      have hu_ne : y / (1 + y) ^ 2 ≠ 0 := div_ne_zero hy0 (pow_ne_zero 2 (ne_of_gt h1y_pos))
      have hS := (catalan_hasSum hu_abs hu_ne).tsum_eq
      change 1 / (1 + 1 * y) * series s (y / (1 + 1 * y) ^ 2) = 1
      rw [one_mul, series, hS]
      have hrad_sq : 1 - 4 * (y / (1 + y) ^ 2) = ((1 - y) / (1 + y)) ^ 2 := by
        field_simp [ne_of_gt h1y_pos]; ring
      rw [hrad_sq, Real.sqrt_sq (le_of_lt (div_pos h1my_pos h1y_pos))]
      field_simp [hy0, ne_of_gt h1y_pos]; ring
  have hfp_t : HasFPowerSeriesAt (series t) (FormalMultilinearSeries.ofScalars ℝ t) 0 := by
    have := (FormalMultilinearSeries.ofScalars ℝ t).hasFPowerSeriesOnBall ht_rad
    rw [ofScalars_sum_eq_series] at this
    exact this.hasFPowerSeriesAt
  have hfp_c : HasFPowerSeriesAt (fun _ : ℝ => (1 : ℝ))
      (FormalMultilinearSeries.ofScalars ℝ (fun m => if m = 0 then (1 : ℝ) else 0)) 0 := by
    obtain ⟨r, hr⟩ := (hasFPowerSeriesOnBall_const (𝕜 := ℝ) (E := ℝ) (c := (1 : ℝ)) (e := (0 : ℝ))).hasFPowerSeriesAt
    have heq : constFormalMultilinearSeries ℝ ℝ (1 : ℝ) =
        FormalMultilinearSeries.ofScalars ℝ (fun m => if m = 0 then (1 : ℝ) else 0) := by
      ext m
      cases m with
      | zero => simp [constFormalMultilinearSeries]
      | succ k => simp [constFormalMultilinearSeries]
    exact ⟨r, heq ▸ hr⟩
  have heq_fms := hfp_t.eq_formalMultilinearSeries_of_eventually hfp_c hev
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ heq_fms

lemma part2 :
    let s := fun n => (catalan n : ℝ)
    let t := transform 1 1 s
    Inside s (2 / 9) ∧ Inside t 2 ∧
    HasSum (fun n => s n * (2 / 9) ^ n) (3 / 2) ∧
    HasSum (fun m => 3 * (t m * 2 ^ m)) 3 := by
  dsimp only
  refine ⟨catalan_inside, ?_, ?_, ?_⟩
  · rw [catalan_transform_eq]
    have hrad : ((3 : NNReal) : ENNReal) ≤
        (FormalMultilinearSeries.ofScalars ℝ (fun m => if m = 0 then (1 : ℝ) else 0)).radius := by
      refine FormalMultilinearSeries.le_radius_of_bound _ 1 (r := 3) fun m => ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      cases m with
      | zero => simp
      | succ k => simp
    have hlt : ‖(2 : ℝ)‖ₑ < ((3 : NNReal) : ENNReal) := by
      rw [Real.enorm_eq_ofReal (by norm_num)]
      exact_mod_cast (by norm_num : (2 : ℝ) < 3)
    exact lt_of_lt_of_le hlt hrad
  · have h := catalan_hasSum (x := (2 / 9 : ℝ)) (by norm_num) (by norm_num)
    convert h using 1
    norm_num
  · rw [catalan_transform_eq]
    have := hasSum_ite_eq (0 : ℕ) (3 : ℝ)
    refine this.congr_fun fun m => ?_
    split_ifs with hm
    · subst hm; norm_num
    · simp [hm]

end OMA.P_mo_446778_c2

theorem OMA.solution : type_of% @OMA.S_mo_446778_c2.main :=
  ⟨OMA.P_mo_446778_c2.part1, OMA.P_mo_446778_c2.part2⟩
