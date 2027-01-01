import OMAStatements.S_mo_266525_c2
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
-- ID: mo-266525-c2
-- UTC: 2027-01-01T13:10:00Z
-- SHA: e7e408922d9e8bba260a8a9dbd436a6ade78fe9f
-- Model: GPT-6

open OMA.S_mo_266525_c2 Filter Topology Real

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_266525_c2.main := by
  have mid (x : ℝ) (hx : 0 < x) : Gamma (x+1/2)^2 ≤ x * Gamma x ^ 2 := by
    have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx
      (show 0 < x+1 by positivity) one_half_pos one_half_pos (by norm_num)
    rw [show 1/2*x+1/2*(x+1) = x+1/2 by ring, Gamma_add_one hx.ne',
      ← sqrt_eq_rpow, ← sqrt_eq_rpow] at h
    have g := Gamma_pos_of_pos hx
    have q := pow_le_pow_left₀ (Gamma_pos_of_pos (show 0 < x+1/2 by positivity)).le h 2
    rw [mul_pow, sq_sqrt g.le, sq_sqrt (by positivity)] at q
    linarith
  have bounds (x : ℝ) (hx : 0 < x) :
      1 ≤ x^2 * fourth x ∧ x^2 * fourth x ≤ (1+1/2/x)^2 := by
    have g := Gamma_pos_of_pos hx
    have j := Gamma_pos_of_pos (show 0 < x+1/2 by positivity)
    have h := mid (x+1/2) (by positivity)
    rw [show x+1/2+1/2 = x+1 by ring, Gamma_add_one hx.ne'] at h
    unfold fourth
    rw [show (Gamma x / Gamma (x+1/2))^4 = ((Gamma x / Gamma (x+1/2))^2)^2 by ring,
      ← mul_pow]
    constructor
    · apply one_le_pow₀
      field_simp
      rw [show (x*2+1)/2 = x+1/2 by ring]
      exact mid x hx
    · apply pow_le_pow_left₀ (by positivity)
      field_simp
      rw [show (x*2+1)/2 = x+1/2 by ring]
      linarith
  let c := fun n : ℕ => correction (n+1)
  let S := fun n : ℕ => ∑ i ∈ Finset.range n, c i
  let B := fun n : ℕ => 9 / (320 * (n : ℝ)^5)
  have sm : Monotone S := monotone_nat_of_le_succ fun n => by
    unfold S
    rw [Finset.sum_range_succ]
    unfold c correction fourth
    exact le_add_of_nonneg_right (by positivity)
  have bm : AntitoneOn (fun n => S n + B n) (Set.Ici 1) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro n hn
    simp only [S, Finset.sum_range_succ, c, B, Nat.cast_succ]
    rw [add_assoc]
    apply add_le_add_right
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have aux (y : ℝ) (hy : 0 ≤ y) :
        correction (y+1+1) + 9/(320*(y+1+1)^5) ≤ 9/(320*(y+1)^5) := by
      have h := (bounds (y+1+1) (by positivity)).2
      unfold correction
      apply le_trans (b := (7*(y+1+1)+2)*((1+1/2/(y+1+1))^2/(y+1+1)^2) /
        (64*(y+1+1)*(y+1+1+1/2)^4) + 9/(320*(y+1+1)^5))
      · gcongr
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact h
      · field_simp
        ring_nf
        gcongr <;> norm_num
    simpa only [sub_add_cancel] using aux (n-1) (by linarith)
  have cap (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : S k ≤ S n + B n := by
    rcases le_total k n with h|h
    · exact (sm h).trans (le_add_of_nonneg_right (by unfold B; positivity))
    · exact (le_add_of_nonneg_right (show 0 ≤ B k by unfold B; positivity)).trans
        (bm hn (hn.trans h) h)
  have bd : BddAbove (Set.range S) := ⟨S 1 + B 1, by rintro _ ⟨k,rfl⟩; exact cap 1 le_rfl k⟩
  have ts := tendsto_atTop_ciSup sm bd
  have cs : HasSum c (⨆ i, S i) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold c correction fourth; positivity) _).2 ts
  have val : value = 10 - 84 / π ^ 2 - (⨆ i, S i) := by
    unfold value
    congr 1
    rw [← cs.tsum_eq]
    suffices h : 9/64 * Complex.Gamma (9/7) * Complex.regularizedHGFun uppers lowers 1 =
        ((∑' i, c i : ℝ) : ℂ) by rw [h, Complex.ofReal_re]
    unfold Complex.regularizedHGFun FormalMultilinearSeries.sum
    rw [← tsum_mul_left, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const_one,
      one_smul, Complex.regularizedHGFunSeries_coeff, Complex.regularizedHGFunCoeff,
      uppers, lowers, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton]
    have poch (x : ℝ) (hx : 0 < x) :
        (ascPochhammer ℂ n).eval (x : ℂ) = ↑(Gamma (x+n)/Gamma x) := by
      rw [← Complex.Gamma_add_nat_div_Gamma_eq]
      · simp only [Complex.ofReal_div, ← Complex.ofReal_add, ← Complex.ofReal_natCast,
          Complex.Gamma_ofReal]
      · intro k
        exact_mod_cast (show x ≠ -(k : ℝ) by linarith [(Nat.cast_nonneg (α := ℝ) k)])
    have p := poch (16/7) (by norm_num)
    have q := poch 1 (by norm_num)
    simp only [p, q, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_add,
      Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
    unfold c correction fourth
    rw [Gamma_one, add_comm (1 : ℝ) (n : ℝ), ← Gamma_nat_eq_factorial,
      show 2+(n:ℝ) = n+1+1 by ring, show 5/2+(n:ℝ) = n+1+1/2+1 by ring,
      show 16/7+(n:ℝ) = 9/7+n+1 by ring, show (16:ℝ)/7 = 9/7+1 by norm_num,
      Gamma_add_one (show (n:ℝ)+1 ≠ 0 by positivity),
      Gamma_add_one (show (n:ℝ)+1+1/2 ≠ 0 by positivity),
      Gamma_add_one (show 9/7+(n:ℝ) ≠ 0 by positivity),
      Gamma_add_one (show (9:ℝ)/7 ≠ 0 by positivity)]
    have g := Gamma_pos_of_pos (show 0 < (n:ℝ)+1 by positivity)
    have j := Gamma_pos_of_pos (show 0 < (n:ℝ)+1+1/2 by positivity)
    have k := Gamma_pos_of_pos (show 0 < 9/7+(n:ℝ) by positivity)
    have l := Gamma_pos_of_pos (show 0 < (9:ℝ)/7 by positivity)
    field_simp
    ring
  rw [val]
  constructor
  · let P := fun x : ℝ => (10*x^2-6*x+5/4)*fourth x
    have step (x : ℝ) (hx : 0 < x) :
        (x-1/2)/x * fourth x = P (x+1) - P x - correction x := by
      unfold P correction fourth
      rw [show x+1+1/2 = x+1/2+1 by ring, Gamma_add_one hx.ne',
        Gamma_add_one (show x+1/2 ≠ 0 by positivity)]
      have g := Gamma_pos_of_pos (show 0 < x+1/2 by positivity)
      field_simp
      ring
    have init : P 1 = 84 / π ^ 2 := by
      unfold P fourth
      rw [Gamma_one, add_comm (1 : ℝ) (1/2), Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
        Gamma_one_half_eq]
      have hp := Real.pi_pos
      field_simp
      ring_nf
      norm_num [Real.sq_sqrt hp.le, show √π ^ 4 = π ^ 2 by
        rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hp.le]]
    have ti : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have tl : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * fourth (n+1)) atTop (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
        (fun n : ℕ => (bounds (n+1) (by positivity)).1)
        (fun n : ℕ => (bounds (n+1) (by positivity)).2)
      simpa [div_eq_mul_inv] using
        ((ti.const_mul (1/2:ℝ)).const_add 1).pow 2
    have tp : Tendsto (fun n : ℕ => P (n+1)) atTop (𝓝 10) := by
      have t := ((tendsto_const_nhds (x := (10:ℝ)) |>.sub (ti.const_mul 6)).add
        ((ti.pow 2).const_mul (5/4))).mul tl
      simp only [mul_zero, sub_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, add_zero, mul_one] at t
      apply t.congr
      intro n
      simp only [P]
      generalize fourth ((n:ℝ)+1) = z
      field_simp
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by
      apply mul_nonneg (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      positivity) _).2
    apply ((tp.sub_const (84/π^2)).sub ts).congr
    intro n
    change P (n+1) - 84/π^2 - S n = ∑ i ∈ Finset.range n,
      ((i:ℝ)+1-1/2)/(i+1)*fourth (i+1)
    induction n with
    | zero => simp [S, init]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, step _ (by positivity)]
      simp only [S, Finset.sum_range_succ, c, Nat.cast_succ]
      ring
  · intro n hn
    change _ ≤ 10 - 84/π^2 - S n ∧ 10 - 84/π^2 - S n ≤ _ + B n
    constructor
    · exact sub_le_sub_left (le_ciSup bd n) _
    · linarith only [show (⨆ i, S i) ≤ S n + B n from ciSup_le (cap n hn)]

