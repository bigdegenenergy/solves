import OMAStatements.S_mo_238796_c3

/-!
The finite approximation argument and the zeta and reciprocal expansions use
mo-238796-c2. The additional results establish absolute convergence to the right,
recursive recovery, uniqueness, further examples, and an obstruction.
-/

namespace OMA.P_mo_238796_c3

open Filter Topology LSeries OMA.S_mo_238796_c3
open scoped ArithmeticFunction.Moebius

private theorem growth {f : ℂ → ℂ} {σ k : ℝ} {a : ℕ → ℂ}
    (ha : Represents f σ a) (hk : σ < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ C * (n : ℝ) ^ k := by
  have ht := ha k (by simpa using hk)
  have hz : Tendsto (term a k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self]
      using (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  obtain ⟨C, hC⟩ := hz.norm.bddAbove_range
  have hb (n : ℕ) : ‖term a k n‖ ≤ C := hC (Set.mem_range_self n)
  refine ⟨C, (norm_nonneg _).trans (hb 0), fun n hn => ?_⟩
  have he := hb n
  rw [norm_term_eq, if_neg hn, Complex.ofReal_re] at he
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _)).mp he

private theorem approximate {f : ℂ → ℂ} (h : Expands f) : Approximable f := by
  obtain ⟨σ, a, ha⟩ := h
  obtain ⟨C, hC, hb⟩ := growth ha (k := σ + 1) (by linarith)
  refine ⟨σ + 1, C, hC, ?_⟩
  let P := fun N : ℕ => fun s : {z : ℂ // σ + 1 + 1 < z.re} =>
    ∑ n ∈ Finset.range N, term a s.val n
  have hp : Tendsto P atTop (𝓝 (fun s => f s.val)) :=
    tendsto_pi_nhds.mpr fun s => ha s.val (by linarith [s.property])
  exact mem_closure_of_tendsto hp
    (Eventually.of_forall fun N => ⟨N, a, fun n _ hn => hb n hn, rfl⟩)

private theorem expand {f : ℂ → ℂ} (h : Approximable f) : Expands f := by
  obtain ⟨k, C, hC, hf⟩ := h
  let R := fun n : ℕ => C * (n : ℝ) ^ k
  have hR (n : ℕ) : 0 ≤ R n := by unfold R; positivity
  let K : Set (ℕ → ℂ) := Set.univ.pi (fun n => Metric.closedBall 0 (R n))
  have hc : IsCompact K := isCompact_univ_pi fun n => isCompact_closedBall _ _
  have bound {a : ℕ → ℂ} (ha : a ∈ K) (n : ℕ) : ‖a n‖ ≤ R n := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha n (Set.mem_univ n)
  let D := {z : ℂ // k + 1 < z.re}
  let F := fun a : ℕ → ℂ => fun s : D => LSeries a s.val
  -- A single absolutely summable majorant for each evaluation on the box K.
  have cont : ContinuousOn F K := by
    apply continuousOn_pi.mpr
    intro s
    let g := fun n : ℕ => (R n : ℂ)
    have hg (n : ℕ) : ‖g n‖ = R n := by
      simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hR n)]
    have hs : LSeriesSummable g s.val := by
      apply LSeriesSummable_of_le_const_mul_rpow s.property
      exact ⟨C, fun n _ => by rw [hg, add_sub_cancel_right]⟩
    refine continuousOn_tsum (f := fun n a => term a s.val n) ?_ hs.norm ?_
    · intro n
      by_cases hn : n = 0
      · subst n
        simp only [term_zero]
        exact continuousOn_const
      · simp only [term_of_ne_zero hn]
        exact ((continuous_apply n).div_const _).continuousOn
    · intro n a ha
      exact norm_term_le s.val ((bound ha n).trans_eq (hg n).symm)
  -- The compact image contains every allowed finite polynomial, hence its closure.
  have him : (fun s : D => f s.val) ∈ F '' K := by
    refine closure_minimal ?_ (hc.image_of_continuousOn cont).isClosed hf
    rintro p ⟨N, b, hb, rfl⟩
    let a := fun n : ℕ => if n ∈ Finset.range N ∧ n ≠ 0 then b n else 0
    refine ⟨a, ?_, ?_⟩
    · intro n _
      rw [Metric.mem_closedBall, dist_zero_right]
      unfold a
      split
      · next h => exact hb n h.1 h.2
      · simpa using hR n
    · funext s
      change (∑' n, term a s.val n) = _
      rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by simp [term, a, -Finset.mem_range, hn])]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases h0 : n = 0
      · simp [h0]
      · simp [term, a, -Finset.mem_range, hn, h0]
  obtain ⟨a, ha, he⟩ := him
  refine ⟨k + 1, a, fun s hs => ?_⟩
  have hsum : LSeriesSummable a s := by
    apply LSeriesSummable_of_le_const_mul_rpow hs
    exact ⟨C, fun n _ => by rw [add_sub_cancel_right]; exact bound ha n⟩
  have heq : LSeries a s = f s := congrFun he ⟨s, hs⟩
  rw [← heq]
  exact HasSum.tendsto_sum_nat hsum.LSeriesHasSum

private theorem absolute {f : ℂ → ℂ} {σ : ℝ} {a : ℕ → ℂ}
    (ha : Represents f σ a) (s : ℂ) (hs : σ + 1 < s.re) :
    LSeriesHasSum a s (f s) := by
  have hsum : LSeriesSummable a s := by
    obtain ⟨k, hk, hks⟩ := exists_between (show σ < s.re - 1 by linarith)
    obtain ⟨D, _, hD⟩ := growth ha hk
    apply LSeriesSummable_of_le_const_mul_rpow (x := k + 1) (by linarith)
    exact ⟨D, fun n hn => by rw [add_sub_cancel_right]; exact hD n hn⟩
  have heq := tendsto_nhds_unique hsum.LSeriesHasSum.tendsto_sum_nat (ha s (by linarith))
  rw [← heq]
  exact hsum.LSeriesHasSum

private theorem absolute_abscissa {f : ℂ → ℂ} {σ : ℝ} {a : ℕ → ℂ}
    (ha : Represents f σ a) : abscissaOfAbsConv a < ⊤ := by
  have hs : σ + 1 < ((σ + 2 : ℝ) : ℂ).re := by simp
  exact (absolute ha _ hs).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)

private theorem recover {f : ℂ → ℂ} {σ : ℝ} {a : ℕ → ℂ}
    (ha : Represents f σ a) : Recovers f a := by
  intro n
  let b (m : ℕ) : ℂ := if m < n + 1 then a m else 0
  have hb (s : ℂ) : LSeriesHasSum b s (∑ m ∈ Finset.range (n + 1), term a s m) := by
    have hzero : ∀ m ∉ Finset.range (n + 1), term b s m = 0 := by
      intro m hm
      have hlt : ¬ m < n + 1 := by simpa only [Finset.mem_range] using hm
      simp only [term, b, if_neg hlt, zero_div, ite_self]
    have heq : ∑ m ∈ Finset.range (n + 1), term b s m =
        ∑ m ∈ Finset.range (n + 1), term a s m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [term, b, if_pos (Finset.mem_range.mp hm)]
    exact heq ▸ hasSum_sum_of_ne_finset_zero hzero
  let c := a - b
  have hc (s : ℂ) (hs : σ + 1 < s.re) :
      LSeriesHasSum c s (f s - ∑ m ∈ Finset.range (n + 1), term a s m) :=
    (absolute ha s hs).sub (hb s)
  have hs : σ + 1 < ((σ + 2 : ℝ) : ℂ).re := by simp
  have hab : abscissaOfAbsConv c < ⊤ :=
    (hc _ hs).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hcz (m : ℕ) (hm : m ≤ n) : c m = 0 := by
    simp only [c, Pi.sub_apply, b, if_pos (Nat.lt_succ_of_le hm), sub_self]
  have hcn : c (n + 1) = a (n + 1) := by simp [c, b]
  have ht := LSeries.tendsto_cpow_mul_atTop hcz hab
  rw [hcn] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (σ + 1)] with x hx
  rw [(hc (x : ℂ) (by simpa using hx)).LSeries_eq]

private theorem unique_coefficients {f : ℂ → ℂ} {σ τ : ℝ} {a b : ℕ → ℂ}
    (ha : Represents f σ a) (hb : Represents f τ b) (n : ℕ) (hn : 0 < n) :
    a n = b n := by
  refine LSeries.eq_of_LSeries_eventually_eq (absolute_abscissa ha) (absolute_abscissa hb)
    ?_ hn.ne'
  filter_upwards [eventually_gt_atTop (max (σ + 1) (τ + 1))] with x hx
  have hxa := lt_of_le_of_lt (le_max_left (σ + 1) (τ + 1)) hx
  have hxb := lt_of_le_of_lt (le_max_right (σ + 1) (τ + 1)) hx
  exact (absolute ha (x : ℂ) (by simpa using hxa)).LSeries_eq.trans
    (absolute hb (x : ℂ) (by simpa using hxb)).LSeries_eq.symm

private theorem inverse_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (μ n : ℂ)) s (riemannZeta s)⁻¹ := by
  refine LSeriesHasSum_iff.mpr ⟨ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs, ?_⟩
  rw [← LSeries_one_eq_riemannZeta hs]
  exact (inv_eq_of_mul_eq_one_right (LSeries_one_mul_Lseries_moebius hs)).symm

private theorem zeta_square {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (n.divisors.card : ℂ)) s (riemannZeta s ^ 2) := by
  let z : ArithmeticFunction ℂ := ArithmeticFunction.zeta
  have hz : LSeriesHasSum (z : ℕ → ℂ) s (riemannZeta s) := ArithmeticFunction.LSeriesHasSum_zeta hs
  rw [pow_two]
  refine (LSeriesHasSum_congr s _ (f := (z * z : ArithmeticFunction ℂ)) ?_).mp
    (ArithmeticFunction.LSeriesHasSum_mul hz hz)
  intro n _
  rw [show z = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) from rfl,
      ArithmeticFunction.coe_zeta_mul_apply]
  calc
    _ = ∑ d ∈ n.divisors, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      simp [ArithmeticFunction.zeta_apply_ne hd0]
    _ = _ := by simp

private theorem geometric {s : ℂ} (hs : 0 < s.re) :
    LSeriesHasSum (Set.indicator (Set.range (fun j : ℕ => 2 ^ j)) 1) s
      ((1 - (2 : ℂ) ^ (-s))⁻¹) := by
  let g (j : ℕ) : ℕ := 2 ^ j
  let a := Set.indicator (Set.range g) (1 : ℕ → ℂ)
  have hg : Function.Injective g := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))
  have hzero : ∀ n ∉ Set.range g, term a s n = 0 := by
    intro n hn
    simp [term, a, Set.indicator_of_notMem hn]
  change HasSum (term a s) _
  apply (hg.hasSum_iff hzero).mp
  have hnorm : ‖(2 : ℂ) ^ (-s)‖ < 1 := by
    simpa only [Complex.ofReal_ofNat, Complex.neg_re] using
      (Complex.norm_cpow_eq_rpow_re_of_pos (x := 2) (by norm_num) (-s)).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simpa using neg_lt_zero.mpr hs))
  refine (hasSum_geometric_of_norm_lt_one hnorm).congr_fun fun j => ?_
  change term a s (g j) = _
  rw [term_of_ne_zero (by dsimp [g]; positivity)]
  have ha : a (g j) = 1 := Set.indicator_of_mem (Set.mem_range_self j) _
  rw [ha, Complex.cpow_neg, inv_pow, one_div]
  congr 1
  simpa only [g, Nat.cast_pow, Nat.cast_ofNat, Complex.cpow_nat_mul] using
    (Complex.natCast_cpow_natCast_mul 2 j s).symm

private theorem identity_no_expansion : ¬ Expands (fun s => s) := by
  rintro ⟨σ, a, ha⟩
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) atTop (𝓝 (a 1)) := by
    simpa [term_zero] using recover ha 0
  have hr : Tendsto (fun x : ℝ => x) atTop (𝓝 (a 1).re) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp ht
  have hsmall := (tendsto_order.mp hr).2 ((a 1).re + 1) (by linarith)
  have hlarge := eventually_ge_atTop ((a 1).re + 1)
  obtain ⟨x, hx₁, hx₂⟩ := (hsmall.and hlarge).exists
  exact (not_lt_of_ge hx₂) hx₁

end OMA.P_mo_238796_c3

open OMA.P_mo_238796_c3

theorem OMA.solution : type_of% @OMA.S_mo_238796_c3.main := by
  refine ⟨fun _ => ⟨approximate, expand⟩, fun _ _ _ ha => ⟨absolute ha, recover ha⟩,
    fun _ _ _ _ _ => unique_coefficients, fun _ hs => ⟨LSeriesHasSum_one hs, inverse_zeta hs,
      zeta_square hs⟩, fun _ => geometric, identity_no_expansion⟩
