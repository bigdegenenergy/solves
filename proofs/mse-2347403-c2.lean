import OMAStatements.S_mse_2347403_c2

open Filter

theorem OMA.solution : type_of% @OMA.S_mse_2347403_c2.main := by
  rintro q hq _ ⟨c, hc, ht⟩ e he
  let A : ℝ := 1 + e
  let d : ℝ := c * e / (2 * (2 + e))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hd_eq : d * (2 * (2 + e)) = c * e := by
    dsimp [d]
    exact div_mul_cancel₀ _ (by positivity)
  have hcoef : c + d ≤ A * (c - d) := by
    dsimp [A]
    nlinarith [mul_pos hc he]
  let F (i : ℕ) : ℝ := ((i : ℝ) + 1) * Real.log ((i : ℝ) + 1) ^ 2
  change Tendsto (fun i => (q i : ℝ) / F i) atTop (nhds c) at ht
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht d hd
  let N := max N₀ 1
  have hb (i : ℕ) (hi : N ≤ i) :
      (c - d) * F i ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ (c + d) * F i := by
    have hni : 1 ≤ i := (le_max_right N₀ 1).trans hi
    have hri : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hni
    have hF : 0 < F i := by
      dsimp [F]
      exact mul_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) _)
    have hh := hN₀ i ((le_max_left N₀ 1).trans hi)
    rw [Real.dist_eq] at hh
    obtain ⟨hl, hu⟩ := abs_lt.mp hh
    exact ⟨(le_div_iff₀ hF).mp (by linarith), (div_le_iff₀ hF).mp (by linarith)⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * A * (N : ℝ) / e)
  refine ⟨q (max N M), ?_⟩
  intro k hk
  have hk₀ : max N M ≤ k := le_of_lt (hq.lt_iff_lt.mp hk)
  have hkN : N ≤ k := (le_max_left N M).trans hk₀
  have hkM : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right N M).trans hk₀
  have hsmall : A * (N : ℝ) ≤ (e / 2) * ((k : ℝ) + 1) := by
    have hh := (div_lt_iff₀ he).mp (hM.trans_le hkM)
    nlinarith
  let t : ℝ := (k : ℝ) + 1
  have htpos : 0 < t := by dsimp [t]; positivity
  have hqpos : 0 ≤ (q k : ℝ) := by positivity
  have hpoint (i : ℕ) (hi : i ∈ Finset.range k) :
      t * (q i : ℝ) ≤ A * ((i : ℝ) + 1 + N) * (q k : ℝ) := by
    let j := max i N
    have hij : i ≤ j := le_max_left _ _
    have hNj : N ≤ j := le_max_right _ _
    have hjk : j ≤ k := max_le (Finset.mem_range.mp hi).le hkN
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (le_max_right N₀ 1).trans hNj
    have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have hjplus : (j : ℝ) ≤ (i : ℝ) + (N : ℝ) := by
      exact_mod_cast (max_le (Nat.le_add_right i N) (Nat.le_add_left N i) : j ≤ i + N)
    have hlogj : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hlog : Real.log ((j : ℝ) + 1) ≤ Real.log t :=
      Real.log_le_log (by linarith) (by dsimp [t]; linarith)
    have hlog2 : Real.log ((j : ℝ) + 1) ^ 2 ≤ Real.log t ^ 2 := by
      gcongr
    have hqij : (q i : ℝ) ≤ (q j : ℝ) := by exact_mod_cast hq.monotone hij
    calc
      t * (q i : ℝ) ≤ t * (q j : ℝ) := mul_le_mul_of_nonneg_left hqij htpos.le
      _ ≤ t * ((c + d) * F j) := mul_le_mul_of_nonneg_left (hb j hNj).2 htpos.le
      _ = ((j : ℝ) + 1) * (t * (c + d) * Real.log ((j : ℝ) + 1) ^ 2) := by
        dsimp [F]
        ring
      _ ≤ ((j : ℝ) + 1) * (t * (A * (c - d)) * Real.log t ^ 2) := by
        gcongr
        exact mul_nonneg htpos.le ((add_nonneg hc.le hd.le).trans hcoef)
      _ = A * ((j : ℝ) + 1) * ((c - d) * F k) := by
        change _ = _ * _ * (_ * (t * Real.log t ^ 2))
        ring
      _ ≤ A * ((j : ℝ) + 1) * (q k : ℝ) :=
        mul_le_mul_of_nonneg_left (hb k hkN).1 (by positivity)
      _ ≤ A * ((i : ℝ) + 1 + N) * (q k : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) hqpos
  have hsum (n : ℕ) :
      (∑ i ∈ Finset.range n, ((i : ℝ) + 1 + (N : ℝ))) =
        (n : ℝ) * ((n : ℝ) + 1) / 2 + (n : ℝ) * N := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  have hsum' : (∑ i ∈ Finset.range k, ((i : ℝ) + 1 + (N : ℝ))) =
      (k : ℝ) * t / 2 + (k : ℝ) * N := hsum k
  have hfactor : A * (t / 2 + (N : ℝ)) ≤ (1 / 2 + e) * t := by
    change A * (t / 2 + (N : ℝ)) ≤ _
    have hs : A * (N : ℝ) ≤ e / 2 * t := hsmall
    dsimp [A] at *
    linarith only [hs, show (1 + e) * (t / 2 + (N : ℝ)) -
        (1 / 2 + e) * t = (1 + e) * (N : ℝ) - e / 2 * t by ring]
  have hfull : t * (∑ i ∈ Finset.range k, (q i : ℝ)) ≤
      t * ((1 / 2 + e) * t * (q k : ℝ)) := by
    calc
      _ = ∑ i ∈ Finset.range k, t * (q i : ℝ) := Finset.mul_sum ..
      _ ≤ ∑ i ∈ Finset.range k, A * ((i : ℝ) + 1 + N) * (q k : ℝ) :=
        Finset.sum_le_sum hpoint
      _ = A * ((k : ℝ) * t / 2 + (k : ℝ) * N) * (q k : ℝ) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum']
      _ = (k : ℝ) * (A * (t / 2 + (N : ℝ))) * (q k : ℝ) := by ring
      _ ≤ (k : ℝ) * ((1 / 2 + e) * t) * (q k : ℝ) := by gcongr
      _ ≤ t * ((1 / 2 + e) * t) * (q k : ℝ) := by
        have : (k : ℝ) ≤ t := by dsimp [t]; linarith
        gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ Finset.range k, (q i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ ≤ _ := le_of_mul_le_mul_left hfull htpos
