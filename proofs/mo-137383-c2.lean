import OMAStatements.S_mo_137383_c2

open OMA.S_mo_137383_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137383_c2.main) := by
  intro h
  obtain ⟨C, X, _, hX, h⟩ := h (1 / 2) (by norm_num)
  let x := max X (Real.exp (Real.exp 2))
  have hx : X ≤ x := le_max_left _ _
  have he : Real.exp (Real.exp 2) ≤ x := le_max_right _ _
  have hx2 : 2 ≤ x := hX.trans hx
  have hlog : Real.exp 2 ≤ Real.log x := by
    simpa only [Real.log_exp] using
      (Real.strictMonoOn_log.monotoneOn (Real.exp_pos _) (by linarith : 0 < x) he)
  have hlog2 : 2 ≤ Real.log (Real.log x) := by
    simpa only [Real.log_exp] using
      (Real.strictMonoOn_log.monotoneOn (Real.exp_pos _)
        ((Real.exp_pos _).trans_le hlog) hlog)
  let d : Fin (1 + 1) → ℤ := fun i => (i.val : ℤ) + 1
  have hd : StrictMono d := by
    intro i j hij
    have hij' : i.val < j.val := hij
    dsimp [d]
    have hc : (i.val : ℤ) < (j.val : ℤ) := by exact_mod_cast hij'
    omega
  obtain ⟨S, hS, hb⟩ := h x hx 1 (by norm_num; exact hlog2) d hd
  have hf : localFactor d 2 = 0 := by
    norm_num [localFactor, d, Fin.univ_succ]
  have hz : ∀ᶠ N in Filter.atTop, partialSeries d N = 0 := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    unfold partialSeries
    apply Finset.prod_eq_zero (i := 2) _ hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
  have hzero : Filter.Tendsto (partialSeries d) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [hz] with N hN using hN.symm)
  have hs : S = 0 := tendsto_nhds_unique hS hzero
  have hm : (1 : ℤ) ∈ (Finset.Icc (1 : ℤ) ⌊x⌋).filter
      (fun n => ∀ i, 0 ≤ n + d i ∧ Nat.Prime (n + d i).toNat) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, Int.le_floor.mpr ?_⟩, ?_⟩
    · norm_num
      linarith
    · decide
  have hp : 0 < primeTupleCount x d := Finset.card_pos.mpr ⟨1, hm⟩
  have hp' : (0 : ℝ) < primeTupleCount x d := by exact_mod_cast hp
  rw [hs, zero_mul, zero_mul, zero_div] at hb
  exact (not_lt_of_ge hb) hp'
