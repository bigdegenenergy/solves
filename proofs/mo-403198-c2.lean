import OMAStatements.S_mo_403198_c2

open OMA.S_mo_403198_c2
open Filter Topology
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_403198_c2.main := by
  have hcount (N : ℕ) : goodCount N ≤ Nat.primeCounting N := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hg⟩
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hp).2, hg.1⟩
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hbound := hcast.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hinv : Tendsto (fun n : ℕ => (Real.log 4 + 1) * (Real.log n)⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply] using tendsto_const_nhds.mul hlog.inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ hinv
  filter_upwards [hbound, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hn' : (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * n / Real.log n := by
    simpa using hn
  apply (div_le_iff₀ hnpos).mpr
  calc
    (goodCount n : ℝ) ≤ (Nat.primeCounting n : ℝ) := by exact_mod_cast hcount n
    _ ≤ (Real.log 4 + 1) * n / Real.log n := hn'
    _ = (Real.log 4 + 1) * (Real.log n)⁻¹ * n := by rw [div_eq_mul_inv]; ring
