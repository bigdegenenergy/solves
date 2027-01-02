import OMAStatements.S_oeis_a076092_c2

open OMA.S_oeis_a076092_c2
open Filter Topology

private theorem collatz_pos {n : ℕ} (hn : 0 < n) : 0 < collatz n := by
  unfold collatz
  split <;> omega

private theorem orbit_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < collatz^[m] n := by
  induction m with
  | zero => exact hn
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact collatz_pos ih

private theorem two_step (n k : ℕ) :
    evenOrbit n (k + 1) = collatz (collatz (evenOrbit n k)) := by
  unfold evenOrbit
  rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
  rfl

private theorem fixed_two {n : ℕ} (hn : 0 < n)
    (h : collatz (collatz n) = n) : n = 1 ∨ n = 2 := by
  generalize hu : collatz n = u at h
  unfold collatz at hu h
  split at hu <;> split at h <;> omega

private theorem iterate_one (m : ℕ) : collatz^[m] 1 = m % 2 + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [h]
      change 2 = (m + 1) % 2 + 1
      omega
    · rw [h]
      change 1 = (m + 1) % 2 + 1
      omega

private theorem b_reached {n : ℕ} (h : reachesOne n) :
    b n = Nat.find h % 2 := by
  unfold b steps
  unfold reachesOne at h
  rw [dif_pos h]
  omega

private theorem reaches_limit {n : ℕ} (h : reachesOne n) :
    Tendsto (evenOrbit n) atTop (𝓝 (b n + 1)) := by
  rw [nhds_discrete, tendsto_pure]
  filter_upwards [eventually_ge_atTop (Nat.find h)] with k hk
  have hk' : Nat.find h ≤ 2 * k := by omega
  unfold evenOrbit
  rw [← Nat.sub_add_cancel hk', Function.iterate_add_apply, Nat.find_spec h,
    iterate_one, b_reached h]
  omega

private theorem limit_reaches {n L : ℕ} (hn : 0 < n)
    (h : Tendsto (evenOrbit n) atTop (𝓝 L)) : reachesOne n := by
  rw [nhds_discrete, tendsto_pure] at h
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  have h₀ := hk k le_rfl
  have h₁ := hk (k + 1) (by omega)
  rw [two_step, h₀] at h₁
  have hL : 0 < L := h₀ ▸ orbit_pos hn (2 * k)
  rcases fixed_two hL h₁ with hL | hL
  · exact ⟨2 * k, h₀.trans hL⟩
  · refine ⟨2 * k + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    change collatz (evenOrbit n k) = 1
    rw [h₀, hL]
    rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a076092_c2.main := by
  intro n hn
  refine ⟨⟨fun h => ⟨_, reaches_limit h⟩, ?_⟩, reaches_limit, ?_⟩
  · rintro ⟨L, hL⟩
    exact limit_reaches hn hL
  · intro hall
    have ht : ∀ i ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ b i =
          1 - 2 * (((limUnder atTop (evenOrbit i) : ℕ) : ℤ) - 1) := by
      intro i hi
      have hr := hall i hi
      rw [(reaches_limit hr).limUnder_eq, b_reached hr]
      rcases Nat.mod_two_eq_zero_or_one (Nat.find hr) with h | h <;> rw [h] <;> norm_num
    unfold a
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
