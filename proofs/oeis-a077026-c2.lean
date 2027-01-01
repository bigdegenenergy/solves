import OMAStatements.S_oeis_a077026_c2

open OMA.S_oeis_a077026_c2

private theorem term_eq (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    ⌊(n : ℝ) / k + 1⌋ - ⌊(n : ℝ) / k + 1 / 2⌋ =
      1 - f (n : ℤ) ((n - k : ℕ) : ℤ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
  let q : ℤ := (n : ℤ) / k
  let r : ℤ := (n : ℤ) % k
  have hr : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hkZ)
  have hrk : r < k := Int.emod_lt_of_pos _ hkZ
  have hd : r + (k : ℤ) * q = n := Int.emod_add_mul_ediv _ _
  have hdR : (r : ℝ) + (k : ℝ) * (q : ℝ) = n := by exact_mod_cast hd
  have hx : (n : ℝ) / k = (q : ℝ) + (r : ℝ) / k := by
    apply (div_eq_iff (ne_of_gt hkR)).2
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hkR)]
    linarith
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hrkR : (r : ℝ) < k := by exact_mod_cast hrk
  have hy0 : 0 ≤ (r : ℝ) / k := div_nonneg hrR hkR.le
  have hy1 : (r : ℝ) / k < 1 := by
    apply (div_lt_iff₀ hkR).2
    simpa using hrkR
  have hfloor : ⌊(n : ℝ) / k + 1⌋ = q + 1 := by
    rw [Int.floor_eq_iff, hx]
    push_cast
    constructor <;> linarith
  have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Int.ofNat_sub hkn.le
  have habs : |(n : ℤ) - ((n - k : ℕ) : ℤ)| = k := by
    rw [hsub, show (n : ℤ) - ((n : ℤ) - k) = k by ring, abs_of_pos hkZ]
  have hmod : ((n - k : ℕ) : ℤ) % k = r := by
    rw [hsub, Int.sub_emod]
    simp [r]
  have hmodsum : ((n : ℤ) + ((n - k : ℕ) : ℤ)) % k = (r + r) % k := by
    rw [Int.add_emod, hmod]
  rw [hfloor, f, habs, hmod, hmodsum]
  change q + 1 - ⌊(n : ℝ) / k + 1 / 2⌋ =
    1 - (if (r + r) % (k : ℤ) ≠ r + r then 1 else 0)
  by_cases h : r + r < (k : ℤ)
  · have hm : (r + r) % (k : ℤ) = r + r :=
      Int.emod_eq_of_lt (by omega) h
    have hh : (r : ℝ) + (r : ℝ) < k := by exact_mod_cast h
    have hy : (r : ℝ) / k < 1 / 2 := by
      apply (div_lt_iff₀ hkR).2
      linarith
    have hf : ⌊(n : ℝ) / k + 1 / 2⌋ = q := by
      rw [Int.floor_eq_iff, hx]
      constructor <;> linarith
    rw [hf]
    simp [hm]
  · have hm : (r + r) % (k : ℤ) ≠ r + r := by
      have := Int.emod_lt_of_pos (r + r) hkZ
      omega
    have hh : (k : ℝ) ≤ (r : ℝ) + (r : ℝ) := by
      exact_mod_cast (le_of_not_gt h)
    have hy : 1 / 2 ≤ (r : ℝ) / k := by
      apply (le_div_iff₀ hkR).2
      linarith
    have hf : ⌊(n : ℝ) / k + 1 / 2⌋ = q + 1 := by
      rw [Int.floor_eq_iff, hx]
      push_cast
      constructor <;> linarith
    rw [hf]
    simp [hm]

theorem OMA.solution : type_of% @OMA.S_oeis_a077026_c2.main := by
  intro n hn
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hdiag : ⌊(n : ℝ) / n + 1⌋ - ⌊(n : ℝ) / n + 1 / 2⌋ = 1 := by
    rw [div_self hnR]
    norm_num
  unfold a
  rw [hsplit, Finset.sum_insert hnot, hdiag]
  apply congrArg (fun z : ℤ => 1 + z)
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk j hj he
    simp only [Finset.mem_Icc] at hk hj
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨n - j, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact term_eq n k (by omega) (by omega)
