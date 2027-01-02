import OMAStatements.S_oeis_a054977_c2

open OMA.S_oeis_a054977_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a054977_c2.main := by
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hlo : 2 < Real.sqrt 5 := by nlinarith
  have hhi : Real.sqrt 5 < 3 := by nlinarith
  let x : ℝ := (3 + √5) / 2
  let y : ℝ := (1 + √5) / 2
  have hx : ⌊x⌋ = 2 := Int.floor_eq_iff.mpr (by dsimp [x]; constructor <;> norm_num <;> linarith)
  have hy : ⌊y⌋ = 1 := Int.floor_eq_iff.mpr (by dsimp [y]; constructor <;> norm_num <;> linarith)
  have hxy : (x - 2)⁻¹ = y := by
    have hn : x - 2 ≠ 0 := by dsimp [x]; linarith
    have hprod : (x - 2) * y = 1 := by
      dsimp [x, y]
      nlinarith
    calc
      (x - 2)⁻¹ = (x - 2)⁻¹ * ((x - 2) * y) := by rw [hprod, mul_one]
      _ = y := by rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hyy : (y - 1)⁻¹ = y := by
    convert hxy using 2
    dsimp [x, y]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (GenContFract.of x).h = _ ∧ _
    constructor
    · simp [GenContFract.of_h_eq_floor, hx, a]
    · intro n
      have hxf : (GenContFract.IntFractPair.of x).fr = x - 2 := by
        simp [GenContFract.IntFractPair.of, Int.fract, hx]
      have hyf : (GenContFract.IntFractPair.of y).fr = y - 1 := by
        simp [GenContFract.IntFractPair.of, Int.fract, hy]
      have hxn : x - 2 ≠ 0 := by dsimp [x]; linarith
      have hyn : y - 1 ≠ 0 := by dsimp [y]; linarith
      have hstream : ∀ k : ℕ, GenContFract.IntFractPair.stream x (k + 1) =
          some (GenContFract.IntFractPair.of y) := by
        intro k
        induction k with
        | zero =>
          change (if (GenContFract.IntFractPair.of x).fr = 0 then none else
            some (GenContFract.IntFractPair.of (GenContFract.IntFractPair.of x).fr⁻¹)) = _
          rw [hxf, if_neg hxn, hxy]
        | succ k ih =>
          rw [GenContFract.IntFractPair.stream, ih]
          change (if (GenContFract.IntFractPair.of y).fr = 0 then none else
            some (GenContFract.IntFractPair.of (GenContFract.IntFractPair.of y).fr⁻¹)) = _
          rw [hyf, if_neg hyn, hyy]
      change ((GenContFract.IntFractPair.seq1 x).snd.get? n).map
        (fun p => (⟨1, (p.b : ℝ)⟩ : GenContFract.Pair ℝ)) = _
      rw [GenContFract.IntFractPair.get?_seq1_eq_succ_get?_stream, hstream]
      simp [GenContFract.IntFractPair.of, hy, a]
  · intro n
    cases n with
    | zero => norm_num [a, bernoulli_one]
    | succ n =>
      rw [bernoulli_eq_zero_of_odd]
      · simp [a]
      · exact ⟨n + 1, by omega⟩
      · omega
  · have hg := hasSum_geometric_of_norm_lt_one (ξ := (1 / 10 : ℝ)) (by norm_num)
    have ht : HasSum (fun n : ℕ => (a (n + 1) : ℝ) / 10 ^ (n + 1 + 1))
        (1 / 90) := by
      have hterm : (fun n : ℕ => (a (n + 1) : ℝ) / 10 ^ (n + 1 + 1)) =
          (fun n : ℕ => (1 / 100 : ℝ) * (1 / 10) ^ n) := by
        funext n
        simp [a, div_pow, pow_add] <;> ring
      have hv : (1 / 90 : ℝ) = (1 / 100) * (1 - 1 / 10)⁻¹ := by norm_num
      rw [hterm, hv]
      exact hg.mul_left _
    refine (hasSum_nat_add_iff' 1).mp ?_
    have htail : (19 / 90 : ℝ) -
        ∑ i ∈ Finset.range 1, (a i : ℝ) / 10 ^ (i + 1) = 1 / 90 := by
      norm_num [a, Finset.sum_range_succ]
    rw [htail]
    exact ht
  · have hrow : ∀ k j : ℕ, akiyamaTanigawa (fun n => (a n : ℤ)) (k + 1) j =
          if j = 0 then 1 else 0 := by
      intro k
      induction k with
      | zero =>
        intro j
        cases j <;> simp [akiyamaTanigawa, a]
      | succ k ih =>
        intro j
        rw [akiyamaTanigawa]
        rw [ih, ih]
        cases j <;> simp
    intro k
    cases k with
    | zero => rfl
    | succ k => rw [hrow]; simp [a]
