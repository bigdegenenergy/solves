import OMAStatements.S_oeis_a131012_c2

open OMA.S_oeis_a131012_c2

namespace DecimalOrder

noncomputable section

def s (b : ℕ) : ℝ := Real.log b / Real.log 10
def L (x : ℕ) : ℝ := Real.log x
def C : ℝ := Real.log 11 / (s 11 - 1)

theorem ten_pos : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)

theorem scale_gt : 1 < s 11 := by
  unfold s
  rw [lt_div_iff₀ ten_pos, one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem scale_mono {b : ℕ} (hb : 10 ≤ b) : 1 ≤ s b := by
  unfold s
  rw [le_div_iff₀ ten_pos, one_mul]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hb)

theorem scale_log (b : ℕ) : s b * Real.log 10 = Real.log b :=
  div_mul_cancel₀ _ ten_pos.ne'

theorem add_power {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 1 ≤ r) :
    x ^ r + y ^ r ≤ (x + y) ^ r := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, Real.zero_rpow (by linarith : r ≠ 0)]
  rcases hy.eq_or_lt with k | k
  · simp [← k, Real.zero_rpow (by linarith : r ≠ 0)]
  have hx' := Real.rpow_le_rpow h.le (show x ≤ x + y by linarith) (show 0 ≤ r - 1 by linarith)
  have hy' := Real.rpow_le_rpow k.le (show y ≤ x + y by linarith) (show 0 ≤ r - 1 by linarith)
  conv_lhs =>
    rw [show r = 1 + (r - 1) by ring, Real.rpow_add h, Real.rpow_add k]
  conv_rhs =>
    rw [show r = 1 + (r - 1) by ring, Real.rpow_add (by positivity : 0 < x + y)]
  simp only [Real.rpow_one, add_mul]
  gcongr

theorem polynomial_upper {b : ℕ} (hb : 10 ≤ b) (ds : List ℕ) :
    (↑(Nat.ofDigits b ds : ℕ) : ℝ) ≤ (↑(Nat.ofDigits 10 ds : ℕ) : ℝ) ^ s b := by
  have hs := scale_mono hb
  have he : (10 : ℝ) ^ s b = b := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
      mul_comm, scale_log, Real.exp_log (by exact_mod_cast (show 0 < b by omega))]
  induction ds with
  | nil => simp [Nat.ofDigits, Real.zero_rpow (by linarith : s b ≠ 0)]
  | cons d ds ih =>
    simp only [Nat.ofDigits, Nat.cast_add, Nat.cast_mul, Nat.cast_id, Nat.cast_ofNat]
    calc
      _ ≤ (d : ℝ) ^ s b + (10 : ℝ) ^ s b * (↑(Nat.ofDigits 10 ds : ℕ) : ℝ) ^ s b := by
        rw [he]
        gcongr
        rcases Nat.eq_zero_or_pos d with hd | hd
        · simp [hd, Real.zero_rpow (by linarith : s b ≠ 0)]
        · conv_lhs => rw [← Real.rpow_one (d : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) hs
      _ ≤ _ := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 10) (by positivity)]
        simpa [add_comm, mul_comm] using add_power
          (x := (d : ℝ)) (y := 10 * ↑(Nat.ofDigits 10 ds : ℕ)) (by positivity) (by positivity) hs

theorem compare_powers {b : ℕ} (hb : 10 ≤ b) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < 10) (k : ℕ) :
    Nat.ofDigits b ds < b ^ k ↔ Nat.ofDigits 10 ds < 10 ^ k := by
  induction ds generalizing k with
  | nil => simp [Nat.ofDigits, pow_pos (show 0 < b by omega)]
  | cons d ds ih =>
    have h := hd d (by simp)
    have hds : ∀ e ∈ ds, e < 10 := fun e he => hd e (by simp [he])
    cases k with
    | zero =>
      specialize ih hds 0
      simp only [pow_zero, Nat.lt_one_iff, Nat.ofDigits] at ih ⊢
      simp [Nat.add_eq_zero_iff, Nat.mul_eq_zero, show b ≠ 0 by omega, ih]
    | succ k =>
      have step (a v w : ℕ) (ha : d < a) :
          d + a * v < a * w ↔ v < w := by
        constructor
        · intro hv
          by_contra! hn
          have := Nat.mul_le_mul_left a hn
          omega
        · intro hv
          have hm := Nat.mul_le_mul_left a (show v + 1 ≤ w by omega)
          rw [Nat.mul_succ] at hm
          omega
      simp only [Nat.ofDigits, pow_succ', Nat.cast_id]
      rw [step b _ _ (show d < b by omega), step 10 _ _ h]
      exact ih hds k

theorem lower {b x : ℕ} (hb : 11 ≤ b) (hx : 0 < x) :
    0 < readDecimal b x ∧ s b * (L x - Real.log 10) ≤ L (readDecimal b x) := by
  let k := Nat.log 10 x
  have h₁ : 10 ^ k ≤ x := Nat.pow_log_le_self 10 hx.ne'
  have h₂ : x < 10 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have h₃ : b ^ k ≤ readDecimal b x := by
    rw [← not_lt] at h₁ ⊢
    unfold readDecimal
    rw [compare_powers (show 10 ≤ b by omega) _ _ k, Nat.ofDigits_digits]
    · exact h₁
    · intro d hd
      exact Nat.digits_lt_base (by norm_num) hd
  have hy : 0 < readDecimal b x := lt_of_lt_of_le (pow_pos (by omega) _) h₃
  refine ⟨hy, ?_⟩
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < (b : ℝ) ^ k)
    (show (b : ℝ) ^ k ≤ readDecimal b x by exact_mod_cast h₃)
  have hu := (Real.log_lt_log (by exact_mod_cast hx)
    (show (x : ℝ) < (10 : ℝ) ^ (k + 1) by exact_mod_cast h₂)).le
  rw [Real.log_pow] at hl hu
  have hs := scale_mono (show 10 ≤ b by omega)
  have hh : L x - Real.log 10 ≤ (k : ℝ) * Real.log 10 := by
    unfold L
    push_cast at hu
    linarith
  calc
    _ ≤ s b * ((k : ℝ) * Real.log 10) := mul_le_mul_of_nonneg_left hh (by linarith)
    _ = (k : ℝ) * Real.log b := by rw [mul_left_comm, scale_log]
    _ ≤ _ := hl

theorem upper {b x : ℕ} (hb : 11 ≤ b) (hx : 0 < x) :
    L (readDecimal b x) ≤ s b * L x := by
  have h := polynomial_upper (show 10 ≤ b by omega) (Nat.digits 10 x)
  rw [Nat.ofDigits_digits] at h
  have hp := (lower hb hx).1
  unfold L
  have hl := Real.log_le_log (by exact_mod_cast hp) h
  rwa [Real.log_rpow (by exact_mod_cast hx)] at hl

theorem shifted {b x : ℕ} (hb : 11 ≤ b) (hx : 0 < x) :
    s b * (L x - C) ≤ L (readDecimal b x) - C := by
  have hc : C - Real.log 10 = Real.log 10 / (s 11 - 1) := by
    unfold C
    have hs : s 11 * Real.log 10 = Real.log 11 := scale_log 11
    field_simp [show s 11 - 1 ≠ 0 by have := scale_gt; linarith]
    linear_combination -hs
  have hm : s 11 ≤ s b := by
    unfold s
    gcongr
  have hh : (s 11 - 1) * (C - Real.log 10) = Real.log 10 := by
    rw [hc]
    field_simp [show s 11 - 1 ≠ 0 by have := scale_gt; linarith]
  have h := mul_le_mul_of_nonneg_right (sub_le_sub_right hm 1)
    (show 0 ≤ C - Real.log 10 by rw [hc]; have := scale_gt; positivity)
  rw [hh] at h
  linarith [(lower hb hx).2]

def P : ℕ → ℝ
  | 0 => 1
  | n + 1 => P n * s (n + 11)

theorem ppos (n : ℕ) : 0 < P n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have := scale_mono (b := n + 11) (by omega)
    simp only [P]
    positivity

theorem desc_bound (n x : ℕ) (hx : 0 < x) :
    0 < descend n x ∧ P n * (L x - C) ≤ L (descend n x) - C := by
  induction n generalizing x with
  | zero => simpa [descend, readDecimal, Nat.ofDigits_digits, P] using hx
  | succ n ih =>
    have hb : 11 ≤ n + 11 := by omega
    have h := ih _ (lower hb hx).1
    refine ⟨h.1, ?_⟩
    rw [descend, P, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (shifted hb hx) (ppos n).le).trans h.2

theorem seed_gap : L 13 < s 12 * L 11 := by
  have hr : (14 : ℝ) / 13 < s 12 := by
    rw [s, lt_div_iff₀ ten_pos]
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < 10 ^ (14 : ℕ))
      (by norm_num : (10 : ℝ) ^ (14 : ℕ) < 12 ^ (13 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have h := Real.log_lt_log (by positivity : (0 : ℝ) < 13 ^ (13 : ℕ))
    (by norm_num : (13 : ℝ) ^ (13 : ℕ) < 11 ^ (14 : ℕ))
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  have h₁ := mul_lt_mul_of_pos_right hr (Real.log_pos (by norm_num : (1 : ℝ) < 11))
  unfold L
  push_cast
  linarith

def q : ℝ := L 13 / P 2

theorem q_lt : q < Real.log 10 := by
  rw [q, div_lt_iff₀ (ppos 2)]
  norm_num [P]
  rw [mul_comm (Real.log 10), mul_assoc, mul_comm (s 12), ← mul_assoc, scale_log]
  simpa [L, mul_comm] using seed_gap

theorem beta_bound (n : ℕ) : 0 < beta (n + 2) ∧ L (beta (n + 2)) ≤ P (n + 2) * q := by
  induction n with
  | zero =>
    have h : beta 2 = 13 := by decide
    change 0 < beta 2 ∧ L (beta 2) ≤ P 2 * q
    rw [h, q, mul_div_cancel₀]
    · norm_num
    · exact (ppos 2).ne'
  | succ n ih =>
    change 0 < readDecimal (n + 2 + 11) (beta (n + 2)) ∧ _
    have hb : 11 ≤ n + 2 + 11 := by omega
    refine ⟨(lower hb ih.1).1, (upper hb ih.1).trans ?_⟩
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, P, mul_comm (P (n + 2)), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (le_trans (by norm_num) (scale_mono (by omega)))

end

end DecimalOrder

open DecimalOrder

theorem OMA.solution : type_of% @OMA.S_oeis_a131012_c2.main := by
  have hd : 0 < Real.log 10 - q := sub_pos.mpr q_lt
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (C * Real.log 10 / (Real.log 10 - q)))
  refine ⟨M + 2, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hM' : Real.exp (C * Real.log 10 / (Real.log 10 - q)) < (k + 12 : ℕ) :=
    hM.trans_le (by exact_mod_cast (show M ≤ k + 12 by omega))
  have hl := Real.log_lt_log (Real.exp_pos _) hM'
  rw [Real.log_exp, div_lt_iff₀ hd] at hl
  have hs : s (k + 12) * q ≤ L (k + 12) - C := by
    unfold s L
    rw [div_mul_eq_mul_div, div_le_iff₀ ten_pos]
    linarith
  have hdesc := desc_bound (k + 1) (k + 12) (by omega)
  have hbeta := beta_bound k
  have hfin : L (beta (k + 2)) ≤ L (delta (k + 2)) := by
    calc
      _ ≤ P (k + 2) * q := hbeta.2
      _ ≤ P (k + 1) * (L (k + 12) - C) := by
        rw [P, mul_assoc]
        exact mul_le_mul_of_nonneg_left hs (ppos _).le
      _ ≤ _ := by
        change _ ≤ L (descend (k + 1) (k + 12))
        have hc : 0 ≤ C := by unfold C; have := scale_gt; positivity
        linarith [hdesc.2]
  have hle : beta (k + 2) ≤ delta (k + 2) := by
    by_contra! h
    change descend (k + 1) (k + 12) < _ at h
    exact (not_lt_of_ge hfin) (Real.log_lt_log (by exact_mod_cast hdesc.1) (by exact_mod_cast h))
  exact sub_nonneg.mpr (by exact_mod_cast hle)
