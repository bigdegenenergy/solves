import OMAStatements.S_oeis_a227054_c3

/-!
Proof of `OMA.S_oeis_a227054_c3.main`: complete characterization of all zeros of
OEIS A227054 (https://oeis.org/A227054) and verification of the 20 listed zeros
in `1 ≤ n ≤ 729`.

Outline:
1. Rewrite `n * T k = T j` as `n * ((2 * k + 1) ^ 2 - 1) = (2 * j + 1) ^ 2 - 1`.
2. For every non-square `n ≥ 1`, a nontrivial solution to Pell's equation
   `u ^ 2 - n * v ^ 2 = 1` produces odd integers `y = u ^ 2 + n * v ^ 2 + 2 * u * v`
   and `x = u ^ 2 + n * v ^ 2 + 2 * n * u * v` giving `n * T k = T j` with `k ≥ 1`.
3. For a square `n = m ^ 2` with `m ≥ 2`, `m ^ 2 * T k = T j` reduces to the
   quadratic Diophantine equation `m ^ 2 - 2 * y * m * d + d ^ 2 = 1` with
   `y = 2 * k + 1 ≥ 3` and `0 < d < m`. By Vieta descent, its solutions are
   precisely the consecutive Chebyshev second-kind values `(U_r(y), U_{r-1}(y))`
   with `r ≥ 1`.
4. For `m ≤ 27`, every `r ≥ 2` gives `U_r(2 * k + 1) ≥ 35 > 27`, leaving only
   `r = 1` (`U_1(2 * k + 1) = 4 * k + 2`), which yields exact agreement with `L`
   on `1 ≤ n ≤ 729`.
-/

namespace OMA.P_oeis_a227054_c3

open OMA.S_oeis_a227054_c3

private lemma two_mul_T (k : ℕ) : 2 * T k = k * (k + 1) := by
  unfold T
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma eight_mul_T (k : ℕ) :
    (8 : ℤ) * (T k : ℤ) = (2 * (k : ℤ) + 1) ^ 2 - 1 := by
  have h : (2 : ℤ) * (T k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_T k
  linear_combination 4 * h

private lemma eq_T_iff (n k j : ℕ) :
    n * T k = T j ↔
      (n : ℤ) * ((2 * (k : ℤ) + 1) ^ 2 - 1) = (2 * (j : ℤ) + 1) ^ 2 - 1 := by
  have hk := eight_mul_T k
  have hj := eight_mul_T j
  constructor
  · intro h
    have h' : (n : ℤ) * (T k : ℤ) = (T j : ℤ) := by exact_mod_cast h
    rw [← hk, ← hj]
    linear_combination 8 * h'
  · intro h
    rw [← hk, ← hj] at h
    have h' : (n : ℤ) * (T k : ℤ) = (T j : ℤ) := by linarith
    exact_mod_cast h'

private lemma not_isZero_of_not_isSquare {n : ℕ} (hn : 1 ≤ n)
    (hns : ¬ ∃ m : ℕ, n = m ^ 2) : ¬ IsZero n := by
  have hpos : (0 : ℤ) < (n : ℤ) := by omega
  have hnsZ : ¬ IsSquare (n : ℤ) := by
    rintro ⟨z, hz⟩
    apply hns
    refine ⟨z.natAbs, ?_⟩
    have h1 : (n : ℤ) = ((z.natAbs : ℤ) ^ 2) := by
      rw [Int.natAbs_sq, sq]
      exact hz
    exact_mod_cast h1
  obtain ⟨u, v, huv, hv⟩ := Pell.exists_of_not_isSquare hpos hnsZ
  set u' : ℕ := u.natAbs
  set v' : ℕ := v.natAbs
  have hv1 : 1 ≤ v' := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hv)
  have hsol : (u' : ℤ) ^ 2 - (n : ℤ) * (v' : ℤ) ^ 2 = 1 := by
    dsimp [u', v']
    rw [Int.natAbs_sq, Int.natAbs_sq]
    exact huv
  have hu2 : 2 ≤ u' := by
    have hsq : (2 : ℤ) ≤ (u' : ℤ) ^ 2 := by nlinarith
    have : (2 : ℤ) ≤ (u' : ℤ) := by nlinarith
    omega
  set k : ℕ := u' ^ 2 + u' * v' - 1
  set j : ℕ := u' ^ 2 + n * u' * v' - 1
  have hk1 : 1 ≤ k := by
    dsimp [k]
    have : 4 ≤ u' ^ 2 := by nlinarith
    omega
  have hk_cast : (k : ℤ) = (u' : ℤ) ^ 2 + (u' : ℤ) * (v' : ℤ) - 1 := by
    have hle : 1 ≤ u' ^ 2 + u' * v' := by nlinarith
    dsimp [k]
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hj_cast : (j : ℤ) = (u' : ℤ) ^ 2 + (n : ℤ) * (u' : ℤ) * (v' : ℤ) - 1 := by
    have hle : 1 ≤ u' ^ 2 + n * u' * v' := by nlinarith
    dsimp [j]
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have h2k : 2 * (k : ℤ) + 1 =
      ((u' : ℤ) ^ 2 + (n : ℤ) * (v' : ℤ) ^ 2) + 2 * (u' : ℤ) * (v' : ℤ) := by
    rw [hk_cast]
    linear_combination hsol
  have h2j : 2 * (j : ℤ) + 1 =
      ((u' : ℤ) ^ 2 + (n : ℤ) * (v' : ℤ) ^ 2) + 2 * (n : ℤ) * (u' : ℤ) * (v' : ℤ) := by
    rw [hj_cast]
    linear_combination hsol
  have hT : n * T k = T j := by
    rw [eq_T_iff, h2k, h2j]
    linear_combination ((n : ℤ) - 1) * ((u' : ℤ) ^ 2 - (n : ℤ) * (v' : ℤ) ^ 2 + 1) * hsol
  intro hz
  exact hz ⟨k, j, hk1, hT⟩

private noncomputable def uval (y : ℤ) (r : ℤ) : ℤ :=
  (Polynomial.Chebyshev.U ℤ r).eval y

private lemma uval_neg_one (y : ℤ) : uval y (-1) = 0 := by
  simp [uval, Polynomial.Chebyshev.U_neg_one]

private lemma uval_zero (y : ℤ) : uval y 0 = 1 := by
  simp [uval, Polynomial.Chebyshev.U_zero]

private lemma uval_one (y : ℤ) : uval y 1 = 2 * y := by
  simp [uval, Polynomial.Chebyshev.U_one]

private lemma uval_add_one (y r : ℤ) :
    uval y (r + 1) = 2 * y * uval y r - uval y (r - 1) := by
  simp [uval, Polynomial.Chebyshev.U_add_one]

private lemma uval_two (y : ℤ) : uval y 2 = 4 * y ^ 2 - 1 := by
  have h := uval_add_one y 1
  norm_num at h
  rw [h, uval_one, uval_zero]
  ring

private lemma uval_quad (y : ℤ) (r : ℕ) :
    uval y (r : ℤ) ^ 2 - 2 * y * uval y (r : ℤ) * uval y ((r : ℤ) - 1) +
      uval y ((r : ℤ) - 1) ^ 2 = 1 := by
  induction r with
  | zero =>
    simp [uval_zero, uval_neg_one]
  | succ r ih =>
    have hstep : uval y ((r + 1 : ℕ) : ℤ) = 2 * y * uval y (r : ℤ) - uval y ((r : ℤ) - 1) := by
      push_cast
      exact uval_add_one y (r : ℤ)
    have hsub : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
    rw [hstep, hsub]
    linear_combination ih

private lemma uval_step_lt {y : ℤ} (hy : 3 ≤ y) (r : ℕ) :
    0 ≤ uval y ((r : ℤ) - 1) ∧ uval y ((r : ℤ) - 1) < uval y (r : ℤ) := by
  induction r with
  | zero =>
    simp [uval_neg_one, uval_zero]
  | succ r ih =>
    have hstep : uval y ((r + 1 : ℕ) : ℤ) = 2 * y * uval y (r : ℤ) - uval y ((r : ℤ) - 1) := by
      push_cast
      exact uval_add_one y (r : ℤ)
    have hsub : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
    rw [hstep, hsub]
    constructor
    · linarith
    · nlinarith

private lemma uval_strictMono {y : ℤ} (hy : 3 ≤ y) :
    StrictMono (fun r : ℕ => uval y (r : ℤ)) := by
  refine strictMono_nat_of_lt_succ ?_
  intro r
  have h := (uval_step_lt hy (r + 1)).2
  have hsub : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
  rwa [hsub] at h

private lemma uval_ge_35 {y : ℤ} (hy : 3 ≤ y) {r : ℕ} (hr : 2 ≤ r) :
    35 ≤ uval y (r : ℤ) := by
  have hmono : uval y (2 : ℕ) ≤ uval y (r : ℤ) := (uval_strictMono hy).monotone hr
  have h2 : uval y (2 : ℕ) = 4 * y ^ 2 - 1 := by
    norm_cast
    exact uval_two y
  nlinarith

private lemma vieta_descent {y : ℤ} (hy : 3 ≤ y) :
    ∀ a : ℕ, ∀ b : ℕ, b < a →
      (a : ℤ) ^ 2 - 2 * y * (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 = 1 →
      ∃ r : ℕ, (a : ℤ) = uval y (r : ℤ) ∧ (b : ℤ) = uval y ((r : ℤ) - 1) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hba heq
    by_cases hb : b = 0
    · subst hb
      simp at heq
      have ha_pos : (0 : ℤ) < (a : ℤ) := by omega
      have haZ : (a : ℤ) = 1 := by nlinarith
      have ha : a = 1 := by omega
      subst ha
      exact ⟨0, by simp [uval_zero], by simp [uval_neg_one]⟩
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
      have hbZ : (1 : ℤ) ≤ (b : ℤ) := by omega
      have hbaZ : (b : ℤ) < (a : ℤ) := by omega
      set cZ : ℤ := 2 * y * (b : ℤ) - (a : ℤ)
      have hac : (a : ℤ) * cZ = (b : ℤ) ^ 2 - 1 := by
        dsimp [cZ]
        linear_combination -heq
      have hc0 : 0 ≤ cZ := by nlinarith
      have hcb : cZ < (b : ℤ) := by nlinarith
      set c : ℕ := cZ.toNat
      have hcZ : (c : ℤ) = cZ := Int.toNat_of_nonneg hc0
      have hcb_nat : c < b := by omega
      have heq' : (b : ℤ) ^ 2 - 2 * y * (b : ℤ) * (c : ℤ) + (c : ℤ) ^ 2 = 1 := by
        rw [hcZ]
        dsimp [cZ]
        linear_combination heq
      obtain ⟨r, hbr, hcr⟩ := ih b hba c hcb_nat heq'
      refine ⟨r + 1, ?_, ?_⟩
      · have hstep : uval y ((r + 1 : ℕ) : ℤ) = 2 * y * uval y (r : ℤ) - uval y ((r : ℤ) - 1) := by
          push_cast
          exact uval_add_one y (r : ℤ)
        rw [hstep, ← hbr, ← hcr, hcZ]
        dsimp [cZ]
        ring
      · have hsub : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
        rw [hsub, ← hbr]

private lemma exists_sol_sq_iff {m : ℕ} (hm : 2 ≤ m) :
    (∃ k j : ℕ, 1 ≤ k ∧ m ^ 2 * T k = T j) ↔
      ∃ k r : ℕ, 1 ≤ k ∧ 1 ≤ r ∧ (m : ℤ) = uval (2 * (k : ℤ) + 1) (r : ℤ) := by
  constructor
  · rintro ⟨k, j, hk, hT⟩
    rw [eq_T_iff] at hT
    set y : ℤ := 2 * (k : ℤ) + 1
    set x : ℤ := 2 * (j : ℤ) + 1
    have hy : 3 ≤ y := by dsimp [y]; omega
    have hx : 1 ≤ x := by dsimp [x]; omega
    have hT' : (m : ℤ) ^ 2 * (y ^ 2 - 1) = x ^ 2 - 1 := by
      simpa [y, x, Nat.cast_pow] using hT
    have hmZ : (2 : ℤ) ≤ (m : ℤ) := by omega
    set dZ : ℤ := (m : ℤ) * y - x
    have hprod : dZ * ((m : ℤ) * y + x) = (m : ℤ) ^ 2 - 1 := by
      dsimp [dZ]
      linear_combination hT'
    have hsum_pos : (0 : ℤ) < (m : ℤ) * y + x := by nlinarith
    have hm2_pos : (0 : ℤ) < (m : ℤ) ^ 2 - 1 := by nlinarith
    have hd_pos : 0 < dZ := by nlinarith
    have hd_lt : dZ < (m : ℤ) := by
      have hlt_sum : dZ < (m : ℤ) * y + x := by dsimp [dZ]; linarith
      have hsq : dZ * dZ < dZ * ((m : ℤ) * y + x) := by nlinarith
      nlinarith
    set d : ℕ := dZ.toNat
    have hdZ : (d : ℤ) = dZ := Int.toNat_of_nonneg (le_of_lt hd_pos)
    have hdm : d < m := by omega
    have hquad : (m : ℤ) ^ 2 - 2 * y * (m : ℤ) * (d : ℤ) + (d : ℤ) ^ 2 = 1 := by
      rw [hdZ]
      dsimp [dZ]
      linear_combination -hT'
    obtain ⟨r, hmr, _⟩ := vieta_descent hy m d hdm hquad
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr : r = 0 := by omega
      subst hr
      rw [Nat.cast_zero, uval_zero] at hmr
      omega
    exact ⟨k, r, hk, hr1, hmr⟩
  · rintro ⟨k, r, hk, hr, hmr⟩
    set y : ℤ := 2 * (k : ℤ) + 1
    have hy : 3 ≤ y := by dsimp [y]; omega
    set d : ℤ := uval y ((r : ℤ) - 1)
    have hstep := uval_step_lt hy r
    have hd0 : 0 ≤ d := hstep.1
    have hdm : d < (m : ℤ) := by
      rw [hmr]
      exact hstep.2
    have hquad : (m : ℤ) ^ 2 - 2 * y * (m : ℤ) * d + d ^ 2 = 1 := by
      rw [hmr]
      exact uval_quad y r
    set x : ℤ := (m : ℤ) * y - d
    have hx5 : 5 ≤ x := by dsimp [x]; nlinarith
    have hx2 : x ^ 2 - 1 = (m : ℤ) ^ 2 * (y ^ 2 - 1) := by
      dsimp [x]
      linear_combination hquad
    have hx2_odd : x ^ 2 = 1 + 4 * ((m : ℤ) ^ 2 * (k : ℤ) * ((k : ℤ) + 1)) := by
      have hy2 : y ^ 2 - 1 = 4 * (k : ℤ) * ((k : ℤ) + 1) := by dsimp [y]; ring
      linear_combination hx2 + (m : ℤ) ^ 2 * hy2
    have hx_odd : x % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one x with h0 | h1
      · set q : ℤ := x / 2
        have hdiv : x = 2 * q := by dsimp [q]; omega
        have hsq : x ^ 2 = 4 * q ^ 2 := by rw [hdiv]; ring
        omega
      · exact h1
    set j : ℕ := ((x - 1) / 2).toNat
    have hj_eq : 2 * (j : ℤ) + 1 = x := by
      dsimp [j]
      omega
    have hT : m ^ 2 * T k = T j := by
      rw [eq_T_iff]
      rw [hj_eq]
      simpa [y, Nat.cast_pow] using hx2.symm
    exact ⟨k, j, hk, hT⟩

private lemma isZero_iff_char {n : ℕ} (hn : 1 ≤ n) :
    IsZero n ↔
      ∃ m : ℕ, 2 ≤ m ∧ n = m ^ 2 ∧
        ¬ ∃ k r : ℕ, 1 ≤ k ∧ 1 ≤ r ∧
          (m : ℤ) = (Polynomial.Chebyshev.U ℤ (r : ℤ)).eval (2 * (k : ℤ) + 1) := by
  by_cases hsq : ∃ m : ℕ, n = m ^ 2
  · rcases hsq with ⟨m, rfl⟩
    by_cases hm2 : 2 ≤ m
    · constructor
      · intro hz
        refine ⟨m, hm2, rfl, ?_⟩
        intro hex
        exact hz ((exists_sol_sq_iff hm2).mpr hex)
      · rintro ⟨m', _, hmeq, hno⟩
        have hmm' : m = m' := by nlinarith
        subst hmm'
        intro hex
        exact hno ((exists_sol_sq_iff hm2).mp hex)
    · have hm1 : m = 1 := by nlinarith
      subst hm1
      constructor
      · intro hz
        exfalso
        exact hz ⟨1, 1, le_rfl, rfl⟩
      · rintro ⟨m', hm', hmeq, _⟩
        nlinarith
  · constructor
    · intro hz
      exfalso
      exact not_isZero_of_not_isSquare hn hsq hz
    · rintro ⟨m, _, hmeq, _⟩
      exfalso
      exact hsq ⟨m, hmeq⟩

private lemma small_square_cond {m : ℕ} (hm2 : 2 ≤ m) (hm27 : m ≤ 27) :
    (¬ ∃ k r : ℕ, 1 ≤ k ∧ 1 ≤ r ∧ (m : ℤ) = uval (2 * (k : ℤ) + 1) (r : ℤ)) ↔
      (m = 2 ∨ m % 4 ≠ 2) := by
  constructor
  · intro hno
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne2, hmod⟩
    set k : ℕ := (m - 2) / 4
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hmk : (m : ℤ) = uval (2 * (k : ℤ) + 1) ((1 : ℕ) : ℤ) := by
      rw [Nat.cast_one, uval_one]
      dsimp [k]
      omega
    exact hno ⟨k, 1, hk1, le_rfl, hmk⟩
  · intro hcond
    rintro ⟨k, r, hk, hr, hmr⟩
    by_cases hr1 : r = 1
    · subst hr1
      have h1 : uval (2 * (k : ℤ) + 1) ((1 : ℕ) : ℤ) = 4 * (k : ℤ) + 2 := by
        rw [Nat.cast_one, uval_one]
        ring
      rw [h1] at hmr
      omega
    · have hr2 : 2 ≤ r := by omega
      have hy : 3 ≤ 2 * (k : ℤ) + 1 := by omega
      have h35 : 35 ≤ uval (2 * (k : ℤ) + 1) (r : ℤ) := uval_ge_35 hy hr2
      omega

private lemma mem_L_of_small :
    ∀ m : Fin 28, 2 ≤ m.val → (m.val = 2 ∨ m.val % 4 ≠ 2) → m.val ^ 2 ∈ L := by
  decide

private lemma small_of_mem_L :
    ∀ n ∈ L, ∃ m ∈ Finset.Icc 2 27, n = m ^ 2 ∧ (m = 2 ∨ m % 4 ≠ 2) := by
  decide

private lemma range_729 (n : ℕ) (hn1 : 1 ≤ n) (hn729 : n ≤ 729) :
    IsZero n ↔ n ∈ L := by
  rw [isZero_iff_char hn1]
  constructor
  · rintro ⟨m, hm2, rfl, hno⟩
    have hm27 : m ≤ 27 := by nlinarith
    have hcond : m = 2 ∨ m % 4 ≠ 2 := (small_square_cond hm2 hm27).mp hno
    exact mem_L_of_small ⟨m, by omega⟩ hm2 hcond
  · intro hL
    obtain ⟨m, hmIcc, rfl, hcond⟩ := small_of_mem_L n hL
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hm27 : m ≤ 27 := (Finset.mem_Icc.mp hmIcc).2
    exact ⟨m, hm2, rfl, (small_square_cond hm2 hm27).mpr hcond⟩

end OMA.P_oeis_a227054_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a227054_c3.main :=
  ⟨fun _ hn => OMA.P_oeis_a227054_c3.isZero_iff_char hn,
   fun n hn1 hn729 => OMA.P_oeis_a227054_c3.range_729 n hn1 hn729⟩
