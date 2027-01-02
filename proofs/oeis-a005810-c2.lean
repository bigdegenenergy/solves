import OMAStatements.S_oeis_a005810_c2

open OMA.S_oeis_a005810_c2
open scoped BigOperators Nat
open Polynomial

private noncomputable def block (p : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.range (p - 1), (X + C (i + 1 : ℤ))

private theorem block_neg (p : ℕ) (hp : Odd p) :
    (block p).eval (-(p : ℤ)) = (block p).eval 0 := by
  rw [block, eval_prod, eval_prod]
  simp only [eval_add, eval_X, eval_C, zero_add]
  conv_rhs => rw [← Finset.prod_range_reflect]
  have hsign : (-1 : ℤ) ^ (p - 1) = 1 := by
    obtain ⟨k, hk⟩ := hp
    rw [show p - 1 = 2 * k by omega, pow_mul]
    norm_num
  calc
    (∏ i ∈ Finset.range (p - 1), (-(p : ℤ) + (↑i + 1))) =
        ∏ i ∈ Finset.range (p - 1), (-1 : ℤ) * (↑(p - 1 - 1 - i) + 1) := by
          apply Finset.prod_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ p - 1),
            Nat.cast_sub (by omega : i ≤ p - 1 - 1)]
          ring
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hsign, one_mul]

private theorem block_coeff (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℤ) ∣ (block p).coeff 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f : ℤ →+* ZMod p := Int.castRingHom _
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply (monic_X.pow p).sub_of_left
    simpa [degree_X, degree_X_pow] using (show (1 : WithBot ℕ) < p by exact_mod_cast hp.one_lt)
  have hprod : (∏ x : ZMod p, (X - C x)) = (X ^ p - X : (ZMod p)[X]) := by
    have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by
      rw [hroots, ← Finset.card_def, Finset.card_univ, ZMod.card,
        FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt])
    rwa [hroots] at h
  have hrange : (∏ i ∈ Finset.range p, (X + C (i : ZMod p))) =
      (∏ x : ZMod p, (X - C x)) := by
    refine Finset.prod_bij (fun i _ => -(i : ZMod p)) (by simp) ?_ ?_ ?_
    · intro i hi j hj hij
      have h := congrArg ZMod.val (neg_injective hij)
      simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using h
    · intro x _
      exact ⟨(-x).val, Finset.mem_range.mpr (ZMod.val_lt _), by simp⟩
    · intro i _
      simp
  have hpoly : X * (block p).map f = (X ^ p - X : (ZMod p)[X]) := by
    rw [← hprod, ← hrange]
    have hsize := congrArg (fun n : ℕ => ∏ i ∈ Finset.range n, (X + C (i : ZMod p)))
      (show p = (p - 1) + 1 by omega)
    rw [hsize, Finset.prod_range_succ']
    rw [mul_comm]
    simp [block, Polynomial.map_prod, f]
  have h := congrArg (fun q : (ZMod p)[X] => q.coeff 3) hpoly
  change (_ * _ : (ZMod p)[X]).coeff (2 + 1) = _ at h
  rw [coeff_X_mul, coeff_map] at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa [f, coeff_sub, coeff_X_pow, coeff_X, show 3 ≠ p by omega] using h

private theorem trunc (q : ℤ[X]) (x : ℤ) :
    q.eval x = x ^ 3 * q.divX.divX.divX.eval x + x ^ 2 * q.coeff 2 +
      x * q.coeff 1 + q.coeff 0 := by
  have h (r : ℤ[X]) : r.eval x = x * r.divX.eval x + r.coeff 0 := by
    simpa using (congrArg (eval x) (X_mul_divX_add r)).symm
  rw [h q, h q.divX, h q.divX.divX]
  simp only [coeff_divX]
  ring

private def b (p k : ℕ) : ℕ := ∏ i ∈ Finset.range (p - 1), (k * p + (i + 1))

private theorem b_cast (p k : ℕ) : (b p k : ℤ) = (block p).eval ((k : ℤ) * p) := by
  simp [b, block, eval_prod, Nat.cast_prod]

private theorem b_zero (p : ℕ) : b p 0 = (Nat.factorial (p - 1)) := by
  simp only [b, zero_mul, zero_add, Finset.prod_range_add_one_eq_factorial]

private theorem b_shift (p k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    b p k ≡ b p 0 [MOD p ^ 3] := by
  obtain ⟨d, hd⟩ := block_coeff p hp h5
  let q := block p
  have hn : q.eval (-(p : ℤ)) = q.eval 0 := block_neg p (hp.odd_of_ne_two (by omega))
  rw [trunc q (-(p : ℤ)), coeff_zero_eq_eval_zero] at hn
  have hc : q.coeff 1 = (p : ℤ)^2 * (d - q.divX.divX.divX.eval (-(p : ℤ))) := by
    have hz : (p : ℤ) * (q.coeff 1 - (p : ℤ)^2 *
        (d - q.divX.divX.divX.eval (-(p : ℤ)))) = 0 := by
      rw [show q.coeff 2 = (p : ℤ) * d from hd] at hn
      linear_combination -hn
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp0)
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd, b_cast, b_cast, Nat.cast_zero, zero_mul]
  change (↑(p ^ 3) : ℤ) ∣ q.eval 0 - q.eval ((k : ℤ) * (p : ℤ))
  refine ⟨-((k : ℤ)^3 * q.divX.divX.divX.eval ((k : ℤ) * (p : ℤ)) +
    (k : ℤ)^2 * d + (k : ℤ) * (d - q.divX.divX.divX.eval (-(p : ℤ)))), ?_⟩
  rw [trunc q ((k : ℤ) * (p : ℤ)), hc, show q.coeff 2 = (p : ℤ) * d from hd,
    coeff_zero_eq_eval_zero, Nat.cast_pow]
  ring

private def bs (p m : ℕ) : ℕ := ∏ k ∈ Finset.range m, b p k

private theorem fact_split (p m : ℕ) (hp : 0 < p) :
    (Nat.factorial (m * p)) = p ^ m * (Nat.factorial m) * bs p m := by
  induction m with
  | zero => simp [bs]
  | succ m ih =>
    have hindex : (m + 1) * p = (m * p + (p - 1)) + 1 := by rw [add_mul]; omega
    have hmid : Nat.factorial (m * p + (p - 1)) = Nat.factorial (m * p) * b p m := by
      rw [Nat.factorial_eq_prod_range_add_one (m * p + (p - 1)),
        Finset.prod_range_add, ← Nat.factorial_eq_prod_range_add_one]
      simp only [b, add_assoc]
    have hstep : Nat.factorial ((m + 1) * p) =
        Nat.factorial (m * p) * b p m * ((m + 1) * p) := by
      calc
        _ = Nat.factorial ((m * p + (p - 1)) + 1) := congrArg Nat.factorial hindex
        _ = _ := by rw [Nat.factorial_succ, hmid, ← hindex, mul_comm]
    rw [hstep, ih, pow_succ, Nat.factorial_succ,
      show bs p (m + 1) = bs p m * b p m by simp [bs, Finset.prod_range_succ]]
    ring

private theorem bs_shift (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    bs p m ≡ ((Nat.factorial (p - 1))) ^ m [MOD p ^ 3] := by
  induction m with
  | zero => simp [bs, Nat.ModEq]
  | succ m ih =>
    rw [show bs p (m + 1) = bs p m * b p m by simp [bs, Finset.prod_range_succ],
      pow_succ (Nat.factorial (p - 1)) m]
    exact ih.mul ((b_shift p m hp h5).trans (by rw [b_zero]))

private theorem a_fact (n : ℕ) : a n * (Nat.factorial n) * (Nat.factorial (3 * n)) = (Nat.factorial (4 * n)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 4 * n by omega)
  simpa [a, show 4 * n - n = 3 * n by omega] using h

private theorem shift (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    a (m * p) ≡ a m [MOD p ^ 3] := by
  have h := a_fact (m * p)
  rw [← mul_assoc 3 m p, ← mul_assoc 4 m p, fact_split p m hp.pos,
    fact_split p (3 * m) hp.pos, fact_split p (4 * m) hp.pos] at h
  have he : a (m * p) * (bs p m * bs p (3 * m)) = a m * bs p (4 * m) := by
    apply mul_left_cancel₀ (show p ^ (4 * m) * (Nat.factorial m) * (Nat.factorial (3 * m)) ≠ 0 by positivity)
    calc
      _ = a (m * p) * (p ^ m * (Nat.factorial m) * bs p m) *
          (p ^ (3 * m) * (Nat.factorial (3 * m)) * bs p (3 * m)) := by
        rw [show 4 * m = m + 3 * m by omega, pow_add]
        ring
      _ = _ := by rw [h, ← a_fact m]; ring
  have hpow : ((Nat.factorial (p - 1))) ^ m * ((Nat.factorial (p - 1))) ^ (3 * m) = ((Nat.factorial (p - 1))) ^ (4 * m) := by
    rw [← pow_add, show m + 3 * m = 4 * m by omega]
  apply Nat.ModEq.cancel_right_of_coprime (c := ((Nat.factorial (p - 1))) ^ (4 * m))
  · exact ((hp.coprime_factorial_of_lt (by omega : p - 1 < p)).pow 3 (4 * m)).gcd_eq_one
  · rw [← hpow]
    calc
      _ ≡ a (m * p) * (bs p m * bs p (3 * m)) [MOD p ^ 3] :=
        ((bs_shift p m hp h5).mul (bs_shift p (3 * m) hp h5)).symm.mul_left _
      _ = a m * bs p (4 * m) := he
      _ ≡ _ [MOD p ^ 3] := by
        simpa only [hpow] using (bs_shift p (4 * m) hp h5).mul_left (a m)

private theorem a_lower (m : ℕ) (hm : 2 ≤ m) : 28 ≤ a m := by
  calc
    28 = Nat.choose 8 6 := by decide
    _ ≤ Nat.choose (m + 6) 6 := Nat.choose_le_choose _ (by omega)
    _ = Nat.choose (m + 6) m := Nat.choose_symm_add.symm
    _ ≤ a m := Nat.choose_le_choose _ (by omega)

private theorem small_prime (p : ℕ) (hp : p.Prime) (h : p < 5) : p = 2 ∨ p = 3 := by
  have h2 := hp.two_le
  interval_cases p <;> norm_num at *

private theorem a_congr (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (h : a (m * p) ≡ 4 [MOD (m * p) ^ 3]) : 4 ≡ a m [MOD p ^ 3] := by
  exact (h.of_dvd (by rw [mul_pow]; exact dvd_mul_left _ _)).symm.trans (shift p m hp h5)

private theorem above (p m : ℕ) (hp : p.Prime) (hm : 2 ≤ m) (hb : a m < p ^ 3) :
    ¬ a (m * p) ≡ 4 [MOD (m * p) ^ 3] := by
  have ha := a_lower m hm
  have h5 : 5 ≤ p := by
    by_contra! h
    rcases small_prime p hp h with rfl | rfl <;> norm_num at hb <;> omega
  intro h
  have h' := a_congr p m hp h5 h
  have h4 : 4 < p ^ 3 := by omega
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h4] at h'
  omega

private theorem a_bounded (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 12) :
    a m ≤ 69668534468 := by
  interval_cases m <;>
    norm_num [a, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem finite_cubes (m p : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 12) (h5 : 5 ≤ p)
    (hp' : p < 4201) (hd : p ^ 3 ∣ a m - 4) :
    p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 11 ∨ p = 22 := by
  have test (v : ℕ) (h : (List.range 4201).all (fun n =>
      decide (5 ≤ n → n ^ 3 ∣ v → n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 11 ∨ n = 22)) = true)
      (hd' : p ^ 3 ∣ v) : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 11 ∨ p = 22 := by
    have ht := List.all_eq_true.mp h p (List.mem_range.mpr hp')
    exact of_decide_eq_true ht h5 hd'
  interval_cases m <;>
    norm_num [a, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial,
      Nat.factorial] at hd <;>
    exact test _ (by decide) hd

private theorem finite_m (p m : ℕ) (hp : p.Prime) (hm : 2 ≤ m) (hm' : m ≤ 12) :
    ¬ a (m * p) ≡ 4 [MOD (m * p) ^ 3] := by
  by_cases h5 : 5 ≤ p
  · by_cases hb : a m < p ^ 3
    · exact above p m hp hm hb
    have hp' : p < 4201 := by
      by_contra! h
      have hh := Nat.pow_le_pow_left h 3
      have hbound := a_bounded m hm hm'
      norm_num at hh
      omega
    intro h
    have hd := (a_congr p m hp h5 h).dvd'
    rcases finite_cubes m p hm hm' h5 hp' hd with rfl | rfl | rfl | rfl | rfl <;>
      norm_num at hp
    all_goals
      interval_cases m <;>
        norm_num [a, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial,
          Nat.factorial] at hd <;>
        norm_num [a, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial,
          Nat.factorial, Nat.ModEq] at h
  · rcases small_prime p hp (by omega) with rfl | rfl <;>
      interval_cases m <;>
        norm_num [a, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial,
          Nat.factorial, Nat.ModEq]

theorem OMA.solution : type_of% @OMA.S_oeis_a005810_c2.main := by
  refine ⟨?_, shift, above, finite_m⟩
  intro p hp
  by_cases h5 : 5 ≤ p
  · simpa [a, Nat.choose_one_right] using shift p 1 hp h5
  · rcases small_prime p hp (by omega) with rfl | rfl <;>
      norm_num [a, Nat.choose_eq_descFactorial_div_factorial,
        Nat.descFactorial, Nat.factorial, Nat.ModEq]
