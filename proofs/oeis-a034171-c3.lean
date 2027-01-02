import OMAStatements.S_oeis_a034171_c3

/-!
Exact characterization of the modulo `p^2` congruence for OEIS A034171
(https://oeis.org/A034171).

The definitions `entry` and `a` come from `oeis-a034171-c2` (reused in `oeis-a034171-c3`).
The block-reindexing and residue-pairing structure adapts the elementary technique used for
related triple/quadruple-factorial congruences (`oeis-a004981`).

Proof outline for prime `p ≡ 1 (mod 3)` and `n > 0`:
1. Exactness of the integer division defining `a n` (and `b n = 3 * a n`).
2. Block factorization of `a (p * n) / a n` into `n` blocks of unit products `3^(p-1) * U_j / V_j`.
3. Pairing `r` with `p - r` modulo `p^2` proves `V_j ≡ V_0 (mod p^2)`, `U_j ≡ U_0 (mod p^2)`,
   and `3^(p-1) * U_0^2 ≡ V_0^2 (mod p^2)`.
4. Writing `3^(p-1) * U_0 = V_0 + p * D` in `ℤ` yields both
   `p ∣ D ↔ 3^(p-1) ≡ 1 (mod p^2)` and
   `a (p * n) ≡ a n (mod p^2) ↔ p ∣ a n ∨ p ∣ n ∨ p ∣ D`.
5. Base-`p` recursion on `b (p * m + r)` proves
   `p ∣ a n ↔ ∃ d ∈ Nat.digits p n, (p - 1) / 3 < d`.
-/

namespace OMA.P_oeis_a034171_c3

open Finset Nat
open OMA.S_oeis_a034171_c3

private def progression (n : ℕ) : ℕ :=
  ∏ k ∈ range n, (3 * k + 1)

private theorem shifted_progression (d t : ℕ) (ht : 1 ≡ 3 * t [MOD d]) (n : ℕ) :
    progression n ≡ 3 ^ n * t.ascFactorial n [MOD d] := by
  induction n with
  | zero => simp [progression, ModEq]
  | succ n ih =>
    rw [show progression (n + 1) = progression n * (3 * n + 1) from prod_range_succ _ n,
      pow_succ, ascFactorial_succ]
    have hterm : 3 * n + 1 ≡ 3 * (t + n) [MOD d] := by
      simpa only [mul_add, add_comm (3 * t)] using ht.add_left (3 * n)
    convert ih.mul hterm using 1
    ring

private theorem factorial_dvd_numerator (n : ℕ) (hn : 0 < n) :
    n.factorial ∣ 3 ^ (n - 1) * progression n := by
  let d := ordCompl[3] n.factorial
  have hndvd : ¬ 3 ∣ d := not_dvd_ordCompl Nat.prime_three n.factorial_ne_zero
  let t := if d % 3 = 1 then (2 * d + 1) / 3 else (d + 1) / 3
  have ht : 1 ≡ 3 * t [MOD d] := by
    have h3t : 3 * t = 1 + (if d % 3 = 1 then 2 else 1) * d := by
      dsimp [t]
      split_ifs <;> omega
    rw [h3t, modEq_add_mul_modulus_iff]
  have hfac : d ∣ t.ascFactorial n :=
    (ordCompl_dvd n.factorial 3).trans (t.factorial_dvd_ascFactorial n)
  have hd : d ∣ progression n :=
    modEq_zero_iff_dvd.mp ((shifted_progression d t ht n).trans
      (modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hfac _)))
  have hthree : ordProj[3] n.factorial ∣ 3 ^ (n - 1) := by
    apply pow_dvd_pow
    have hle := factorization_factorial_le_div_pred Nat.prime_three n
    omega
  simpa only [d, ordProj_mul_ordCompl_eq_self] using mul_dvd_mul hthree hd

private def b (n : ℕ) : ℕ :=
  (3 ^ n * progression n) / n.factorial

private theorem a_mul_factorial {n : ℕ} (hn : 0 < n) :
    a n * n.factorial = 3 ^ (n - 1) * progression n := by
  have hsub : n - 1 + 1 = n := by omega
  have ha : a n = (3 ^ (n - 1) * progression n) / n.factorial := by
    simp only [a, entry, progression, hsub]
  rw [ha]
  exact Nat.div_mul_cancel (factorial_dvd_numerator n hn)

private theorem b_mul_factorial (n : ℕ) :
    b n * n.factorial = 3 ^ n * progression n := by
  cases n with
  | zero => simp [b, progression]
  | succ m =>
    have hpos : 0 < m + 1 := Nat.succ_pos m
    have hdvd : (m + 1).factorial ∣ 3 ^ (m + 1) * progression (m + 1) := by
      rw [pow_succ, mul_assoc, mul_comm 3, ← mul_assoc]
      have h := factorial_dvd_numerator (m + 1) hpos
      simpa only [add_tsub_cancel_right] using dvd_mul_of_dvd_left h 3
    exact Nat.div_mul_cancel hdvd

private theorem b_eq_three_mul_a {n : ℕ} (hn : 0 < n) :
    b n = 3 * a n := by
  apply eq_of_mul_eq_mul_right n.factorial_pos
  rw [b_mul_factorial, mul_assoc, a_mul_factorial hn, ← mul_assoc, ← pow_succ']
  congr 1
  congr 1
  omega

private def s (r : ℕ) : ℕ := (4 - r % 3) % 3
private def t0 (r : ℕ) : ℕ := (3 - r % 3) % 3

private abbrev U (p j : ℕ) : ℕ := ∏ r ∈ Ico 1 p, (r + (3 * j + s r) * p)
private abbrev V (p j : ℕ) : ℕ := ∏ r ∈ Ico 1 p, (r + j * p)

private theorem prod_reindex_self (fs : Finset ℕ) (idx f : ℕ → ℕ)
    (hmaps : ∀ r ∈ fs, idx r ∈ fs) (hinj : Set.InjOn idx (fs : Set ℕ)) :
    (∏ r ∈ fs, f (idx r)) = ∏ r ∈ fs, f r := by
  have hi : fs.image idx = fs := eq_of_subset_of_card_le
    (image_subset_iff.mpr hmaps) (Finset.card_image_of_injOn hinj).ge
  calc
    _ = ∏ x ∈ fs.image idx, f x := (prod_image hinj).symm
    _ = _ := by rw [hi]

private theorem numerator_block (p j : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) :
    (∏ k ∈ range p, (3 * (p * j + k) + 1)) = p * (3 * j + 1) * U p j := by
  change p % 3 = 1 at hp3
  let lift (r : ℕ) := r + s r * p
  let idx (r : ℕ) := lift r / 3
  have hl (r : ℕ) : 3 * idx r + 1 = lift r := by
    have h : lift r % 3 = 1 := by
      dsimp [lift, s]
      rw [add_mod, mul_mod, hp3]
      have hr := mod_lt r (by decide : 0 < 3)
      omega
    dsimp [idx]
    omega
  have hmaps (r : ℕ) (hr : r ∈ range p) : idx r ∈ range p := by
    simp only [mem_range] at *
    have hb : s r * p ≤ 2 * p := mul_le_mul_right p (by unfold s; omega)
    dsimp [idx, lift]
    omega
  have hinj : Set.InjOn idx ((range p : Finset ℕ) : Set ℕ) := by
    intro u hu v hv he
    have hh : lift u = lift v := by rw [← hl u, ← hl v, he]
    have hm := congrArg (fun x => x % p) hh
    simpa [lift, add_mul_mod_self_right, mod_eq_of_lt (mem_range.mp hu),
      mod_eq_of_lt (mem_range.mp hv)] using hm
  calc
    _ = ∏ r ∈ range p, (3 * (p * j + idx r) + 1) :=
      (prod_reindex_self (range p) idx (fun k => 3 * (p * j + k) + 1) hmaps hinj).symm
    _ = ∏ r ∈ range p, (r + (3 * j + s r) * p) := by
      apply prod_congr rfl
      intro r _
      have h := hl r
      dsimp [lift] at h
      nlinarith
    _ = _ := by
      rw [prod_range_eq_mul_Ico _ hp.pos]
      congr 1
      simp [s, mul_comm]

private theorem all_numerator_blocks (p n : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) :
    progression (p * n) = p ^ n * progression n * ∏ j ∈ range n, U p j := by
  induction n with
  | zero => simp [progression]
  | succ n ih =>
    have step : progression (p * n + p) = progression (p * n) * (p * (3 * n + 1) * U p n) :=
      (prod_range_add (fun k => 3 * k + 1) (p * n) p).trans
        (congrArg (progression (p * n) * ·) (numerator_block p n hp hp3))
    rw [mul_succ, step, ih, prod_range_succ, pow_succ,
      show progression (n + 1) = progression n * (3 * n + 1) by exact prod_range_succ _ n]
    ring

private theorem denominator_block (p j : ℕ) (hp : 0 < p) :
    (p * j + 1).ascFactorial p = V p j * (p * (j + 1)) := by
  obtain ⟨k, rfl⟩ := exists_eq_succ_of_ne_zero hp.ne'
  rw [ascFactorial_eq_prod_range, prod_range_succ]
  unfold V
  rw [prod_Ico_eq_prod_range]
  congr 1
  · apply prod_congr rfl
    intro r _
    ring
  · simp only [succ_eq_add_one]
    ring

private theorem all_denominator_blocks (p n : ℕ) (hp : 0 < p) :
    (p * n).factorial = p ^ n * n.factorial * ∏ j ∈ range n, V p j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_succ, ← factorial_mul_ascFactorial, ih, denominator_block p n hp,
      pow_succ, factorial_succ, prod_range_succ]
    ring

private theorem cross_product (p n : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) (hn : 0 < n) :
    a (p * n) * (∏ j ∈ range n, V p j) = a n * (∏ j ∈ range n, 3 ^ (p - 1) * U p j) := by
  have split_exp : p * n - 1 = (n - 1) + (p - 1) * n := by
    have hp1 : 1 ≤ p := hp.pos
    have hmul : p * n = n + (p - 1) * n := by
      conv_lhs => rw [show p = 1 + (p - 1) by omega, add_mul, one_mul]
    omega
  have hpow : 3 ^ (p * n - 1) = 3 ^ (n - 1) * (3 ^ (p - 1)) ^ n := by
    rw [split_exp, pow_add, pow_mul]
  have hprod : (∏ j ∈ range n, 3 ^ (p - 1) * U p j) =
      (3 ^ (p - 1)) ^ n * ∏ j ∈ range n, U p j := by
    simp [prod_mul_distrib]
  apply eq_of_mul_eq_mul_right
    (show 0 < p ^ n * n.factorial from mul_pos (pow_pos hp.pos _) n.factorial_pos)
  calc
    _ = a (p * n) * (p * n).factorial := by rw [all_denominator_blocks p n hp.pos]; ring
    _ = 3 ^ (p * n - 1) * progression (p * n) := a_mul_factorial (mul_pos hp.pos hn)
    _ = (3 ^ (n - 1) * progression n) * ((3 ^ (p - 1)) ^ n * (∏ j ∈ range n, U p j) * p ^ n) := by
      rw [hpow, all_numerator_blocks p n hp hp3]; ring
    _ = _ := by rw [← a_mul_factorial hn, hprod]; ring

private theorem tripled_residues (p : ℕ) (_hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) :
    3 ^ (p - 1) * V p 0 = ∏ r ∈ Ico 1 p, (r + t0 r * p) := by
  change p % 3 = 1 at hp3
  let lift (r : ℕ) := r + t0 r * p
  let idx (r : ℕ) := lift r / 3
  have hl (r : ℕ) : 3 * idx r = lift r := by
    have h : lift r % 3 = 0 := by
      dsimp [lift, t0]
      rw [add_mod, mul_mod, hp3]
      have hr := mod_lt r (by decide : 0 < 3)
      omega
    dsimp [idx]
    omega
  have hmaps (r : ℕ) (hr : r ∈ Ico 1 p) : idx r ∈ Ico 1 p := by
    simp only [mem_Ico] at *
    have hb : t0 r * p ≤ 2 * p := mul_le_mul_right p (by unfold t0; omega)
    have h := hl r
    dsimp [lift] at h
    omega
  have hinj : Set.InjOn idx ((Ico 1 p : Finset ℕ) : Set ℕ) := by
    intro u hu v hv he
    have hh : lift u = lift v := by rw [← hl u, ← hl v, he]
    have hm := congrArg (fun x => x % p) hh
    simpa [lift, add_mul_mod_self_right, mod_eq_of_lt (mem_Ico.mp hu).2,
      mod_eq_of_lt (mem_Ico.mp hv).2] using hm
  calc
    3 ^ (p - 1) * V p 0 = ∏ r ∈ Ico 1 p, (3 * r) := by
      unfold V
      rw [prod_mul_distrib]
      simp
    _ = ∏ r ∈ Ico 1 p, (3 * idx r) :=
      (prod_reindex_self (Ico 1 p) idx (fun k => 3 * k) hmaps hinj).symm
    _ = _ := prod_congr rfl (fun r _ => hl r)

private theorem prime_mod_two {p : ℕ} (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) : p % 2 = 1 := by
  change p % 3 = 1 at hp3
  exact hp.eq_two_or_odd.resolve_left (by omega)

private theorem product_by_pairs (p : ℕ) (hp2 : p % 2 = 1) (f : ℕ → ℕ) :
    ∏ r ∈ Ico 1 p, f r = ∏ r ∈ Icc 1 (p / 2), f r * f (p - r) := by
  let lo := Icc 1 (p / 2)
  let hi := Ico (p / 2 + 1) p
  have cover : Ico 1 p = lo ∪ hi := by
    ext x
    simp [lo, hi]
    omega
  have sep : Disjoint lo hi := disjoint_left.mpr (by
    intro x h1 h2
    simp [lo, hi] at h1 h2
    omega)
  have reflect : (∏ r ∈ lo, f (p - r)) = ∏ t ∈ hi, f t := by
    apply prod_bij (fun r _ => p - r)
    · intro r hr
      simp [lo, hi] at *
      omega
    · intro r hr u hu h
      simp [lo] at hr hu
      omega
    · intro t ht
      simp [hi] at ht
      refine ⟨p - t, ?_, by omega⟩
      simp [lo]
      omega
    · intros
      rfl
  rw [cover, prod_union sep, ← reflect, prod_mul_distrib]

private theorem shift_pair_mod_p2 (p r a b d : ℤ) :
    (r + (a + d) * p) * (p - r + (b + d) * p) ≡ (r + a * p) * (p - r + b * p) [ZMOD p ^ 2] :=
  Int.modEq_iff_dvd.mpr ⟨-(d + d * (a + b + d)), by ring⟩

private theorem V_mod_p2 (p j : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) :
    V p j ≡ V p 0 [MOD p ^ 2] := by
  have hp2 := prime_mod_two hp hp3
  unfold V
  rw [product_by_pairs p hp2, product_by_pairs p hp2]
  apply ModEq.prod
  intro r hr
  obtain ⟨_, hhalf⟩ := mem_Icc.mp hr
  have hle : r ≤ p := by omega
  apply Int.natCast_modEq_iff.mp
  push_cast [cast_sub hle]
  simpa using shift_pair_mod_p2 p r 0 0 j

private theorem U_mod_p2 (p j : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) :
    U p j ≡ U p 0 [MOD p ^ 2] := by
  have hp2 := prime_mod_two hp hp3
  unfold U
  rw [product_by_pairs p hp2, product_by_pairs p hp2]
  apply ModEq.prod
  intro r hr
  obtain ⟨_, hhalf⟩ := mem_Icc.mp hr
  have hle : r ≤ p := by omega
  apply Int.natCast_modEq_iff.mp
  push_cast [cast_sub hle]
  convert shift_pair_mod_p2 p r (s r) (s (p - r)) (3 * j) using 1 <;> ring

private theorem six_lifts (p r a1 a2 b1 b2 : ℤ) (hw : a1 + 2 * a2 = b1 + 2 * b2) :
    (r + a1 * p) * (r + a2 * p) ^ 2 * ((p - r + b1 * p) * (p - r + b2 * p) ^ 2) ≡
      r ^ 3 * (p - r) ^ 3 [ZMOD p ^ 2] := by
  have h1 : (r + a1 * p) * (r + a2 * p) ^ 2 ≡
      r ^ 3 + (a1 + 2 * a2) * r ^ 2 * p [ZMOD p ^ 2] :=
    Int.modEq_iff_dvd.mpr ⟨-(r * a2 ^ 2 + 2 * r * a1 * a2 + a1 * a2 ^ 2 * p), by ring⟩
  have h2 : (p - r + b1 * p) * (p - r + b2 * p) ^ 2 ≡
      -r ^ 3 + (b1 + 2 * b2 + 3) * r ^ 2 * p [ZMOD p ^ 2] :=
    Int.modEq_iff_dvd.mpr ⟨r * (b2 + 1) ^ 2 + 2 * r * (b1 + 1) * (b2 + 1) -
      (b1 + 1) * (b2 + 1) ^ 2 * p, by ring⟩
  have h3 : r ^ 3 * (p - r) ^ 3 ≡ -r ^ 6 + 3 * r ^ 5 * p [ZMOD p ^ 2] :=
    Int.modEq_iff_dvd.mpr ⟨-(r ^ 3 * p - 3 * r ^ 4), by ring⟩
  refine ((h1.mul h2).trans ?_).trans h3.symm
  rw [hw]
  exact Int.modEq_iff_dvd.mpr ⟨-((b1 + 2 * b2) * (b1 + 2 * b2 + 3) * r ^ 4), by ring⟩

private theorem coprime_residue {p r : ℕ} (hp : p.Prime) (hr : r ∈ Ico 1 p) :
    p.Coprime r := by
  obtain ⟨hpos, hlt⟩ := mem_Ico.mp hr
  exact hp.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hpos hlt)

private theorem coprime_V0 {p : ℕ} (hp : p.Prime) : p.Coprime (V p 0) := by
  apply Coprime.prod_right
  intro r hr
  simpa using coprime_residue hp hr

private theorem three_pow_mul_U0_sq (p : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) :
    3 ^ (p - 1) * U p 0 ^ 2 ≡ V p 0 ^ 2 [MOD p ^ 2] := by
  have hp2 := prime_mod_two hp hp3
  have hcube : (3 ^ (p - 1) * V p 0) * U p 0 ^ 2 ≡ V p 0 ^ 3 [MOD p ^ 2] := by
    rw [tripled_residues p hp hp3]
    have hlhs : (∏ r ∈ Ico 1 p, (r + t0 r * p)) * U p 0 ^ 2 =
        ∏ r ∈ Ico 1 p, ((r + t0 r * p) * (r + s r * p) ^ 2) := by
      unfold U
      simp only [mul_zero, zero_add, pow_two, ← prod_mul_distrib]
    have hrhs : V p 0 ^ 3 = ∏ r ∈ Ico 1 p, r ^ 3 := by
      unfold V
      simp only [zero_mul, add_zero, Finset.prod_pow]
    rw [hlhs, hrhs, product_by_pairs p hp2, product_by_pairs p hp2]
    apply ModEq.prod
    intro r hr
    obtain ⟨_, hhalf⟩ := mem_Icc.mp hr
    have hle : r ≤ p := by omega
    have hw_nat : t0 r + 2 * s r = t0 (p - r) + 2 * s (p - r) := by
      change p % 3 = 1 at hp3
      unfold t0 s
      omega
    have hw : (t0 r : ℤ) + 2 * (s r : ℤ) = (t0 (p - r) : ℤ) + 2 * (s (p - r) : ℤ) := by
      exact_mod_cast hw_nat
    apply Int.natCast_modEq_iff.mp
    push_cast [cast_sub hle]
    exact six_lifts p r (t0 r) (s r) (t0 (p - r)) (s (p - r)) hw
  apply ModEq.cancel_right_of_coprime ((coprime_V0 hp).pow_left 2)
  simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hcube

private theorem U0_mod_p (p : ℕ) : U p 0 ≡ V p 0 [MOD p] := by
  unfold U V
  apply ModEq.prod
  intro r _
  simp only [zero_mul, add_zero]
  exact Nat.modEq_iff_dvd.mpr ⟨-(s r : ℤ), by push_cast; ring⟩

private theorem three_pow_mod_p (p : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) :
    3 ^ (p - 1) ≡ 1 [MOD p] := by
  have h : 3 ^ (p - 1) * V p 0 ≡ 1 * V p 0 [MOD p] := by
    rw [one_mul, tripled_residues p hp hp3]
    unfold V
    apply ModEq.prod
    intro r _
    simp only [zero_mul, add_zero]
    exact Nat.modEq_iff_dvd.mpr ⟨-(t0 r : ℤ), by push_cast; ring⟩
  exact ModEq.cancel_right_of_coprime (coprime_V0 hp) h

private theorem pow_linear_mod_p2 (p x D : ℤ) (n : ℕ) (hn : 0 < n) :
    (x + p * D) ^ n ≡ x ^ n + (n : ℤ) * x ^ (n - 1) * p * D [ZMOD p ^ 2] := by
  obtain ⟨m, rfl⟩ := exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  simp only [Nat.succ_sub_one]
  induction m with
  | zero =>
    simp only [pow_one, pow_zero, Nat.cast_one, one_mul]
    exact Int.ModEq.rfl
  | succ k ih =>
    have hstep : (x + p * D) ^ (k + 1 + 1) = (x + p * D) ^ (k + 1) * (x + p * D) := by
      rw [pow_succ]
    rw [hstep]
    refine (ih.mul_right (x + p * D)).trans ?_
    refine Int.modEq_iff_dvd.mpr ⟨-(((k : ℤ) + 1) * x ^ k * D ^ 2), ?_⟩
    push_cast
    rw [pow_succ x k, pow_succ x (k + 1)]
    ring

private theorem int_prime_p {p : ℕ} (hp : p.Prime) : Prime (p : ℤ) :=
  Nat.prime_iff_prime_int.mp hp

private theorem p_not_dvd_two {p : ℕ} (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) :
    ¬ (p : ℤ) ∣ 2 := by
  have hp2 := prime_mod_two hp hp3
  intro h
  have hnat : p ∣ 2 := Int.ofNat_dvd.mp h
  have hle := Nat.le_of_dvd (by decide) hnat
  have h2 := hp.two_le
  omega

private theorem p_not_dvd_V0 {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ (V p 0 : ℤ) := by
  intro h
  have hnat : p ∣ V p 0 := Int.ofNat_dvd.mp h
  have h1 : p ∣ 1 := (coprime_V0 hp).dvd_of_dvd_mul_right (by simpa using hnat)
  exact hp.not_dvd_one h1

private theorem cong_iff_dvd (p n : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) (hn : 0 < n) :
    a (p * n) ≡ a n [MOD p ^ 2] ↔
      3 ^ (p - 1) ≡ 1 [MOD p ^ 2] ∨ p ∣ n ∨ p ∣ a n := by
  have hstep1 : 3 ^ (p - 1) * U p 0 ≡ V p 0 [MOD p] := by
    simpa only [one_mul] using (three_pow_mod_p p hp hp3).mul (U0_mod_p p)
  have hdvd_p : (p : ℤ) ∣ ((3 ^ (p - 1) * U p 0 : ℤ) - (V p 0 : ℤ)) := by
    have h := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hstep1.symm)
    simpa using h
  obtain ⟨D, hD⟩ := hdvd_p
  have hlin : (3 ^ (p - 1) * U p 0 : ℤ) = (V p 0 : ℤ) + (p : ℤ) * D := by linarith
  have hsq_nat : (3 ^ (p - 1) * U p 0) ^ 2 ≡ 3 ^ (p - 1) * V p 0 ^ 2 [MOD p ^ 2] := by
    have h := (ModEq.rfl (a := 3 ^ (p - 1)) (n := p ^ 2)).mul (three_pow_mul_U0_sq p hp hp3)
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using h
  have hsq_int : ((3 ^ (p - 1) : ℤ) - 1) * (V p 0 : ℤ) ^ 2 ≡
      2 * (V p 0 : ℤ) * (p : ℤ) * D [ZMOD (p : ℤ) ^ 2] := by
    have h1 : (3 ^ (p - 1) * U p 0 : ℤ) ^ 2 ≡
        (3 ^ (p - 1) : ℤ) * (V p 0 : ℤ) ^ 2 [ZMOD (p : ℤ) ^ 2] := by
      simpa using Int.natCast_modEq_iff.mpr hsq_nat
    have h2 : (3 ^ (p - 1) * U p 0 : ℤ) ^ 2 ≡
        (V p 0 : ℤ) ^ 2 + 2 * (V p 0 : ℤ) * (p : ℤ) * D [ZMOD (p : ℤ) ^ 2] := by
      rw [hlin]
      exact Int.modEq_iff_dvd.mpr ⟨-(D ^ 2), by ring⟩
    have h3 := (h1.symm.trans h2).sub_right ((V p 0 : ℤ) ^ 2)
    simpa [sub_mul, one_mul, add_sub_cancel_left] using h3
  have hpZ : Prime (p : ℤ) := int_prime_p hp
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcop_V0_p2 : IsCoprime ((p : ℤ) ^ 2) (V p 0 : ℤ) := by
    exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr
      (p_not_dvd_V0 hp)).pow_left
  have hD_iff : (p : ℤ) ∣ D ↔ 3 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
    constructor
    · intro hD_dvd
      have hdiv_rhs : (p : ℤ) ^ 2 ∣ 2 * (V p 0 : ℤ) * (p : ℤ) * D := by
        obtain ⟨k, rfl⟩ := hD_dvd
        exact ⟨2 * (V p 0 : ℤ) * k, by ring⟩
      have hdiv_lhs : (p : ℤ) ^ 2 ∣ ((3 ^ (p - 1) : ℤ) - 1) * (V p 0 : ℤ) ^ 2 := by
        have hdiff := Int.modEq_iff_dvd.mp hsq_int
        have := dvd_sub hdiv_rhs hdiff
        simpa using this
      have hdiv : (p : ℤ) ^ 2 ∣ ((3 ^ (p - 1) : ℤ) - 1) :=
        (hcop_V0_p2.pow_right).dvd_of_dvd_mul_right hdiv_lhs
      have hmod : (1 : ℤ) ≡ (3 ^ (p - 1) : ℤ) [ZMOD (p : ℤ) ^ 2] :=
        Int.modEq_iff_dvd.mpr hdiv
      exact (Int.natCast_modEq_iff.mp (by simpa using hmod)).symm
    · intro hwie
      have hdiv : (p : ℤ) ^ 2 ∣ ((3 ^ (p - 1) : ℤ) - 1) := by
        have hmod : (1 : ℤ) ≡ (3 ^ (p - 1) : ℤ) [ZMOD (p : ℤ) ^ 2] := by
          simpa using Int.natCast_modEq_iff.mpr hwie.symm
        exact Int.modEq_iff_dvd.mp hmod
      have hdiv_lhs : (p : ℤ) ^ 2 ∣ ((3 ^ (p - 1) : ℤ) - 1) * (V p 0 : ℤ) ^ 2 :=
        dvd_mul_of_dvd_left hdiv _
      have hdiv_rhs : (p : ℤ) ^ 2 ∣ 2 * (V p 0 : ℤ) * (p : ℤ) * D := by
        have hdiff := Int.modEq_iff_dvd.mp hsq_int
        have := dvd_add hdiv_lhs hdiff
        simpa using this
      have hdiv_p : (p : ℤ) ∣ 2 * (V p 0 : ℤ) * D := by
        obtain ⟨k, hk⟩ := hdiv_rhs
        refine ⟨k, mul_left_cancel₀ hpZ_ne ?_⟩
        linarith
      rcases hpZ.dvd_or_dvd hdiv_p with h2V | hD_dvd
      · rcases hpZ.dvd_or_dvd h2V with h2 | hV
        · exact absurd h2 (p_not_dvd_two hp hp3)
        · exact absurd hV (p_not_dvd_V0 hp)
      · exact hD_dvd
  have hblocks_V : (∏ j ∈ range n, V p j) ≡ V p 0 ^ n [MOD p ^ 2] := by
    have h : (∏ j ∈ range n, V p j) ≡ (∏ _j ∈ range n, V p 0) [MOD p ^ 2] :=
      ModEq.prod (fun j _ => V_mod_p2 p j hp hp3)
    simpa using h
  have hblocks_U : (∏ j ∈ range n, 3 ^ (p - 1) * U p j) ≡
      (3 ^ (p - 1) * U p 0) ^ n [MOD p ^ 2] := by
    have h : (∏ j ∈ range n, 3 ^ (p - 1) * U p j) ≡
        (∏ _j ∈ range n, 3 ^ (p - 1) * U p 0) [MOD p ^ 2] :=
      ModEq.prod (fun j _ => ModEq.rfl.mul (U_mod_p2 p j hp hp3))
    simpa using h
  have hcross_mod : a (p * n) * V p 0 ^ n ≡ a n * (3 ^ (p - 1) * U p 0) ^ n [MOD p ^ 2] := by
    calc
      a (p * n) * V p 0 ^ n ≡ a (p * n) * (∏ j ∈ range n, V p j) [MOD p ^ 2] :=
        ModEq.rfl.mul hblocks_V.symm
      _ = a n * (∏ j ∈ range n, 3 ^ (p - 1) * U p j) := cross_product p n hp hp3 hn
      _ ≡ a n * (3 ^ (p - 1) * U p 0) ^ n [MOD p ^ 2] := ModEq.rfl.mul hblocks_U
  have hmain_int : ((a (p * n) : ℤ) - (a n : ℤ)) * (V p 0 : ℤ) ^ n ≡
      (a n : ℤ) * (n : ℤ) * (V p 0 : ℤ) ^ (n - 1) * (p : ℤ) * D [ZMOD (p : ℤ) ^ 2] := by
    have h1 : (a (p * n) : ℤ) * (V p 0 : ℤ) ^ n ≡
        (a n : ℤ) * (3 ^ (p - 1) * U p 0 : ℤ) ^ n [ZMOD (p : ℤ) ^ 2] := by
      simpa using Int.natCast_modEq_iff.mpr hcross_mod
    have h2 : (3 ^ (p - 1) * U p 0 : ℤ) ^ n ≡
        (V p 0 : ℤ) ^ n + (n : ℤ) * (V p 0 : ℤ) ^ (n - 1) * (p : ℤ) * D [ZMOD (p : ℤ) ^ 2] := by
      rw [hlin]
      exact pow_linear_mod_p2 p (V p 0) D n hn
    have h3 := (h1.trans (Int.ModEq.rfl.mul h2)).sub_right ((a n : ℤ) * (V p 0 : ℤ) ^ n)
    convert h3 using 1 <;> ring
  constructor
  · intro hcong
    have hdiv_lhs : (p : ℤ) ^ 2 ∣ ((a (p * n) : ℤ) - (a n : ℤ)) * (V p 0 : ℤ) ^ n := by
      have hmod : (a n : ℤ) ≡ (a (p * n) : ℤ) [ZMOD (p : ℤ) ^ 2] := by
        simpa using Int.natCast_modEq_iff.mpr hcong.symm
      exact dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp hmod) _
    have hdiv_rhs : (p : ℤ) ^ 2 ∣
        (a n : ℤ) * (n : ℤ) * (V p 0 : ℤ) ^ (n - 1) * (p : ℤ) * D := by
      have hdiff := Int.modEq_iff_dvd.mp hmain_int
      have := dvd_add hdiv_lhs hdiff
      simpa using this
    have hdiv_p : (p : ℤ) ∣ (a n : ℤ) * (n : ℤ) * (V p 0 : ℤ) ^ (n - 1) * D := by
      obtain ⟨k, hk⟩ := hdiv_rhs
      refine ⟨k, mul_left_cancel₀ hpZ_ne ?_⟩
      linarith
    rcases hpZ.dvd_or_dvd hdiv_p with h123 | hD_dvd
    · rcases hpZ.dvd_or_dvd h123 with h12 | hVpow
      · rcases hpZ.dvd_or_dvd h12 with ha | hn_dvd
        · exact Or.inr (Or.inr (Int.ofNat_dvd.mp ha))
        · exact Or.inr (Or.inl (Int.ofNat_dvd.mp hn_dvd))
      · exact absurd (hpZ.dvd_of_dvd_pow hVpow) (p_not_dvd_V0 hp)
    · exact Or.inl (hD_iff.mp hD_dvd)
  · intro hor
    have hdiv_rhs : (p : ℤ) ^ 2 ∣
        (a n : ℤ) * (n : ℤ) * (V p 0 : ℤ) ^ (n - 1) * (p : ℤ) * D := by
      rcases hor with hwie | hn_dvd | ha_dvd
      · obtain ⟨k, hk⟩ := hD_iff.mpr hwie
        exact ⟨(a n : ℤ) * (n : ℤ) * (V p 0 : ℤ) ^ (n - 1) * k, by rw [hk]; ring⟩
      · obtain ⟨k, hk⟩ := Int.ofNat_dvd.mpr hn_dvd
        exact ⟨(a n : ℤ) * k * (V p 0 : ℤ) ^ (n - 1) * D, by rw [hk]; ring⟩
      · obtain ⟨k, hk⟩ := Int.ofNat_dvd.mpr ha_dvd
        exact ⟨k * (n : ℤ) * (V p 0 : ℤ) ^ (n - 1) * D, by rw [hk]; ring⟩
    have hdiv_lhs : (p : ℤ) ^ 2 ∣ ((a (p * n) : ℤ) - (a n : ℤ)) * (V p 0 : ℤ) ^ n := by
      have hdiff := Int.modEq_iff_dvd.mp hmain_int
      have := dvd_sub hdiv_rhs hdiff
      simpa using this
    have hdiv : (p : ℤ) ^ 2 ∣ ((a (p * n) : ℤ) - (a n : ℤ)) :=
      (hcop_V0_p2.pow_right).dvd_of_dvd_mul_right hdiv_lhs
    have hmod : (a n : ℤ) ≡ (a (p * n) : ℤ) [ZMOD (p : ℤ) ^ 2] :=
      Int.modEq_iff_dvd.mpr hdiv
    exact (Int.natCast_modEq_iff.mp (by simpa using hmod)).symm

private theorem b_step (p m r : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) :
    b (p * m + r) * (∏ j ∈ range m, V p j) * (p * m + 1).ascFactorial r =
      b m * 3 ^ ((p - 1) * m + r) * (∏ j ∈ range m, U p j) *
        (∏ k ∈ range r, (3 * (p * m + k) + 1)) := by
  have hexp : m + ((p - 1) * m + r) = p * m + r := by
    have hp1 : 1 ≤ p := hp.pos
    have hmul : p * m = m + (p - 1) * m := by
      conv_lhs => rw [show p = 1 + (p - 1) by omega, add_mul, one_mul]
    omega
  apply eq_of_mul_eq_mul_right
    (show 0 < p ^ m * m.factorial from mul_pos (pow_pos hp.pos _) m.factorial_pos)
  calc
    b (p * m + r) * (∏ j ∈ range m, V p j) * (p * m + 1).ascFactorial r * (p ^ m * m.factorial)
        = b (p * m + r) * ((p * m).factorial * (p * m + 1).ascFactorial r) := by
          rw [all_denominator_blocks p m hp.pos]; ring
    _ = b (p * m + r) * (p * m + r).factorial := by rw [factorial_mul_ascFactorial]
    _ = 3 ^ (p * m + r) * progression (p * m + r) := b_mul_factorial (p * m + r)
    _ = 3 ^ (p * m + r) * (progression (p * m) * ∏ k ∈ range r, (3 * (p * m + k) + 1)) := by
          rw [progression, prod_range_add]; rfl
    _ = (3 ^ m * progression m) * 3 ^ ((p - 1) * m + r) *
          (∏ j ∈ range m, U p j) * (∏ k ∈ range r, (3 * (p * m + k) + 1)) * p ^ m := by
          rw [all_numerator_blocks p m hp hp3, ← hexp, pow_add]; ring
    _ = _ := by rw [← b_mul_factorial m]; ring

private theorem coprime_three {p : ℕ} (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) : p.Coprime 3 := by
  change p % 3 = 1 at hp3
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hle := Nat.le_of_dvd (by decide) h
  have h2 := hp.two_le
  omega

private theorem coprime_U_prod (p m : ℕ) (hp : p.Prime) :
    p.Coprime (∏ j ∈ range m, U p j) := by
  apply Coprime.prod_right
  intro j _
  apply Coprime.prod_right
  intro r hr
  exact (coprime_add_mul_right_right p r (3 * j + s r)).mpr (coprime_residue hp hr)

private theorem coprime_V_prod (p m : ℕ) (hp : p.Prime) :
    p.Coprime (∏ j ∈ range m, V p j) := by
  apply Coprime.prod_right
  intro j _
  apply Coprime.prod_right
  intro r hr
  exact (coprime_add_mul_right_right p r j).mpr (coprime_residue hp hr)

private theorem coprime_asc (p m r : ℕ) (hp : p.Prime) (hr : r < p) :
    p.Coprime ((p * m + 1).ascFactorial r) := by
  rw [ascFactorial_eq_prod_range]
  apply Coprime.prod_right
  intro k hk
  have hlt : k + 1 < p := by
    have := mem_range.mp hk
    omega
  have hcop : p.Coprime (k + 1) :=
    hp.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt (Nat.succ_pos k) hlt)
  have heq : p * m + 1 + k = (k + 1) + m * p := by ring
  rw [heq]
  exact (coprime_add_mul_right_right p (k + 1) m).mpr hcop

private theorem p_dvd_tail_iff (p m r : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) (_hr : r < p) :
    p ∣ (∏ k ∈ range r, (3 * (p * m + k) + 1)) ↔ (p - 1) / 3 < r := by
  change p % 3 = 1 at hp3
  constructor
  · intro hdvd
    by_contra hle
    have hcop : p.Coprime (∏ k ∈ range r, (3 * (p * m + k) + 1)) := by
      apply Coprime.prod_right
      intro k hk
      have hk_lt : k < r := mem_range.mp hk
      have hpos : 0 < 3 * k + 1 := by omega
      have hltp : 3 * k + 1 < p := by omega
      have hcop_k : p.Coprime (3 * k + 1) :=
        hp.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hpos hltp)
      have heq : 3 * (p * m + k) + 1 = (3 * k + 1) + (3 * m) * p := by ring
      rw [heq]
      exact (coprime_add_mul_right_right p (3 * k + 1) (3 * m)).mpr hcop_k
    exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))
  · intro hgt
    have hmem : (p - 1) / 3 ∈ range r := mem_range.mpr hgt
    have hfac : p ∣ 3 * (p * m + (p - 1) / 3) + 1 := by
      refine ⟨3 * m + 1, ?_⟩
      have h3 : 3 * ((p - 1) / 3) + 1 = p := by omega
      nlinarith
    exact hfac.trans (Finset.dvd_prod_of_mem _ hmem)

private theorem p_dvd_b_step (p m r : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) (hr : r < p) :
    p ∣ b (p * m + r) ↔ (p - 1) / 3 < r ∨ p ∣ b m := by
  have heq := b_step p m r hp hp3
  have hcopL : p.Coprime ((∏ j ∈ range m, V p j) * (p * m + 1).ascFactorial r) :=
    (coprime_V_prod p m hp).mul_right (coprime_asc p m r hp hr)
  have hcopR : p.Coprime (3 ^ ((p - 1) * m + r) * ∏ j ∈ range m, U p j) :=
    ((coprime_three hp hp3).pow_right _).mul_right (coprime_U_prod p m hp)
  have hlhs : p ∣ b (p * m + r) ↔
      p ∣ b (p * m + r) * ((∏ j ∈ range m, V p j) * (p * m + 1).ascFactorial r) := by
    constructor
    · intro h; exact dvd_mul_of_dvd_left h _
    · intro h; exact hcopL.dvd_of_dvd_mul_right h
  have hrhs : p ∣ b m * (∏ k ∈ range r, (3 * (p * m + k) + 1)) ↔
      p ∣ (b m * (∏ k ∈ range r, (3 * (p * m + k) + 1))) *
        (3 ^ ((p - 1) * m + r) * ∏ j ∈ range m, U p j) := by
    constructor
    · intro h; exact dvd_mul_of_dvd_left h _
    · intro h; exact hcopR.dvd_of_dvd_mul_right h
  have hrearr : b (p * m + r) * ((∏ j ∈ range m, V p j) * (p * m + 1).ascFactorial r) =
      (b m * (∏ k ∈ range r, (3 * (p * m + k) + 1))) *
        (3 ^ ((p - 1) * m + r) * ∏ j ∈ range m, U p j) := by
    calc
      _ = b (p * m + r) * (∏ j ∈ range m, V p j) * (p * m + 1).ascFactorial r := by ring
      _ = b m * 3 ^ ((p - 1) * m + r) * (∏ j ∈ range m, U p j) *
            (∏ k ∈ range r, (3 * (p * m + k) + 1)) := heq
      _ = _ := by ring
  rw [hlhs, hrearr, ← hrhs, hp.dvd_mul, p_dvd_tail_iff p m r hp hp3 hr, or_comm]

private theorem p_dvd_b_iff (p : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) (n : ℕ) :
    p ∣ b n ↔ ∃ d ∈ Nat.digits p n, (p - 1) / 3 < d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [b, progression, hp.not_dvd_one]
    | succ k =>
      have hn : 0 < k + 1 := Nat.succ_pos k
      have hdig : Nat.digits p (k + 1) = (k + 1) % p :: Nat.digits p ((k + 1) / p) :=
        Nat.digits_def' hp.one_lt hn
      have hdiv : k + 1 = p * ((k + 1) / p) + (k + 1) % p := (Nat.div_add_mod (k + 1) p).symm
      have hlt : (k + 1) / p < k + 1 := Nat.div_lt_self hn hp.one_lt
      have hrm : (k + 1) % p < p := Nat.mod_lt (k + 1) hp.pos
      rw [hdig]
      simp only [List.mem_cons, exists_eq_or_imp]
      rw [← ih ((k + 1) / p) hlt]
      conv_lhs => rw [hdiv]
      exact p_dvd_b_step p ((k + 1) / p) ((k + 1) % p) hp hp3 hrm

private theorem p_dvd_a_iff (p n : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) (hn : 0 < n) :
    p ∣ a n ↔ ∃ d ∈ Nat.digits p n, (p - 1) / 3 < d := by
  have hb : p ∣ b n ↔ p ∣ a n := by
    rw [b_eq_three_mul_a hn, hp.dvd_mul]
    have hnot : ¬ p ∣ 3 := by
      have h := coprime_three hp hp3
      intro hd
      exact hp.not_dvd_one (h.dvd_of_dvd_mul_right (by simpa using hd))
    simp [hnot]
  rw [← hb]
  exact p_dvd_b_iff p hp hp3 n

theorem main_iff (p n : ℕ) (hp : p.Prime) (hp3 : p ≡ 1 [MOD 3]) (hn : 0 < n) :
    a (p * n) ≡ a n [MOD p ^ 2] ↔
      3 ^ (p - 1) ≡ 1 [MOD p ^ 2] ∨ p ∣ n ∨
        ∃ d ∈ Nat.digits p n, (p - 1) / 3 < d := by
  rw [cong_iff_dvd p n hp hp3 hn, p_dvd_a_iff p n hp hp3 hn]

end OMA.P_oeis_a034171_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a034171_c3.main := by
  intro p n hp hp3 hn
  exact OMA.P_oeis_a034171_c3.main_iff p n hp hp3 hn
