import OMAStatements.S_oeis_a002162_c3

/-!
Proof of both claims of `OMA.S_oeis_a002162_c3.main` (OEIS A002162, October 22, 2023 entry).

The lemmas for the second claim (`base`, `D`, `Q2`, `G`, `step`, `decay`, `prefixSum`, and the
inductive proof of `secondClaim`) are adapted from `oeis-a002162-c2`.

The first (main) claim is proved by explicit Hermite fraction decomposition of
`(d/dx)^r P(x, k) / P(x, k)^2` over `ℚ`: the `j <-> k - j` reflection symmetry of
`P(x, k) = x (x + 1) ⋯ (x + k)` forces the total weight of the `1 / (n + j)^2`
terms to vanish identically when `r` is even, leaving a rational multiple of `log 2` plus a
rational constant and a vanishing finite tail.
-/

namespace OMA.P_oeis_a002162_c3

open OMA.S_oeis_a002162_c3 Finset Filter Topology

/-! Part 1: Second claim (adapted from `oeis-a002162-c2`) -/

def P2 (k n : ℕ) : ℚ :=
  ∏ i ∈ range (2 * k + 1), ((n : ℚ) + 1 + i)

def term2 (k n : ℕ) : ℚ :=
  C k * (-1) ^ (n + 1 + k + 1) * ((n : ℚ) + 1 + k) / P2 k n ^ 2

set_option maxHeartbeats 1200000 in
lemma base : Tendsto (fun N => ∑ n ∈ range N, (term2 0 n : ℝ)) atTop (𝓝 (Real.log 2)) := by
  have eq (n : ℕ) : (term2 0 n : ℝ) = (-1 : ℝ) ^ n / (n + 1) := by
    simp [term2, C, P2, pow_succ]
    field_simp
  simp_rw [eq]
  obtain ⟨l, h⟩ : ∃ l, Tendsto (fun N => ∑ n ∈ range N, (-1 : ℝ) ^ n / (n + 1)) atTop (𝓝 l) := by
    apply Antitone.tendsto_alternating_series_of_tendsto_zero
    · exact antitone_iff_forall_lt.mpr fun _ _ _ => by gcongr
    · apply Tendsto.inv_tendsto_atTop
      apply tendsto_atTop_add_const_right
      exact tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have he (n : ℕ) : ∑ i ∈ range (2 * n), (-1 : ℝ) ^ i / (i + 1) =
      (harmonic (2 * n) : ℝ) - harmonic n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, harmonic_succ,
        harmonic_succ (2 * n), harmonic_succ n, pow_succ, pow_mul]
      push_cast
      norm_num
      field_simp
      ring
  have ht := ((Real.tendsto_harmonic_sub_log.comp hd).sub Real.tendsto_harmonic_sub_log).add
    (tendsto_const_nhds (x := Real.log 2))
  rw [sub_self, zero_add] at ht
  have hl : l = Real.log 2 := by
    apply tendsto_nhds_unique (h.comp hd)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, he, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num) (by positivity)]
    ring
  exact hl ▸ h

def D (k n : ℕ) : ℚ := ∏ i ∈ range (2 * k + 2), ((n : ℚ) + 1 + i)
def Q2 (a x : ℚ) : ℚ := (x - 1 / 2) ^ 3 / 2 - 3 * (2 * a - 1) ^ 2 * (x - 1 / 2) / 8
def G (k n : ℕ) : ℚ := C k * (-1) ^ (n + 2 + k + 1) * Q2 (k + 1) (n + 2 + k) / D k n ^ 2

set_option maxHeartbeats 1200000 in
lemma leftD (k n : ℕ) : D k n = (n + 1 : ℚ) * P2 k (n + 1) := by
  unfold D P2
  rw [prod_range_succ', mul_comm]
  push_cast
  simp only [add_zero]
  congr 1
  apply prod_congr rfl
  intros
  ring

set_option maxHeartbeats 1200000 in
lemma rightP (k n : ℕ) : P2 (k + 1) n = D k n * ((n : ℚ) + 2 * k + 3) := by
  unfold P2 D
  rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega, prod_range_succ]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
lemma leftP (k n : ℕ) : P2 (k + 1) n = ((n : ℚ) + 1) * D k (n + 1) := by
  unfold P2 D
  rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega, prod_range_succ', mul_comm]
  push_cast
  simp only [add_zero]
  congr 1
  apply prod_congr rfl
  intros
  ring

set_option maxHeartbeats 1200000 in
lemma coeff (k : ℕ) : C (k + 1) = C k * ((k : ℚ) + 1) * (2 * k + 1) ^ 3 / 2 := by
  unfold C
  rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ (16 : ℚ) k]
  push_cast
  have h : (0 : ℚ) < k.factorial := by positivity
  field_simp
  ring

set_option maxHeartbeats 1200000 in
lemma step (k n : ℕ) : term2 k (n + 1) - term2 (k + 1) n = G k n - G k (n + 1) := by
  have hp : 0 < P2 k (n + 1) := prod_pos fun i _ => by positivity
  have hd : D k (n + 1) = D k n * ((n : ℚ) + 2 * k + 3) / (n + 1) := by
    rw [eq_div_iff (by positivity), mul_comm, ← leftP, rightP]
  unfold term2 G
  rw [coeff, rightP, hd, leftD,
    show n + 1 + 1 + k + 1 = n + 2 + k + 1 by omega,
    show n + 1 + (k + 1) + 1 = n + 2 + k + 1 by omega,
    show n + 1 + 2 + k + 1 = n + 2 + k + 1 + 1 by omega,
    pow_succ (-1 : ℚ) (n + 2 + k + 1)]
  unfold Q2
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1200000 in
lemma bound (k n : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ (D k n : ℝ) := by
  unfold D
  push_cast
  calc
    _ ≤ ((n : ℝ) + 1) ^ (2 * k + 2) := pow_le_pow_right₀ (by simp) (by omega)
    _ = ∏ _i ∈ range (2 * k + 2), ((n : ℝ) + 1) := by simp
    _ ≤ _ := prod_le_prod (by intros; positivity) (by intros; simp)

set_option maxHeartbeats 1200000 in
lemma decay (k : ℕ) : Tendsto (fun n => (G k n : ℝ)) atTop (𝓝 0) := by
  let f (t : ℝ) := (C k : ℝ) * (((1 + (k + 1 / 2 : ℝ) * t) ^ 3 / 2) * t -
    3 * (2 * (k : ℝ) + 1) ^ 2 * (1 + (k + 1 / 2 : ℝ) * t) * t ^ 3 / 8)
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_add_const_right
    exact tendsto_natCast_atTop_atTop
  have hf : Continuous f := by unfold f; fun_prop
  have ht := ((hf.continuousAt (x := 0)).tendsto |>.comp hi).norm
  rw [show f 0 = 0 by simp [f], norm_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  change ‖(G k n : ℝ)‖ ≤ ‖f ((n : ℝ) + 1)⁻¹‖
  have e : f ((n : ℝ) + 1)⁻¹ =
      (C k : ℝ) * (Q2 (k + 1) (n + 2 + k) : ℝ) / (((n : ℝ) + 1) ^ 2) ^ 2 := by
    unfold f Q2
    push_cast
    field_simp
    ring
  rw [e]
  unfold G
  push_cast
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  have hb := bound k n
  rw [Real.norm_of_nonneg (show 0 ≤ (D k n : ℝ) by exact le_trans (sq_nonneg _) hb),
    Real.norm_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  gcongr

set_option maxHeartbeats 1200000 in
lemma prefixSum (k N : ℕ) (c : ℚ) :
    ((c + term2 k 0 + G k 0 : ℚ) : ℝ) + ∑ n ∈ range N, (term2 (k + 1) n : ℝ) =
    ((c : ℝ) + ∑ n ∈ range (N + 1), (term2 k n : ℝ)) + (G k N : ℝ) := by
  have h := sum_congr (s₁ := range N) rfl (fun n _ => step k n)
  rw [sum_sub_distrib, sum_range_sub'] at h
  rw [sum_range_succ']
  exact_mod_cast (show c + term2 k 0 + G k 0 + ∑ n ∈ range N, term2 (k + 1) n =
    c + ((∑ n ∈ range N, term2 k (n + 1)) + term2 k 0) + G k N by linear_combination -h)

lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ m ∈ Finset.range N, f (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

lemma secondClaim_aux : ∀ k : ℕ, ∃ c : ℚ, (k = 0 → c = 0) ∧
    Tendsto (fun N => (c : ℝ) + ∑ n ∈ range N, (term2 k n : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨0, fun _ => rfl, ?_⟩
    simpa using base
  | succ k ih =>
    obtain ⟨c, _, hc⟩ := ih
    refine ⟨c + term2 k 0 + G k 0, by simp, ?_⟩
    simp_rw [prefixSum]
    simpa only [Function.comp_def, add_zero] using
      (hc.comp (tendsto_add_atTop_nat 1)).add (decay k)

lemma secondClaim :
    ∀ k : ℕ, ∃ c : ℚ, (k = 0 → c = 0) ∧
      Tendsto (fun N : ℕ =>
          (c : ℝ) + (C k : ℝ) * ∑ n ∈ Finset.Icc 1 N, seriesTerm k n)
        atTop (𝓝 (Real.log 2)) := by
  intro k
  obtain ⟨c, hc0, hlim⟩ := secondClaim_aux k
  refine ⟨c, hc0, ?_⟩
  refine hlim.congr fun N => ?_
  congr 1
  rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold term2 P2 seriesTerm P
  push_cast
  have hprod : (∏ i ∈ range (2 * k + 1), ((m : ℝ) + 1 + (i : ℝ))) =
      ∏ j ∈ range (2 * k + 1), (((m : ℝ) + 1) + (j : ℝ)) := rfl
  rw [hprod]
  have hexp : m + 1 + k + 1 = m + 1 + k + 1 := rfl
  ring

lemma tendsto_alt_harmonic :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m / (m : ℝ))
      atTop (𝓝 (-Real.log 2)) := by
  have hneg : Tendsto (fun N => -(∑ n ∈ range N, (term2 0 n : ℝ))) atTop (𝓝 (-Real.log 2)) :=
    base.neg
  refine hneg.congr fun N => ?_
  rw [sum_Icc_one_eq_sum_range, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have eq0 : (term2 0 m : ℝ) = (-1 : ℝ) ^ m / ((m : ℝ) + 1) := by
    simp [term2, C, P2, pow_succ]
    field_simp
  rw [eq0, pow_succ]
  push_cast
  ring

/-! Part 2: First (main) claim via Hermite fraction decomposition and reflection symmetry -/

open Polynomial

noncomputable def Ppoly (k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range (k + 1), (Polynomial.X + Polynomial.C (j : ℚ))

noncomputable def Pj (k j : ℕ) : Polynomial ℚ :=
  ∏ m ∈ (Finset.range (k + 1)).erase j, (Polynomial.X + Polynomial.C (m : ℚ))

lemma Ppoly_monic (k : ℕ) : (Ppoly k).Monic := by
  unfold Ppoly
  refine Polynomial.monic_prod_of_monic _ _ fun j _ => ?_
  exact Polynomial.monic_X_add_C (j : ℚ)

lemma Ppoly_natDegree (k : ℕ) : (Ppoly k).natDegree = k + 1 := by
  unfold Ppoly
  rw [Polynomial.natDegree_prod_of_monic (Finset.range (k + 1))
    (fun j => Polynomial.X + Polynomial.C (j : ℚ))
    (fun j _ => Polynomial.monic_X_add_C (j : ℚ))]
  simp_rw [Polynomial.natDegree_X_add_C]
  simp

lemma Pj_monic (k j : ℕ) : (Pj k j).Monic := by
  unfold Pj
  refine Polynomial.monic_prod_of_monic _ _ fun m _ => ?_
  exact Polynomial.monic_X_add_C (m : ℚ)

lemma Pj_natDegree {k j : ℕ} (hj : j ∈ Finset.range (k + 1)) : (Pj k j).natDegree = k := by
  unfold Pj
  rw [Polynomial.natDegree_prod_of_monic ((Finset.range (k + 1)).erase j)
    (fun m => Polynomial.X + Polynomial.C (m : ℚ))
    (fun m _ => Polynomial.monic_X_add_C (m : ℚ))]
  simp_rw [Polynomial.natDegree_X_add_C]
  simp [Finset.card_erase_of_mem hj]

lemma Ppoly_eq_mul_Pj {k j : ℕ} (hj : j ∈ Finset.range (k + 1)) :
    Ppoly k = (Polynomial.X + Polynomial.C (j : ℚ)) * Pj k j := by
  unfold Ppoly Pj
  exact (Finset.mul_prod_erase (Finset.range (k + 1))
    (fun m => Polynomial.X + Polynomial.C (m : ℚ)) hj).symm

lemma Pj_eval_neg_ne_zero (k j : ℕ) : (Pj k j).eval (-(j : ℚ)) ≠ 0 := by
  unfold Pj
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun m hm => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  intro hzero
  have hmj : m = j := by
    have : (m : ℚ) = (j : ℚ) := by linarith
    exact Nat.cast_injective this
  exact (Finset.mem_erase.mp hm).1 hmj

lemma Pj_eval_neg_eq_zero_of_ne {k i j : ℕ} (hi : i ∈ Finset.range (k + 1)) (hne : j ≠ i) :
    (Pj k j).eval (-(i : ℚ)) = 0 := by
  unfold Pj
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := i) (Finset.mem_erase.mpr ⟨hne.symm, hi⟩) ?_
  simp

lemma deriv_Ppoly_eval_neg {k j : ℕ} (hj : j ∈ Finset.range (k + 1)) :
    (Polynomial.derivative (Ppoly k)).eval (-(j : ℚ)) = (Pj k j).eval (-(j : ℚ)) := by
  rw [Ppoly_eq_mul_Pj hj, Polynomial.derivative_mul]
  simp

noncomputable def alpha (k : ℕ) (Q : Polynomial ℚ) (j : ℕ) : ℚ :=
  Q.eval (-(j : ℚ)) / ((Pj k j).eval (-(j : ℚ))) ^ 2

noncomputable def beta (k : ℕ) (Q : Polynomial ℚ) (j : ℕ) : ℚ :=
  (Polynomial.derivative Q).eval (-(j : ℚ)) / ((Pj k j).eval (-(j : ℚ))) ^ 2 -
    2 * alpha k Q j * (Polynomial.derivative (Pj k j)).eval (-(j : ℚ)) /
      (Pj k j).eval (-(j : ℚ))

noncomputable def Hterm (k : ℕ) (Q : Polynomial ℚ) (j : ℕ) : Polynomial ℚ :=
  (Polynomial.C (alpha k Q j) +
      Polynomial.C (beta k Q j) * (Polynomial.X + Polynomial.C (j : ℚ))) * (Pj k j) ^ 2

noncomputable def Hpoly (k : ℕ) (Q : Polynomial ℚ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (k + 1), Hterm k Q j

lemma Hpoly_eval_neg {k i : ℕ} (Q : Polynomial ℚ) (hi : i ∈ Finset.range (k + 1)) :
    (Hpoly k Q).eval (-(i : ℚ)) = Q.eval (-(i : ℚ)) := by
  unfold Hpoly
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single i]
  · unfold Hterm alpha
    have hd : (Pj k i).eval (-(i : ℚ)) ≠ 0 := Pj_eval_neg_ne_zero k i
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, neg_add_cancel, mul_zero, add_zero]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hd)
  · intro j hj hne
    unfold Hterm
    simp [Pj_eval_neg_eq_zero_of_ne hi hne]
  · intro hni
    exact absurd hi hni

lemma deriv_Hpoly_eval_neg {k i : ℕ} (Q : Polynomial ℚ) (hi : i ∈ Finset.range (k + 1)) :
    (Polynomial.derivative (Hpoly k Q)).eval (-(i : ℚ)) =
      (Polynomial.derivative Q).eval (-(i : ℚ)) := by
  unfold Hpoly
  rw [map_sum, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single i]
  · unfold Hterm beta
    have hd : (Pj k i).eval (-(i : ℚ)) ≠ 0 := Pj_eval_neg_ne_zero k i
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, zero_add, zero_mul, mul_one, add_zero, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, neg_add_cancel, mul_zero]
    field_simp [hd]
    ring
  · intro j hj hne
    unfold Hterm
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp [Pj_eval_neg_eq_zero_of_ne hi hne]
  · intro hni
    exact absurd hi hni

lemma sq_dvd_of_eval_and_deriv_eq_zero (p : Polynomial ℚ) (a : ℚ)
    (h0 : p.eval a = 0) (h1 : (Polynomial.derivative p).eval a = 0) :
    (Polynomial.X - Polynomial.C a) ^ 2 ∣ p := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hq0 : q.eval a = 0 := by
    have hd := congrArg (fun f => (Polynomial.derivative f).eval a) hq
    simp [Polynomial.derivative_mul] at hd
    linarith
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
  exact ⟨r, by rw [hq, hr]; ring⟩

lemma natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (n : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n) : (∑ i ∈ s, f i).natDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

lemma Hpoly_natDegree_le (k : ℕ) (Q : Polynomial ℚ) :
    (Hpoly k Q).natDegree ≤ 2 * k + 1 := by
  unfold Hpoly
  refine natDegree_sum_le_of_forall (Finset.range (k + 1)) (Hterm k Q) (2 * k + 1) fun j hj => ?_
  unfold Hterm
  have hlin : (Polynomial.C (alpha k Q j) +
      Polynomial.C (beta k Q j) * (Polynomial.X + Polynomial.C (j : ℚ))).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_add_C]
  have hsq : ((Pj k j) ^ 2).natDegree ≤ 2 * k := by
    rw [Polynomial.natDegree_pow, Pj_natDegree hj]
  refine (Polynomial.natDegree_mul_le).trans ?_
  omega

lemma hermite_eq {k : ℕ} {Q : Polynomial ℚ} (hdeg : Q.natDegree < 2 * (k + 1)) :
    Q = Hpoly k Q := by
  set Dp : Polynomial ℚ := Q - Hpoly k Q
  have hdvd_each : ∀ i ∈ Finset.range (k + 1), (Polynomial.X + Polynomial.C (i : ℚ)) ^ 2 ∣ Dp := by
    intro i hi
    have h0 : Dp.eval (-(i : ℚ)) = 0 := by
      simp [Dp, Hpoly_eval_neg Q hi]
    have h1 : (Polynomial.derivative Dp).eval (-(i : ℚ)) = 0 := by
      simp [Dp, deriv_Hpoly_eval_neg Q hi]
    have hsq := sq_dvd_of_eval_and_deriv_eq_zero Dp (-(i : ℚ)) h0 h1
    simpa [sub_neg_eq_add] using hsq
  have hcop : Set.Pairwise (Finset.range (k + 1) : Set ℕ)
      (fun i j => IsCoprime ((Polynomial.X + Polynomial.C (i : ℚ)) ^ 2)
        ((Polynomial.X + Polynomial.C (j : ℚ)) ^ 2)) := by
    intro i _ j _ hne
    have hsub : IsUnit (-(i : ℚ) - -(j : ℚ)) := by
      refine isUnit_iff_ne_zero.mpr ?_
      intro hzero
      have hij : (i : ℚ) = (j : ℚ) := by linarith
      exact hne (Nat.cast_injective hij)
    have hc : IsCoprime (Polynomial.X - Polynomial.C (-(i : ℚ)))
        (Polynomial.X - Polynomial.C (-(j : ℚ))) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub hsub
    have hc' : IsCoprime (Polynomial.X + Polynomial.C (i : ℚ))
        (Polynomial.X + Polynomial.C (j : ℚ)) := by
      simpa [sub_neg_eq_add] using hc
    exact hc'.pow
  have hdvd_prod : (Ppoly k) ^ 2 ∣ Dp := by
    have hp := Finset.prod_dvd_of_coprime hcop hdvd_each
    simpa [Ppoly, Finset.prod_pow] using hp
  have hD0 : Dp = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_prod hne
    have hpdeg : ((Ppoly k) ^ 2).natDegree = 2 * (k + 1) := by
      rw [Polynomial.natDegree_pow, Ppoly_natDegree]
    have hDdeg : Dp.natDegree < 2 * (k + 1) := by
      have hsub : Dp.natDegree ≤ max Q.natDegree (Hpoly k Q).natDegree :=
        Polynomial.natDegree_sub_le Q (Hpoly k Q)
      have hH := Hpoly_natDegree_le k Q
      omega
    omega
  exact sub_eq_zero.mp hD0

lemma fraction_decomp_eval {k n : ℕ} {Q : Polynomial ℚ}
    (hdeg : Q.natDegree < 2 * (k + 1)) (hn : 1 ≤ n) :
    Q.eval (n : ℚ) / ((Ppoly k).eval (n : ℚ)) ^ 2 =
      ∑ j ∈ Finset.range (k + 1),
        (alpha k Q j / ((n : ℚ) + j) ^ 2 + beta k Q j / ((n : ℚ) + j)) := by
  have hPpos : 0 < (Ppoly k).eval (n : ℚ) := by
    unfold Ppoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_pos fun j _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    positivity
  have hPne : (Ppoly k).eval (n : ℚ) ≠ 0 := ne_of_gt hPpos
  conv_lhs => rw [hermite_eq hdeg]
  unfold Hpoly
  rw [Polynomial.eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hnj : ((n : ℚ) + (j : ℚ)) ≠ 0 := by
    have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    positivity
  have hmul := congrArg (fun p => p.eval (n : ℚ)) (Ppoly_eq_mul_Pj hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hmul
  have hPj_ne : (Pj k j).eval (n : ℚ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hPne hmul
  unfold Hterm
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  rw [hmul]
  field_simp [hnj, hPj_ne]

lemma natDegree_iterate_derivative_le (r : ℕ) (p : Polynomial ℚ) :
    (Polynomial.derivative^[r] p).natDegree ≤ p.natDegree := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans ih)

lemma Ppoly_comp_reflect (k : ℕ) :
    (Ppoly k).comp (-Polynomial.X - Polynomial.C (k : ℚ)) =
      (-1 : Polynomial ℚ) ^ (k + 1) * Ppoly k := by
  unfold Ppoly
  rw [Polynomial.prod_comp]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (Polynomial.X + Polynomial.C (j : ℚ)).comp (-Polynomial.X - Polynomial.C (k : ℚ)) =
        (-1 : Polynomial ℚ) * (Polynomial.X + Polynomial.C ((k - j : ℕ) : ℚ)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [Nat.cast_sub hjk, map_sub]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  congr 1
  · simp
  · exact Finset.prod_range_reflect (fun j => Polynomial.X + Polynomial.C (j : ℚ)) (k + 1)

lemma iterate_derivative_neg_one_pow_mul (r m : ℕ) (p : Polynomial ℚ) :
    Polynomial.derivative^[r] ((-1 : Polynomial ℚ) ^ m * p) =
      (-1 : Polynomial ℚ) ^ m * Polynomial.derivative^[r] p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Polynomial.derivative_mul]
    have h0 : Polynomial.derivative ((-1 : Polynomial ℚ) ^ m) = 0 := by
      have : (-1 : Polynomial ℚ) ^ m = Polynomial.C ((-1 : ℚ) ^ m) := by simp
      rw [this, Polynomial.derivative_C]
    rw [h0, zero_mul, zero_add]

lemma iterate_derivative_comp_reflect (r : ℕ) (c : ℚ) (p : Polynomial ℚ) :
    Polynomial.derivative^[r] (p.comp (-Polynomial.X - Polynomial.C c)) =
      (-1 : Polynomial ℚ) ^ r *
        (Polynomial.derivative^[r] p).comp (-Polynomial.X - Polynomial.C c) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_mul]
    have h0 : Polynomial.derivative ((-1 : Polynomial ℚ) ^ r) = 0 := by
      have : (-1 : Polynomial ℚ) ^ r = Polynomial.C ((-1 : ℚ) ^ r) := by simp
      rw [this, Polynomial.derivative_C]
    rw [h0, zero_mul, zero_add, Polynomial.derivative_comp]
    have hg : Polynomial.derivative (-Polynomial.X - Polynomial.C c) = -1 := by
      simp
    rw [hg, Function.iterate_succ_apply', pow_succ]
    ring

lemma iterate_derivative_Ppoly_comp_reflect (r k : ℕ) :
    (Polynomial.derivative^[r] (Ppoly k)).comp (-Polynomial.X - Polynomial.C (k : ℚ)) =
      (-1 : Polynomial ℚ) ^ (k + 1 + r) * Polynomial.derivative^[r] (Ppoly k) := by
  have h1 := congrArg (Polynomial.derivative^[r]) (Ppoly_comp_reflect k)
  rw [iterate_derivative_comp_reflect, iterate_derivative_neg_one_pow_mul] at h1
  have h2 := congrArg (fun f => (-1 : Polynomial ℚ) ^ r * f) h1
  have hsq : (-1 : Polynomial ℚ) ^ r * (-1 : Polynomial ℚ) ^ r = 1 := by
    rw [← mul_pow]
    simp
  calc
    (Polynomial.derivative^[r] (Ppoly k)).comp (-Polynomial.X - Polynomial.C (k : ℚ))
        = ((-1 : Polynomial ℚ) ^ r * (-1 : Polynomial ℚ) ^ r) *
            (Polynomial.derivative^[r] (Ppoly k)).comp (-Polynomial.X - Polynomial.C (k : ℚ)) := by
          rw [hsq, one_mul]
    _ = (-1 : Polynomial ℚ) ^ r *
          ((-1 : Polynomial ℚ) ^ r *
            (Polynomial.derivative^[r] (Ppoly k)).comp (-Polynomial.X - Polynomial.C (k : ℚ))) := by
          ring
    _ = (-1 : Polynomial ℚ) ^ r *
          ((-1 : Polynomial ℚ) ^ (k + 1) * Polynomial.derivative^[r] (Ppoly k)) := h2
    _ = (-1 : Polynomial ℚ) ^ (k + 1 + r) * Polynomial.derivative^[r] (Ppoly k) := by
          rw [pow_add]
          ring

lemma iterate_derivative_Ppoly_eval_reflect {r k j : ℕ} (hjk : j ≤ k) :
    (Polynomial.derivative^[r] (Ppoly k)).eval (-((k - j : ℕ) : ℚ)) =
      (-1 : ℚ) ^ (k + 1 + r) * (Polynomial.derivative^[r] (Ppoly k)).eval (-(j : ℚ)) := by
  have h := congrArg (fun f => f.eval (-(j : ℚ))) (iterate_derivative_Ppoly_comp_reflect r k)
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one] at h
  have hg : (-Polynomial.X - Polynomial.C (k : ℚ)).eval (-(j : ℚ)) = -((k - j : ℕ) : ℚ) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C]
    rw [Nat.cast_sub hjk]
    ring
  rw [hg] at h
  exact h

lemma alpha_reflect {r k j : ℕ} (hj : j ∈ Finset.range (k + 1)) :
    alpha k (Polynomial.derivative^[r] (Ppoly k)) (k - j) =
      (-1 : ℚ) ^ (k + 1 + r) * alpha k (Polynomial.derivative^[r] (Ppoly k)) j := by
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hkj : k - j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  unfold alpha
  rw [iterate_derivative_Ppoly_eval_reflect hjk]
  rw [← deriv_Ppoly_eval_neg hkj, ← deriv_Ppoly_eval_neg hj]
  have h1 : (Polynomial.derivative (Ppoly k)).eval (-((k - j : ℕ) : ℚ)) =
      (-1 : ℚ) ^ (k + 1 + 1) * (Polynomial.derivative (Ppoly k)).eval (-(j : ℚ)) :=
    iterate_derivative_Ppoly_eval_reflect (r := 1) hjk
  rw [h1, mul_pow, ← pow_mul, show (k + 1 + 1) * 2 = 2 * (k + 1 + 1) by ring, pow_mul]
  norm_num
  ring

lemma sum_alpha_alt_eq_zero {k r : ℕ} (hr : Even r) :
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ j * alpha k (Polynomial.derivative^[r] (Ppoly k)) j = 0 := by
  obtain ⟨m, rfl⟩ := hr
  set S : ℚ := ∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ j * alpha k (Polynomial.derivative^[m + m] (Ppoly k)) j
  have hrefl : S = -S := by
    calc
      S = ∑ j ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ (k - j) * alpha k (Polynomial.derivative^[m + m] (Ppoly k)) (k - j) := by
          exact (Finset.sum_range_reflect
            (fun j => (-1 : ℚ) ^ j * alpha k (Polynomial.derivative^[m + m] (Ppoly k)) j)
            (k + 1)).symm
      _ = ∑ j ∈ Finset.range (k + 1),
            -((-1 : ℚ) ^ j * alpha k (Polynomial.derivative^[m + m] (Ppoly k)) j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [alpha_reflect hj, ← mul_assoc, ← pow_add]
          have hsign : (-1 : ℚ) ^ ((k - j) + (k + 1 + (m + m))) = -((-1 : ℚ) ^ j) := by
            have hexp : (k - j) + (k + 1 + (m + m)) = 2 * (k - j + m) + 1 + j := by omega
            rw [hexp, pow_add, pow_add, pow_mul]
            norm_num
          rw [hsign]
          ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  linarith

lemma iteratedDeriv_polynomial_eval (r : ℕ) (p : Polynomial ℝ) :
    iteratedDeriv r (fun x : ℝ => p.eval x) =
      fun x : ℝ => (Polynomial.derivative^[r] p).eval x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [Function.iterate_succ_apply']
    exact (Polynomial.hasDerivAt (Polynomial.derivative^[r] p) x).deriv

lemma P_eq_eval_map (k : ℕ) (x : ℝ) :
    P k x = ((Ppoly k).map (algebraMap ℚ ℝ)).eval x := by
  unfold P Ppoly
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

lemma derivTerm_eq_rat (r k n : ℕ) :
    derivTerm r k n =
      (-1 : ℝ) ^ n *
        ((((Polynomial.derivative^[r] (Ppoly k)).eval (n : ℚ) /
            ((Ppoly k).eval (n : ℚ)) ^ 2) : ℚ) : ℝ) := by
  unfold derivTerm
  have hfun : P k = fun x : ℝ => ((Ppoly k).map (algebraMap ℚ ℝ)).eval x :=
    funext (P_eq_eval_map k)
  have hnum : iteratedDeriv r (P k) (n : ℝ) =
      (((Polynomial.derivative^[r] (Ppoly k)).eval (n : ℚ) : ℚ) : ℝ) := by
    rw [hfun, iteratedDeriv_polynomial_eval, Polynomial.iterate_derivative_map]
    simpa using (Polynomial.eval_map_apply (f := algebraMap ℚ ℝ)
      (p := Polynomial.derivative^[r] (Ppoly k)) (x := (n : ℚ)))
  have hden : P k (n : ℝ) = (((Ppoly k).eval (n : ℚ) : ℚ) : ℝ) := by
    rw [P_eq_eval_map]
    simpa using (Polynomial.eval_map_apply (f := algebraMap ℚ ℝ) (p := Ppoly k) (x := (n : ℚ)))
  rw [hnum, hden]
  push_cast
  ring

lemma sum_Icc_split (g : ℕ → ℝ) (a b : ℕ) :
    ∑ m ∈ Finset.Icc 1 (a + b), g m =
      (∑ m ∈ Finset.Icc 1 a, g m) + ∑ m ∈ Finset.Icc (a + 1) (a + b), g m := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      ih, add_assoc]

lemma sum_Icc_shift_aux (f : ℕ → ℝ) (j N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * f (n + j) =
      (-1 : ℝ) ^ j * ∑ m ∈ Finset.Icc (j + 1) (j + N), (-1 : ℝ) ^ m * f m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, Finset.sum_Icc_succ_top (by omega),
      mul_add, ← ih]
    congr 1
    rw [← mul_assoc, ← pow_add]
    have hsign : (-1 : ℝ) ^ (j + (j + N + 1)) = (-1 : ℝ) ^ (N + 1) := by
      have hexp : j + (j + N + 1) = 2 * j + (N + 1) := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    rw [hsign, show j + N + 1 = N + 1 + j by omega]

lemma sum_Icc_shift (f : ℕ → ℝ) (j N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * f (n + j) =
      (-1 : ℝ) ^ j * (∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m * f m) -
        (-1 : ℝ) ^ j * (∑ m ∈ Finset.Icc 1 j, (-1 : ℝ) ^ m * f m) +
        (-1 : ℝ) ^ j * (∑ m ∈ Finset.Icc (N + 1) (N + j), (-1 : ℝ) ^ m * f m) := by
  rw [sum_Icc_shift_aux]
  set g : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * f m
  have h1 := sum_Icc_split g j N
  have h2 := sum_Icc_split g N j
  rw [add_comm j N] at h1
  have h3 : ∑ m ∈ Finset.Icc (j + 1) (j + N), g m =
      (∑ m ∈ Finset.Icc 1 N, g m) - (∑ m ∈ Finset.Icc 1 j, g m) +
        ∑ m ∈ Finset.Icc (N + 1) (N + j), g m := by
    rw [add_comm j N]
    linarith
  rw [h3]
  ring

lemma sum_Icc_tail_eq_range (g : ℕ → ℝ) (N j : ℕ) :
    ∑ m ∈ Finset.Icc (N + 1) (N + j), g m = ∑ t ∈ Finset.range j, g (N + 1 + t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
    rw [show N + j + 1 = N + 1 + j by omega]

lemma tendsto_tail_zero {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc (N + 1) (N + j), g m) atTop (𝓝 0) := by
  simp_rw [sum_Icc_tail_eq_range]
  have hsum : Tendsto (fun N : ℕ => ∑ t ∈ Finset.range j, g (N + 1 + t))
      atTop (𝓝 (∑ _t ∈ Finset.range j, (0 : ℝ))) := by
    refine tendsto_finsetSum (Finset.range j) fun t _ => ?_
    have hshift : Tendsto (fun N : ℕ => N + (1 + t)) atTop atTop :=
      tendsto_add_atTop_nat (1 + t)
    exact (hg.comp hshift).congr fun N => by simp [add_assoc]
  simpa using hsum

lemma tendsto_alt_inv_zero :
    Tendsto (fun m : ℕ => (-1 : ℝ) ^ m * (1 / (m : ℝ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hinv : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine hinv.congr fun m => ?_
  simp

lemma tendsto_alt_inv_sq_zero :
    Tendsto (fun m : ℕ => (-1 : ℝ) ^ m * (1 / ((m : ℝ) ^ 2))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ => (((m : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using h1.pow 2
  refine hinv.congr fun m => ?_
  simp

lemma firstClaim :
    ∀ k r : ℕ, Even r → r ≤ k + 1 →
      ∃ A B : ℚ,
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, derivTerm r k n)
          atTop (𝓝 ((A : ℝ) * Real.log 2 + (B : ℝ))) := by
  intro k r hr _
  set Q : Polynomial ℚ := Polynomial.derivative^[r] (Ppoly k)
  have hdeg : Q.natDegree < 2 * (k + 1) := by
    have h1 : Q.natDegree ≤ (Ppoly k).natDegree := natDegree_iterate_derivative_le r (Ppoly k)
    rw [Ppoly_natDegree] at h1
    omega
  set A : ℚ := -(∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * beta k Q j)
  set B1 : ℚ := -(∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ j * alpha k Q j *
        (∑ m ∈ Finset.Icc 1 j, (-1 : ℚ) ^ m * (1 / ((m : ℚ) ^ 2))))
  set B2 : ℚ := -(∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ j * beta k Q j *
        (∑ m ∈ Finset.Icc 1 j, (-1 : ℚ) ^ m * (1 / (m : ℚ))))
  refine ⟨A, B1 + B2, ?_⟩
  have halpha0 : (∑ j ∈ Finset.range (k + 1), (alpha k Q j : ℝ) * (-1 : ℝ) ^ j) = 0 := by
    have hq := sum_alpha_alt_eq_zero (k := k) hr
    have hq' : (∑ j ∈ Finset.range (k + 1), alpha k Q j * (-1 : ℚ) ^ j) = 0 := by
      simpa [mul_comm] using hq
    exact_mod_cast hq'
  have htail1 : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range (k + 1), (alpha k Q j : ℝ) * (-1 : ℝ) ^ j *
        (∑ m ∈ Finset.Icc (N + 1) (N + j), (-1 : ℝ) ^ m * (1 / ((m : ℝ) ^ 2))))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range (k + 1)) fun j _ =>
      (tendsto_tail_zero tendsto_alt_inv_sq_zero j).const_mul ((alpha k Q j : ℝ) * (-1 : ℝ) ^ j)
    simpa using h
  have htail2 : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) * (-1 : ℝ) ^ j *
        (∑ m ∈ Finset.Icc (N + 1) (N + j), (-1 : ℝ) ^ m * (1 / (m : ℝ))))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range (k + 1)) fun j _ =>
      (tendsto_tail_zero tendsto_alt_inv_zero j).const_mul ((beta k Q j : ℝ) * (-1 : ℝ) ^ j)
    simpa using h
  have hmain : Tendsto (fun N : ℕ =>
      (∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) * (-1 : ℝ) ^ j) *
        (∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m / (m : ℝ)) +
      ((B1 + B2 : ℚ) : ℝ) +
      (∑ j ∈ Finset.range (k + 1), (alpha k Q j : ℝ) * (-1 : ℝ) ^ j *
        (∑ m ∈ Finset.Icc (N + 1) (N + j), (-1 : ℝ) ^ m * (1 / ((m : ℝ) ^ 2)))) +
      (∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) * (-1 : ℝ) ^ j *
        (∑ m ∈ Finset.Icc (N + 1) (N + j), (-1 : ℝ) ^ m * (1 / (m : ℝ)))))
      atTop (𝓝 ((A : ℝ) * Real.log 2 + ((B1 + B2 : ℚ) : ℝ))) := by
    have hlog : Tendsto (fun N : ℕ =>
        (∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) * (-1 : ℝ) ^ j) *
          (∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m / (m : ℝ)))
        atTop (𝓝 ((A : ℝ) * Real.log 2)) := by
      have hcoef : (∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) * (-1 : ℝ) ^ j) * (-Real.log 2) =
          (A : ℝ) * Real.log 2 := by
        simp only [A]
        push_cast
        have hswap : (∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) * (-1 : ℝ) ^ j) =
            ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (beta k Q j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hswap]
        ring
      rw [← hcoef]
      exact tendsto_alt_harmonic.const_mul _
    have hall := ((hlog.add (tendsto_const_nhds (x := ((B1 + B2 : ℚ) : ℝ)))).add htail1).add htail2
    simpa using hall
  refine hmain.congr fun N => ?_
  have hpart : ∑ n ∈ Finset.Icc 1 N, derivTerm r k n =
      (∑ j ∈ Finset.range (k + 1), (alpha k Q j : ℝ) *
        (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (1 / (((n + j : ℕ) : ℝ) ^ 2)))) +
      (∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) *
        (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (1 / ((n + j : ℕ) : ℝ)))) := by
    have hinner : ∀ n ∈ Finset.Icc 1 N, derivTerm r k n =
        ∑ j ∈ Finset.range (k + 1),
          ((alpha k Q j : ℝ) * ((-1 : ℝ) ^ n * (1 / (((n + j : ℕ) : ℝ) ^ 2))) +
           (beta k Q j : ℝ) * ((-1 : ℝ) ^ n * (1 / ((n + j : ℕ) : ℝ)))) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [derivTerm_eq_rat, fraction_decomp_eval hdeg hn1]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hpart]
  have h1 : (∑ j ∈ Finset.range (k + 1), (alpha k Q j : ℝ) *
        (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (1 / (((n + j : ℕ) : ℝ) ^ 2)))) =
      (B1 : ℝ) +
      (∑ j ∈ Finset.range (k + 1), (alpha k Q j : ℝ) * (-1 : ℝ) ^ j *
        (∑ m ∈ Finset.Icc (N + 1) (N + j), (-1 : ℝ) ^ m * (1 / ((m : ℝ) ^ 2)))) := by
    have hs : ∀ j ∈ Finset.range (k + 1),
        (alpha k Q j : ℝ) * (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (1 / (((n + j : ℕ) : ℝ) ^ 2))) =
          ((alpha k Q j : ℝ) * (-1 : ℝ) ^ j) *
            (∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m * (1 / ((m : ℝ) ^ 2))) -
          (alpha k Q j : ℝ) * (-1 : ℝ) ^ j *
            (∑ m ∈ Finset.Icc 1 j, (-1 : ℝ) ^ m * (1 / ((m : ℝ) ^ 2))) +
          (alpha k Q j : ℝ) * (-1 : ℝ) ^ j *
            (∑ m ∈ Finset.Icc (N + 1) (N + j), (-1 : ℝ) ^ m * (1 / ((m : ℝ) ^ 2))) := by
      intro j _
      rw [sum_Icc_shift (fun m : ℕ => 1 / ((m : ℝ) ^ 2)) j N]
      ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      halpha0, zero_mul, zero_sub]
    congr 1
    simp only [B1]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : (∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) *
        (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (1 / ((n + j : ℕ) : ℝ)))) =
      (∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) * (-1 : ℝ) ^ j) *
        (∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m / (m : ℝ)) +
      (B2 : ℝ) +
      (∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) * (-1 : ℝ) ^ j *
        (∑ m ∈ Finset.Icc (N + 1) (N + j), (-1 : ℝ) ^ m * (1 / (m : ℝ)))) := by
    have hs : ∀ j ∈ Finset.range (k + 1),
        (beta k Q j : ℝ) * (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (1 / ((n + j : ℕ) : ℝ))) =
          ((beta k Q j : ℝ) * (-1 : ℝ) ^ j) *
            (∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m * (1 / (m : ℝ))) -
          (beta k Q j : ℝ) * (-1 : ℝ) ^ j *
            (∑ m ∈ Finset.Icc 1 j, (-1 : ℝ) ^ m * (1 / (m : ℝ))) +
          (beta k Q j : ℝ) * (-1 : ℝ) ^ j *
            (∑ m ∈ Finset.Icc (N + 1) (N + j), (-1 : ℝ) ^ m * (1 / (m : ℝ))) := by
      intro j _
      rw [sum_Icc_shift (fun m : ℕ => 1 / (m : ℝ)) j N]
      ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hdiv : (∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m * (1 / (m : ℝ))) =
        ∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m / (m : ℝ) := by
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hdiv]
    have hB2 : -(∑ j ∈ Finset.range (k + 1), (beta k Q j : ℝ) * (-1 : ℝ) ^ j *
        (∑ m ∈ Finset.Icc 1 j, (-1 : ℝ) ^ m * (1 / (m : ℝ)))) = (B2 : ℝ) := by
      simp only [B2]
      push_cast
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  rw [h1, h2]
  push_cast
  ring

end OMA.P_oeis_a002162_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a002162_c3.main :=
  ⟨OMA.P_oeis_a002162_c3.firstClaim, OMA.P_oeis_a002162_c3.secondClaim⟩
