import OMAStatements.S_mo_199108_c3

/-!
Proof of explicit lower bound on the tails of the hypergeometric distribution

This proof establishes `OMA.S_mo_199108_c3.main`. The two-ray recurrence and potential
comparison method extends the balanced-table argument from `mo-199108-c2` to arbitrary
non-integer means `a = n * M / N` by centering the upper ray at `⌊a⌋ + 1` and the lower
ray at `⌊a⌋`, bounding the mode by `10 / √v`, the side asymmetry by `25 / v ^ (1/4)`,
and the gap between the mean and `±t` by `(n * t + 1) * 10 / √v`.
-/

open Finset OMA.S_mo_199108_c3

namespace OMA.P_mo_199108_c3

noncomputable def ray (a b c d : ℕ) (D : ℝ) (j : ℕ) : ℝ :=
  (↑((a + c).choose (a + j)) * ↑((d + b).choose (d + j)) : ℝ) / D

structure Bounds (P : ℕ → ℝ) (A S : ℝ) : Prop where
  nn : ∀ j, 0 ≤ P j
  step : ∀ j : ℕ, S * j * P (j + 1) ≤ A * (P j - P (j + 1)) ∧
    A * (P j - P (j + 1)) ≤ S * (j * P j + P j + 2 * P (j + 1))

private lemma step_bounds {x y z w δ j p q : ℝ}
    (hx : 0 < x) (hw : 0 < w) (hS : 1 ≤ x + y + z + w)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hj : 0 ≤ j) (hy : j + δ ≤ y) (hz : j + δ ≤ z)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hbal : x * w = y * z)
    (h : (x + δ + j + 1) * (w + δ + j + 1) * q = (y - δ - j) * (z - δ - j) * p) :
    (x + y + z + w) * j * q ≤ x * w * (p - q) ∧
    x * w * (p - q) ≤ (x + y + z + w) * (j * p + p + 2 * q) := by
  have hu0 : 0 ≤ j + δ := by linarith
  have hyz : 0 ≤ y + z - (j + δ) := by linarith
  have e : x * w * (p - q) =
      (j + δ) * (y + z - (j + δ)) * p + (j + δ + 1) * (x + w + (j + δ) + 1) * q := by
    linear_combination p * hbal - h
  have hpq : 0 ≤ p - q := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos hx hw)
    rw [e]
    positivity
  constructor
  · have hdiff : x * w * (p - q) - (x + y + z + w) * j * q =
        (j + δ) * (y + z - (j + δ)) * (p - q) +
        (x + w + 2 * (j + δ) + 1) * q +
        (x + y + z + w) * δ * q := by
      linear_combination e
    have hnn : 0 ≤ (j + δ) * (y + z - (j + δ)) * (p - q) +
        (x + w + 2 * (j + δ) + 1) * q +
        (x + y + z + w) * δ * q := by
      positivity
    linarith
  · have hdiff : (x + y + z + w) * (j * p + p + 2 * q) - x * w * (p - q) =
        (x + y + z + w) * (1 - δ) * p +
        (j + δ) * (x + w + (j + δ)) * (p - q) +
        ((x + y + z + w - 1) + (y - (j + δ)) + (z - (j + δ))) * q := by
      linear_combination -e
    have h1δ : 0 ≤ 1 - δ := by linarith
    have hS1 : 0 ≤ x + y + z + w - 1 := by linarith
    have hy' : 0 ≤ y - (j + δ) := by linarith
    have hz' : 0 ≤ z - (j + δ) := by linarith
    have hnn : 0 ≤ (x + y + z + w) * (1 - δ) * p +
        (j + δ) * (x + w + (j + δ)) * (p - q) +
        ((x + y + z + w - 1) + (y - (j + δ)) + (z - (j + δ))) * q := by
      positivity
    linarith

private lemma ray_bounds (a b c d : ℕ) {x y z w δ D : ℝ}
    (hD : 0 < D) (hx : 0 < x) (hw : 0 < w) (hS : 1 ≤ x + y + z + w)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hbal : x * w = y * z)
    (ha : (a : ℝ) = x + δ) (hb : (b : ℝ) = y - δ)
    (hc : (c : ℝ) = z - δ) (hd : (d : ℝ) = w + δ) :
    Bounds (ray a b c d D) (x * w) (x + y + z + w) := by
  have nn : ∀ j, 0 ≤ ray a b c d D j := by
    intro j
    unfold ray
    positivity
  refine ⟨nn, fun j => ?_⟩
  by_cases hj : j ≤ b ∧ j ≤ c
  · obtain ⟨hjb, hjc⟩ := hj
    have hjb' : (j : ℝ) ≤ b := by exact_mod_cast hjb
    have hjc' : (j : ℝ) ≤ c := by exact_mod_cast hjc
    apply step_bounds hx hw hS hδ0 hδ1 (by positivity)
      (by linarith) (by linarith) (nn j) (nn (j + 1)) hbal
    have h₁ := Nat.choose_succ_right_eq (a + c) (a + j)
    have h₂ := Nat.choose_succ_right_eq (d + b) (d + j)
    rw [show a + c - (a + j) = c - j by omega] at h₁
    rw [show d + b - (d + j) = b - j by omega] at h₂
    have eq := congrArg (Nat.cast : ℕ → ℝ) (congrArg₂ (· * ·) h₁ h₂)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hjc, Nat.cast_sub hjb] at eq
    have hrec : ((a : ℝ) + j + 1) * ((d : ℝ) + j + 1) * ray a b c d D (j + 1) =
        ((b : ℝ) - j) * ((c : ℝ) - j) * ray a b c d D j := by
      unfold ray
      rw [← Nat.add_assoc a j 1, ← Nat.add_assoc d j 1]
      simp only [← mul_div_assoc]
      congr 1
      linear_combination eq
    rw [ha, hb, hc, hd] at hrec
    linear_combination hrec
  · have z0 : ∀ i, j ≤ i → ray a b c d D i = 0 := by
      intro i hi
      unfold ray
      rcases lt_or_ge b j with h | h
      · simp [Nat.choose_eq_zero_of_lt (show d + b < d + i by omega)]
      · simp [Nat.choose_eq_zero_of_lt (show a + c < a + i by omega)]
    simp [z0 j le_rfl, z0 (j + 1) (by omega)]

section RayAnalysis

variable {P Q : ℕ → ℝ} {A S : ℝ}

private lemma step_anti (hp : Bounds P A S) (hA : 0 < A) (hS : 0 < S) (j : ℕ) :
    P (j + 1) ≤ P j := by
  have h := (hp.step j).1
  have h' : 0 ≤ S * j * P (j + 1) :=
    mul_nonneg (mul_nonneg hS.le (Nat.cast_nonneg (α := ℝ) j)) (hp.nn (j + 1))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h'.trans h) hA)

private lemma at_most_center (hp : Bounds P A S) (hA : 0 < A) (hS : 0 < S)
    (j : ℕ) : P j ≤ P 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (step_anti hp hA hS j).trans ih

private lemma center_bound (hp : Bounds P A S) (hA : 0 < A) (hS : 0 < S)
    {H : ℕ} (hsize : 6 * S * (H : ℝ) ^ 2 ≤ A)
    (hprob : ∑ j ∈ range H, P j ≤ 1) :
    (H : ℝ) * P 0 ≤ 2 := by
  have decay (j : ℕ) : A * (P 0 - P j) ≤ 3 * S * (j : ℝ) ^ 2 * P 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := (hp.step j).2
      have u := mul_le_mul_of_nonneg_left
        (at_most_center hp hA hS j) (mul_nonneg hS.le (Nat.cast_nonneg (α := ℝ) j))
      have v1 := mul_le_mul_of_nonneg_left (at_most_center hp hA hS j) hS.le
      have v2 := mul_le_mul_of_nonneg_left (at_most_center hp hA hS (j + 1)) hS.le
      have w := mul_nonneg (mul_nonneg hS.le (Nat.cast_nonneg (α := ℝ) j)) (hp.nn 0)
      rw [Nat.cast_succ]
      linarith only [ih, h, u, v1, v2, w]
  have near (j : ℕ) (hj : j ∈ range H) : P 0 ≤ 2 * P j := by
    have hle : (j : ℝ) ≤ H := by exact_mod_cast (mem_range.mp hj).le
    have hsq : (j : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
    have hmul : 6 * S * (j : ℝ) ^ 2 * P 0 ≤ A * P 0 :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans hsize) (hp.nn 0)
    apply le_of_mul_le_mul_left _ hA
    linarith only [decay j, hmul]
  have hsum := sum_le_sum near
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  linarith only [hsum, hprob]

private lemma mode_bound (hp : Bounds P A S) (hA : 0 < A) (hS : 0 < S)
    {v : ℝ} (hv : 0 < v) (hAv : A = S * v)
    (hprob : ∀ K, ∑ j ∈ range K, P j ≤ 1) :
    P 0 ≤ 10 / Real.sqrt v := by
  have hp0 : P 0 ≤ 1 := by
    have h1 := hprob 1
    simp at h1
    exact h1
  by_cases hv24 : v < 24
  · have hsq : Real.sqrt v < 5 := by
      have : Real.sqrt v < Real.sqrt 25 := Real.sqrt_lt_sqrt hv.le (by linarith)
      have h25 : Real.sqrt 25 = 5 := by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    rw [le_div_iff₀ hsv]
    nlinarith
  · have hv24 : 24 ≤ v := not_lt.mp hv24
    let H : ℕ := Nat.floor (Real.sqrt (v / 6))
    have hv6 : (4 : ℝ) ≤ v / 6 := by linarith
    have hrt_ge2 : (2 : ℝ) ≤ Real.sqrt (v / 6) := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h4]
      exact Real.sqrt_le_sqrt hv6
    have hH_le : (H : ℝ) ≤ Real.sqrt (v / 6) := Nat.floor_le (Real.sqrt_nonneg _)
    have hH_gt : Real.sqrt (v / 6) - 1 < (H : ℝ) := Nat.sub_one_lt_floor _
    have hH_half : Real.sqrt (v / 6) / 2 ≤ (H : ℝ) := by linarith
    have hH_pos : (0 : ℝ) < H := by linarith
    have hsize : 6 * S * (H : ℝ) ^ 2 ≤ A := by
      have hsq : (H : ℝ) ^ 2 ≤ v / 6 := by
        calc (H : ℝ) ^ 2 ≤ (Real.sqrt (v / 6)) ^ 2 := pow_le_pow_left₀ (by positivity) hH_le 2
          _ = v / 6 := Real.sq_sqrt (by linarith)
      rw [hAv]
      nlinarith
    have hcb : (H : ℝ) * P 0 ≤ 2 := center_bound hp hA hS hsize (hprob H)
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have hcomp : 2 * Real.sqrt v ≤ 10 * (H : ℝ) := by
      have h1 : 4 * Real.sqrt v ≤ 10 * Real.sqrt (v / 6) := by
        have hsq : (4 * Real.sqrt v) ^ 2 ≤ (10 * Real.sqrt (v / 6)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt (by linarith)]
          linarith
        nlinarith [Real.sqrt_nonneg v, Real.sqrt_nonneg (v / 6)]
      linarith
    rw [le_div_iff₀ hsv]
    have hmul : (H : ℝ) * (P 0 * Real.sqrt v) ≤ (H : ℝ) * 10 := by
      calc (H : ℝ) * (P 0 * Real.sqrt v) = ((H : ℝ) * P 0) * Real.sqrt v := by ring
        _ ≤ 2 * Real.sqrt v := mul_le_mul_of_nonneg_right hcb hsv.le
        _ ≤ 10 * (H : ℝ) := hcomp
        _ = (H : ℝ) * 10 := by ring
    exact le_of_mul_le_mul_left hmul hH_pos

noncomputable def potential (P Q : ℕ → ℝ) (A S : ℝ) (j : ℕ) : ℝ :=
  A * |P j - Q j| + S * j * (P j + Q j)

private lemma compare_step (hp : Bounds P A S) (hq : Bounds Q A S)
    (hA : 0 < A) (hS : 0 < S) (j : ℕ) :
    S * (j * |P (j + 1) - Q (j + 1)|) ≤
      (potential P Q A S j - potential P Q A S (j + 1)) +
      S * (P j + Q j) + 3 * S * (P (j + 1) + Q (j + 1)) := by
  obtain ⟨p₁, p₂⟩ := hp.step j
  obtain ⟨q₁, q₂⟩ := hq.step j
  have hl := mul_le_mul_of_nonneg_left (le_abs_self (P j - Q j)) hA.le
  have hr := mul_le_mul_of_nonneg_left (neg_le_abs (P j - Q j)) hA.le
  have hp_anti := mul_le_mul_of_nonneg_left (step_anti hp hA hS j)
    (mul_nonneg hS.le (Nat.cast_nonneg (α := ℝ) j))
  have hq_anti := mul_le_mul_of_nonneg_left (step_anti hq hA hS j)
    (mul_nonneg hS.le (Nat.cast_nonneg (α := ℝ) j))
  have hp0 : 0 ≤ S * P j := mul_nonneg hS.le (hp.nn j)
  have hq0 : 0 ≤ S * Q j := mul_nonneg hS.le (hq.nn j)
  have hp1 : 0 ≤ S * P (j + 1) := mul_nonneg hS.le (hp.nn (j + 1))
  have hq1 : 0 ≤ S * Q (j + 1) := mul_nonneg hS.le (hq.nn (j + 1))
  unfold potential
  rw [Nat.cast_succ]
  rcases le_total (Q (j + 1)) (P (j + 1)) with e | e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    linarith only [p₁, p₂, q₁, q₂, hl, hp_anti, hp0, hp1]
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    linarith only [p₁, p₂, q₁, q₂, hr, hq_anti, hq0, hq1]

private lemma distance_bound (hp : Bounds P A S) (hq : Bounds Q A S)
    (hA : 0 < A) (hS : 0 < S)
    (hinit : A * |P 0 - Q 0| ≤ S)
    {T : ℕ} (hsum1 : ∑ j ∈ range T, (P j + Q j) ≤ 1)
    (hsum2 : ∑ j ∈ range T, (P (j + 1) + Q (j + 1)) ≤ 1) :
    ∑ j ∈ range T, (j : ℝ) * |P (j + 1) - Q (j + 1)| ≤ 5 := by
  have h := sum_le_sum (s := range T) (fun j _ => compare_step hp hq hA hS j)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_range_sub',
    ← mul_sum, ← mul_sum] at h
  have hz : potential P Q A S 0 ≤ S := by
    unfold potential
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact hinit
  have hn : 0 ≤ potential P Q A S T := by
    unfold potential
    have := hp.nn T
    have := hq.nn T
    positivity
  have h1 : S * ∑ j ∈ range T, (P j + Q j) ≤ S := by
    simpa using mul_le_mul_of_nonneg_left hsum1 hS.le
  have h2 : 3 * S * ∑ j ∈ range T, (P (j + 1) + Q (j + 1)) ≤ 3 * S := by
    simpa using mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℝ) ≤ 3 * S)
  apply le_of_mul_le_mul_left _ hS
  linarith only [h, hz, hn, h1, h2]

private lemma compare_sums (hp : Bounds P A S) (hq : Bounds Q A S)
    (hA : 0 < A) (hS : 0 < S)
    (hinit : A * |P 0 - Q 0| ≤ S)
    {T : ℕ} (hsum1 : ∑ j ∈ range T, (P j + Q j) ≤ 1)
    (hsum2 : ∑ j ∈ range T, (P (j + 1) + Q (j + 1)) ≤ 1)
    {m : ℕ} (hm : 0 < m) :
    |(∑ j ∈ range (T + 1), P j) - (∑ j ∈ range (T + 1), Q j)| ≤
      5 / (m : ℝ) + ((m : ℝ) + 1) * max (P 0) (Q 0) := by
  let M₀ := max (P 0) (Q 0)
  have hM₀ : 0 ≤ M₀ := le_trans (hp.nn 0) (le_max_left _ _)
  have close (j : ℕ) : |P j - Q j| ≤ M₀ := by
    rw [abs_le]
    have hP0 : P j ≤ M₀ := (at_most_center hp hA hS j).trans (le_max_left _ _)
    have hQ0 : Q j ≤ M₀ := (at_most_center hq hA hS j).trans (le_max_right _ _)
    constructor <;> linarith only [hp.nn j, hq.nn j, hP0, hQ0]
  have point (j : ℕ) : (m : ℝ) * |P (j + 1) - Q (j + 1)| ≤
      (j : ℝ) * |P (j + 1) - Q (j + 1)| + (if j ∈ range m then (m : ℝ) * M₀ else 0) := by
    by_cases h : j ∈ range m
    · rw [if_pos h]
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (close (j + 1)) (by positivity))
    · rw [if_neg h, add_zero]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact_mod_cast (le_of_not_gt (mt mem_range.mpr h))
  have hcard : ((range T).filter (fun j => j ∈ range m)).card ≤ m := by
    calc ((range T).filter (fun j => j ∈ range m)).card
        ≤ (range m).card := card_le_card (fun j hj => (mem_filter.mp hj).2)
      _ = m := card_range m
  have hfilt : (∑ j ∈ range T, if j ∈ range m then (m : ℝ) * M₀ else 0) ≤ (m : ℝ) ^ 2 * M₀ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (((range T).filter (fun j => j ∈ range m)).card : ℝ) ≤ m := by exact_mod_cast hcard
    have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hM₀)
    linarith only [hmul, show (m : ℝ) * ((m : ℝ) * M₀) = (m : ℝ) ^ 2 * M₀ by ring]
  have htail : (m : ℝ) * |∑ j ∈ range T, (P (j + 1) - Q (j + 1))| ≤ 5 + (m : ℝ) ^ 2 * M₀ := by
    calc (m : ℝ) * |∑ j ∈ range T, (P (j + 1) - Q (j + 1))|
        ≤ (m : ℝ) * ∑ j ∈ range T, |P (j + 1) - Q (j + 1)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ j ∈ range T, (m : ℝ) * |P (j + 1) - Q (j + 1)| := mul_sum _ _ _
      _ ≤ ∑ j ∈ range T, ((j : ℝ) * |P (j + 1) - Q (j + 1)| +
            (if j ∈ range m then (m : ℝ) * M₀ else 0)) := sum_le_sum (fun j _ => point j)
      _ = (∑ j ∈ range T, (j : ℝ) * |P (j + 1) - Q (j + 1)|) +
            (∑ j ∈ range T, if j ∈ range m then (m : ℝ) * M₀ else 0) := sum_add_distrib
      _ ≤ 5 + (m : ℝ) ^ 2 * M₀ :=
          add_le_add (distance_bound hp hq hA hS hinit hsum1 hsum2) hfilt
  have hsplit : (∑ j ∈ range (T + 1), P j) - (∑ j ∈ range (T + 1), Q j) =
      (P 0 - Q 0) + ∑ j ∈ range T, (P (j + 1) - Q (j + 1)) := by
    rw [sum_range_succ' P T, sum_range_succ' Q T, sum_sub_distrib]
    ring
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have htot : (m : ℝ) * |(∑ j ∈ range (T + 1), P j) - (∑ j ∈ range (T + 1), Q j)| ≤
      5 + (m : ℝ) * ((m : ℝ) + 1) * M₀ := by
    rw [hsplit]
    have htri := abs_add_le (P 0 - Q 0) (∑ j ∈ range T, (P (j + 1) - Q (j + 1)))
    have hmul := mul_le_mul_of_nonneg_left htri hmr.le
    have h0 := mul_le_mul_of_nonneg_left (close 0) hmr.le
    linarith only [hmul, h0, htail]
  have hdiv : |(∑ j ∈ range (T + 1), P j) - (∑ j ∈ range (T + 1), Q j)| ≤
      (5 + (m : ℝ) * ((m : ℝ) + 1) * M₀) / (m : ℝ) :=
    (le_div_iff₀ hmr).mpr (by rw [mul_comm]; exact htot)
  calc |(∑ j ∈ range (T + 1), P j) - (∑ j ∈ range (T + 1), Q j)|
      ≤ (5 + (m : ℝ) * ((m : ℝ) + 1) * M₀) / (m : ℝ) := hdiv
    _ = 5 / (m : ℝ) + ((m : ℝ) + 1) * M₀ := by field_simp [hmr.ne']

end RayAnalysis

private lemma mass_nonneg (n N M i : ℕ) : 0 ≤ mass n N M i := by
  unfold mass
  positivity

private lemma upper_nonneg (n N M : ℕ) (t : ℝ) : 0 ≤ upper n N M t := by
  unfold upper
  exact sum_nonneg fun i _ => by split_ifs <;> [exact mass_nonneg n N M i; exact le_rfl]

private lemma lower_nonneg (n N M : ℕ) (t : ℝ) : 0 ≤ lower n N M t := by
  unfold lower
  exact sum_nonneg fun i _ => by split_ifs <;> [exact mass_nonneg n N M i; exact le_rfl]

private lemma total_mass {n N M : ℕ} (hn : n ≤ N) (hM : M ≤ N) :
    ∑ i ∈ range (n + 1), mass n N M i = 1 := by
  have h := Nat.add_choose_eq M (N - M) n
  rw [Nat.add_sub_of_le hM, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hpos : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn
  unfold mass
  rw [← sum_div, div_eq_iff hpos.ne', one_mul]
  exact_mod_cast h.symm

private lemma split_range_sum (f : ℕ → ℝ) {n a₀ b₀ : ℕ} (hrow : a₀ + b₀ = n) :
    ∑ i ∈ range (n + 1), f i =
      (∑ j ∈ range b₀, f (a₀ + 1 + j)) + ∑ j ∈ range (a₀ + 1), f (a₀ - j) := by
  rw [← hrow, show a₀ + b₀ + 1 = (a₀ + 1) + b₀ by omega, sum_range_add]
  have hleft : ∑ i ∈ range (a₀ + 1), f i = ∑ j ∈ range (a₀ + 1), f (a₀ - j) := by
    rw [← sum_range_reflect f (a₀ + 1)]
    rfl
  rw [hleft, add_comm]

private lemma varProxy_pos {n N M : ℕ} (hn : 0 < n) (hnN : n < N)
    (hM0 : 0 < M) (hMN : M < N) : 0 < varProxy n N M := by
  unfold varProxy
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hNn' : (0 : ℝ) < (N : ℝ) - n := by
    have : (n : ℝ) < N := by exact_mod_cast hnN
    linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hNM' : (0 : ℝ) < (N : ℝ) - M := by
    have : (M : ℝ) < N := by exact_mod_cast hMN
    linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast (hn.trans hnN)
  positivity

private lemma varProxy_scale (k n N M : ℕ) (hk : 0 < k) :
    varProxy (k * n) (k * N) (k * M) = (k : ℝ) * varProxy n N M := by
  unfold varProxy
  push_cast
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  by_cases hN : (N : ℝ) = 0
  · simp [hN]
  · field_simp [hk', hN]

private lemma init_diff_bound {a₀ b₀ c₀ d₀ M N : ℕ} {a b c d θ D : ℝ}
    (hcol : a₀ + c₀ = M) (hblk : d₀ + b₀ = N - M)
    (hb₀ : 0 < b₀) (hc₀ : 0 < c₀)
    (hN : 0 < (N : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hS : a + b + c + d = (N : ℝ)) (hbal : a * d = b * c)
    (hbc1 : 1 ≤ b + c) (had1 : 1 ≤ a + d)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha₀_eq : (a₀ : ℝ) = a - θ) (hb₀_eq : (b₀ : ℝ) = b + θ)
    (hc₀_eq : (c₀ : ℝ) = c + θ) (hd₀_eq : (d₀ : ℝ) = d - θ)
    (hD : 0 < D)
    (hPQ_sum : ray (a₀ + 1) (b₀ - 1) (c₀ - 1) (d₀ + 1) D 0 + ray b₀ a₀ d₀ c₀ D 0 ≤ 1) :
    a * d * |ray (a₀ + 1) (b₀ - 1) (c₀ - 1) (d₀ + 1) D 0 - ray b₀ a₀ d₀ c₀ D 0| ≤ (N : ℝ) := by
  let P0 := ray (a₀ + 1) (b₀ - 1) (c₀ - 1) (d₀ + 1) D 0
  let Q0 := ray b₀ a₀ d₀ c₀ D 0
  have hP0_nn : 0 ≤ P0 := by unfold P0 ray; positivity
  have hQ0_nn : 0 ≤ Q0 := by unfold Q0 ray; positivity
  have h₁ := Nat.choose_succ_right_eq M a₀
  have h₂ := Nat.choose_succ_right_eq (N - M) d₀
  rw [show M - a₀ = c₀ by omega] at h₁
  rw [show N - M - d₀ = b₀ by omega] at h₂
  have hsym_M := Nat.choose_symm (show a₀ ≤ M by omega)
  rw [show M - a₀ = c₀ by omega] at hsym_M
  have hsym_NM := Nat.choose_symm (show d₀ ≤ N - M by omega)
  rw [show N - M - d₀ = b₀ by omega] at hsym_NM
  have hPQ0 : ((a₀ : ℝ) + 1) * ((d₀ : ℝ) + 1) * P0 = (b₀ : ℝ) * (c₀ : ℝ) * Q0 := by
    have eq := congrArg (Nat.cast : ℕ → ℝ) (congrArg₂ (· * ·) h₁ h₂)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at eq
    unfold P0 Q0 ray
    rw [show (a₀ + 1) + (c₀ - 1) = M by omega, show (d₀ + 1) + (b₀ - 1) = N - M by omega,
      show b₀ + d₀ = N - M by omega, show c₀ + a₀ = M by omega]
    simp only [Nat.add_zero]
    rw [hsym_M, hsym_NM]
    simp only [← mul_div_assoc]
    congr 1
    linear_combination eq
  have hdiff_eq : a * d * (Q0 - P0) =
      ((a + d) * (1 - θ) + (1 - θ) ^ 2) * P0 - ((b + c) * θ + θ ^ 2) * Q0 := by
    rw [ha₀_eq, hb₀_eq, hc₀_eq, hd₀_eq] at hPQ0
    linear_combination -hPQ0 + Q0 * hbal
  have h1θ : 0 ≤ 1 - θ := by linarith only [hθ1]
  have hc1_lo : 0 ≤ (a + d) * (1 - θ) + (1 - θ) ^ 2 := by positivity
  have hc1_hi : (a + d) * (1 - θ) + (1 - θ) ^ 2 ≤ (N : ℝ) := by
    have h1 : (a + d) * (1 - θ) ≤ a + d := by nlinarith only [ha, hd, hθ0]
    have h2 : (1 - θ) ^ 2 ≤ 1 := by nlinarith only [hθ0, hθ1]
    linarith only [h1, h2, hS, hbc1]
  have hc2_lo : 0 ≤ (b + c) * θ + θ ^ 2 := by positivity
  have hc2_hi : (b + c) * θ + θ ^ 2 ≤ (N : ℝ) := by
    have h1 : (b + c) * θ ≤ b + c := by nlinarith only [hb, hc, hθ1]
    have h2 : θ ^ 2 ≤ 1 := by nlinarith only [hθ0, hθ1]
    linarith only [h1, h2, hS, had1]
  have h1 : a * d * (Q0 - P0) ≤ (N : ℝ) * P0 := by
    nlinarith only [hdiff_eq, hc1_hi, hc2_lo, hP0_nn, hQ0_nn]
  have h2 : -((N : ℝ) * Q0) ≤ a * d * (Q0 - P0) := by
    nlinarith only [hdiff_eq, hc1_lo, hc2_hi, hP0_nn, hQ0_nn]
  have h3 : (N : ℝ) * (P0 + Q0) ≤ (N : ℝ) := by nlinarith only [hN, hPQ_sum]
  have h4 : 0 ≤ (N : ℝ) * P0 := mul_nonneg hN.le hP0_nn
  have h5 : 0 ≤ (N : ℝ) * Q0 := mul_nonneg hN.le hQ0_nn
  change a * d * |P0 - Q0| ≤ (N : ℝ)
  rw [abs_sub_comm, ← abs_of_pos (mul_pos ha hd), ← abs_mul, abs_le]
  constructor <;> linarith only [h1, h2, h3, h4, h5]

private lemma upper_tail_gap {n N M a₀ b₀ : ℕ} {P : ℕ → ℝ} {t : ℝ}
    (hn : 0 < n) (hrow : a₀ + b₀ = n) (ht : 0 < t)
    (ha₀_le : (a₀ : ℝ) ≤ (n : ℝ) * M / N) (ha₀_lt : (n : ℝ) * M / N < (a₀ : ℝ) + 1)
    (hP_nn : ∀ j, 0 ≤ P j) (hP_le : ∀ j, P j ≤ P 0)
    (hP_mass : ∀ j, j < b₀ → mass n N M (a₀ + 1 + j) = P j)
    (hP_sum : ∑ j ∈ range (n + 1), P j = ∑ j ∈ range b₀, P j) :
    (∑ j ∈ range (n + 1), P j) - upper n N M t ≤ ((n : ℝ) * t + 1) * P 0 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  let K : ℕ := Nat.ceil ((n : ℝ) * t)
  have hK_lt : (K : ℝ) < (n : ℝ) * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK_ge : (n : ℝ) * t ≤ (K : ℝ) := Nat.le_ceil _
  have hup_split : upper n N M t = ∑ j ∈ range b₀,
      if ((a₀ : ℝ) + 1 + j) / n ≥ (M : ℝ) / N + t then P j else 0 := by
    unfold upper
    rw [split_range_sum _ hrow]
    have hleft_zero : (∑ j ∈ range (a₀ + 1),
        if ((a₀ - j : ℕ) : ℝ) / n ≥ (M : ℝ) / N + t then mass n N M (a₀ - j) else 0) = 0 := by
      refine sum_eq_zero fun j _ => if_neg (not_le.mpr ?_)
      rw [div_lt_iff₀ hnr]
      have hle : ((a₀ - j : ℕ) : ℝ) ≤ a₀ := by exact_mod_cast Nat.sub_le a₀ j
      have ha_eq : ((M : ℝ) / N + t) * n = (n : ℝ) * M / N + (n : ℝ) * t := by ring
      linarith only [hle, ha₀_le, ha_eq, mul_pos hnr ht]
    rw [hleft_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [hP_mass j (mem_range.mp hj)]
    push_cast
    rfl
  rw [hP_sum, hup_split, ← sum_sub_distrib]
  have hterm : ∀ j ∈ range b₀,
      P j - (if ((a₀ : ℝ) + 1 + j) / n ≥ (M : ℝ) / N + t then P j else 0) ≤
      if j ∈ range K then P 0 else 0 := by
    intro j _
    by_cases hcond : ((a₀ : ℝ) + 1 + j) / n ≥ (M : ℝ) / N + t
    · rw [if_pos hcond, sub_self]
      split_ifs <;> [exact hP_nn 0; exact le_rfl]
    · rw [if_neg hcond, sub_zero]
      have hlt := not_le.mp hcond
      rw [div_lt_iff₀ hnr] at hlt
      have ha_eq : ((M : ℝ) / N + t) * n = (n : ℝ) * M / N + (n : ℝ) * t := by ring
      have hj_lt : (j : ℝ) < (n : ℝ) * t := by linarith only [hlt, ha₀_lt, ha_eq]
      have hjK : j ∈ range K := by
        rw [mem_range]
        exact_mod_cast (lt_of_lt_of_le hj_lt hK_ge)
      rw [if_pos hjK]
      exact hP_le j
  calc ∑ j ∈ range b₀, (P j - if ((a₀ : ℝ) + 1 + j) / n ≥ (M : ℝ) / N + t then P j else 0)
      ≤ ∑ j ∈ range b₀, (if j ∈ range K then P 0 else 0) := sum_le_sum hterm
    _ ≤ (K : ℝ) * P 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hc : ((range b₀).filter (fun j => j ∈ range K)).card ≤ K := by
          calc ((range b₀).filter (fun j => j ∈ range K)).card
              ≤ (range K).card := card_le_card (fun j hj => (mem_filter.mp hj).2)
            _ = K := card_range K
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hP_nn 0)
    _ ≤ ((n : ℝ) * t + 1) * P 0 :=
        mul_le_mul_of_nonneg_right hK_lt.le (hP_nn 0)

private lemma lower_tail_gap {n N M a₀ b₀ : ℕ} {Q : ℕ → ℝ} {t : ℝ}
    (hn : 0 < n) (hrow : a₀ + b₀ = n) (ht : 0 < t)
    (ha₀_le : (a₀ : ℝ) ≤ (n : ℝ) * M / N) (ha₀_lt : (n : ℝ) * M / N < (a₀ : ℝ) + 1)
    (hQ_nn : ∀ j, 0 ≤ Q j) (hQ_le : ∀ j, Q j ≤ Q 0)
    (hQ_mass : ∀ j, j ≤ a₀ → mass n N M (a₀ - j) = Q j)
    (hQ_sum : ∑ j ∈ range (n + 1), Q j = ∑ j ∈ range (a₀ + 1), Q j) :
    (∑ j ∈ range (n + 1), Q j) - lower n N M t ≤ ((n : ℝ) * t + 1) * Q 0 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  let K : ℕ := Nat.ceil ((n : ℝ) * t)
  have hK_lt : (K : ℝ) < (n : ℝ) * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK_ge : (n : ℝ) * t ≤ (K : ℝ) := Nat.le_ceil _
  have hlo_split : lower n N M t = ∑ j ∈ range (a₀ + 1),
      if ((a₀ - j : ℕ) : ℝ) / n ≤ (M : ℝ) / N - t then Q j else 0 := by
    unfold lower
    rw [split_range_sum _ hrow]
    have hright_zero : (∑ j ∈ range b₀,
        if ((a₀ + 1 + j : ℕ) : ℝ) / n ≤ (M : ℝ) / N - t then mass n N M (a₀ + 1 + j) else 0) = 0 := by
      refine sum_eq_zero fun j _ => if_neg (not_le.mpr ?_)
      rw [lt_div_iff₀ hnr]
      have hge : (a₀ : ℝ) + 1 ≤ ((a₀ + 1 + j : ℕ) : ℝ) := by push_cast; linarith
      have ha_eq : ((M : ℝ) / N - t) * n = (n : ℝ) * M / N - (n : ℝ) * t := by ring
      linarith only [hge, ha₀_lt, ha_eq, mul_pos hnr ht]
    rw [hright_zero, zero_add]
    refine sum_congr rfl fun j hj => ?_
    rw [hQ_mass j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  rw [hQ_sum, hlo_split, ← sum_sub_distrib]
  have hterm : ∀ j ∈ range (a₀ + 1),
      Q j - (if ((a₀ - j : ℕ) : ℝ) / n ≤ (M : ℝ) / N - t then Q j else 0) ≤
      if j ∈ range K then Q 0 else 0 := by
    intro j hj
    by_cases hcond : ((a₀ - j : ℕ) : ℝ) / n ≤ (M : ℝ) / N - t
    · rw [if_pos hcond, sub_self]
      split_ifs <;> [exact hQ_nn 0; exact le_rfl]
    · rw [if_neg hcond, sub_zero]
      have hjm : j ≤ a₀ := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hgt := not_le.mp hcond
      rw [lt_div_iff₀ hnr, Nat.cast_sub hjm] at hgt
      have ha_eq : ((M : ℝ) / N - t) * n = (n : ℝ) * M / N - (n : ℝ) * t := by ring
      have hj_lt : (j : ℝ) < (n : ℝ) * t := by linarith only [hgt, ha₀_le, ha_eq]
      have hjK : j ∈ range K := by
        rw [mem_range]
        exact_mod_cast (lt_of_lt_of_le hj_lt hK_ge)
      rw [if_pos hjK]
      exact hQ_le j
  calc ∑ j ∈ range (a₀ + 1), (Q j - if ((a₀ - j : ℕ) : ℝ) / n ≤ (M : ℝ) / N - t then Q j else 0)
      ≤ ∑ j ∈ range (a₀ + 1), (if j ∈ range K then Q 0 else 0) := sum_le_sum hterm
    _ ≤ (K : ℝ) * Q 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hc : ((range (a₀ + 1)).filter (fun j => j ∈ range K)).card ≤ K := by
          calc ((range (a₀ + 1)).filter (fun j => j ∈ range K)).card
              ≤ (range K).card := card_le_card (fun j hj => (mem_filter.mp hj).2)
            _ = K := card_range K
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hQ_nn 0)
    _ ≤ ((n : ℝ) * t + 1) * Q 0 :=
        mul_le_mul_of_nonneg_right hK_lt.le (hQ_nn 0)

private lemma nondegenerate_bound {n N M : ℕ} (hn : 0 < n) (hnN : n < N)
    (hM0 : 0 < M) (hMN : M < N) {t : ℝ} (ht : 0 < t) :
    let v := varProxy n N M
    (1 / 2 : ℝ) - 18 / Real.sqrt (Real.sqrt v) - 10 * (n : ℝ) * t / Real.sqrt v ≤
      upper n N M t ∧
    (1 / 2 : ℝ) - 18 / Real.sqrt (Real.sqrt v) - 10 * (n : ℝ) * t / Real.sqrt v ≤
      lower n N M t := by
  intro v
  have hv : 0 < v := varProxy_pos hn hnN hM0 hMN
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hr : 0 < Real.sqrt (Real.sqrt v) := Real.sqrt_pos.mpr hsv
  by_cases hr2 : Real.sqrt (Real.sqrt v) < 2
  · have hbig : (9 : ℝ) < 18 / Real.sqrt (Real.sqrt v) := by
      rw [lt_div_iff₀ hr]
      linarith only [hr2]
    have hterm : 0 ≤ 10 * (n : ℝ) * t / Real.sqrt v := by positivity
    constructor
    · linarith only [hbig, hterm, upper_nonneg n N M t]
    · linarith only [hbig, hterm, lower_nonneg n N M t]
  · have hr2 : 2 ≤ Real.sqrt (Real.sqrt v) := not_lt.mp hr2
    have hN0 : 0 < N := hn.trans hnN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
    have hNnr : (0 : ℝ) < (N : ℝ) - n := by
      have : (n : ℝ) < N := by exact_mod_cast hnN
      linarith only [this]
    have hNMr : (0 : ℝ) < (N : ℝ) - M := by
      have : (M : ℝ) < N := by exact_mod_cast hMN
      linarith only [this]
    let a : ℝ := (n : ℝ) * M / N
    let b : ℝ := (n : ℝ) * ((N : ℝ) - M) / N
    let c : ℝ := ((N : ℝ) - n) * M / N
    let d : ℝ := ((N : ℝ) - n) * ((N : ℝ) - M) / N
    have ha_pos : 0 < a := by unfold a; positivity
    have hb_pos : 0 < b := by unfold b; positivity
    have hc_pos : 0 < c := by unfold c; positivity
    have hd_pos : 0 < d := by unfold d; positivity
    have hS_eq : a + b + c + d = (N : ℝ) := by
      unfold a b c d; field_simp [hNr.ne']; ring
    have hS_ge1 : (1 : ℝ) ≤ a + b + c + d := by
      rw [hS_eq]; exact_mod_cast (show 1 ≤ N by omega)
    have hbal : a * d = b * c := by
      unfold a b c d; field_simp [hNr.ne']
    have hAv : a * d = (N : ℝ) * v := by
      unfold a d v varProxy; field_simp [hNr.ne']
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM0
    have h1Nn : (1 : ℝ) ≤ (N : ℝ) - n := by
      have hsub : ((N - n : ℕ) : ℝ) = (N : ℝ) - n := Nat.cast_sub hnN.le
      have h1 : (1 : ℝ) ≤ ((N - n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - n by omega)
      linarith only [hsub, h1]
    have h1NM : (1 : ℝ) ≤ (N : ℝ) - M := by
      have hsub : ((N - M : ℕ) : ℝ) = (N : ℝ) - M := Nat.cast_sub hMN.le
      have h1 : (1 : ℝ) ≤ ((N - M : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - M by omega)
      linarith only [hsub, h1]
    have hbc_ge1 : (1 : ℝ) ≤ b + c := by
      unfold b c
      rw [← add_div, le_div_iff₀ hNr, one_mul]
      nlinarith only [h1n, h1Nn, h1M, h1NM]
    have had_ge1 : (1 : ℝ) ≤ a + d := by
      unfold a d
      rw [← add_div, le_div_iff₀ hNr, one_mul]
      nlinarith only [h1n, h1Nn, h1M, h1NM]
    let a₀ : ℕ := Nat.floor a
    have ha₀_le : (a₀ : ℝ) ≤ a := Nat.floor_le ha_pos.le
    have ha₀_lt : a < (a₀ : ℝ) + 1 := Nat.lt_floor_add_one a
    have ha_lt_n : a < (n : ℝ) := by
      unfold a
      rw [div_lt_iff₀ hNr]
      have : (M : ℝ) < N := by exact_mod_cast hMN
      nlinarith only [hnr, this]
    have ha_lt_M : a < (M : ℝ) := by
      unfold a
      rw [div_lt_iff₀ hNr]
      have : (n : ℝ) < N := by exact_mod_cast hnN
      nlinarith only [hMr, this]
    have ha₀_lt_n : a₀ < n := by exact_mod_cast (lt_of_le_of_lt ha₀_le ha_lt_n)
    have ha₀_lt_M : a₀ < M := by exact_mod_cast (lt_of_le_of_lt ha₀_le ha_lt_M)
    have hMn_le : M + n ≤ N + a₀ := by
      have hreal : (M : ℝ) + n < (N : ℝ) + a₀ + 1 := by
        have h1 : (N : ℝ) + a - (M : ℝ) - n = d := by
          unfold a d; field_simp [hNr.ne']; ring
        linarith only [h1, hd_pos, ha₀_lt]
      have hint : M + n < N + a₀ + 1 := by exact_mod_cast hreal
      omega
    let b₀ : ℕ := n - a₀
    let c₀ : ℕ := M - a₀
    let d₀ : ℕ := N + a₀ - M - n
    have hb₀_pos : 0 < b₀ := by omega
    have hc₀_pos : 0 < c₀ := by omega
    have hrow : a₀ + b₀ = n := by omega
    have hcol : a₀ + c₀ = M := by omega
    have hblk : d₀ + b₀ = N - M := by omega
    let θ : ℝ := a - (a₀ : ℝ)
    have hθ0 : 0 ≤ θ := by unfold θ; linarith only [ha₀_le]
    have hθ1 : θ ≤ 1 := by unfold θ; linarith only [ha₀_lt]
    let θ' : ℝ := 1 - θ
    have hθ'0 : 0 ≤ θ' := by unfold θ'; linarith only [hθ1]
    have hθ'1 : θ' ≤ 1 := by unfold θ'; linarith only [hθ0]
    have ha₀_eq : (a₀ : ℝ) = a - θ := by unfold θ; ring
    have hb₀_eq : (b₀ : ℝ) = b + θ := by
      have h1 : (a₀ : ℝ) + (b₀ : ℝ) = (n : ℝ) := by exact_mod_cast hrow
      have h2 : a + b = (n : ℝ) := by unfold a b; field_simp [hNr.ne']; ring
      linarith only [h1, h2, ha₀_eq]
    have hc₀_eq : (c₀ : ℝ) = c + θ := by
      have h1 : (a₀ : ℝ) + (c₀ : ℝ) = (M : ℝ) := by exact_mod_cast hcol
      have h2 : a + c = (M : ℝ) := by unfold a c; field_simp [hNr.ne']; ring
      linarith only [h1, h2, ha₀_eq]
    have hd₀_eq : (d₀ : ℝ) = d - θ := by
      have hsub : ((N - M : ℕ) : ℝ) = (N : ℝ) - M := Nat.cast_sub hMN.le
      have h1 : (d₀ : ℝ) + (b₀ : ℝ) = ((N - M : ℕ) : ℝ) := by exact_mod_cast hblk
      have h2 : d + b = (N : ℝ) - M := by unfold d b; field_simp [hNr.ne']; ring
      linarith only [hsub, h1, h2, hb₀_eq]
    let D : ℝ := ↑(N.choose n)
    have hD : 0 < D := by unfold D; exact_mod_cast Nat.choose_pos hnN.le
    let P := ray (a₀ + 1) (b₀ - 1) (c₀ - 1) (d₀ + 1) D
    let Q := ray b₀ a₀ d₀ c₀ D
    have hP_bounds : Bounds P (a * d) (N : ℝ) := by
      have hb := ray_bounds (a₀ + 1) (b₀ - 1) (c₀ - 1) (d₀ + 1) hD ha_pos hd_pos hS_ge1
        hθ'0 hθ'1 hbal
        (by push_cast; unfold θ'; linarith only [ha₀_eq])
        (by rw [Nat.cast_sub hb₀_pos]; push_cast; unfold θ'; linarith only [hb₀_eq])
        (by rw [Nat.cast_sub hc₀_pos]; push_cast; unfold θ'; linarith only [hc₀_eq])
        (by push_cast; unfold θ'; linarith only [hd₀_eq])
      rwa [hS_eq] at hb
    have hQ_bounds : Bounds Q (a * d) (N : ℝ) := by
      have hS2 : b + a + d + c = (N : ℝ) := by linarith only [hS_eq]
      have hb := ray_bounds b₀ a₀ d₀ c₀ hD hb_pos hc_pos (by linarith only [hS_ge1, hS_eq, hS2])
        hθ0 hθ1 hbal.symm hb₀_eq ha₀_eq hd₀_eq hc₀_eq
      rwa [← hbal, hS2] at hb
    have hP_mass : ∀ j, j < b₀ → mass n N M (a₀ + 1 + j) = P j := by
      intro j hj
      have h1 : (a₀ + 1) + (c₀ - 1) = M := by omega
      have h2 : (d₀ + 1) + (b₀ - 1) = N - M := by omega
      have hsym := Nat.choose_symm (show d₀ + 1 + j ≤ N - M by omega)
      rw [show N - M - (d₀ + 1 + j) = n - (a₀ + 1 + j) by omega] at hsym
      unfold mass P ray
      rw [h1, h2, hsym]
    have hQ_mass : ∀ j, j ≤ a₀ → mass n N M (a₀ - j) = Q j := by
      intro j hj
      have h1 : b₀ + d₀ = N - M := by omega
      have h2 : c₀ + a₀ = M := by omega
      have hsym := Nat.choose_symm (show c₀ + j ≤ M by omega)
      rw [show M - (c₀ + j) = a₀ - j by omega] at hsym
      unfold mass Q ray
      rw [h1, h2, hsym, show n - (a₀ - j) = b₀ + j by omega, mul_comm]
    have hP_zero : ∀ j, b₀ ≤ j → P j = 0 := by
      intro j hj
      unfold P ray
      simp [Nat.choose_eq_zero_of_lt (show (d₀ + 1) + (b₀ - 1) < (d₀ + 1) + j by omega)]
    have hQ_zero : ∀ j, a₀ + 1 ≤ j → Q j = 0 := by
      intro j hj
      unfold Q ray
      simp [Nat.choose_eq_zero_of_lt (show c₀ + a₀ < c₀ + j by omega)]
    have hP_sum_eq : ∀ K, b₀ ≤ K → ∑ j ∈ range K, P j = ∑ j ∈ range b₀, P j := by
      intro K hK
      symm
      apply sum_subset (range_mono hK)
      intro j _ hj
      exact hP_zero j (le_of_not_gt (mt mem_range.mpr hj))
    have hQ_sum_eq : ∀ K, a₀ + 1 ≤ K → ∑ j ∈ range K, Q j = ∑ j ∈ range (a₀ + 1), Q j := by
      intro K hK
      symm
      apply sum_subset (range_mono hK)
      intro j _ hj
      exact hQ_zero j (le_of_not_gt (mt mem_range.mpr hj))
    have htot_PQ : (∑ j ∈ range (n + 1), P j) + (∑ j ∈ range (n + 1), Q j) = 1 := by
      rw [hP_sum_eq (n + 1) (by omega), hQ_sum_eq (n + 1) (by omega)]
      have hm := total_mass hnN.le hMN.le
      rw [split_range_sum (mass n N M) hrow] at hm
      have hp_eq : ∑ j ∈ range b₀, P j = ∑ j ∈ range b₀, mass n N M (a₀ + 1 + j) :=
        sum_congr rfl fun j hj => (hP_mass j (mem_range.mp hj)).symm
      have hq_eq : ∑ j ∈ range (a₀ + 1), Q j = ∑ j ∈ range (a₀ + 1), mass n N M (a₀ - j) :=
        sum_congr rfl fun j hj => (hQ_mass j (Nat.lt_succ_iff.mp (mem_range.mp hj))).symm
      rw [hp_eq, hq_eq]
      exact hm
    have hP_le1 : ∀ K, ∑ j ∈ range K, P j ≤ 1 := by
      intro K
      have hsub : ∑ j ∈ range K, P j ≤ ∑ j ∈ range (max K (n + 1)), P j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
          (fun j _ _ => hP_bounds.nn j)
      rw [hP_sum_eq (max K (n + 1)) (by omega), ← hP_sum_eq (n + 1) (by omega)] at hsub
      have hQnn : 0 ≤ ∑ j ∈ range (n + 1), Q j := sum_nonneg fun j _ => hQ_bounds.nn j
      linarith only [hsub, htot_PQ, hQnn]
    have hQ_le1 : ∀ K, ∑ j ∈ range K, Q j ≤ 1 := by
      intro K
      have hsub : ∑ j ∈ range K, Q j ≤ ∑ j ∈ range (max K (n + 1)), Q j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
          (fun j _ _ => hQ_bounds.nn j)
      rw [hQ_sum_eq (max K (n + 1)) (by omega), ← hQ_sum_eq (n + 1) (by omega)] at hsub
      have hPnn : 0 ≤ ∑ j ∈ range (n + 1), P j := sum_nonneg fun j _ => hP_bounds.nn j
      linarith only [hsub, htot_PQ, hPnn]
    have hP0_bound : P 0 ≤ 10 / Real.sqrt v :=
      mode_bound hP_bounds (mul_pos ha_pos hd_pos) hNr hv hAv hP_le1
    have hQ0_bound : Q 0 ≤ 10 / Real.sqrt v :=
      mode_bound hQ_bounds (mul_pos ha_pos hd_pos) hNr hv hAv hQ_le1
    have hPQ_sum : P 0 + Q 0 ≤ 1 := by
      have hP0_le : P 0 ≤ ∑ j ∈ range (n + 1), P j :=
        single_le_sum (fun j _ => hP_bounds.nn j) (mem_range.mpr (by omega))
      have hQ0_le : Q 0 ≤ ∑ j ∈ range (n + 1), Q j :=
        single_le_sum (fun j _ => hQ_bounds.nn j) (mem_range.mpr (by omega))
      linarith only [hP0_le, hQ0_le, htot_PQ]
    have hinit : a * d * |P 0 - Q 0| ≤ (N : ℝ) :=
      init_diff_bound hcol hblk hb₀_pos hc₀_pos hNr ha_pos hb_pos hc_pos hd_pos
        hS_eq hbal hbc_ge1 had_ge1 hθ0 hθ1 ha₀_eq hb₀_eq hc₀_eq hd₀_eq hD hPQ_sum
    have hsum1 : ∑ j ∈ range n, (P j + Q j) ≤ 1 := by
      rw [sum_add_distrib]
      have h1 : ∑ j ∈ range n, P j ≤ ∑ j ∈ range (n + 1), P j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n)) (fun j _ _ => hP_bounds.nn j)
      have h2 : ∑ j ∈ range n, Q j ≤ ∑ j ∈ range (n + 1), Q j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n)) (fun j _ _ => hQ_bounds.nn j)
      linarith only [h1, h2, htot_PQ]
    have hsum2 : ∑ j ∈ range n, (P (j + 1) + Q (j + 1)) ≤ 1 := by
      rw [sum_add_distrib]
      have h1 : ∑ j ∈ range n, P (j + 1) ≤ ∑ j ∈ range (n + 1), P j := by
        rw [sum_range_succ' P n]
        linarith only [hP_bounds.nn 0]
      have h2 : ∑ j ∈ range n, Q (j + 1) ≤ ∑ j ∈ range (n + 1), Q j := by
        rw [sum_range_succ' Q n]
        linarith only [hQ_bounds.nn 0]
      linarith only [h1, h2, htot_PQ]
    let m : ℕ := Nat.ceil (Real.sqrt (Real.sqrt v))
    have hm_ge : Real.sqrt (Real.sqrt v) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_lt : (m : ℝ) < Real.sqrt (Real.sqrt v) + 1 := Nat.ceil_lt_add_one hr.le
    have hm_pos : 0 < m := by exact_mod_cast (lt_of_lt_of_le hr hm_ge)
    have hdiff := compare_sums hP_bounds hQ_bounds (mul_pos ha_pos hd_pos) hNr hinit hsum1 hsum2 hm_pos
    have hM0_le : max (P 0) (Q 0) ≤ 10 / Real.sqrt v := max_le hP0_bound hQ0_bound
    have hr_sq : (Real.sqrt (Real.sqrt v)) ^ 2 = Real.sqrt v := Real.sq_sqrt hsv.le
    have hdiff_25 : |(∑ j ∈ range (n + 1), P j) - (∑ j ∈ range (n + 1), Q j)| ≤
        25 / Real.sqrt (Real.sqrt v) := by
      have h1 : 5 / (m : ℝ) ≤ 5 / Real.sqrt (Real.sqrt v) :=
        div_le_div_of_nonneg_left (by norm_num) hr hm_ge
      have h2 : ((m : ℝ) + 1) * max (P 0) (Q 0) ≤ 20 / Real.sqrt (Real.sqrt v) := by
        have hm1 : (m : ℝ) + 1 ≤ 2 * Real.sqrt (Real.sqrt v) := by linarith only [hm_lt, hr2]
        calc ((m : ℝ) + 1) * max (P 0) (Q 0)
            ≤ (2 * Real.sqrt (Real.sqrt v)) * (10 / Real.sqrt v) :=
              mul_le_mul hm1 hM0_le (le_trans (hP_bounds.nn 0) (le_max_left _ _)) (by positivity)
          _ = 20 / Real.sqrt (Real.sqrt v) := by
              field_simp [hsv.ne', hr.ne']
              linear_combination 20 * hr_sq
      have h520 : 5 / Real.sqrt (Real.sqrt v) + 20 / Real.sqrt (Real.sqrt v) =
          25 / Real.sqrt (Real.sqrt v) := by ring
      linarith only [hdiff, h1, h2, h520]
    have h25_half : 2 * (25 / (2 * Real.sqrt (Real.sqrt v))) = 25 / Real.sqrt (Real.sqrt v) := by
      field_simp [hr.ne']
    have hRP_ge : (1 / 2 : ℝ) - 25 / (2 * Real.sqrt (Real.sqrt v)) ≤ ∑ j ∈ range (n + 1), P j := by
      have := (abs_le.mp hdiff_25).1
      linarith only [this, htot_PQ, h25_half]
    have hRQ_ge : (1 / 2 : ℝ) - 25 / (2 * Real.sqrt (Real.sqrt v)) ≤ ∑ j ∈ range (n + 1), Q j := by
      have := (abs_le.mp hdiff_25).2
      linarith only [this, htot_PQ, h25_half]
    have hinv_le : 10 / Real.sqrt v ≤ 5 / Real.sqrt (Real.sqrt v) := by
      rw [div_le_div_iff₀ hsv hr]
      nlinarith only [hr_sq, hr, hr2]
    have hup_gap := upper_tail_gap hn hrow ht ha₀_le ha₀_lt
      hP_bounds.nn (at_most_center hP_bounds (mul_pos ha_pos hd_pos) hNr)
      hP_mass (hP_sum_eq (n + 1) (by omega))
    have hlo_gap := lower_tail_gap hn hrow ht ha₀_le ha₀_lt
      hQ_bounds.nn (at_most_center hQ_bounds (mul_pos ha_pos hd_pos) hNr)
      hQ_mass (hQ_sum_eq (n + 1) (by omega))
    have hP_gap_v : ((n : ℝ) * t + 1) * P 0 ≤ 10 * (n : ℝ) * t / Real.sqrt v + 10 / Real.sqrt v := by
      calc ((n : ℝ) * t + 1) * P 0
          ≤ ((n : ℝ) * t + 1) * (10 / Real.sqrt v) :=
            mul_le_mul_of_nonneg_left hP0_bound (by positivity)
        _ = 10 * (n : ℝ) * t / Real.sqrt v + 10 / Real.sqrt v := by ring
    have hQ_gap_v : ((n : ℝ) * t + 1) * Q 0 ≤ 10 * (n : ℝ) * t / Real.sqrt v + 10 / Real.sqrt v := by
      calc ((n : ℝ) * t + 1) * Q 0
          ≤ ((n : ℝ) * t + 1) * (10 / Real.sqrt v) :=
            mul_le_mul_of_nonneg_left hQ0_bound (by positivity)
        _ = 10 * (n : ℝ) * t / Real.sqrt v + 10 / Real.sqrt v := by ring
    have h18 : 25 / (2 * Real.sqrt (Real.sqrt v)) + 5 / Real.sqrt (Real.sqrt v) ≤
        18 / Real.sqrt (Real.sqrt v) := by
      have : 25 / (2 * Real.sqrt (Real.sqrt v)) + 5 / Real.sqrt (Real.sqrt v) =
          (35 / 2) / Real.sqrt (Real.sqrt v) := by field_simp [hr.ne']; ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) hr.le
    constructor
    · linarith only [hRP_ge, hup_gap, hP_gap_v, hinv_le, h18]
    · linarith only [hRQ_ge, hlo_gap, hQ_gap_v, hinv_le, h18]

lemma tail_bounds (n N M : ℕ) (hn : 0 < n) (hnN : n ≤ N) (hM : M ≤ N)
    (t : ℝ) (ht : 0 < t) :
    lowerBound n N M t ≤ upper n N M t ∧ lowerBound n N M t ≤ lower n N M t := by
  unfold lowerBound
  dsimp only
  split_ifs with hv
  · exact ⟨upper_nonneg n N M t, lower_nonneg n N M t⟩
  · have hv : 0 < varProxy n N M := not_le.mp hv
    have hnN' : n < N := by
      rcases lt_or_eq_of_le hnN with h | rfl
      · exact h
      · exfalso; unfold varProxy at hv; simp at hv
    have hM0 : 0 < M := by
      rcases Nat.eq_zero_or_pos M with rfl | h
      · exfalso; unfold varProxy at hv; simp at hv
      · exact h
    have hMN : M < N := by
      rcases lt_or_eq_of_le hM with h | rfl
      · exact h
      · exfalso; unfold varProxy at hv; simp at hv
    obtain ⟨hu, hl⟩ := nondegenerate_bound hn hnN' hM0 hMN ht
    exact ⟨max_le (upper_nonneg n N M t) hu, max_le (lower_nonneg n N M t) hl⟩

lemma scaling_bound (n N M : ℕ) (hn : 0 < n) (hnN : n < N)
    (hM0 : 0 < M) (hMN : M < N) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ t : ℝ, 0 < t ∧
      (1 / 2 : ℝ) - ε < lowerBound (k * n) (k * N) (k * M) t := by
  have hv : 0 < varProxy n N M := varProxy_pos hn hnN hM0 hMN
  obtain ⟨k, hk_gt⟩ := exists_nat_gt ((36 / ε) ^ 4 / varProxy n N M)
  have hk_pos_r : (0 : ℝ) < k := lt_trans (by positivity) hk_gt
  have hk : 0 < k := by exact_mod_cast hk_pos_r
  have hvk : varProxy (k * n) (k * N) (k * M) = (k : ℝ) * varProxy n N M :=
    varProxy_scale k n N M hk
  have hvk_pos : 0 < varProxy (k * n) (k * N) (k * M) := by rw [hvk]; positivity
  have hsvk : 0 < Real.sqrt (varProxy (k * n) (k * N) (k * M)) := Real.sqrt_pos.mpr hvk_pos
  have hrk : 0 < Real.sqrt (Real.sqrt (varProxy (k * n) (k * N) (k * M))) :=
    Real.sqrt_pos.mpr hsvk
  have hkn_pos : (0 : ℝ) < ((k * n : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hk hn)
  let t : ℝ := ε * Real.sqrt (varProxy (k * n) (k * N) (k * M)) / (40 * ((k * n : ℕ) : ℝ))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨k, hk, t, ht, ?_⟩
  unfold lowerBound
  dsimp only
  rw [if_neg (not_le.mpr hvk_pos)]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  have h1 : 18 / Real.sqrt (Real.sqrt (varProxy (k * n) (k * N) (k * M))) < ε / 2 := by
    have hpow : (36 / ε) ^ 4 < varProxy (k * n) (k * N) (k * M) := by
      rw [hvk]
      exact (div_lt_iff₀ hv).mp hk_gt
    have hsq1 : (36 / ε) ^ 2 < Real.sqrt (varProxy (k * n) (k * N) (k * M)) := by
      have h36 : (0 : ℝ) ≤ (36 / ε) ^ 2 := by positivity
      rw [← Real.sqrt_sq h36]
      apply Real.sqrt_lt_sqrt (by positivity)
      linarith [show ((36 / ε) ^ 2) ^ 2 = (36 / ε) ^ 4 by ring]
    have hsq2 : 36 / ε < Real.sqrt (Real.sqrt (varProxy (k * n) (k * N) (k * M))) := by
      have h36 : (0 : ℝ) ≤ 36 / ε := by positivity
      rw [← Real.sqrt_sq h36]
      exact Real.sqrt_lt_sqrt (by positivity) hsq1
    rw [div_lt_iff₀ hrk]
    have := (div_lt_iff₀ hε).mp hsq2
    linarith
  have h2 : 10 * ((k * n : ℕ) : ℝ) * t / Real.sqrt (varProxy (k * n) (k * N) (k * M)) = ε / 4 := by
    unfold t
    field_simp [hsvk.ne', hkn_pos.ne']
    ring
  linarith

end OMA.P_mo_199108_c3

theorem OMA.solution : type_of% @OMA.S_mo_199108_c3.main :=
  ⟨OMA.P_mo_199108_c3.tail_bounds, OMA.P_mo_199108_c3.scaling_bound⟩
