import OMAStatements.S_oeis_a308823_c3

/-!
Proof for OEIS A308823 (oeis-a308823-c3).

Using the partition definitions IsPart5, parts5, smallest, and a from oeis-a308823-c2, we prove:
1. The generating function identity in PowerSeries ℤ via the part-difference bijection
   (d5, d4, d3, d2) <-> (x, y, z, w, v) with x = d5 + 1, y - x = d4, z - y = d3, w - z = d2,
   which identifies a(n) with the coefficient of x^n in
   x^5 / ((1 - x) * (1 - x^2) * (1 - x^3) * (1 - x^4) * (1 - x^5)^2).
2. The linear recurrence for n > 19 by extracting the n-th coefficient of the generating function
   identity.
3. The quadruple sum formula via a direct bijection between parts5 n and the 4-fold interval sum.
-/

namespace OMA.P_oeis_a308823_c3

open Finset PowerSeries OMA.S_oeis_a308823_c3

/-- Cumulative sum along a stride `k`, corresponding to multiplication by `(1 - X ^ k)⁻¹`. -/
def step (k : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n / k + 1), f (n - k * j)

lemma step_lt (k : ℕ) (f : ℕ → ℤ) {n : ℕ} (hn : n < k) : step k f n = f n := by
  unfold step
  rw [Nat.div_eq_of_lt hn]
  simp

lemma step_add (k : ℕ) (hk : 0 < k) (f : ℕ → ℤ) (m : ℕ) :
    step k f (m + k) = step k f m + f (m + k) := by
  unfold step
  rw [Nat.add_div_right m hk, Finset.sum_range_succ']
  simp only [Nat.mul_zero, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : m + k - k * (j + 1) = m - k * j := by
    rw [Nat.mul_succ, Nat.add_sub_add_right]
  rw [hsub]

lemma step_ge (k : ℕ) (hk : 0 < k) (f : ℕ → ℤ) {n : ℕ} (hn : k ≤ n) :
    step k f n - step k f (n - k) = f n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, step_add k hk f m]
  ring

lemma step_mul (k : ℕ) (hk : 0 < k) (f : ℕ → ℤ) :
    (1 - (X : PowerSeries ℤ) ^ k) * PowerSeries.mk (step k f) = PowerSeries.mk f := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk]
  split_ifs with h
  · exact step_ge k hk f h
  · rw [sub_zero]
    exact step_lt k f (Nat.lt_of_not_ge h)

def f0 (n : ℕ) : ℤ := if n = 0 then 1 else 0
def f1 : ℕ → ℤ := step 1 f0
def f2 : ℕ → ℤ := step 2 f1
def f3 : ℕ → ℤ := step 3 f2
def f4 : ℕ → ℤ := step 4 f3
def f5 : ℕ → ℤ := step 5 f4
def f6 : ℕ → ℤ := step 5 f5

lemma mk_f0 : PowerSeries.mk f0 = (1 : PowerSeries ℤ) := by
  ext n
  simp [f0, PowerSeries.coeff_one]

lemma f1_eq (n : ℕ) : f1 n = 1 := by
  unfold f1 step f0
  rw [Nat.div_one]
  have h : ∑ j ∈ Finset.range (n + 1), (if n - 1 * j = 0 then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.range (n + 1), (if j = n then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hiff : n - j = 0 ↔ j = n := by omega
    simp [hiff]
  rw [h, Finset.sum_ite_eq']
  simp

lemma mul_f6 :
    PowerSeries.mk f6 *
      ((1 - (X : PowerSeries ℤ)) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5) ^ 2) = 1 := by
  have h1 : (1 - (X : PowerSeries ℤ)) * PowerSeries.mk f1 = 1 := by
    simpa [f1, mk_f0, pow_one] using step_mul 1 (by omega) f0
  have h2 : (1 - (X : PowerSeries ℤ) ^ 2) * PowerSeries.mk f2 = PowerSeries.mk f1 :=
    step_mul 2 (by omega) f1
  have h3 : (1 - (X : PowerSeries ℤ) ^ 3) * PowerSeries.mk f3 = PowerSeries.mk f2 :=
    step_mul 3 (by omega) f2
  have h4 : (1 - (X : PowerSeries ℤ) ^ 4) * PowerSeries.mk f4 = PowerSeries.mk f3 :=
    step_mul 4 (by omega) f3
  have h5 : (1 - (X : PowerSeries ℤ) ^ 5) * PowerSeries.mk f5 = PowerSeries.mk f4 :=
    step_mul 5 (by omega) f4
  have h6 : (1 - (X : PowerSeries ℤ) ^ 5) * PowerSeries.mk f6 = PowerSeries.mk f5 :=
    step_mul 5 (by omega) f5
  calc PowerSeries.mk f6 *
          ((1 - (X : PowerSeries ℤ)) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5) ^ 2)
      = (1 - X) * ((1 - X ^ 2) * ((1 - X ^ 3) * ((1 - X ^ 4) *
          ((1 - X ^ 5) * ((1 - X ^ 5) * PowerSeries.mk f6))))) := by ring
    _ = 1 := by rw [h6, h5, h4, h3, h2, h1]

lemma f6_eq (m : ℕ) :
    f6 m = ∑ d5 ∈ Finset.range (m / 5 + 1), ((d5 : ℤ) + 1) * f4 (m - 5 * d5) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 5
    · have h5 : f5 m = f4 m := step_lt 5 f4 hm
      have h6 : f6 m = f5 m := step_lt 5 f5 hm
      rw [h6, h5, Nat.div_eq_of_lt hm]
      simp
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ m by omega)
      have h6 : f6 (r + 5) = f6 r + f5 (r + 5) := step_add 5 (by omega) f5 r
      have h5 : f5 (r + 5) = f5 r + f4 (r + 5) := step_add 5 (by omega) f4 r
      rw [h6, h5, ih r (by omega)]
      rw [Nat.add_div_right r (by omega : 0 < 5)]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, one_mul, Nat.mul_zero, Nat.sub_zero]
      have hsum :
          ∑ d5 ∈ Finset.range (r / 5 + 1), (((d5 + 1 : ℕ) : ℤ) + 1) * f4 (r + 5 - 5 * (d5 + 1)) =
            (∑ d5 ∈ Finset.range (r / 5 + 1), ((d5 : ℤ) + 1) * f4 (r - 5 * d5)) + f5 r := by
        unfold f5 step
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d5 _ => ?_
        have hsub : r + 5 - 5 * (d5 + 1) = r - 5 * d5 := by omega
        rw [hsub]
        push_cast
        ring
      rw [hsum]
      ring

/-- The finite set of part-difference tuples `(d5, d4, d3, d2)` for `m = n - 5`. -/
def diffFinset (m : ℕ) : Finset ((_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ) :=
  (Finset.range (m / 5 + 1)).sigma fun d5 =>
    (Finset.range ((m - 5 * d5) / 4 + 1)).sigma fun d4 =>
      (Finset.range ((m - 5 * d5 - 4 * d4) / 3 + 1)).sigma fun d3 =>
        Finset.range ((m - 5 * d5 - 4 * d4 - 3 * d3) / 2 + 1)

lemma f6_eq_sum_diffFinset (m : ℕ) :
    f6 m = ∑ q ∈ diffFinset m, ((q.1 : ℤ) + 1) := by
  rw [f6_eq]
  unfold diffFinset
  simp only [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun d5 _ => ?_
  unfold f4 step
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d4 _ => ?_
  unfold f3 step
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d3 _ => ?_
  unfold f2 step
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d2 _ => ?_
  rw [f1_eq, mul_one]

lemma mem_parts5 {n x y z w v : ℕ} :
    (x, y, z, w, v) ∈ parts5 n ↔
      1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ w ∧ w ≤ v ∧ x + y + z + w + v = n := by
  simp only [parts5, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, IsPart5]
  constructor
  · intro h; exact h.2
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h1, h2, h3, h4, h5, h6⟩

lemma a_eq_zero_of_lt {n : ℕ} (hn : n < 5) : a n = 0 := by
  unfold a parts5
  have hempty : (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ
      Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (IsPart5 n) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, y, z, w, v⟩ _
    unfold IsPart5
    omega
  rw [hempty, Finset.sum_empty]

lemma a_add_five_eq_f6 (m : ℕ) : (a (m + 5) : ℤ) = f6 m := by
  rw [f6_eq_sum_diffFinset]
  unfold a
  rw [Nat.cast_sum]
  symm
  refine Finset.sum_bij
    (fun q _ =>
      let d5 := q.1
      let d4 := q.2.1
      let d3 := q.2.2.1
      let d2 := q.2.2.2
      (d5 + 1, d5 + d4 + 1, d5 + d4 + d3 + 1, d5 + d4 + d3 + d2 + 1,
        (m - 5 * d5 - 4 * d4 - 3 * d3 - 2 * d2) + d5 + d4 + d3 + d2 + 1))
    ?_ ?_ ?_ ?_
  · rintro ⟨d5, d4, d3, d2⟩ hq
    simp only [diffFinset, Finset.mem_sigma, Finset.mem_range] at hq
    rcases hq with ⟨h5, h4, h3, h2⟩
    dsimp only
    rw [mem_parts5]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨d5, d4, d3, d2⟩ _ ⟨d5', d4', d3', d2'⟩ _ heq
    dsimp only at heq
    simp only [Prod.mk.injEq] at heq
    have hd5 : d5 = d5' := by omega
    have hd4 : d4 = d4' := by omega
    have hd3 : d3 = d3' := by omega
    have hd2 : d2 = d2' := by omega
    subst hd5; subst hd4; subst hd3; subst hd2; rfl
  · rintro ⟨x, y, z, w, v⟩ ht
    rw [mem_parts5] at ht
    rcases ht with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨x - 1, y - x, z - y, w - z⟩, ?_, ?_⟩
    · simp only [diffFinset, Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · dsimp only
      simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨d5, d4, d3, d2⟩ _
    simp only [smallest]
    push_cast
    ring

lemma mk_a_eq : PowerSeries.mk (fun n => (a n : ℤ)) = (X : PowerSeries ℤ) ^ 5 * PowerSeries.mk f6 := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel]
    exact a_add_five_eq_f6 m
  · rw [a_eq_zero_of_lt (by omega)]
    rfl

lemma gf_identity :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - (X : PowerSeries ℤ)) ^ 6 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) *
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ^ 2) = X ^ 5 := by
  have hden :
      ((1 - (X : PowerSeries ℤ)) ^ 6 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) *
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ^ 2) =
      (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5) ^ 2 := by
    ring
  rw [hden, mk_a_eq, mul_assoc, mul_f6, mul_one]

lemma recurrence (n : ℕ) (hn : 19 < n) :
    (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 6) - 2 * a (n - 7) + a (n - 8) + a (n - 9)
      + 2 * a (n - 10) + a (n - 11) + a (n - 12) - 2 * a (n - 13) - 2 * a (n - 14) + a (n - 18)
      + a (n - 19) - a (n - 20) := by
  set A : PowerSeries ℤ := PowerSeries.mk (fun k => (a k : ℤ))
  have hexp :
      A * ((1 - (X : PowerSeries ℤ)) ^ 6 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) *
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ^ 2) =
      A - A * X ^ 1 - A * X ^ 2 + A * X ^ 6 + A * X ^ 6 + A * X ^ 7 + A * X ^ 7
        - A * X ^ 8 - A * X ^ 9 - A * X ^ 10 - A * X ^ 10 - A * X ^ 11 - A * X ^ 12
        + A * X ^ 13 + A * X ^ 13 + A * X ^ 14 + A * X ^ 14 - A * X ^ 18 - A * X ^ 19
        + A * X ^ 20 := by
    ring
  have hcoeff := congr_arg (PowerSeries.coeff n) (hexp.symm.trans gf_identity)
  simp only [map_add, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow] at hcoeff
  have hA : ∀ k, PowerSeries.coeff k A = (a k : ℤ) := fun k => PowerSeries.coeff_mk k _
  simp only [hA, if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
    if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega),
    if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega),
    if_pos (show 10 ≤ n by omega), if_pos (show 11 ≤ n by omega),
    if_pos (show 12 ≤ n by omega), if_pos (show 13 ≤ n by omega),
    if_pos (show 14 ≤ n by omega), if_pos (show 18 ≤ n by omega),
    if_pos (show 19 ≤ n by omega), if_pos (show 20 ≤ n by omega),
    if_neg (show n ≠ 5 by omega)] at hcoeff
  linarith

/-- The finite set indexing the 4-fold sum in the quadruple sum formula. -/
def quadFinset (n : ℕ) : Finset ((_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ) :=
  (Finset.Icc 1 (n / 5)).sigma fun l =>
    (Finset.Icc l ((n - l) / 4)).sigma fun k =>
      (Finset.Icc k ((n - k - l) / 3)).sigma fun j =>
        Finset.Icc j ((n - j - k - l) / 2)

lemma quadsum_eq (n : ℕ) :
    a n = ∑ l ∈ Finset.Icc 1 (n / 5), ∑ k ∈ Finset.Icc l ((n - l) / 4),
      ∑ j ∈ Finset.Icc k ((n - k - l) / 3), ∑ _ ∈ Finset.Icc j ((n - j - k - l) / 2), l := by
  have hsigma :
      ∑ q ∈ quadFinset n, q.1 =
        ∑ l ∈ Finset.Icc 1 (n / 5), ∑ k ∈ Finset.Icc l ((n - l) / 4),
          ∑ j ∈ Finset.Icc k ((n - k - l) / 3), ∑ _ ∈ Finset.Icc j ((n - j - k - l) / 2), l := by
    unfold quadFinset
    simp only [Finset.sum_sigma]
  rw [← hsigma]
  unfold a
  symm
  refine Finset.sum_bij
    (fun q _ => (q.1, q.2.1, q.2.2.1, q.2.2.2, n - q.2.2.2 - q.2.2.1 - q.2.1 - q.1))
    ?_ ?_ ?_ ?_
  · rintro ⟨l, k, j, i⟩ hq
    simp only [quadFinset, Finset.mem_sigma, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hl1, hl2⟩, ⟨hk1, hk2⟩, ⟨hj1, hj2⟩, ⟨hi1, hi2⟩⟩
    dsimp only
    rw [mem_parts5]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨l, k, j, i⟩ _ ⟨l', k', j', i'⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, _⟩
    rfl
  · rintro ⟨x, y, z, w, v⟩ ht
    rw [mem_parts5] at ht
    rcases ht with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨x, y, z, w⟩, ?_, ?_⟩
    · simp only [quadFinset, Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · simp only [Prod.mk.injEq, true_and]
      omega
  · rintro ⟨l, k, j, i⟩ _
    rfl

end OMA.P_oeis_a308823_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a308823_c3.main :=
  ⟨OMA.P_oeis_a308823_c3.gf_identity, OMA.P_oeis_a308823_c3.recurrence,
    OMA.P_oeis_a308823_c3.quadsum_eq⟩
