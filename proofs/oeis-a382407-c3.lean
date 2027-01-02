import OMAStatements.S_oeis_a382407_c3
import Mathlib

/-!
Complete proof of the corrected zero-set characterization for OEIS A382407
(https://oeis.org/A382407).

Reuses the 3-adic descent argument from oeis-a382407-c2 for the 9-divisibility step
(showing that 9 | n forces 3 | x, y, z, r).

Structure of the proof:
1. Forward direction (k in S implies a(k) = 0):
   Finite verification for k in {1, 2, 3, 4, 5, 8, 10, 13, 15}, plus induction via the
   3-adic descent lemma from oeis-a382407-c2 for k = 3^j and k = 5 * 3^j.
2. Backward direction (k not in S implies a(k) > 0):
   - Scaling reduces to k = 6, k = 39, and k with 3 not dividing k and k not in {1,2,4,5,8,10,13}.
   - Small cases k <= 405 are certified by an explicit witness table.
   - For k >= 406 with 3 not dividing k:
     a. Pick k0 >= 1 with 5 * k0^2 < k and 4 * k < 25 * k0^2. Then M = k - 3 * k0^2 > 0
        and 3 does not divide M.
     b. Prove that every positive integer M not divisible by 3 is represented by the ternary
        quadratic form x^2 + y^2 + y*z + z^2 (via Dirichlet prime selection, quadratic
        reciprocity, Minkowski's convex body theorem for a positive definite even ternary form
        of determinant 6, and Gauss binary reduction showing class number 1).
     c. Convert M = x^2 + y^2 + y*z + z^2 by parity into M = a^2 + c^2 + 3 * b^2, giving
        k = a^2 + c^2 + 3 * b^2 + 3 * k0^2.
     d. Use hexagonal parametrization of a^2 + 3*k0^2 and c^2 + 3*b^2 to produce positive
        integers x, y, z with x + y + z = k and x*y + y*z + x*z = r^2.
-/

namespace OMA.P_oeis_a382407_c3

open Matrix MeasureTheory
open scoped NumberTheorySymbols

/-! Section 1: Triple predicate, equivalence with a(n), and 3-adic descent -/

private def triple (n x y z r : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ x * y + y * z + x * z = r * r

private lemma triple_perm_sort {n x y z r : ℕ} (h : triple n x y z r) :
    ∃ x' y' z' : ℕ, x' ≤ y' ∧ y' ≤ z' ∧ triple n x' y' z' r := by
  obtain ⟨hx, hy, hz, hs, hq⟩ := h
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · exact ⟨x, y, z, hxy, hyz, hx, hy, hz, hs, hq⟩
    · by_cases hxz : x ≤ z
      · exact ⟨x, z, y, hxz, by omega, hx, hz, hy, by omega, by nlinarith⟩
      · exact ⟨z, x, y, by omega, hxy, hz, hx, hy, by omega, by nlinarith⟩
  · by_cases hxz : x ≤ z
    · exact ⟨y, x, z, by omega, hxz, hy, hx, hz, by omega, by nlinarith⟩
    · by_cases hyz : y ≤ z
      · exact ⟨y, z, x, hyz, by omega, hy, hz, hx, by omega, by nlinarith⟩
      · exact ⟨z, y, x, by omega, by omega, hz, hy, hx, by omega, by nlinarith⟩

private lemma a_eq_zero_iff_no_triple (n : ℕ) :
    OMA.S_oeis_a382407_c3.a n = 0 ↔ ∀ x y z r : ℕ, ¬ triple n x y z r := by
  unfold OMA.S_oeis_a382407_c3.a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h x y z r ht
    obtain ⟨x', y', z', hxy, hyz, hx', hy', hz', hs, hq⟩ := triple_perm_sort ht
    have hmem : (x', y', z') ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n := by
      simp only [Finset.mem_product, Finset.mem_Icc]
      omega
    exact h hmem ⟨hxy, hyz, hs, ⟨r, hq⟩⟩
  · intro h t ht hpred
    rcases t with ⟨x, y, z⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at ht
    obtain ⟨hxy, hyz, hs, ⟨r, hq⟩⟩ := hpred
    exact h x y z r ⟨by omega, by omega, by omega, hs, hq⟩

private lemma a_ne_zero_of_triple {n x y z r : ℕ} (h : triple n x y z r) :
    OMA.S_oeis_a382407_c3.a n ≠ 0 := by
  intro h0
  exact (a_eq_zero_iff_no_triple n).mp h0 x y z r h

private lemma triple_mul {k n x y z r : ℕ} (hk : 0 < k) (h : triple n x y z r) :
    triple (k * n) (k * x) (k * y) (k * z) (k * r) := by
  obtain ⟨hx, hy, hz, hs, hq⟩ := h
  refine ⟨Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ?_, ?_⟩
  · rw [← hs]; ring
  · calc k * x * (k * y) + k * y * (k * z) + k * x * (k * z)
        = k * k * (x * y + y * z + x * z) := by ring
      _ = k * k * (r * r) := by rw [hq]
      _ = (k * r) * (k * r) := by ring

-- 3-adic descent from oeis-a382407-c2
private def qMod9 (x y r : ℕ) : ℕ :=
  (((x * x % 9 + x * y % 9) % 9 + y * y % 9) % 9 + r * r % 9) % 9

private theorem residues_mod9 : ∀ a b c : Fin 9, qMod9 a.val b.val c.val = 0 →
    a.val % 3 = 0 ∧ b.val % 3 = 0 ∧ c.val % 3 = 0 := by
  decide

private theorem descend_nine (n x y z r : ℕ) (h : triple (9 * n) x y z r) :
    3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z ∧ 3 ∣ r := by
  obtain ⟨_, _, _, hs, hq⟩ := h
  have he : x * x + x * y + y * y + r * r = 9 * ((x + y) * n) := by
    nlinarith [hs, hq]
  have hc : qMod9 (x % 9) (y % 9) (r % 9) = 0 := by
    simp only [qMod9, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
    rw [he, Nat.mul_mod_right]
  have hv := residues_mod9 ⟨x % 9, Nat.mod_lt _ (by decide)⟩
    ⟨y % 9, Nat.mod_lt _ (by decide)⟩ ⟨r % 9, Nat.mod_lt _ (by decide)⟩ hc
  dsimp only at hv
  omega

private theorem descend_step {m : ℕ} (hno : ∀ x y z r, ¬ triple (3 * m) x y z r) :
    ∀ x y z r, ¬ triple (9 * m) x y z r := by
  intro x y z r ht
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := descend_nine m x y z r ht
  obtain ⟨hx, hy, hz, hs, hq⟩ := ht
  apply hno a b c d
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have h9 : 9 * (a * b + b * c + a * c) = 9 * (d * d) := by linarith [hq]
  omega

private def hasSmallTriple (n : ℕ) : Bool :=
  (List.range n).any fun x =>
    (List.range n).any fun y =>
      0 < x && 0 < y && x + y < n &&
        (List.range (n + 1)).any fun r =>
          x * y + y * (n - x - y) + x * (n - x - y) == r * r

private lemma no_triple_of_hasSmallTriple_false {n : ℕ} (h : hasSmallTriple n = false) :
    ∀ x y z r : ℕ, ¬ triple n x y z r := by
  intro x y z r ⟨hx, hy, hz, hs, hq⟩
  have hxlt : x ∈ List.range n := List.mem_range.mpr (by omega)
  have hylt : y ∈ List.range n := List.mem_range.mpr (by omega)
  have hrle : r ≤ n := by nlinarith
  have hrlt : r ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
  have htrue : hasSmallTriple n = true := by
    unfold hasSmallTriple
    rw [List.any_eq_true]
    refine ⟨x, hxlt, ?_⟩
    rw [List.any_eq_true]
    refine ⟨y, hylt, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
    refine ⟨⟨⟨hx, hy⟩, by omega⟩, r, hrlt, ?_⟩
    have hz_eq : n - x - y = z := by omega
    rw [hz_eq, hq]
  rw [h] at htrue
  exact Bool.false_ne_true htrue

private lemma no_triple_small_zeros :
    ∀ n ∈ ([1, 2, 3, 4, 5, 8, 10, 13, 15] : List ℕ), ∀ x y z r, ¬ triple n x y z r := by
  have hchk : ([1, 2, 3, 4, 5, 8, 10, 13, 15] : List ℕ).all (fun n => !hasSmallTriple n) = true := by
    decide
  intro n hn
  have h1 := List.all_eq_true.mp hchk n hn
  have h2 : hasSmallTriple n = false := by
    cases hb : hasSmallTriple n <;> simp_all
  exact no_triple_of_hasSmallTriple_false h2

private lemma no_triple_pow_three : ∀ j x y z r : ℕ, ¬ triple (3 ^ j) x y z r := by
  intro j
  induction j with
  | zero => exact no_triple_small_zeros 1 (by decide)
  | succ j ih =>
    cases j with
    | zero => exact no_triple_small_zeros 3 (by decide)
    | succ m =>
      have h1 : 3 ^ (m + 2) = 9 * 3 ^ m := by ring
      have h2 : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      rw [h1]
      exact descend_step (by rw [← h2]; exact ih)

private lemma no_triple_five_mul_pow_three : ∀ j x y z r : ℕ, ¬ triple (5 * 3 ^ j) x y z r := by
  intro j
  induction j with
  | zero => exact no_triple_small_zeros 5 (by decide)
  | succ j ih =>
    cases j with
    | zero => exact no_triple_small_zeros 15 (by decide)
    | succ m =>
      have h1 : 5 * 3 ^ (m + 2) = 9 * (5 * 3 ^ m) := by ring
      have h2 : 5 * 3 ^ (m + 1) = 3 * (5 * 3 ^ m) := by ring
      rw [h1]
      exact descend_step (by rw [← h2]; exact ih)

private theorem forward_zero (k : ℕ)
    (hk : k ∈ ({2, 4, 8, 10, 13} : Set ℕ) ∨ (∃ j : ℕ, k = 3 ^ j) ∨ (∃ j : ℕ, k = 5 * 3 ^ j)) :
    OMA.S_oeis_a382407_c3.a k = 0 := by
  rw [a_eq_zero_iff_no_triple]
  rcases hk with hfin | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfin
    rcases hfin with rfl | rfl | rfl | rfl | rfl
    · exact no_triple_small_zeros 2 (by decide)
    · exact no_triple_small_zeros 4 (by decide)
    · exact no_triple_small_zeros 8 (by decide)
    · exact no_triple_small_zeros 10 (by decide)
    · exact no_triple_small_zeros 13 (by decide)
  · exact no_triple_pow_three j
  · exact no_triple_five_mul_pow_three j

/-! Section 2: Algebraic bridge from n = a^2 + c^2 + 3*b^2 + 3*k^2 -/

private lemma triple_of_hex_pair {p1 q1 p2 q2 : ℕ}
    (hx : 0 < p1 * q1 + q1 ^ 2 + p2 * q2 + q2 ^ 2)
    (hy : p2 * q2 < p1 ^ 2 + p1 * q1)
    (hz : p1 * q1 < p2 ^ 2 + p2 * q2) :
    ∃ x y z r : ℕ,
      triple ((p1 ^ 2 + p1 * q1 + q1 ^ 2) + (p2 ^ 2 + p2 * q2 + q2 ^ 2)) x y z r := by
  refine ⟨p1 * q1 + q1 ^ 2 + p2 * q2 + q2 ^ 2,
          p1 ^ 2 + p1 * q1 - p2 * q2,
          p2 ^ 2 + p2 * q2 - p1 * q1,
          p1 * p2 + p1 * q2 + q1 * p2,
          hx, by omega, by omega, ?_, ?_⟩
  · omega
  · zify [hy.le, hz.le]
    ring

private lemma hex_rep_of_sq_add_three_sq (u v : ℕ) :
    ∃ p q : ℕ,
      q ≤ p ∧
      p ^ 2 + p * q + q ^ 2 = u ^ 2 + 3 * v ^ 2 ∧
      (v = 0 ∨ u = v ∨ 0 < q) ∧
      (u ≤ v → p * q = v ^ 2 - u ^ 2) ∧
      (v < u → p * q = 2 * v * (u - v)) := by
  by_cases huv : u ≤ v
  · refine ⟨v + u, v - u, by omega, ?_, ?_, ?_, by omega⟩
    · zify [huv]; ring
    · right
      by_cases heq : u = v
      · exact Or.inl heq
      · exact Or.inr (by omega)
    · intro _
      zify [huv, Nat.pow_le_pow_left huv 2]
      ring
  · have huv' : v < u := by omega
    by_cases h2 : 2 * v ≤ u - v
    · refine ⟨u - v, 2 * v, h2, ?_, ?_, by omega, ?_⟩
      · zify [huv'.le]; ring
      · by_cases hv0 : v = 0
        · exact Or.inl hv0
        · exact Or.inr (Or.inr (by omega))
      · intro _; ring
    · refine ⟨2 * v, u - v, by omega, ?_, ?_, by omega, ?_⟩
      · zify [huv'.le]; ring
      · exact Or.inr (Or.inr (by omega))
      · intro _; ring

private lemma hex_upper_prod {p q : ℕ} :
    3 * (p * q) ≤ p ^ 2 + p * q + q ^ 2 := by
  nlinarith [sq_nonneg ((p : ℤ) - (q : ℤ))]

private lemma hex_lower_head {p q : ℕ} (hqp : q ≤ p) :
    2 * (p ^ 2 + p * q + q ^ 2) ≤ 3 * (p ^ 2 + p * q) := by
  nlinarith

private lemma triple_of_four_form {n a b c k : ℕ}
    (hk : 0 < k) (hac : a ≤ c)
    (hn : n = a ^ 2 + c ^ 2 + 3 * b ^ 2 + 3 * k ^ 2)
    (hlo : 5 * k ^ 2 < n) (hhi : 4 * n < 25 * k ^ 2) :
    ∃ x y z r : ℕ, triple n x y z r := by
  by_cases hdeg : a = k ∧ b = 0
  · obtain ⟨hak, hb0⟩ := hdeg
    subst b
    subst a
    have hkc : k < c := by nlinarith only [hn, hlo, hk]
    obtain ⟨p1, q1, hqp1, hsum1, hpos1, _, hprod1⟩ := hex_rep_of_sq_add_three_sq c k
    have hq1pos : 0 < q1 := by
      rcases hpos1 with h0 | heq | hpos
      · omega
      · omega
      · exact hpos
    have hp1q1 : p1 * q1 = 2 * k * (c - k) := hprod1 hkc
    have h3k : 2 * c < 3 * k := by nlinarith only [hn, hhi]
    have hx : 0 < p1 * q1 + q1 ^ 2 + k * 0 + 0 ^ 2 := by nlinarith only [hq1pos]
    have hy : k * 0 < p1 ^ 2 + p1 * q1 := by nlinarith only [hqp1, hq1pos]
    have hz : p1 * q1 < k ^ 2 + k * 0 := by
      rw [hp1q1]
      zify [hkc.le] at h3k hk ⊢
      nlinarith only [h3k, hk]
    have htot : (p1 ^ 2 + p1 * q1 + q1 ^ 2) + (k ^ 2 + k * 0 + 0 ^ 2) = n := by
      rw [hsum1, hn]; ring
    rw [← htot]
    exact triple_of_hex_pair hx hy hz
  · obtain ⟨p1, q1, hqp1, hsum1, hpos1, hle1, hgt1⟩ := hex_rep_of_sq_add_three_sq a k
    obtain ⟨p2, q2, hqp2, hsum2, hpos2, _, _⟩ := hex_rep_of_sq_add_three_sq c b
    have htot : (p1 ^ 2 + p1 * q1 + q1 ^ 2) + (p2 ^ 2 + p2 * q2 + q2 ^ 2) = n := by
      rw [hsum1, hsum2, hn]; ring
    have hx : 0 < p1 * q1 + q1 ^ 2 + p2 * q2 + q2 ^ 2 := by
      by_cases hak : a = k
      · have hb0 : b ≠ 0 := fun h => hdeg ⟨hak, h⟩
        have hcb : c ≠ b := by
          intro hcb
          have h1 : k ≤ b := by omega
          have h2 : n = 4 * k ^ 2 + 4 * b ^ 2 := by rw [hn, hak, hcb]; ring
          nlinarith
        have hq2pos : 0 < q2 := by
          rcases hpos2 with h0 | heq | hpos
          · exact absurd h0 hb0
          · exact absurd heq hcb
          · exact hpos
        nlinarith
      · have hq1pos : 0 < q1 := by
          rcases hpos1 with h0 | heq | hpos
          · omega
          · exact absurd heq hak
          · exact hpos
        nlinarith
    have hy : p2 * q2 < p1 ^ 2 + p1 * q1 := by
      have h1 := hex_lower_head hqp1
      have h2 := @hex_upper_prod p2 q2
      nlinarith [hsum1, hsum2, hn, hhi]
    have hz : p1 * q1 < p2 ^ 2 + p2 * q2 := by
      have hhead2 := hex_lower_head hqp2
      have hBnat : p2 ^ 2 + p2 * q2 + q2 ^ 2 + (a ^ 2 + 3 * k ^ 2) = n := by
        rw [hsum2, hn]; ring
      have hB : (p2 : ℤ) ^ 2 + (p2 : ℤ) * (q2 : ℤ) + (q2 : ℤ) ^ 2
          = (n : ℤ) - 3 * (k : ℤ) ^ 2 - (a : ℤ) ^ 2 := by
        have hcast : ((p2 ^ 2 + p2 * q2 + q2 ^ 2 + (a ^ 2 + 3 * k ^ 2) : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast hBnat
        push_cast at hcast
        linarith
      by_cases hak : a ≤ k
      · have hpq := hle1 hak
        have hsub : (p1 : ℤ) * (q1 : ℤ) = (k : ℤ) ^ 2 - (a : ℤ) ^ 2 := by
          have hcast : ((p1 * q1 : ℕ) : ℤ) = ((k ^ 2 - a ^ 2 : ℕ) : ℤ) := by exact_mod_cast hpq
          rw [Nat.cast_sub (Nat.pow_le_pow_left hak 2)] at hcast
          push_cast at hcast
          exact hcast
        have hk2pos : (0 : ℤ) < (k : ℤ) ^ 2 := by positivity
        zify at hhead2 hlo ⊢
        linarith only [hhead2, hlo, hsub, hB, sq_nonneg (a : ℤ), hk2pos]
      · have hka : k < a := by omega
        have hpq := hgt1 hka
        have hsub : (p1 : ℤ) * (q1 : ℤ) = 2 * (k : ℤ) * ((a : ℤ) - (k : ℤ)) := by
          have hcast : ((p1 * q1 : ℕ) : ℤ) = ((2 * k * (a - k) : ℕ) : ℤ) := by exact_mod_cast hpq
          push_cast [Nat.cast_sub hka.le] at hcast
          linarith
        have ha2 : 2 * (a : ℤ) ^ 2 ≤ (n : ℤ) - 3 * (k : ℤ) ^ 2 := by
          have hnat : a ^ 2 + a ^ 2 + 3 * k ^ 2 ≤ n := by nlinarith only [hn, hac]
          have hcast : ((a ^ 2 + a ^ 2 + 3 * k ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnat
          push_cast at hcast
          linarith
        have hk2nn : (0 : ℤ) ≤ (k : ℤ) ^ 2 := sq_nonneg _
        have h1 : 36 * (a : ℤ) ^ 2 * (k : ℤ) ^ 2 ≤ 18 * (k : ℤ) ^ 2 * ((n : ℤ) - 3 * (k : ℤ) ^ 2) := by
          nlinarith only [ha2, hk2nn]
        have hk4 : (0 : ℤ) < (k : ℤ) ^ 4 := by positivity
        have hsq : (6 * (a : ℤ) * (k : ℤ)) ^ 2 < ((n : ℤ) + 3 * (k : ℤ) ^ 2) ^ 2 := by
          nlinarith only [h1, hk4, sq_nonneg ((n : ℤ) - 6 * (k : ℤ) ^ 2)]
        have hpos_rhs : (0 : ℤ) ≤ (n : ℤ) + 3 * (k : ℤ) ^ 2 := by positivity
        have h6ak : 6 * (a : ℤ) * (k : ℤ) < (n : ℤ) + 3 * (k : ℤ) ^ 2 := by
          nlinarith only [hsq, hpos_rhs]
        zify at hhead2 ⊢
        linarith only [hhead2, hB, hsub, ha2, h6ak]
    rw [← htot]
    exact triple_of_hex_pair hx hy hz

private lemma exists_k_window {n : ℕ} (hn : 406 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ 5 * k ^ 2 < n ∧ 4 * n < 25 * k ^ 2 := by
  let k := Nat.sqrt ((n - 1) / 5)
  have hk9 : 9 ≤ k := by
    dsimp [k]
    rw [Nat.le_sqrt]
    omega
  have hk2 : k ^ 2 ≤ (n - 1) / 5 := by
    simpa [sq] using Nat.sqrt_le ((n - 1) / 5)
  have hk1 : (n - 1) / 5 < (k + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt ((n - 1) / 5)
  refine ⟨k, by omega, by omega, ?_⟩
  have h5 : n ≤ 5 * (k + 1) ^ 2 := by omega
  nlinarith

private lemma sq_add_three_sq_of_hex (x y z : ℤ) :
    ∃ a b c : ℕ,
      (a : ℤ) ^ 2 + (c : ℤ) ^ 2 + 3 * (b : ℤ) ^ 2 = x ^ 2 + y ^ 2 + y * z + z ^ 2 := by
  by_cases hy : y % 2 = 0
  · refine ⟨x.natAbs, (y / 2).natAbs, (z + y / 2).natAbs, ?_⟩
    simp only [Int.natCast_natAbs, sq_abs]
    have hy2 : y = 2 * (y / 2) := by omega
    calc x ^ 2 + (z + y / 2) ^ 2 + 3 * (y / 2) ^ 2
        = x ^ 2 + (2 * (y / 2)) ^ 2 + (2 * (y / 2)) * z + z ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 + y * z + z ^ 2 := by rw [← hy2]
  · by_cases hz : z % 2 = 0
    · refine ⟨x.natAbs, (z / 2).natAbs, (y + z / 2).natAbs, ?_⟩
      simp only [Int.natCast_natAbs, sq_abs]
      have hz2 : z = 2 * (z / 2) := by omega
      calc x ^ 2 + (y + z / 2) ^ 2 + 3 * (z / 2) ^ 2
          = x ^ 2 + y ^ 2 + y * (2 * (z / 2)) + (2 * (z / 2)) ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 + y * z + z ^ 2 := by rw [← hz2]
    · refine ⟨x.natAbs, ((y + z) / 2).natAbs, ((y - z) / 2).natAbs, ?_⟩
      simp only [Int.natCast_natAbs, sq_abs]
      have hy' : y = (y + z) / 2 + (y - z) / 2 := by omega
      have hz' : z = (y + z) / 2 - (y - z) / 2 := by omega
      calc x ^ 2 + ((y - z) / 2) ^ 2 + 3 * ((y + z) / 2) ^ 2
          = x ^ 2 + ((y + z) / 2 + (y - z) / 2) ^ 2
            + ((y + z) / 2 + (y - z) / 2) * ((y + z) / 2 - (y - z) / 2)
            + ((y + z) / 2 - (y - z) / 2) ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 + y * z + z ^ 2 := by rw [← hy', ← hz']

/-! Section 3: Dirichlet prime and Jacobi symbol construction for det 6 matrix -/

private lemma exists_det6_params (M : ℕ) (hM : 0 < M) (h4 : ¬ 4 ∣ M) (h3 : ¬ 3 ∣ M) :
    ∃ (q : ℕ) (e f : ℤ),
      0 < q ∧ 4 * (M : ℤ) * (q : ℤ) * f - (M : ℤ) * e ^ 2 - (q : ℤ) = 3 := by
  classical
  let a : ℕ := if M % 2 = 0 then 1 else 0
  let m₁ : ℕ := if M % 2 = 0 then M / 2 else M
  have ha01 : a = 0 ∨ a = 1 := by dsimp [a]; split_ifs <;> simp
  have hMfact : M = 2 ^ a * m₁ := by dsimp [a, m₁]; split_ifs <;> omega
  have hm₁odd : m₁ % 2 = 1 := by dsimp [m₁]; split_ifs <;> omega
  have hm₁odd' : Odd m₁ := Nat.odd_iff.mpr hm₁odd
  have hm₁3 : ¬ 3 ∣ m₁ := by
    intro hd
    apply h3
    rw [hMfact]
    exact dvd_mul_of_dvd_right hd _
  have hm₁pos : 0 < m₁ := by dsimp [m₁]; split_ifs <;> omega
  have hcop3 : Nat.Coprime 3 m₁ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm₁3
  have hcop2 : Nat.Coprime 2 m₁ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcop24 : Nat.Coprime 24 m₁ := by
    have h8 : Nat.Coprime 8 m₁ := by simpa using hcop2.pow_left 3
    simpa using h8.mul_left hcop3
  have hJne : J((-3 : ℤ) | m₁) = 1 ∨ J((-3 : ℤ) | m₁) = -1 := by
    apply jacobiSym.eq_one_or_neg_one
    simpa [Int.gcd] using hcop3
  let target : ℤ := (-1 : ℤ) ^ a * J((-3 : ℤ) | m₁)
  have htarget : target = 1 ∨ target = -1 := by
    dsimp [target]
    rcases ha01 with ha | ha <;> rcases hJne with hj | hj <;> rw [ha, hj] <;> norm_num
  let α₀ : ℕ := if target = 1 then 13 else 5
  have hα₀ : α₀ = 13 ∨ α₀ = 5 := by dsimp [α₀]; split_ifs <;> simp
  have hα₀_unit : IsUnit (α₀ : ZMod 24) := by
    rcases hα₀ with h | h <;> rw [h]
    · exact (ZMod.isUnit_iff_coprime 13 24).mpr (by decide)
    · exact (ZMod.isUnit_iff_coprime 5 24).mpr (by decide)
  have hm3_unit : IsUnit ((-3 : ℤ) : ZMod m₁) := by
    have h3u : IsUnit ((3 : ℕ) : ZMod m₁) := (ZMod.isUnit_iff_coprime 3 m₁).mpr hcop3
    have hneg : ((-3 : ℤ) : ZMod m₁) = -((3 : ℕ) : ZMod m₁) := by push_cast; ring
    rw [hneg]
    exact h3u.neg
  have : NeZero (24 * m₁) := ⟨Nat.mul_ne_zero (by decide) hm₁pos.ne'⟩
  let eCRT := ZMod.chineseRemainder hcop24
  let α : ZMod (24 * m₁) := eCRT.symm ((α₀ : ZMod 24), ((-3 : ℤ) : ZMod m₁))
  have hα_unit : IsUnit α := by
    refine IsUnit.map eCRT.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hα₀_unit, hm3_unit⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hα_unit (3 * M)
  have hsplit : ((q : ZMod 24), (q : ZMod m₁)) = ((α₀ : ZMod 24), ((-3 : ℤ) : ZMod m₁)) := by
    have h1 : eCRT ((q : ℕ) : ZMod (24 * m₁)) = ((α₀ : ZMod 24), ((-3 : ℤ) : ZMod m₁)) := by
      rw [hqeq]; exact RingEquiv.apply_symm_apply _ _
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq24 : (q : ZMod 24) = (α₀ : ZMod 24) := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
  have hqm₁ : (q : ZMod m₁) = ((-3 : ℤ) : ZMod m₁) := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
  have hq24_mod : q % 24 = α₀ % 24 := by
    have h := congrArg ZMod.val hq24
    simpa [ZMod.val_natCast] using h
  have hq8 : q % 8 = 5 := by rcases hα₀ with h | h <;> rw [h] at hq24_mod <;> omega
  have hq4 : q % 4 = 1 := by omega
  have hqodd : q % 2 = 1 := by omega
  have hqodd' : Odd q := Nat.odd_iff.mpr hqodd
  have hq3 : q % 3 = α₀ % 3 := by omega
  have hm₁dvd : (m₁ : ℤ) ∣ (q : ℤ) + 3 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₁).mp ?_
    push_cast
    rw [hqm₁]
    push_cast
    ring
  have hJq3 : J((q : ℤ) | 3) = target := by
    have hmod3 : (q : ℤ) ≡ (α₀ : ℤ) [ZMOD (3 : ℕ)] := by
      rw [Int.ModEq]; omega
    rw [jacobiSym.mod_left' hmod3]
    dsimp [α₀]
    split_ifs with ht
    · rw [ht]
      push_cast
      have h13 : (13 : ℤ) ≡ (1 : ℤ) [ZMOD (3 : ℕ)] := by decide
      rw [jacobiSym.mod_left' h13, jacobiSym.one_left]
    · have htneg : target = -1 := by rcases htarget with h | h <;> simp_all
      rw [htneg]
      push_cast
      have h5 : (5 : ℤ) ≡ (2 : ℤ) [ZMOD (3 : ℕ)] := by decide
      rw [jacobiSym.mod_left' h5, jacobiSym.at_two (by decide : Odd 3),
        ZMod.χ₈_nat_eq_if_mod_eight]
      decide
  have hJfull : J((-3 * (M : ℤ)) | q) = 1 := by
    have hMcast : (-3 * (M : ℤ)) = (-1 : ℤ) * (3 : ℤ) * ((2 : ℤ) ^ a * (m₁ : ℤ)) := by
      rw [hMfact]; push_cast; ring
    rw [hMcast, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left]
    have hneg1 : J((-1 : ℤ) | q) = 1 := by
      rw [jacobiSym.at_neg_one hqodd', ZMod.χ₄_nat_eq_if_mod_four]
      simp [hqodd, hq4]
    have h2q : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hqodd', ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have h3q : J((3 : ℤ) | q) = J((q : ℤ) | 3) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 (by decide : Odd 3)).symm
    have hm₁q : J((m₁ : ℤ) | q) = J((q : ℤ) | m₁) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hm₁odd').symm
    have hqm₁J : J((q : ℤ) | m₁) = J((-3 : ℤ) | m₁) := by
      refine jacobiSym.mod_left' ?_
      exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (q : ℤ) - (-3 : ℤ) = (q : ℤ) + 3 by ring]
        exact hm₁dvd))
    rw [hneg1, h2q, h3q, hJq3, hm₁q, hqm₁J]
    have hprod : 1 * target * ((-1 : ℤ) ^ a * J((-3 : ℤ) | m₁)) = target * target := by
      dsimp [target]; ring
    rw [hprod]
    rcases htarget with h | h <;> rw [h] <;> norm_num
  have : Fact q.Prime := ⟨hqp⟩
  have hsq : IsSquare ((-3 * (M : ℤ) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJfull
  obtain ⟨s, hs⟩ := hsq
  have hqM : ¬ q ∣ M := Nat.not_dvd_of_pos_of_lt hM (by omega)
  have hM0 : ((M : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    exact hqM ((CharP.cast_eq_zero_iff (ZMod q) q M).mp h0)
  let e₀ : ZMod q := s * ((M : ℕ) : ZMod q)⁻¹
  have he₀ : ((M : ℕ) : ZMod q) * e₀ ^ 2 + 3 = 0 := by
    have hs' : s * s = -3 * ((M : ℕ) : ZMod q) := by
      push_cast at hs
      linear_combination -hs
    dsimp [e₀]
    have hcalc : ((M : ℕ) : ZMod q) * (s * ((M : ℕ) : ZMod q)⁻¹) ^ 2
        = (s * s) * ((M : ℕ) : ZMod q)⁻¹ := by
      field_simp [hM0]
    rw [hcalc, hs']
    field_simp [hM0]
    ring
  let e : ℤ := if 2 ∣ e₀.val then (e₀.val : ℤ) else (e₀.val : ℤ) + (q : ℤ)
  have he_even : (2 : ℤ) ∣ e := by
    dsimp [e]
    split_ifs with h2
    · exact_mod_cast h2
    · omega
  have hq_dvd_e : (q : ℤ) ∣ (M : ℤ) * e ^ 2 + 3 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    have he_cast : (e : ZMod q) = e₀ := by
      dsimp [e]
      split_ifs <;> simp
    push_cast
    rw [he_cast]
    exact he₀
  -- Now prove 4 * M * q | M * e^2 + q + 3
  have hdvd_m₁ : (m₁ : ℤ) ∣ (M : ℤ) * e ^ 2 + (q : ℤ) + 3 := by
    have h1 : (m₁ : ℤ) ∣ (M : ℤ) * e ^ 2 := by
      rw [hMfact]; push_cast
      exact ⟨(2 : ℤ) ^ a * e ^ 2, by ring⟩
    have h2 : (m₁ : ℤ) ∣ (q : ℤ) + 3 := hm₁dvd
    have hsum := dvd_add h1 h2
    rwa [← add_assoc] at hsum
  have hdvd_q : (q : ℤ) ∣ (M : ℤ) * e ^ 2 + (q : ℤ) + 3 := by
    have h1 : (M : ℤ) * e ^ 2 + (q : ℤ) + 3 = ((M : ℤ) * e ^ 2 + 3) + (q : ℤ) := by ring
    rw [h1]
    exact dvd_add hq_dvd_e (dvd_refl _)
  have hdvd_pow2 : ((4 * 2 ^ a : ℕ) : ℤ) ∣ (M : ℤ) * e ^ 2 + (q : ℤ) + 3 := by
    obtain ⟨e', he'⟩ := he_even
    have h1 : ((4 * 2 ^ a : ℕ) : ℤ) ∣ (M : ℤ) * e ^ 2 := by
      rw [he', hMfact]; push_cast
      exact ⟨(m₁ : ℤ) * e' ^ 2, by ring⟩
    have h2 : ((4 * 2 ^ a : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
      rcases ha01 with ha | ha <;> rw [ha] <;> norm_num <;> omega
    have hsum := dvd_add h1 h2
    rwa [← add_assoc] at hsum
  have hcop_2a_m₁ : IsCoprime ((4 * 2 ^ a : ℕ) : ℤ) (m₁ : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    rcases ha01 with ha | ha <;> rw [ha]
    · simpa using hcop2.pow_left 2
    · simpa using hcop2.pow_left 3
  have hdvd_4M : ((4 * M : ℕ) : ℤ) ∣ (M : ℤ) * e ^ 2 + (q : ℤ) + 3 := by
    have h := hcop_2a_m₁.mul_dvd hdvd_pow2 hdvd_m₁
    have heq : ((4 * 2 ^ a : ℕ) : ℤ) * (m₁ : ℤ) = ((4 * M : ℕ) : ℤ) := by
      rw [hMfact]; push_cast; ring
    rwa [heq] at h
  have hcop_4M_q : IsCoprime ((4 * M : ℕ) : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    have hq2 : Nat.Coprime 4 q := by
      have : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa using this.pow_left 2
    have hqM' : Nat.Coprime M q := ((Nat.Prime.coprime_iff_not_dvd hqp).mpr hqM).symm
    exact hq2.mul_left hqM'
  obtain ⟨f, hf⟩ := hcop_4M_q.mul_dvd hdvd_4M hdvd_q
  refine ⟨q, e, f, hqp.pos, ?_⟩
  push_cast at hf
  linarith

/-! Section 4: Minkowski's theorem for det 6 matrix -/

private lemma gamma_five_half : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma volume_const_det6 :
    8 * (Real.sqrt 3 / 2)
      < Real.sqrt 2 ^ 3 * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi) = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hs2_gt : (14 : ℝ) / 10 < Real.sqrt 2 := by
    nlinarith [h22, hs2]
  have hs3_lt : Real.sqrt 3 < (18 : ℝ) / 10 := by
    nlinarith [h33, hs3]
  have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    linear_combination Real.sqrt 2 * h22
  rw [gamma_five_half, hgam, hcube]
  nlinarith [hπ3, hs2_gt, hs3_lt]

private noncomputable def cholMat (m q e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt m, 0, 1 / (2 * Real.sqrt m);
     0, Real.sqrt q, e / (2 * Real.sqrt q);
     0, 0, Real.sqrt (3 / (4 * m * q))]

private lemma cholMat_det {m q e : ℝ} (hm : 0 < m) (hq : 0 < q) :
    (cholMat m q e).det = Real.sqrt 3 / 2 := by
  rw [cholMat, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  have h1 : Real.sqrt m * Real.sqrt q * Real.sqrt (3 / (4 * m * q)) = Real.sqrt 3 / 2 := by
    rw [← Real.sqrt_mul hm.le, ← Real.sqrt_mul (by positivity)]
    have h4 : (m * q) * (3 / (4 * m * q)) = 3 / 4 := by
      field_simp [hm.ne', hq.ne']
    rw [h4, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  linarith

private lemma cholMat_normsq {m q e f : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hdet : 4 * m * q * f - m * e ^ 2 - q = 3) (w : Fin 3 → ℝ) :
    ((cholMat m q e).mulVec w 0) ^ 2 + ((cholMat m q e).mulVec w 1) ^ 2
      + ((cholMat m q e).mulVec w 2) ^ 2
      = m * w 0 ^ 2 + q * w 1 ^ 2 + f * w 2 ^ 2 + w 0 * w 2 + e * w 1 * w 2 := by
  have he0 : (cholMat m q e).mulVec w 0 = Real.sqrt m * w 0 + 1 / (2 * Real.sqrt m) * w 2 := by
    simp [cholMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have he1 : (cholMat m q e).mulVec w 1 = Real.sqrt q * w 1 + e / (2 * Real.sqrt q) * w 2 := by
    simp [cholMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have he2 : (cholMat m q e).mulVec w 2 = Real.sqrt (3 / (4 * m * q)) * w 2 := by
    simp [cholMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [he0, he1, he2]
  have hsm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  have hs3 : Real.sqrt (3 / (4 * m * q)) * Real.sqrt (3 / (4 * m * q)) = 3 / (4 * m * q) :=
    Real.mul_self_sqrt (by positivity)
  have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hterm0 : (Real.sqrt m * w 0 + 1 / (2 * Real.sqrt m) * w 2) ^ 2
      = m * w 0 ^ 2 + w 0 * w 2 + w 2 ^ 2 / (4 * m) := by
    have h1 : (Real.sqrt m * w 0 + 1 / (2 * Real.sqrt m) * w 2) ^ 2
        = Real.sqrt m ^ 2 * w 0 ^ 2 + 2 * (Real.sqrt m * (1 / (2 * Real.sqrt m))) * (w 0 * w 2)
          + (1 / (4 * Real.sqrt m ^ 2)) * w 2 ^ 2 := by ring
    rw [h1, Real.sq_sqrt hm.le]
    field_simp [hsm_ne, hm.ne']
  have hterm1 : (Real.sqrt q * w 1 + e / (2 * Real.sqrt q) * w 2) ^ 2
      = q * w 1 ^ 2 + e * w 1 * w 2 + e ^ 2 * w 2 ^ 2 / (4 * q) := by
    have h1 : (Real.sqrt q * w 1 + e / (2 * Real.sqrt q) * w 2) ^ 2
        = Real.sqrt q ^ 2 * w 1 ^ 2 + 2 * (Real.sqrt q * (e / (2 * Real.sqrt q))) * (w 1 * w 2)
          + (e ^ 2 / (4 * Real.sqrt q ^ 2)) * w 2 ^ 2 := by ring
    rw [h1, Real.sq_sqrt hq.le]
    field_simp [hsq_ne, hq.ne']
  have hterm2 : (Real.sqrt (3 / (4 * m * q)) * w 2) ^ 2 = 3 * w 2 ^ 2 / (4 * m * q) := by
    have : (Real.sqrt (3 / (4 * m * q)) * w 2) ^ 2
        = (Real.sqrt (3 / (4 * m * q)) * Real.sqrt (3 / (4 * m * q))) * w 2 ^ 2 := by ring
    rw [this, hs3]
    ring
  rw [hterm0, hterm1, hterm2]
  field_simp [hm.ne', hq.ne']
  linear_combination (-w 2 ^ 2) * hdet

private theorem minkowski_short_vec {m q e f : ℤ} (hm : 0 < m) (hq : 0 < q)
    (hdet : 4 * m * q * f - m * e ^ 2 - q = 3) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧
      m * v 0 ^ 2 + q * v 1 ^ 2 + f * v 2 ^ 2 + v 0 * v 2 + e * v 1 * v 2 < 2 := by
  classical
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdetR : 4 * (m : ℝ) * (q : ℝ) * (f : ℝ) - (m : ℝ) * (e : ℝ) ^ 2 - (q : ℝ) = 3 := by
    exact_mod_cast hdet
  have hdetM : LinearMap.det (Matrix.toLin' (cholMat (m : ℝ) (q : ℝ) (e : ℝ)))
      = Real.sqrt 3 / 2 := by
    rw [LinearMap.det_toLin']
    exact cholMat_det hmR hqR
  have hdetpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hdetne : LinearMap.det (Matrix.toLin' (cholMat (m : ℝ) (q : ℝ) (e : ℝ))) ≠ 0 := by
    rw [hdetM]; exact hdetpos.ne'
  have hs₀ball : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt 2) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [hcoords, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)) := by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2} := by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (cholMat (m : ℝ) (q : ℝ) (e : ℝ))) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2} with hSdef
  have hSconv : Convex ℝ S :=
    Convex.linear_preimage hs₀conv (Matrix.toLin' (cholMat (m : ℝ) (q : ℝ) (e : ℝ)))
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_ofPred_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have hSvol : volume S
      = ENNReal.ofReal ((Real.sqrt 3 / 2)⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hdetne, hdetM,
      hs₀vol, abs_of_pos (inv_pos.mpr hdetpos)]
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hone : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3))) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hone, Matrix.det_one]
    simp
  have hballvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2))
      = ENNReal.ofReal (Real.sqrt 2 ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, hSvol, hballvol, ← ENNReal.ofReal_mul (by positivity)]
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    rw [hrank, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [lt_inv_mul_iff₀ hdetpos]
    linarith [volume_const_det6]
  have : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun : ∀ j, (x : Fin 3 → ℝ) j = (n j : ℝ) := by
    intro j
    rw [← hn]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  refine ⟨n, ?_, ?_⟩
  · intro hn0
    apply hx0
    have hcoe : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [hxfun j, hn0]
      simp
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS' := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_ofPred_eq] at hxS'
    rw [cholMat_normsq hmR hqR hdetR] at hxS'
    rw [hxfun 0, hxfun 1, hxfun 2] at hxS'
    have hcast : ((m * n 0 ^ 2 + q * n 1 ^ 2 + f * n 2 ^ 2 + n 0 * n 2 + e * n 1 * n 2 : ℤ) : ℝ)
        < ((2 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcast

/-! Section 5: Class number 1 for even symmetric 3x3 integer matrices of determinant 6 -/

private def symMat (a d f b c e : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, b, c; b, d, e; c, e, f]

private def H0 : Matrix (Fin 3) (Fin 3) ℤ :=
  symMat 2 2 2 0 0 1

private def GoodMat (H : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  H.IsSymm ∧ (∀ i, 2 ∣ H i i) ∧ H.det = 6 ∧
    (∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ H.mulVec v)

private lemma symMat_even_quad (H : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : H.IsSymm) (heven : ∀ i, 2 ∣ H i i) (v : Fin 3 → ℤ) :
    2 ∣ v ⬝ᵥ H.mulVec v := by
  have h01 : H 1 0 = H 0 1 := by simpa using congrFun (congrFun hsym 0) 1
  have h02 : H 2 0 = H 0 2 := by simpa using congrFun (congrFun hsym 0) 2
  have h12 : H 2 1 = H 1 2 := by simpa using congrFun (congrFun hsym 1) 2
  obtain ⟨a, ha⟩ := heven 0
  obtain ⟨d, hd⟩ := heven 1
  obtain ⟨f, hf⟩ := heven 2
  refine ⟨a * v 0 ^ 2 + d * v 1 ^ 2 + f * v 2 ^ 2
      + H 0 1 * v 0 * v 1 + H 0 2 * v 0 * v 2 + H 1 2 * v 1 * v 2, ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [h01, h02, h12, ha, hd, hf]
  ring

private lemma goodMat_conj {H U : Matrix (Fin 3) (Fin 3) ℤ}
    (hH : GoodMat H) (hU : U.det = 1 ∨ U.det = -1) :
    GoodMat (Uᵀ * H * U) := by
  obtain ⟨hsym, heven, hdet, hpos⟩ := hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, hsym.eq]
  · intro i
    have hdiag : (Uᵀ * H * U) i i = (fun k => U k i) ⬝ᵥ H.mulVec (fun k => U k i) := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hdiag]
    exact symMat_even_quad H hsym heven (fun k => U k i)
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet]
    rcases hU with h | h <;> rw [h] <;> norm_num
  · intro v hv
    have hUv : U.mulVec v ≠ 0 := by
      intro h0
      have h1 : (U.adjugate * U).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [Matrix.adjugate_mul] at h1
      have h2 : U.det • v = 0 := by simpa [Matrix.smul_mulVec] using h1
      rcases hU with hd | hd
      · rw [hd, one_smul] at h2; exact hv h2
      · rw [hd, neg_smul, one_smul, neg_eq_zero] at h2; exact hv h2
    have hquad : v ⬝ᵥ (Uᵀ * H * U).mulVec v = (U.mulVec v) ⬝ᵥ H.mulVec (U.mulVec v) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    exact hpos (U.mulVec v) hUv

private lemma goodMat_init {m q e f : ℤ} (hm : 0 < m) (hq : 0 < q)
    (hdet : 4 * m * q * f - m * e ^ 2 - q = 3) :
    GoodMat (symMat (2 * m) (2 * q) (2 * f) 0 1 e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> simp [symMat]
  · simp [symMat, Matrix.det_fin_three]
    linarith
  · intro v hv
    have hid : 2 * m * q * (v ⬝ᵥ (symMat (2 * m) (2 * q) (2 * f) 0 1 e).mulVec v)
        = q * (2 * m * v 0 + v 2) ^ 2 + m * (2 * q * v 1 + e * v 2) ^ 2 + 3 * v 2 ^ 2 := by
      simp [symMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linear_combination (v 2 ^ 2) * hdet
    have hpos_rhs : 0 < q * (2 * m * v 0 + v 2) ^ 2 + m * (2 * q * v 1 + e * v 2) ^ 2 + 3 * v 2 ^ 2 := by
      by_cases hv2 : v 2 = 0
      · have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra h
          push Not at h
          apply hv
          funext i
          fin_cases i <;> simp [h.1, h.2, hv2]
        rw [hv2]
        rcases hv01 with h0 | h1
        · have hv0sq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0
          have hm2 : 0 < q * (2 * m * v 0 + 0) ^ 2 := by
            have : (2 * m * v 0 + 0) ^ 2 = 4 * m ^ 2 * v 0 ^ 2 := by ring
            rw [this]; positivity
          have hnn : 0 ≤ m * (2 * q * v 1 + e * 0) ^ 2 := by positivity
          linarith
        · have hv1sq : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
          have hq2 : 0 < m * (2 * q * v 1 + e * 0) ^ 2 := by
            have : (2 * q * v 1 + e * 0) ^ 2 = 4 * q ^ 2 * v 1 ^ 2 := by ring
            rw [this]; positivity
          have hnn : 0 ≤ q * (2 * m * v 0 + 0) ^ 2 := by positivity
          linarith
      · have hv2sq : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero hv2
        have hnn1 : 0 ≤ q * (2 * m * v 0 + v 2) ^ 2 := by positivity
        have hnn2 : 0 ≤ m * (2 * q * v 1 + e * v 2) ^ 2 := by positivity
        linarith
    have h2mq : 0 < 2 * m * q := by positivity
    nlinarith

private lemma extend_primitive_vec (v : Fin 3 → ℤ)
    (hv : Int.gcd (Int.gcd (v 0) (v 1)) (v 2) = 1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ,
      (U.det = 1 ∨ U.det = -1) ∧ (∀ i, U i 0 = v i) := by
  let g := Int.gcd (v 0) (v 1)
  by_cases hg : g = 0
  · have hv0 : v 0 = 0 := by
      have : Int.gcd (v 0) (v 1) = 0 := hg
      exact (Int.gcd_eq_zero_iff.mp this).1
    have hv1 : v 1 = 0 := by
      have : Int.gcd (v 0) (v 1) = 0 := hg
      exact (Int.gcd_eq_zero_iff.mp this).2
    have hv2abs : (v 2).natAbs = 1 := by
      have h : Int.gcd (0 : ℤ) (v 2) = 1 := by simpa [g, hg] using hv
      simpa using h
    have hv2 : v 2 = 1 ∨ v 2 = -1 := Int.natAbs_eq_iff.mp hv2abs
    refine ⟨!![0, 1, 0; 0, 0, 1; v 2, 0, 0], ?_, ?_⟩
    · simp [Matrix.det_fin_three]
      rcases hv2 with h | h <;> rw [h] <;> norm_num
    · intro i
      fin_cases i <;> simp [hv0, hv1]
  · have hgpos : (0 : ℤ) < (g : ℤ) := by omega
    obtain ⟨a, ha⟩ : (g : ℤ) ∣ v 0 := Int.gcd_dvd_left (v 0) (v 1)
    obtain ⟨b, hb⟩ : (g : ℤ) ∣ v 1 := Int.gcd_dvd_right (v 0) (v 1)
    have hbez1 := Int.gcd_eq_gcd_ab (v 0) (v 1)
    let u := Int.gcdA (v 0) (v 1)
    let w := Int.gcdB (v 0) (v 1)
    have hau : a * u + b * w = 1 := by
      have h1 : (g : ℤ) * (a * u + b * w) = (g : ℤ) * 1 := by
        dsimp [g, u, w]
        linear_combination -hbez1 + u * ha.symm + w * hb.symm
      exact mul_left_cancel₀ hgpos.ne' h1
    have hbez2 := Int.gcd_eq_gcd_ab (g : ℤ) (v 2)
    let s := Int.gcdA (g : ℤ) (v 2)
    let t := Int.gcdB (g : ℤ) (v 2)
    have hgst : (g : ℤ) * s + v 2 * t = 1 := by
      have h1 : (Int.gcd (g : ℤ) (v 2) : ℤ) = 1 := by exact_mod_cast hv
      dsimp [s, t]
      linarith [hbez2, h1]
    refine ⟨!![v 0, -w, -t * a; v 1, u, -t * b; v 2, 0, s], Or.inl ?_, ?_⟩
    · simp [Matrix.det_fin_three]
      linear_combination hgst + (v 2 * t + s * (g : ℤ)) * hau + (s * u) * ha + (s * w) * hb
    · intro i
      fin_cases i <;> simp

private lemma binary_gauss_reduce (A B C D : ℤ) (hA : 0 < A) (hD : 0 < D)
    (hdisc : 4 * A * C - B ^ 2 = D) :
    ∃ y z u v : ℤ, y * v - z * u = 1 ∧
      0 < A * y ^ 2 + B * y * z + C * z ^ 2 ∧
      3 * (A * y ^ 2 + B * y * z + C * z ^ 2) ^ 2 ≤ D := by
  induction hAn : A.toNat using Nat.strong_induction_on generalizing A B C with
  | _ n ih =>
    let q := (B + A) / (2 * A)
    let k := -q
    let B' := B + 2 * A * k
    let C' := A * k ^ 2 + B * k + C
    have h2A : 0 < 2 * A := by omega
    have hmod_lo : 0 ≤ (B + A) % (2 * A) := Int.emod_nonneg (B + A) h2A.ne'
    have hmod_hi : (B + A) % (2 * A) < 2 * A := Int.emod_lt_of_pos (B + A) h2A
    have hdiv : 2 * A * q + (B + A) % (2 * A) = B + A := Int.mul_ediv_add_emod (B + A) (2 * A)
    have hB'eq : B' = (B + A) % (2 * A) - A := by dsimp [B', k]; linarith
    have hB'lo : -A ≤ B' := by omega
    have hB'hi : B' < A := by omega
    have hB'sq : B' ^ 2 ≤ A ^ 2 := by nlinarith
    have hdisc' : 4 * A * C' - B' ^ 2 = D := by
      dsimp [B', C']; linear_combination hdisc
    have hC'pos : 0 < C' := by nlinarith [sq_nonneg B']
    by_cases hCA : C' < A
    · have hlt : C'.toNat < n := by omega
      have hdisc'' : 4 * C' * A - (-B') ^ 2 = D := by linarith
      obtain ⟨y', z', u', v', hdet', hpos', hle'⟩ := ih C'.toNat hlt C' (-B') A hC'pos hdisc'' rfl
      refine ⟨k * y' - z', y', k * u' - v', u', by linear_combination hdet', ?_, ?_⟩
      · have heq : A * (k * y' - z') ^ 2 + B * (k * y' - z') * y' + C * y' ^ 2
            = C' * y' ^ 2 + (-B') * y' * z' + A * z' ^ 2 := by
          dsimp [B', C']; ring
        rw [heq]; exact hpos'
      · have heq : A * (k * y' - z') ^ 2 + B * (k * y' - z') * y' + C * y' ^ 2
            = C' * y' ^ 2 + (-B') * y' * z' + A * z' ^ 2 := by
          dsimp [B', C']; ring
        rw [heq]; exact hle'
    · refine ⟨1, 0, 0, 1, by norm_num, ?_, ?_⟩
      · simp [hA]
      · simp only [one_pow, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
        nlinarith

private lemma reduce_caseA (d f e : ℤ) (hG : GoodMat (symMat 2 (2 * d) (2 * f) 0 0 e)) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ,
      (U.det = 1 ∨ U.det = -1) ∧ Uᵀ * symMat 2 (2 * d) (2 * f) 0 0 e * U = H0 := by
  have hdet : 4 * d * f - e ^ 2 = 3 := by
    have hd := hG.2.2.1
    simp [symMat, Matrix.det_fin_three] at hd
    linarith
  have hdpos : 0 < d := by
    have hv := hG.2.2.2 ![0, 1, 0] (by decide)
    simp [symMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hv
    omega
  obtain ⟨y, z, u, v, hdetV, hposV, hleV⟩ := binary_gauss_reduce d e f 3 hdpos (by norm_num) hdet
  have hval1 : d * y ^ 2 + e * y * z + f * z ^ 2 = 1 := by nlinarith
  let V : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, y, u; 0, z, v]
  have hVdet : V.det = 1 := by
    simp [V, Matrix.det_fin_three]; linarith
  let H1 := Vᵀ * symMat 2 (2 * d) (2 * f) 0 0 e * V
  let e1 : ℤ := 2 * d * y * u + e * (y * v + z * u) + 2 * f * z * v
  let f1 : ℤ := d * u ^ 2 + e * u * v + f * v ^ 2
  have hH1 : H1 = symMat 2 2 (2 * f1) 0 0 e1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H1, V, symMat, e1, f1, Matrix.mul_apply, Fin.sum_univ_three]
    · ring_nf at hval1 ⊢; linarith
    · ring
    · ring
    · ring
  have hH1good : GoodMat H1 := goodMat_conj hG (Or.inl hVdet)
  rw [hH1] at hH1good
  have hdet1 : 4 * f1 - e1 ^ 2 = 3 := by
    have hd := hH1good.2.2.1
    simp [symMat, Matrix.det_fin_three] at hd
    linarith
  -- Shift e1 by 2 * k to get e2 in {-1, 1}
  -- Note e1 is odd since e1^2 = 4*f1 - 3 ≡ 1 (mod 4)
  have he1_odd : e1 % 2 = 1 := by
    have : e1 ^ 2 % 2 = 1 := by omega
    rcases Int.emod_two_eq_zero_or_one e1 with h | h
    · exfalso
      have : e1 ^ 2 % 2 = 0 := by
        rw [sq, Int.mul_emod, h]; norm_num
      omega
    · exact h
  let k : ℤ := (1 - e1) / 2
  have hk2 : 2 * k = 1 - e1 := by omega
  let S : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, k; 0, 0, 1]
  have hSdet : S.det = 1 := by simp [S, Matrix.det_fin_three]
  refine ⟨V * S, Or.inl (by rw [Matrix.det_mul, hVdet, hSdet, mul_one]), ?_⟩
  have hassoc : (V * S)ᵀ * symMat 2 (2 * d) (2 * f) 0 0 e * (V * S) = Sᵀ * H1 * S := by
    simp only [H1, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hassoc, hH1]
  have hf1_eq : k ^ 2 + e1 * k + f1 = 1 := by nlinarith [hk2, hdet1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, symMat, H0, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | rfl | linarith [hk2, hf1_eq]

private lemma reduce_caseB_01 (f2 e2 : ℤ) (hdet2 : 4 * f2 - e2 ^ 2 = 4) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = -1 ∧ Pᵀ * symMat 2 2 (2 * f2) 0 1 e2 * P = H0 := by
  have he2_even : e2 % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one e2 with h | h
    · exact h
    · exfalso
      have : e2 ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, h]; norm_num
      omega
  let k := e2 / 2
  have hk : e2 = 2 * k := by omega
  have hf2k : f2 = 1 + k ^ 2 := by
    rw [hk] at hdet2
    linarith
  let P : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, -k; 0, 0, 1]
  refine ⟨P, by simp [P, Matrix.det_fin_three], ?_⟩
  rw [hk, hf2k]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, symMat, H0, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma reduce_caseB_10 (f3 e3 : ℤ) (hdet3 : 3 * f3 - e3 ^ 2 = 3) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = -1 ∧ Pᵀ * symMat 2 2 (2 * f3) 1 0 e3 * P = H0 := by
  have he3_3 : e3 % 3 = 0 := by
    have hsq3 : e3 ^ 2 % 3 = 0 := by omega
    have h1 : (e3 % 3) ^ 2 % 3 = 0 := by
      rw [sq, ← Int.mul_emod, ← sq]; exact hsq3
    have hlt := Int.emod_lt_of_pos e3 (by norm_num : (0 : ℤ) < 3)
    have hge := Int.emod_nonneg e3 (by norm_num : (3 : ℤ) ≠ 0)
    have hmod : e3 % 3 = 0 ∨ e3 % 3 = 1 ∨ e3 % 3 = 2 := by omega
    rcases hmod with h | h | h
    · exact h
    · rw [h] at h1; norm_num at h1
    · rw [h] at h1; norm_num at h1
  let k := e3 / 3
  have hk : e3 = 3 * k := by omega
  have hf3k : f3 = 1 + 3 * k ^ 2 := by
    rw [hk] at hdet3
    linarith
  let P : Matrix (Fin 3) (Fin 3) ℤ := !![k, 0, 1; -2 * k, 1, 0; 1, 0, 0]
  refine ⟨P, by simp [P, Matrix.det_fin_three], ?_⟩
  rw [hk, hf3k]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, symMat, H0, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma reduce_caseB (d f e : ℤ) (hG : GoodMat (symMat 2 (2 * d) (2 * f) 1 0 e)) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ,
      (U.det = 1 ∨ U.det = -1) ∧ Uᵀ * symMat 2 (2 * d) (2 * f) 1 0 e * U = H0 := by
  have hdet : f * (4 * d - 1) - e ^ 2 = 3 := by
    have hd := hG.2.2.1
    simp [symMat, Matrix.det_fin_three] at hd
    linarith
  have hdpos : 0 < d := by
    have hv := hG.2.2.2 ![0, 1, 0] (by decide)
    simp [symMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hv
    omega
  have hApos : 0 < 4 * d - 1 := by omega
  have hdisc : 4 * (4 * d - 1) * (4 * f) - (4 * e) ^ 2 = 48 := by linarith
  obtain ⟨y, z, u, v, hdetV, hposV, hleV⟩ :=
    binary_gauss_reduce (4 * d - 1) (4 * e) (4 * f) 48 hApos (by norm_num) hdisc
  set A' := (4 * d - 1) * y ^ 2 + (4 * e) * y * z + (4 * f) * z ^ 2 with hA'def
  have hA'le : A' ≤ 4 := by nlinarith
  let V : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, y, u; 0, z, v]
  have hVdet : V.det = 1 := by simp [V, Matrix.det_fin_three]; linarith
  let H1 := Vᵀ * symMat 2 (2 * d) (2 * f) 1 0 e * V
  have hH1good : GoodMat H1 := goodMat_conj hG (Or.inl hVdet)
  let d1 : ℤ := d * y ^ 2 + e * y * z + f * z ^ 2
  let f1 : ℤ := d * u ^ 2 + e * u * v + f * v ^ 2
  let e1 : ℤ := 2 * d * y * u + e * (y * v + z * u) + 2 * f * z * v
  have hH1eq : H1 = symMat 2 (2 * d1) (2 * f1) y u e1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H1, V, symMat, d1, f1, e1, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hA'rel : 4 * d1 - y ^ 2 = A' := by dsimp [d1, A']; ring
  -- Shift cols 1, 2 by col 0
  let q1 := y / 2
  let q2 := u / 2
  let S : Matrix (Fin 3) (Fin 3) ℤ := !![1, -q1, -q2; 0, 1, 0; 0, 0, 1]
  have hSdet : S.det = 1 := by simp [S, Matrix.det_fin_three]
  let H2 := Sᵀ * H1 * S
  have hH2good : GoodMat H2 := goodMat_conj hH1good (Or.inl hSdet)
  let b2 := y - 2 * q1
  let c2 := u - 2 * q2
  let d2 := d1 - q1 * y + q1 ^ 2
  let f2 := f1 - q2 * u + q2 ^ 2
  let e2 := e1 - q1 * u - q2 * y + 2 * q1 * q2
  have hH2eq : H2 = symMat 2 (2 * d2) (2 * f2) b2 c2 e2 := by
    rw [show H2 = Sᵀ * H1 * S from rfl, hH1eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, symMat, b2, c2, d2, f2, e2, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hb2_01 : b2 = 0 ∨ b2 = 1 := by dsimp [b2, q1]; omega
  have hc2_01 : c2 = 0 ∨ c2 = 1 := by dsimp [c2, q2]; omega
  have hA'rel2 : 4 * d2 - b2 ^ 2 = A' := by
    dsimp [d2, b2]
    linear_combination hA'rel
  -- Now split on b2 = 0 vs b2 = 1
  rcases hb2_01 with hb2 | hb2
  · -- b2 = 0: A' = 4*d2, 0 < A' <= 4 => d2 = 1
    have hd2 : d2 = 1 := by nlinarith
    rcases hc2_01 with hc2 | hc2
    · -- c2 = 0: Case A!
      rw [hH2eq, hb2, hc2, hd2] at hH2good
      obtain ⟨U2, hU2det, hU2eq⟩ := reduce_caseA 1 f2 e2 (by simpa using hH2good)
      refine ⟨V * S * U2, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul, hVdet, hSdet]; rcases hU2det with h | h <;> simp [h]
      · have hassoc : (V * S * U2)ᵀ * symMat 2 (2 * d) (2 * f) 1 0 e * (V * S * U2)
            = U2ᵀ * H2 * U2 := by
          simp only [H2, H1, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hassoc, hH2eq, hb2, hc2, hd2]
        simpa using hU2eq
    · -- c2 = 1: H2 = symMat 2 2 (2*f2) 0 1 e2, det = 6 => 4*f2 - e2^2 = 4 => e2 even
      rw [hH2eq, hb2, hc2, hd2] at hH2good
      have hdet2 : 4 * f2 - e2 ^ 2 = 4 := by
        have hd := hH2good.2.2.1
        simp [symMat, Matrix.det_fin_three] at hd
        linarith
      obtain ⟨P, hPdet, hPeq⟩ := reduce_caseB_01 f2 e2 hdet2
      refine ⟨V * S * P, Or.inr (by rw [Matrix.det_mul, Matrix.det_mul, hVdet, hSdet, hPdet]; norm_num), ?_⟩
      have hassoc : (V * S * P)ᵀ * symMat 2 (2 * d) (2 * f) 1 0 e * (V * S * P)
          = Pᵀ * H2 * P := by
        simp only [H2, H1, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hassoc, hH2eq, hb2, hc2, hd2]
      simpa using hPeq
  · -- b2 = 1: A' = 4*d2 - 1, 0 < A' <= 4 => d2 = 1
    have hd2 : d2 = 1 := by nlinarith
    -- Eliminate c2 if c2 = 1 using T = !![1, 0, 0; 0, 1, -c2; 0, 0, 1]
    let T : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, -c2; 0, 0, 1]
    have hTdet : T.det = 1 := by simp [T, Matrix.det_fin_three]
    let H3 := Tᵀ * H2 * T
    have hH3good : GoodMat H3 := goodMat_conj hH2good (Or.inl hTdet)
    let e3 := e2 - 2 * c2
    let f3 := f2 - c2 * e2 + c2 ^ 2
    have hH3eq : H3 = symMat 2 2 (2 * f3) 1 0 e3 := by
      rw [show H3 = Tᵀ * H2 * T from rfl, hH2eq, hb2, hd2]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [T, symMat, e3, f3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    rw [hH3eq] at hH3good
    have hdet3 : 3 * f3 - e3 ^ 2 = 3 := by
      have hd := hH3good.2.2.1
      simp [symMat, Matrix.det_fin_three] at hd
      linarith
    obtain ⟨P, hPdet, hPeq⟩ := reduce_caseB_10 f3 e3 hdet3
    refine ⟨V * S * T * P, Or.inr (by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hVdet, hSdet, hTdet, hPdet]; norm_num), ?_⟩
    have hassoc : (V * S * T * P)ᵀ * symMat 2 (2 * d) (2 * f) 1 0 e * (V * S * T * P)
        = Pᵀ * H3 * P := by
      simp only [H3, H2, H1, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc, hH3eq]
    exact hPeq

private lemma reduce_of_first_two (H : Matrix (Fin 3) (Fin 3) ℤ) (hH : GoodMat H) (h00 : H 0 0 = 2) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, (U.det = 1 ∨ U.det = -1) ∧ Uᵀ * H * U = H0 := by
  have ⟨hsym, heven, _, _⟩ := hH
  obtain ⟨d, hd⟩ := heven 1
  obtain ⟨f, hf⟩ := heven 2
  let b := H 0 1
  let c := H 0 2
  let e := H 1 2
  have hHeq : H = symMat 2 (2 * d) (2 * f) b c e := by
    have h10 : H 1 0 = b := by simpa [b] using congrFun (congrFun hsym 0) 1
    have h20 : H 2 0 = c := by simpa [c] using congrFun (congrFun hsym 0) 2
    have h21 : H 2 1 = e := by simpa [e] using congrFun (congrFun hsym 1) 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symMat, h00, hd, hf, b, c, e, h10, h20, h21]
  let qb := b / 2
  let qc := c / 2
  let S : Matrix (Fin 3) (Fin 3) ℤ := !![1, -qb, -qc; 0, 1, 0; 0, 0, 1]
  have hSdet : S.det = 1 := by simp [S, Matrix.det_fin_three]
  let H1 := Sᵀ * H * S
  have hH1good : GoodMat H1 := goodMat_conj hH (Or.inl hSdet)
  let b1 := b - 2 * qb
  let c1 := c - 2 * qc
  let d1 := d - qb * b + qb ^ 2
  let f1 := f - qc * c + qc ^ 2
  let e1 := e - qb * c - qc * b + 2 * qb * qc
  have hH1eq : H1 = symMat 2 (2 * d1) (2 * f1) b1 c1 e1 := by
    rw [show H1 = Sᵀ * H * S from rfl, hHeq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, symMat, b1, c1, d1, f1, e1, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hb1 : b1 = 0 ∨ b1 = 1 := by dsimp [b1, qb]; omega
  have hc1 : c1 = 0 ∨ c1 = 1 := by dsimp [c1, qc]; omega
  rcases hb1 with hb1 | hb1 <;> rcases hc1 with hc1 | hc1
  · rw [hH1eq, hb1, hc1] at hH1good
    obtain ⟨U1, hU1det, hU1eq⟩ := reduce_caseA d1 f1 e1 hH1good
    refine ⟨S * U1, ?_, ?_⟩
    · rw [Matrix.det_mul, hSdet, one_mul]; exact hU1det
    · have : (S * U1)ᵀ * H * (S * U1) = U1ᵀ * H1 * U1 := by
        simp only [H1, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [this, hH1eq, hb1, hc1]; exact hU1eq
  · -- b1 = 0, c1 = 1: swap cols 1 and 2
    let Sw : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
    have hSwdet : Sw.det = -1 := by simp [Sw, Matrix.det_fin_three]
    let H2 := Swᵀ * H1 * Sw
    have hH2good : GoodMat H2 := goodMat_conj hH1good (Or.inr hSwdet)
    have hH2eq : H2 = symMat 2 (2 * f1) (2 * d1) 1 0 e1 := by
      rw [show H2 = Swᵀ * H1 * Sw from rfl, hH1eq, hb1, hc1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Sw, symMat, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hH2eq] at hH2good
    obtain ⟨U2, hU2det, hU2eq⟩ := reduce_caseB f1 d1 e1 hH2good
    refine ⟨S * Sw * U2, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, hSdet, hSwdet]
      rcases hU2det with h | h <;> simp [h]
    · have : (S * Sw * U2)ᵀ * H * (S * Sw * U2) = U2ᵀ * H2 * U2 := by
        simp only [H2, H1, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [this, hH2eq]; exact hU2eq
  · rw [hH1eq, hb1, hc1] at hH1good
    obtain ⟨U1, hU1det, hU1eq⟩ := reduce_caseB d1 f1 e1 hH1good
    refine ⟨S * U1, ?_, ?_⟩
    · rw [Matrix.det_mul, hSdet, one_mul]; exact hU1det
    · have : (S * U1)ᵀ * H * (S * U1) = U1ᵀ * H1 * U1 := by
        simp only [H1, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [this, hH1eq, hb1, hc1]; exact hU1eq
  · -- b1 = 1, c1 = 1: subtract col 1 from col 2
    let T : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, -1; 0, 0, 1]
    have hTdet : T.det = 1 := by simp [T, Matrix.det_fin_three]
    let H2 := Tᵀ * H1 * T
    have hH2good : GoodMat H2 := goodMat_conj hH1good (Or.inl hTdet)
    have hH2eq : H2 = symMat 2 (2 * d1) (2 * (f1 - e1 + d1)) 1 0 (e1 - 2 * d1) := by
      rw [show H2 = Tᵀ * H1 * T from rfl, hH1eq, hb1, hc1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [T, symMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    rw [hH2eq] at hH2good
    obtain ⟨U2, hU2det, hU2eq⟩ := reduce_caseB d1 (f1 - e1 + d1) (e1 - 2 * d1) hH2good
    refine ⟨S * T * U2, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, hSdet, hTdet]; simpa using hU2det
    · have : (S * T * U2)ᵀ * H * (S * T * U2) = U2ᵀ * H2 * U2 := by
        simp only [H2, H1, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [this, hH2eq]; exact hU2eq

private theorem exists_hex_rep_not_dvd_four (M : ℕ) (hM : 0 < M) (h4 : ¬ 4 ∣ M) (h3 : ¬ 3 ∣ M) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + y * z + z ^ 2 = (M : ℤ) := by
  obtain ⟨q, e, f, hq, hdet⟩ := exists_det6_params M hM h4 h3
  have hmZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  let H := symMat (2 * (M : ℤ)) (2 * (q : ℤ)) (2 * f) 0 1 e
  have hHgood : GoodMat H := goodMat_init hmZ hqZ hdet
  obtain ⟨v, hv0, hvlt⟩ := minkowski_short_vec hmZ hqZ hdet
  have hvquad_eq : v ⬝ᵥ H.mulVec v
      = 2 * ((M : ℤ) * v 0 ^ 2 + (q : ℤ) * v 1 ^ 2 + f * v 2 ^ 2 + v 0 * v 2 + e * v 1 * v 2) := by
    simp [H, symMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hvpos : 0 < v ⬝ᵥ H.mulVec v := hHgood.2.2.2 v hv0
  have hv2 : v ⬝ᵥ H.mulVec v = 2 := by omega
  -- v is primitive
  have hprim : Int.gcd (Int.gcd (v 0) (v 1)) (v 2) = 1 := by
    let g := Int.gcd (Int.gcd (v 0) (v 1)) (v 2)
    have hg0 : g ≠ 0 := by
      intro h0
      have h01 : Int.gcd (v 0) (v 1) = 0 := by
        have := (Int.gcd_eq_zero_iff.mp h0).1
        exact_mod_cast this
      have hv2_0 : v 2 = 0 := (Int.gcd_eq_zero_iff.mp h0).2
      have hv0_0 : v 0 = 0 := (Int.gcd_eq_zero_iff.mp h01).1
      have hv1_0 : v 1 = 0 := (Int.gcd_eq_zero_iff.mp h01).2
      apply hv0
      funext i; fin_cases i <;> simp [hv0_0, hv1_0, hv2_0]
    have hd0 : (g : ℤ) ∣ v 0 :=
      dvd_trans (Int.gcd_dvd_left (Int.gcd (v 0) (v 1) : ℤ) (v 2)) (Int.gcd_dvd_left (v 0) (v 1))
    have hd1 : (g : ℤ) ∣ v 1 :=
      dvd_trans (Int.gcd_dvd_left (Int.gcd (v 0) (v 1) : ℤ) (v 2)) (Int.gcd_dvd_right (v 0) (v 1))
    have hd2 : (g : ℤ) ∣ v 2 := Int.gcd_dvd_right (Int.gcd (v 0) (v 1) : ℤ) (v 2)
    obtain ⟨w0, hw0⟩ := hd0
    obtain ⟨w1, hw1⟩ := hd1
    obtain ⟨w2, hw2⟩ := hd2
    let w : Fin 3 → ℤ := ![w0, w1, w2]
    have hvw : v = (g : ℤ) • w := by
      funext i; fin_cases i <;> simp [w, hw0, hw1, hw2]
    have hw_ne : w ≠ 0 := by
      intro hw0'
      apply hv0
      rw [hvw, hw0', smul_zero]
    have hwpos : 0 < w ⬝ᵥ H.mulVec w := hHgood.2.2.2 w hw_ne
    have hweven : 2 ∣ w ⬝ᵥ H.mulVec w := symMat_even_quad H hHgood.1 hHgood.2.1 w
    have hw2le : 2 ≤ w ⬝ᵥ H.mulVec w := by omega
    have hscale : v ⬝ᵥ H.mulVec v = (g : ℤ) ^ 2 * (w ⬝ᵥ H.mulVec w) := by
      rw [hvw, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hg2 : (g : ℤ) ^ 2 ≤ 1 := by nlinarith
    have hg1 : g ≤ 1 := by nlinarith
    omega
  obtain ⟨U1, hU1det, hU1col⟩ := extend_primitive_vec v hprim
  let H1 := U1ᵀ * H * U1
  have hH1good := goodMat_conj hHgood hU1det
  have hH1_00 : H1 0 0 = 2 := by
    have hdiag : H1 0 0 = (fun k => U1 k 0) ⬝ᵥ H.mulVec (fun k => U1 k 0) := by
      simp [H1, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hdiag]
    have hfun : (fun k => U1 k 0) = v := funext hU1col
    rw [hfun, hv2]
  obtain ⟨U2, hU2det, hU2eq⟩ := reduce_of_first_two H1 hH1good hH1_00
  let U := U1 * U2
  have hUdet : U.det = 1 ∨ U.det = -1 := by
    rw [Matrix.det_mul]
    rcases hU1det with h1 | h1 <;> rcases hU2det with h2 | h2 <;> simp [h1, h2]
  have hUeq : Uᵀ * H * U = H0 := by
    have : Uᵀ * H * U = U2ᵀ * H1 * U2 := by
      simp only [U, H1, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [this, hU2eq]
  -- Invert U via W = U.det • U.adjugate
  let W : Matrix (Fin 3) (Fin 3) ℤ := U.det • U.adjugate
  have hUW : U * W = 1 := by
    dsimp [W]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rcases hUdet with h | h <;> rw [h] <;> simp
  have hHW : H = Wᵀ * H0 * W := by
    calc H = 1ᵀ * H * 1 := by simp
      _ = (U * W)ᵀ * H * (U * W) := by rw [hUW]
      _ = Wᵀ * (Uᵀ * H * U) * W := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Wᵀ * H0 * W := by rw [hUeq]
  refine ⟨W 0 0, W 1 0, W 2 0, ?_⟩
  have h00 := congrFun (congrFun hHW 0) 0
  have hH00 : H 0 0 = 2 * (M : ℤ) := by simp [H, symMat]
  rw [hH00] at h00
  simp [H0, symMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h00
  linarith

private theorem exists_hex_rep (M : ℕ) (hM : 0 < M) (h3 : ¬ 3 ∣ M) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + y * z + z ^ 2 = (M : ℤ) := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases h4 : 4 ∣ M
    · obtain ⟨M', rfl⟩ := h4
      have hM'pos : 0 < M' := by omega
      have hM'3 : ¬ 3 ∣ M' := fun h => h3 (dvd_mul_of_dvd_right h 4)
      obtain ⟨x, y, z, hxyz⟩ := ih M' (by omega) hM'pos hM'3
      refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
      push_cast
      linear_combination (4 : ℤ) * hxyz
    · exact exists_hex_rep_not_dvd_four M hM h4 h3

/-! Section 6: Small witnesses and final assembly -/

private def smallWitness (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match n with
  | 7 => (2, 2, 3, 4)
  | 11 => (2, 3, 6, 6)
  | 14 => (1, 1, 12, 5)
  | 16 => (3, 6, 7, 9)
  | 17 => (1, 4, 12, 8)
  | 19 => (2, 2, 15, 8)
  | 20 => (2, 3, 15, 9)
  | 22 => (4, 6, 12, 12)
  | 23 => (3, 6, 14, 12)
  | 25 => (5, 8, 12, 14)
  | 26 => (1, 1, 24, 7)
  | 28 => (2, 2, 24, 10)
  | 29 => (4, 12, 13, 16)
  | 31 => (2, 6, 23, 14)
  | 32 => (3, 6, 23, 15)
  | 34 => (2, 8, 24, 16)
  | 35 => (10, 10, 15, 20)
  | 37 => (1, 12, 24, 18)
  | 38 => (1, 4, 33, 13)
  | 40 => (3, 15, 22, 21)
  | 41 => (4, 9, 28, 20)
  | 43 => (2, 3, 38, 14)
  | 44 => (3, 7, 34, 19)
  | 46 => (1, 12, 33, 21)
  | 47 => (2, 6, 39, 18)
  | 49 => (4, 12, 33, 24)
  | 50 => (5, 21, 24, 27)
  | 52 => (2, 2, 48, 14)
  | 53 => (4, 21, 28, 28)
  | 55 => (2, 3, 50, 16)
  | 56 => (3, 6, 47, 21)
  | 58 => (5, 8, 45, 25)
  | 59 => (7, 10, 42, 28)
  | 61 => (8, 8, 45, 28)
  | 62 => (1, 1, 60, 11)
  | 64 => (3, 14, 47, 29)
  | 65 => (1, 24, 40, 32)
  | 67 => (2, 2, 63, 16)
  | 68 => (4, 16, 48, 32)
  | 70 => (5, 5, 60, 25)
  | 71 => (3, 6, 62, 24)
  | 73 => (8, 9, 56, 32)
  | 74 => (2, 24, 48, 36)
  | 76 => (2, 3, 71, 19)
  | 77 => (4, 12, 61, 32)
  | 79 => (6, 7, 66, 30)
  | 80 => (6, 30, 44, 42)
  | 82 => (1, 9, 72, 27)
  | 83 => (2, 18, 63, 36)
  | 85 => (5, 20, 60, 40)
  | 86 => (1, 1, 84, 13)
  | 88 => (3, 6, 79, 27)
  | 89 => (4, 9, 76, 32)
  | 91 => (2, 6, 83, 26)
  | 92 => (2, 3, 87, 21)
  | 94 => (4, 9, 81, 33)
  | 95 => (6, 30, 59, 48)
  | 97 => (8, 17, 72, 44)
  | 98 => (1, 24, 73, 43)
  | 100 => (2, 35, 63, 49)
  | 101 => (1, 4, 96, 22)
  | 103 => (2, 2, 99, 20)
  | 104 => (3, 7, 94, 31)
  | 106 => (5, 45, 56, 55)
  | 107 => (3, 6, 98, 30)
  | 109 => (9, 20, 80, 50)
  | 110 => (1, 4, 105, 23)
  | 112 => (3, 38, 71, 55)
  | 113 => (4, 12, 97, 40)
  | 115 => (2, 18, 95, 44)
  | 116 => (3, 10, 103, 37)
  | 118 => (1, 9, 108, 33)
  | 119 => (2, 3, 114, 24)
  | 121 => (5, 8, 108, 38)
  | 122 => (1, 33, 88, 55)
  | 124 => (2, 2, 120, 22)
  | 125 => (8, 57, 60, 66)
  | 127 => (6, 11, 110, 44)
  | 128 => (3, 6, 119, 33)
  | 130 => (2, 48, 80, 64)
  | 131 => (6, 14, 111, 48)
  | 133 => (5, 8, 120, 40)
  | 134 => (4, 4, 126, 32)
  | 136 => (8, 32, 96, 64)
  | 137 => (9, 56, 72, 72)
  | 139 => (2, 3, 134, 26)
  | 140 => (3, 10, 127, 41)
  | 142 => (5, 20, 117, 55)
  | 143 => (7, 42, 94, 70)
  | 145 => (1, 60, 84, 72)
  | 146 => (1, 1, 144, 17)
  | 148 => (3, 31, 114, 63)
  | 149 => (5, 12, 132, 48)
  | 151 => (2, 6, 143, 34)
  | 152 => (4, 6, 142, 38)
  | 154 => (1, 24, 129, 57)
  | 155 => (6, 19, 130, 58)
  | 157 => (4, 12, 141, 48)
  | 158 => (5, 45, 108, 75)
  | 160 => (3, 7, 150, 39)
  | 161 => (1, 4, 156, 28)
  | 163 => (6, 59, 98, 82)
  | 164 => (2, 18, 144, 54)
  | 166 => (4, 9, 153, 45)
  | 167 => (10, 31, 126, 74)
  | 169 => (9, 52, 108, 84)
  | 170 => (1, 40, 129, 73)
  | 172 => (2, 2, 168, 26)
  | 173 => (4, 9, 160, 46)
  | 175 => (2, 18, 155, 56)
  | 176 => (3, 6, 167, 39)
  | 178 => (5, 29, 144, 71)
  | 179 => (6, 66, 107, 90)
  | 181 => (8, 8, 165, 52)
  | 182 => (1, 1, 180, 19)
  | 184 => (3, 62, 119, 89)
  | 185 => (4, 16, 165, 58)
  | 187 => (2, 6, 179, 38)
  | 188 => (3, 31, 154, 73)
  | 190 => (5, 20, 165, 65)
  | 191 => (10, 43, 138, 88)
  | 193 => (12, 13, 168, 66)
  | 194 => (1, 9, 184, 43)
  | 196 => (2, 3, 191, 31)
  | 197 => (1, 28, 168, 70)
  | 199 => (2, 2, 195, 28)
  | 200 => (4, 70, 126, 98)
  | 202 => (2, 8, 192, 44)
  | 203 => (3, 6, 194, 42)
  | 205 => (8, 77, 120, 104)
  | 206 => (4, 4, 198, 40)
  | 208 => (6, 14, 188, 62)
  | 209 => (1, 4, 204, 32)
  | 211 => (6, 11, 194, 58)
  | 212 => (7, 27, 178, 79)
  | 214 => (6, 12, 196, 60)
  | 215 => (10, 15, 190, 70)
  | 217 => (5, 20, 192, 70)
  | 218 => (13, 48, 157, 101)
  | 220 => (2, 8, 210, 46)
  | 221 => (13, 16, 192, 76)
  | 223 => (2, 18, 203, 64)
  | 224 => (3, 22, 199, 71)
  | 226 => (1, 33, 192, 81)
  | 227 => (2, 6, 219, 42)
  | 229 => (4, 21, 204, 72)
  | 230 => (1, 9, 220, 47)
  | 232 => (3, 6, 223, 45)
  | 233 => (4, 48, 181, 98)
  | 235 => (2, 3, 230, 34)
  | 236 => (2, 18, 216, 66)
  | 238 => (4, 6, 228, 48)
  | 239 => (6, 46, 187, 100)
  | 241 => (8, 33, 200, 92)
  | 242 => (1, 40, 201, 91)
  | 244 => (2, 11, 231, 55)
  | 245 => (4, 81, 160, 118)
  | 247 => (3, 26, 218, 80)
  | 248 => (3, 7, 238, 49)
  | 250 => (5, 21, 224, 77)
  | 251 => (6, 7, 238, 56)
  | 253 => (8, 56, 189, 112)
  | 254 => (9, 28, 217, 91)
  | 256 => (6, 12, 238, 66)
  | 257 => (1, 16, 240, 64)
  | 259 => (2, 2, 255, 32)
  | 260 => (3, 42, 215, 99)
  | 262 => (1, 12, 249, 57)
  | 263 => (2, 3, 258, 36)
  | 265 => (4, 21, 240, 78)
  | 266 => (1, 1, 264, 23)
  | 268 => (3, 7, 258, 51)
  | 269 => (4, 9, 256, 58)
  | 271 => (2, 6, 263, 46)
  | 272 => (3, 22, 247, 79)
  | 274 => (5, 24, 245, 85)
  | 275 => (6, 14, 255, 72)
  | 277 => (5, 20, 252, 80)
  | 278 => (1, 4, 273, 37)
  | 280 => (3, 15, 262, 69)
  | 281 => (4, 48, 229, 110)
  | 283 => (2, 39, 242, 100)
  | 284 => (3, 82, 199, 131)
  | 286 => (9, 113, 164, 145)
  | 287 => (6, 30, 251, 96)
  | 289 => (1, 12, 276, 60)
  | 290 => (1, 9, 280, 53)
  | 292 => (2, 2, 288, 34)
  | 293 => (1, 4, 288, 38)
  | 295 => (6, 34, 255, 102)
  | 296 => (3, 6, 287, 51)
  | 298 => (5, 24, 269, 89)
  | 299 => (6, 39, 254, 108)
  | 301 => (8, 8, 285, 68)
  | 302 => (4, 12, 286, 68)
  | 304 => (8, 12, 284, 76)
  | 305 => (16, 49, 240, 128)
  | 307 => (2, 11, 294, 62)
  | 308 => (2, 3, 303, 39)
  | 310 => (5, 5, 300, 55)
  | 311 => (15, 86, 210, 150)
  | 313 => (8, 44, 261, 118)
  | 314 => (1, 1, 312, 25)
  | 316 => (3, 10, 303, 63)
  | 317 => (12, 24, 281, 102)
  | 319 => (2, 6, 311, 50)
  | 320 => (6, 14, 300, 78)
  | 322 => (2, 8, 312, 56)
  | 323 => (10, 94, 219, 154)
  | 325 => (1, 144, 180, 162)
  | 326 => (9, 9, 308, 75)
  | 328 => (3, 14, 311, 73)
  | 329 => (9, 16, 304, 88)
  | 331 => (3, 6, 322, 54)
  | 332 => (7, 42, 283, 119)
  | 334 => (1, 9, 324, 57)
  | 335 => (7, 10, 318, 74)
  | 337 => (4, 12, 321, 72)
  | 338 => (5, 69, 264, 141)
  | 340 => (2, 3, 335, 41)
  | 341 => (4, 28, 309, 100)
  | 343 => (6, 83, 254, 152)
  | 344 => (4, 4, 336, 52)
  | 346 => (8, 18, 320, 92)
  | 347 => (10, 51, 286, 134)
  | 349 => (16, 84, 249, 162)
  | 350 => (1, 60, 289, 133)
  | 352 => (3, 127, 222, 171)
  | 353 => (4, 16, 333, 82)
  | 355 => (2, 15, 338, 76)
  | 356 => (3, 7, 346, 59)
  | 358 => (5, 45, 308, 125)
  | 359 => (6, 19, 334, 92)
  | 361 => (12, 73, 276, 156)
  | 362 => (1, 57, 304, 133)
  | 364 => (2, 2, 360, 38)
  | 365 => (4, 76, 285, 152)
  | 367 => (2, 11, 354, 68)
  | 368 => (3, 6, 359, 57)
  | 370 => (1, 24, 345, 93)
  | 371 => (2, 6, 363, 54)
  | 373 => (8, 8, 357, 76)
  | 374 => (1, 4, 369, 43)
  | 376 => (6, 7, 363, 69)
  | 377 => (4, 37, 336, 118)
  | 379 => (6, 66, 307, 150)
  | 380 => (3, 7, 370, 61)
  | 382 => (5, 20, 357, 95)
  | 383 => (6, 23, 354, 102)
  | 385 => (8, 12, 365, 86)
  | 386 => (13, 24, 349, 115)
  | 388 => (2, 18, 368, 86)
  | 389 => (1, 12, 376, 70)
  | 391 => (2, 3, 386, 44)
  | 392 => (3, 86, 303, 165)
  | 394 => (2, 56, 336, 140)
  | 395 => (3, 42, 350, 126)
  | 397 => (8, 137, 252, 194)
  | 398 => (1, 129, 268, 187)
  | 400 => (3, 110, 287, 181)
  | 401 => (1, 28, 372, 104)
  | 403 => (2, 2, 399, 40)
  | 404 => (4, 16, 384, 88)
  | _ => (0, 0, 0, 0)

private def checkWitness (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (x, y, z, r) := w
  decide (0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ x * y + y * z + x * z = r * r)

private lemma triple_of_checkWitness {n : ℕ} {w : ℕ × ℕ × ℕ × ℕ}
    (h : checkWitness n w = true) :
    triple n w.1 w.2.1 w.2.2.1 w.2.2.2 := by
  rcases w with ⟨x, y, z, r⟩
  simp only [checkWitness, decide_eq_true_eq] at h
  exact h

private def smallWitnessRow (q : ℕ) : Bool :=
  (List.range 20).all fun r =>
    let n := 20 * q + r
    if n < 406 then
      if n % 3 == 0 || n == 1 || n == 2 || n == 4 || n == 5 || n == 8 || n == 10 || n == 13 then
        true
      else
        checkWitness n (smallWitness n)
    else true

private def smallWitnessOk : Bool :=
  (List.range 21).all smallWitnessRow

private lemma small_witness_all : smallWitnessOk = true := by
  decide

private lemma exists_triple_not_dvd_three (n : ℕ) (h3 : n % 3 ≠ 0)
    (h1 : n ≠ 1) (h2 : n ≠ 2) (h4 : n ≠ 4) (h5 : n ≠ 5)
    (h8 : n ≠ 8) (h10 : n ≠ 10) (h13 : n ≠ 13) :
    ∃ x y z r : ℕ, triple n x y z r := by
  by_cases hlt : n < 406
  · have hq : n / 20 ∈ List.range 21 := List.mem_range.mpr (by omega)
    have hr : n % 20 ∈ List.range 20 := List.mem_range.mpr (by omega)
    have hrow := List.all_eq_true.mp small_witness_all (n / 20) hq
    have hall := List.all_eq_true.mp hrow (n % 20) hr
    have hdiv : 20 * (n / 20) + n % 20 = n := by omega
    dsimp only at hall
    rw [hdiv, if_pos hlt] at hall
    have hcond : (n % 3 == 0 || n == 1 || n == 2 || n == 4 || n == 5 || n == 8 || n == 10 || n == 13) = false := by
      simp [h3, h1, h2, h4, h5, h8, h10, h13]
    rw [hcond, if_neg (by decide)] at hall
    have ht := triple_of_checkWitness hall
    exact ⟨_, _, _, _, ht⟩
  · have hge : 406 ≤ n := by omega
    obtain ⟨k, hkpos, hlo, hhi⟩ := exists_k_window hge
    let M : ℕ := n - 3 * k ^ 2
    have h3k2 : 3 * k ^ 2 < n := by nlinarith
    have hMpos : 0 < M := by dsimp [M]; omega
    have hM3 : ¬ 3 ∣ M := by
      intro ⟨t, ht⟩
      have : n = 3 * (t + k ^ 2) := by dsimp [M] at ht; omega
      omega
    obtain ⟨x0, y0, z0, hhex⟩ := exists_hex_rep M hMpos hM3
    obtain ⟨a, b, c, habc⟩ := sq_add_three_sq_of_hex x0 y0 z0
    have hM_eq : a ^ 2 + c ^ 2 + 3 * b ^ 2 = M := by
      have : ((a ^ 2 + c ^ 2 + 3 * b ^ 2 : ℕ) : ℤ) = (M : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have hn_eq : n = a ^ 2 + c ^ 2 + 3 * b ^ 2 + 3 * k ^ 2 := by
      dsimp [M] at hM_eq; omega
    by_cases hac : a ≤ c
    · exact triple_of_four_form hkpos hac hn_eq hlo hhi
    · have hca : c ≤ a := by omega
      have hn_eq' : n = c ^ 2 + a ^ 2 + 3 * b ^ 2 + 3 * k ^ 2 := by linarith
      exact triple_of_four_form hkpos hca hn_eq' hlo hhi

private lemma exists_triple_of_not_zero_set (k : ℕ) (hk : 1 ≤ k)
    (hnot : ¬ (k ∈ ({2, 4, 8, 10, 13} : Set ℕ) ∨ (∃ j : ℕ, k = 3 ^ j) ∨ (∃ j : ℕ, k = 5 * 3 ^ j))) :
    ∃ x y z r : ℕ, triple k x y z r := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h3 : k % 3 = 0
    · let m := k / 3
      have hkm : k = 3 * m := by omega
      have hmpos : 1 ≤ m := by omega
      by_cases hm1 : m = 1
      · exfalso; apply hnot; right; left; exact ⟨1, by omega⟩
      by_cases hm5 : m = 5
      · exfalso; apply hnot; right; right; exact ⟨1, by omega⟩
      by_cases hm2 : m % 2 = 0
      · have h6 : triple 6 1 1 4 3 := by unfold triple; decide
        have hk6 : k = (m / 2) * 6 := by omega
        rw [hk6]
        exact ⟨_, _, _, _, triple_mul (by omega) h6⟩
      by_cases hm13 : m = 13
      · have h39 : triple 39 2 2 35 12 := by unfold triple; decide
        rw [show k = 39 by omega]
        exact ⟨_, _, _, _, h39⟩
      have hm_not : ¬ (m ∈ ({2, 4, 8, 10, 13} : Set ℕ) ∨ (∃ j : ℕ, m = 3 ^ j) ∨ (∃ j : ℕ, m = 5 * 3 ^ j)) := by
        intro hmS
        apply hnot
        rcases hmS with hfin | ⟨j, hj⟩ | ⟨j, hj⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfin
          rcases hfin with h | h | h | h | h <;> omega
        · right; left; exact ⟨j + 1, by rw [pow_succ', ← hj]; omega⟩
        · right; right; exact ⟨j + 1, by rw [pow_succ', ← mul_assoc, mul_comm 5 3, mul_assoc, ← hj]; omega⟩
      obtain ⟨x, y, z, r, ht⟩ := ih m (by omega) hmpos hm_not
      rw [hkm]
      exact ⟨_, _, _, _, triple_mul (by decide) ht⟩
    · have h1 : k ≠ 1 := fun h => hnot (Or.inr (Or.inl ⟨0, by simp [h]⟩))
      have h5 : k ≠ 5 := fun h => hnot (Or.inr (Or.inr ⟨0, by simp [h]⟩))
      have h2 : k ≠ 2 := fun h => hnot (Or.inl (by simp [h]))
      have h4 : k ≠ 4 := fun h => hnot (Or.inl (by simp [h]))
      have h8 : k ≠ 8 := fun h => hnot (Or.inl (by simp [h]))
      have h10 : k ≠ 10 := fun h => hnot (Or.inl (by simp [h]))
      have h13 : k ≠ 13 := fun h => hnot (Or.inl (by simp [h]))
      exact exists_triple_not_dvd_three k h3 h1 h2 h4 h5 h8 h10 h13

end OMA.P_oeis_a382407_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a382407_c3.main := by
  intro k hk
  constructor
  · intro h0
    by_contra hnot
    obtain ⟨x, y, z, r, ht⟩ := OMA.P_oeis_a382407_c3.exists_triple_of_not_zero_set k hk hnot
    exact OMA.P_oeis_a382407_c3.a_ne_zero_of_triple ht h0
  · exact OMA.P_oeis_a382407_c3.forward_zero k
