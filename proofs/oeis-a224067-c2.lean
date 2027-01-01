import OMAStatements.S_oeis_a224067_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a224067_c2

lemma terms_zero (r : ℤ) (n : ℕ) :
    terms r n = 0 ↔ ¬ ∃ k : ℕ, step^[k] (r, 2 * (n : ℤ) - 1) = (1, 1) := by
  classical
  unfold terms
  split_ifs with h
  · simp [h]
  · simp [h]

lemma four_eq (b : ℤ) : step^[4] (1, b) = step^[4] (3, b) := by
  have h : oddPart (1 - 3 * oddPart (1 + 3 * oddPart (1 - 3 * oddPart (1 + 3 * 1)))) =
      oddPart (1 - 3 * oddPart (1 + 3 * oddPart (1 - 3 * oddPart (1 + 3 * 3)))) := by decide
  exact Prod.ext h rfl

lemma four_one : step^[4] (1, 1) = (1, 1) := by decide

lemma transfer (p q : ℤ × ℤ) (hpq : step^[4] p = step^[4] q)
    (h : ∃ k : ℕ, step^[k] p = (1, 1)) : ∃ k : ℕ, step^[k] q = (1, 1) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 4, ?_⟩
  rw [Function.iterate_add_apply, ← hpq, ← Function.iterate_add_apply, add_comm,
    Function.iterate_add_apply, hk, four_one]

lemma strip_pow (w : ℤ) (hw : w % 2 = 1) (k m : ℕ) : strip (k + m) (w * 2 ^ m) = w := by
  induction m with
  | zero =>
    cases k with
    | zero => simp [strip]
    | succ k => simp [strip, hw]
  | succ m ih =>
    have e : w * 2 ^ (m + 1) = 2 * (w * 2 ^ m) := by ring
    have h1 : (w * 2 ^ (m + 1)) % 2 = 0 := by omega
    have h2 : (w * 2 ^ (m + 1)) / 2 = w * 2 ^ m := by omega
    rw [← add_assoc, strip, if_pos h1, h2, ih]

lemma oddPart_pow (m : ℕ) : oddPart (-61 * 2 ^ m) = -61 := by
  unfold oddPart
  have h : m ≤ (-61 * 2 ^ m : ℤ).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    have : m < 2 ^ m := Nat.lt_two_pow_self
    norm_num
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h
  rw [hk]
  exact strip_pow _ (by decide) k m

def cyc : List (ℤ × ℤ) := (List.range 12).map fun k => step^[k] (-61, 1)

lemma cyc_closed : ∀ p ∈ cyc, step p ∈ cyc := by decide

lemma cyc_avoid : ((1, 1) : ℤ × ℤ) ∉ cyc := by decide

lemma cyc_start : ((-61, 1) : ℤ × ℤ) ∈ cyc := by decide

lemma cyc_iter (k : ℕ) : step^[k] (-61, 1) ∈ cyc := by
  induction k with
  | zero => exact cyc_start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact cyc_closed _ ih

lemma family (N : ℕ) : ∃ n : ℕ, N < n ∧ 1 < n ∧
    ∃ m : ℕ, 1 - 3 * (2 * (n : ℤ) - 1) = -61 * 2 ^ m := by
  induction N with
  | zero => exact ⟨21, by norm_num, by norm_num, 1, by norm_num⟩
  | succ N ih =>
    obtain ⟨n, h1, h2, m, hm⟩ := ih
    refine ⟨4 * n - 2, by omega, by omega, m + 2, ?_⟩
    have e : ((4 * n - 2 : ℕ) : ℤ) = 4 * n - 2 := by omega
    rw [e, pow_add]
    linarith

lemma mem_zeros (n m : ℕ) (h1 : 1 < n) (hm : 1 - 3 * (2 * (n : ℤ) - 1) = -61 * 2 ^ m) :
    n ∈ zeros 1 := by
  refine ⟨by omega, (terms_zero 1 n).2 ?_⟩
  rintro ⟨k, hk⟩
  cases k with
  | zero =>
    have := congrArg Prod.snd hk
    simp only [Function.iterate_zero, id] at this
    omega
  | succ k =>
    have hs : step (1, 2 * (n : ℤ) - 1) = (-61, 1) := by
      refine Prod.ext ?_ ?_
      · show oddPart (1 - 3 * (2 * (n : ℤ) - 1)) = -61
        rw [hm, oddPart_pow]
      · show oddPart (1 + 3 * 1) = 1
        decide
    rw [Function.iterate_succ_apply, hs] at hk
    exact cyc_avoid (hk ▸ cyc_iter k)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a224067_c2.main := by
  constructor
  · refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨n, h1, h2, m, hm⟩ := family N
    exact ⟨n, mem_zeros n m h2 hm, h1⟩
  · ext n
    refine and_congr_right fun _ => ?_
    rw [terms_zero, terms_zero]
    exact not_congr ⟨transfer _ _ (four_eq _), transfer _ _ (four_eq _).symm⟩
