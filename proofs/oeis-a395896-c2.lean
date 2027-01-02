import OMAStatements.S_oeis_a395896_c2
import Mathlib

open OMA.S_oeis_a395896_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a395896_c2.main := by
  classical
  have twoPrime : isPrime 2 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hne : d ≠ 0 := by
      intro h
      subst d
      simp at hd
    omega
  have oneSupported (m : Nat) : supported 1 m := by
    intro p hp hd
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
    have hgt := hp.1
    omega
  have zeroCriterion (m : Nat) (hm : 0 < m) : count m = 0 ↔ m % 2 = 1 := by
    let xs := (List.range (m * m)).filter
      (fun k => decide (0 < k ∧ supported k m ∧ supported (k+1) m))
    change xs.length = 0 ↔ m % 2 = 1
    constructor
    · intro hz
      by_contra ho
      have he : m % 2 = 0 := by omega
      have hd : 2 ∣ m := Nat.dvd_of_mod_eq_zero he
      have hs : supported 2 m := by
        intro p hp hpd
        exact dvd_trans hpd hd
      have hlt : 1 < m * m := by
        have hlarge : 2 ≤ m := by omega
        have hmul := Nat.mul_le_mul hlarge hlarge
        omega
      have hmem : 1 ∈ xs := by
        exact List.mem_filter.mpr
          ⟨List.mem_range.mpr hlt, decide_eq_true ⟨by decide, oneSupported m, hs⟩⟩
      have hnil : xs = [] := List.length_eq_zero_iff.mp hz
      simpa [hnil] using hmem
    · intro ho
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      have hp := of_decide_eq_true (List.mem_filter.mp hk).2
      have hd : 2 ∣ m := by
        by_cases he : k % 2 = 0
        · exact hp.2.1 2 twoPrime (Nat.dvd_of_mod_eq_zero he)
        · exact hp.2.2 2 twoPrime (Nat.dvd_of_mod_eq_zero (by omega))
      have hz := Nat.mod_eq_zero_of_dvd hd
      omega
  have oddProduct (weights : List Nat) :
      ∀ n, (∀ p ∈ weights, p % 2 = 1) → product n weights % 2 = 1 := by
    induction weights with
    | nil => simp [product]
    | cons p ps ih =>
      intro n h
      have hp := h p (by simp)
      have hs := ih (n / 2) (fun q hq => h q (by simp [hq]))
      by_cases hn : n % 2 = 1 <;>
        simp [product, hn, Nat.mul_mod, hp, hs]
  refine ⟨zeroCriterion, ?_⟩
  intro n weights h
  have hs := oddProduct weights (n / 2) h
  have hpos : 0 < product (n / 2) weights := by omega
  have hprod : 0 < product n (2 :: weights) := by
    by_cases hn : n % 2 = 1 <;> simp [product, hn, hpos]
  rw [zeroCriterion _ hprod]
  by_cases hn : n % 2 = 1
  · have hz : n % 2 ≠ 0 := by omega
    simp [product, hn, hz, Nat.mul_mod]
  · have hz : n % 2 = 0 := by omega
    simp [product, hn, hz, hs]
