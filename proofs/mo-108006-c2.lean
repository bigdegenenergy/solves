import OMAStatements.S_mo_108006_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_108006_c2

lemma works_prime (n p : ℕ) (hp : p.Prime) (hn : n < p) : Works n p := by
  intro m _
  refine ⟨p, hp, hn, ?_⟩
  have hpos := hp.pos
  have hmod := Nat.mod_lt m hpos
  have hdiv := Nat.div_add_mod m p
  by_cases h : m % p = 0
  · exact (Nat.dvd_of_mod_eq_zero h).trans
      (Finset.dvd_prod_of_mem (fun j => m + j) (Finset.mem_range.2 hpos))
  · have h1 : p ∣ m + (p - m % p) := by
      refine ⟨m / p + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact h1.trans (Finset.dvd_prod_of_mem (fun j => m + j)
      (Finset.mem_range.2 (by omega)))

lemma lower (n k : ℕ) (hk : Works n k) (m r : ℕ) (hm : n < m) (hr : m + r ≤ 2 * n + 1)
    (hc : ∀ j < r, ¬ (m + j).Prime) : r < k := by
  by_contra hlt
  obtain ⟨p, hp, hnp, hd⟩ := hk m hm
  obtain ⟨j, hj, hdj⟩ := (hp.prime.dvd_finset_prod_iff _).1 hd
  have hj' := Finset.mem_range.1 hj
  apply hc j (by omega)
  have : m + j = p := by
    obtain ⟨c, hcc⟩ := hdj
    rcases c with _ | _ | c
    · omega
    · omega
    · have : p * (c + 1 + 1) = p * c + 2 * p := by ring
      omega
  rw [this]; exact hp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_108006_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_108006_c2.main := by
  intro n hn
  classical
  obtain ⟨q, hq, hnq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hex : ∃ l, Works n l := ⟨q, works_prime n q hq hnq⟩
  have hk := Nat.find_spec hex
  have hmin : ∀ l, Works n l → Nat.find hex ≤ l := fun l hl => Nat.find_min' hex hl
  refine ⟨Nat.find hex, ⟨hk, fun l hl => hmin l hl⟩,
    (hmin q (works_prime n q hq hnq)).trans hq2,
    fun p hp hnp => hmin p (works_prime n p hp hnp),
    fun m r hm hr hc => lower n _ hk m r hm hr hc, ?_⟩
  intro t ht
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · omega
  have hf := Nat.factorial_pos t
  have hmod := Nat.mod_lt n hf
  have hdiv := Nat.div_add_mod n t.factorial
  obtain ⟨a, ha⟩ : ∃ a, a = t.factorial * (n / t.factorial + 1) := ⟨_, rfl⟩
  have ha' : a = t.factorial * (n / t.factorial) + t.factorial := by rw [ha]; ring
  have := lower n _ hk (a + 2) (t - 1) (by omega) (by omega) (by
    intro j hj hp
    have h1 : j + 2 ∣ a := by
      rw [ha]
      exact (Nat.dvd_factorial (by omega) (by omega)).mul_right _
    have h2 : j + 2 ∣ a + 2 + j := by
      have : a + 2 + j = a + (j + 2) := by ring
      rw [this]
      exact h1.add (dvd_refl _)
    rcases (Nat.dvd_prime hp).1 h2 with h | h <;> omega)
  omega
