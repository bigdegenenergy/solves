import OMAStatements.S_oeis_a395754_c2
import Mathlib

open OMA.S_oeis_a395754_c2

private theorem candidate_mem (m k : Nat) :
    k ∈ candidates m ↔ k < m^2 ∧ (0 < k ∧ smooth k m ∧ smooth (k+1) m) := by
  classical
  simp [candidates]

private theorem two_dvd_of_smooth {k m : Nat} (hk : 2 ∣ k)
    (hs : smooth k m) : 2 ∣ m := by
  obtain ⟨t, ht⟩ := hs
  exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two (dvd_trans hk ht)

private theorem candidate_even {m k : Nat} (h : k ∈ candidates m) :
    m % 2 = 0 := by
  obtain ⟨_, _, hk, hnext⟩ := (candidate_mem m k).mp h
  have hd : 2 ∣ m := by
    by_cases he : k % 2 = 0
    · exact two_dvd_of_smooth (Nat.dvd_of_mod_eq_zero he) hk
    · exact two_dvd_of_smooth (Nat.dvd_of_mod_eq_zero (by omega)) hnext
  exact Nat.mod_eq_zero_of_dvd hd

private theorem one_mem {m : Nat} (hm : 0 < m) (he : m % 2 = 0) :
    1 ∈ candidates m := by
  apply (candidate_mem m 1).mpr
  refine ⟨?_, by decide, ⟨0, by simp⟩, ⟨1, ?_⟩⟩
  · have h : 1 < m := by omega
    rw [pow_two]
    exact h.trans_le (by simpa using Nat.mul_le_mul_right m (show 1 ≤ m by omega))
  · simpa using Nat.dvd_of_mod_eq_zero he

theorem OMA.solution : type_of% @OMA.S_oeis_a395754_c2.main := by
  have parity : ∀ m : Nat, 0 < m → ((candidates m).length = 0 ↔ m % 2 = 1) := by
    intro m hm
    rw [List.length_eq_zero_iff]
    constructor
    · intro h
      by_contra hn
      have hmem := one_mem hm (by omega)
      simpa [h] using hmem
    · intro h
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      have := candidate_even hk
      omega
  refine ⟨parity, ?_⟩
  intro p hp
  by_cases h : p = 2
  · subst p
    simp only [if_pos rfl]
    have hone := one_mem (m := 2) (by decide) (by decide)
    have hall : ∀ k ∈ candidates 2, k = 1 := by
      intro k hk
      obtain ⟨_, hpos, ⟨t, ht⟩, ⟨u, hu⟩⟩ := (candidate_mem 2 k).mp hk
      obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
      by_contra hn
      have hexp (i n : Nat) (hi : n = 2^i) (hn : n ≠ 1) : 2 ∣ n := by
        cases i with
        | zero => simp at hi; contradiction
        | succ i => rw [hi, pow_succ]; exact dvd_mul_left _ _
      have hd := Nat.mod_eq_zero_of_dvd (hexp a k ha hn)
      have hd' := Nat.mod_eq_zero_of_dvd (hexp b (k+1) hb (by omega))
      omega
    have hnodup : (candidates 2).Nodup := by
      unfold candidates
      exact (List.nodup_range).filter _
    have hlist : candidates 2 = [1] := by
      cases hc : candidates 2 with
      | nil => simpa [hc] using hone
      | cons k ks =>
        have hk : k ∈ candidates 2 := hc ▸ List.mem_cons_self
        have he := hall k hk
        subst k
        have htail : ks = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro j hj
          have hj' : j ∈ candidates 2 := hc ▸ List.mem_cons_of_mem _ hj
          have hje := hall j hj'
          exact (List.nodup_cons.mp (hc ▸ hnodup)).1 (hje ▸ hj)
        simp [htail]
    simp [hlist]
  · rw [if_neg h, parity p (by have := hp.1; omega)]
    have hn : ¬ 2 ∣ p := by
      intro hd
      exact (hp.2 2 hd).elim (by decide) (fun he => h he.symm)
    have hz : p % 2 ≠ 0 := fun he => hn (Nat.dvd_of_mod_eq_zero he)
    omega
