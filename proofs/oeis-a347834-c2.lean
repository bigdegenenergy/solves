import OMAStatements.S_oeis_a347834_c2
import Mathlib

open OMA.S_oeis_a347834_c2

private theorem entry_odd (k n : Nat) (hk : 0 < k) : entry k n % 2 = 1 := by
  cases n with
  | zero =>
    rw [entry]
    omega
  | succ n =>
    rw [entry]
    omega

private theorem entry_zero_mod (k : Nat) (hk : 0 < k) : entry k 0 % 8 ≠ 5 := by
  rw [entry]
  have h : k = 3 * (k / 3) + k % 3 := by omega
  have hlt : k % 3 < 3 := Nat.mod_lt _ (by omega)
  omega

private theorem entry_succ_mod (k n : Nat) (hk : 0 < k) :
    entry k (n + 1) % 8 = 5 := by
  have h := entry_odd k n hk
  rw [entry]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a347834_c2.main := by
  refine ⟨entry_odd, ?_, ?_⟩
  · intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      have hr : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      rcases hr with h | h | h | h
      · refine ⟨3 * (x / 8) + 1, 0, by omega, ?_⟩
        rw [entry]
        omega
      · refine ⟨3 * (x / 8) + 2, 0, by omega, ?_⟩
        rw [entry]
        omega
      · obtain ⟨k, n, hk, he⟩ := ih (x / 4) (by omega) (by omega)
        refine ⟨k, n + 1, hk, ?_⟩
        rw [entry, he]
        omega
      · refine ⟨3 * (x / 8) + 3, 0, by omega, ?_⟩
        rw [entry]
        omega
  · intro k n
    induction n with
    | zero =>
      intro j m hk hj he
      cases m with
      | zero =>
        rw [entry, entry] at he
        exact ⟨by omega, rfl⟩
      | succ m =>
        exact (entry_zero_mod k hk (he ▸ entry_succ_mod j m hj)).elim
    | succ n ih =>
      intro j m hk hj he
      cases m with
      | zero =>
        exact (entry_zero_mod j hj (he ▸ entry_succ_mod k n hk)).elim
      | succ m =>
        rw [entry, entry] at he
        obtain ⟨hkj, hnm⟩ := ih j m hk hj (by omega)
        exact ⟨hkj, congrArg Nat.succ hnm⟩
