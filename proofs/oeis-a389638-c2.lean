import OMAStatements.S_oeis_a389638_c2
import Mathlib

open OMA.S_oeis_a389638_c2

private theorem test_iff (p : Nat) : primeTest p = true ↔ prime p := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, prime]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun d hd => ?_⟩
    have hle := Nat.le_of_dvd (by omega : 0 < p) hd
    by_cases he : d = p
    · exact Or.inr he
    · exact Or.inl (h d (by omega) hd)
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun d hlt hd => (h d hd).resolve_right (Nat.ne_of_lt hlt)⟩

private theorem squares_iff (n x : Nat) :
    x ∈ squares n ↔ ∃ p : Nat,
      (p ≤ n ∧ prime p) ∧ ∃ q : Nat, (q ≤ n ∧ prime q) ∧ p^2 + q^2 = x := by
  simp only [squares, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, test_iff, Nat.lt_succ_iff]

private theorem square_bound (p : Nat) : p ≤ p^2 := by
  cases p with
  | zero => simp
  | succ p =>
    rw [pow_two]
    simpa using Nat.mul_le_mul_left (p+1) (Nat.succ_le_succ (Nat.zero_le p))

private theorem member_iff (k : Nat) : member k = true ↔ represented k := by
  simp only [member, List.any_eq_true, decide_eq_true_eq, squares_iff, represented]
  constructor
  · rintro ⟨x, ⟨p, ⟨_, hp⟩, q, ⟨_, hq⟩, rfl⟩,
      y, ⟨r, ⟨_, hr⟩, s, ⟨_, hs⟩, rfl⟩, h⟩
    exact ⟨p, q, r, s, hp, hq, hr, hs, by omega⟩
  · rintro ⟨p, q, r, s, hp, hq, hr, hs, h⟩
    have bp := square_bound p
    have bq := square_bound q
    have br := square_bound r
    have bs := square_bound s
    exact ⟨_, ⟨p, ⟨by omega, hp⟩, q, ⟨by omega, hq⟩, rfl⟩,
      _, ⟨r, ⟨by omega, hr⟩, s, ⟨by omega, hs⟩, rfl⟩, by omega⟩

private theorem prime_square (p : Nat) (hp : prime p) :
    p = 2 ∨ p^2 % 8 = 1 := by
  by_cases he : 2 ∣ p
  · exact Or.inl ((hp.2 2 he).resolve_left (by decide)).symm
  · right
    have hm : p % 2 ≠ 0 := fun h => he (Nat.dvd_of_mod_eq_zero h)
    have hmod : p % 8 % 2 = p % 2 := by omega
    have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases h with h | h | h | h <;> rw [h] <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a389638_c2.main := by
  refine ⟨member_iff, ?_⟩
  intro k h
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hsum⟩ := h
  rcases prime_square p hp with rfl | hp'
  · rcases prime_square q hq with rfl | hq' <;>
      rcases prime_square r hr with rfl | hr' <;>
      rcases prime_square s hs with rfl | hs' <;>
      norm_num at hsum <;> omega
  · rcases prime_square q hq with rfl | hq' <;>
      rcases prime_square r hr with rfl | hr' <;>
      rcases prime_square s hs with rfl | hs' <;>
      norm_num at hsum <;> omega
