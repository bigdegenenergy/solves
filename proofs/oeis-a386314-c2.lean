import OMAStatements.S_oeis_a386314_c2
import Mathlib

open OMA.S_oeis_a386314_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a386314_c2.main := by
  intro t ht
  constructor
  · intro h3 n
    have htpos : 0 < t := by omega
    have hrs : t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 4 ∨
        t % 9 = 5 ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
    have hex : ∃ e : Nat, 0 < e ∧ (2^e*t) % 9 = 4 := by
      rcases hrs with h | h | h | h | h | h
      · exact ⟨2, by decide, by rw [Nat.mul_mod]; norm_num [h]⟩
      · exact ⟨1, by decide, by rw [Nat.mul_mod]; norm_num [h]⟩
      · exact ⟨6, by decide, by rw [Nat.mul_mod]; norm_num [h]⟩
      · exact ⟨3, by decide, by rw [Nat.mul_mod]; norm_num [h]⟩
      · exact ⟨4, by decide, by rw [Nat.mul_mod]; norm_num [h]⟩
      · exact ⟨5, by decide, by rw [Nat.mul_mod]; norm_num [h]⟩
    obtain ⟨e, he, hr⟩ := hex
    have hpow (k : Nat) : 64^k % 9 = 1 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ, Nat.mul_mod, ih]
    have hbound (k : Nat) : 3*k + 1 ≤ 64^k := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ]
        omega
    let m := 2^(e+6*(n+1))*t
    have hm : m = (2^e*t)*64^(n+1) := by
      dsimp [m]
      rw [pow_add, pow_mul]
      norm_num
      ac_rfl
    have hm9 : m % 9 = 4 := by
      rw [hm, Nat.mul_mod, hr, hpow]
    have hm2 : m % 2 = 0 := by
      have hsucc : e+6*(n+1) = (e+6*(n+1)-1)+1 := by omega
      dsimp [m]
      rw [hsucc, pow_succ, Nat.mul_mod, Nat.mul_mod (2^(e+6*(n+1)-1)) 2 2]
      simp
    have hmge : 3*(n+1)+1 ≤ m := by
      rw [hm]
      have hpos : 0 < 2^e*t := Nat.mul_pos (by positivity) htpos
      exact (hbound (n+1)).trans (Nat.le_mul_of_pos_left _ hpos)
    refine ⟨m / 3, by omega, ⟨by omega, by omega⟩, e+6*(n+1), by omega, ?_⟩
    change 3*(m/3)+1 = m
    omega
  · intro h h0
    obtain ⟨p, _, _, e, _, he⟩ := h 0
    have hz : (2^e*t) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
    rw [← he] at hz
    omega
