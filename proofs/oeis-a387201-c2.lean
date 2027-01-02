import OMAStatements.S_oeis_a387201_c2
import Mathlib

open OMA.S_oeis_a387201_c2

private theorem prime_of_natPrime {p : Nat} (hp : Nat.Prime p) : prime p :=
  ⟨hp.one_lt, fun d hd => (Nat.dvd_prime hp).mp hd⟩

private theorem exclude_divisor {k d : Nat} (ht : twin k)
    (hd : 1 < d) (hlt : d < 31)
    (h : center k % d = 1 ∨ center k % d = d - 1) : False := by
  have hpos : 0 < 3 ^ k := pow_pos (by decide) _
  have hc : 32 ≤ center k := by
    unfold center
    omega
  rcases h with h | h
  · have hz : (center k - 1) % d = 0 := by
      have he : center k = (center k - 1) + 1 := by omega
      have hr : (center k - 1) % d < d := Nat.mod_lt _ (by omega)
      conv at h => lhs; rw [he, Nat.add_mod]
      rw [Nat.mod_eq_of_lt hd] at h
      by_cases ht' : (center k - 1) % d + 1 < d
      · rw [Nat.mod_eq_of_lt ht'] at h
        omega
      · have he' : (center k - 1) % d + 1 = d := by omega
        rw [he', Nat.mod_self] at h
        omega
    rcases ht.1.2 d (Nat.dvd_of_mod_eq_zero hz) with he | he <;> omega
  · have hz : (center k + 1) % d = 0 := by
      rw [Nat.add_mod, h, Nat.mod_eq_of_lt hd, Nat.sub_add_cancel (by omega : 1 ≤ d),
        Nat.mod_self]
    rcases ht.2.2 d (Nat.dvd_of_mod_eq_zero hz) with he | he <;> omega

private theorem zmod_center {d k : Nat} :
    (center k : ZMod d) = 32 * 3 ^ k := by
  simp [center]

private theorem mod_of_cast {d n r : Nat} [NeZero d]
    (h : (n : ZMod d) = (r : ZMod d)) (hr : r < d) : n % d = r := by
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr] using hv

theorem OMA.solution : type_of% @OMA.S_oeis_a387201_c2.main := by
  refine ⟨rfl, ⟨prime_of_natPrime (by norm_num [center]), ?_⟩, ?_⟩
  · exact prime_of_natPrime (by norm_num [center])
  intro k ht
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    have hk : k = 4 * (k / 4) + k % 4 := by omega
    have hr : k % 4 = 1 ∨ k % 4 = 3 := by omega
    apply exclude_divisor ht (d := 5) (by decide) (by decide)
    have hp : (3 : ZMod 5) ^ 4 = 1 := by decide
    have he := zmod_center (d := 5) (k := k)
    conv at he => rhs; rw [hk]
    rw [pow_add, pow_mul, hp, one_pow, one_mul] at he
    rcases hr with hr | hr
    · rw [hr] at he
      left
      apply mod_of_cast _ (by decide : 1 < 5)
      rw [he]
      decide
    · rw [hr] at he
      right
      apply mod_of_cast _ (by decide : 4 < 5)
      rw [he]
      decide
  · intro hn
    have hk : k = 6 * (k / 6) + k % 6 := by omega
    have hr : k % 6 = 2 ∨ k % 6 = 5 := by omega
    apply exclude_divisor ht (d := 7) (by decide) (by decide)
    have hp : (3 : ZMod 7) ^ 6 = 1 := by decide
    have he := zmod_center (d := 7) (k := k)
    conv at he => rhs; rw [hk]
    rw [pow_add, pow_mul, hp, one_pow, one_mul] at he
    rcases hr with hr | hr
    · rw [hr] at he
      left
      apply mod_of_cast _ (by decide : 1 < 7)
      rw [he]
      decide
    · rw [hr] at he
      right
      apply mod_of_cast _ (by decide : 6 < 7)
      rw [he]
      decide
  · intro hn
    have hk : k = 5 * (k / 5) := by omega
    apply exclude_divisor ht (d := 11) (by decide) (by decide)
    right
    have hp : (3 : ZMod 11) ^ 5 = 1 := by decide
    have he := zmod_center (d := 11) (k := k)
    conv at he => rhs; rw [hk]
    rw [pow_mul, hp, one_pow, mul_one] at he
    apply mod_of_cast _ (by decide : 10 < 11)
    rw [he]
    decide
