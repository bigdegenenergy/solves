import OMAStatements.S_mo_472734_c2
import Mathlib

open OMA.S_mo_472734_c2

private theorem pow_lower (a k : Nat) :
    a^(k+1) + (k+1)*a^k ≤ (a+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a+1) (k+1)]
    calc
      _ ≤ (a^(k+1) + (k+1)*a^k)*(a+1) := by
        rw [pow_succ a (k+1), pow_succ a k]
        calc
          _ ≤ (a^k*a*a + (k+1+1)*(a^k*a)) + (k+1)*a^k := Nat.le_add_right _ _
          _ = _ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem fac_upper (n : Nat) (hn : 0 < n) :
    fac n * 2^n ≤ 2*n^n := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => decide
    | succ k ih =>
      have h := pow_lower (k+1) k
      rw [pow_succ (k+1) k] at h
      have hh : 2*(k+1)^(k+1) ≤ (k+1+1)^(k+1) := by
        rw [pow_succ (k+1) k]
        nlinarith
      calc
        fac (k+1+1)*2^(k+1+1) =
            (fac (k+1)*2^(k+1))*(2*(k+1+1)) := by
              rw [fac, pow_succ 2 (k+1)]
              ring
        _ ≤ (2*(k+1)^(k+1))*(2*(k+1+1)) := Nat.mul_le_mul_right _ ih
        _ ≤ (k+1+1)^(k+1)*(2*(k+1+1)) := Nat.mul_le_mul_right _ hh
        _ = 2*(k+1+1)^(k+1+1) := by rw [pow_succ (k+1+1) (k+1)]; ring

theorem OMA.solution : type_of% @OMA.S_mo_472734_c2.main := by
  intro F hF n hn
  have hb := hF n hn
  have hf := Nat.mul_le_mul_left (F n * 2^n) (fac_upper n hn)
  have hc : n^n * 3^n ≤ n^n * (2 * F n * 2^n) := calc
    _ ≤ F n * fac n * 4^n := hb
    _ = (F n * 2^n) * (fac n * 2^n) := by
      rw [show (4 : Nat) = 2*2 by decide, mul_pow]
      ring
    _ ≤ (F n * 2^n) * (2*n^n) := hf
    _ = _ := by ring
  have he : 3^n ≤ 2 * F n * 2^n := by
    by_contra! ht
    have hp : 0 < n^n := pow_pos hn _
    exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_left ht hp)
  refine ⟨he, ?_⟩
  intro M hM
  by_contra! hm
  cases n with
  | zero => omega
  | succ k =>
    have hu := Nat.mul_le_mul_right (2^(k+1)) (Nat.mul_le_mul_left 2 hm)
    have hl := pow_lower 2 k
    have hs : 2*M*2^(k+1) < 2^(k+1)+(k+1)*2^k := by
      have ht : 4*M < 2+(k+1) := by omega
      have hp : 0 < (2 : Nat)^k := by positivity
      have hv := Nat.mul_lt_mul_of_pos_right ht hp
      rw [pow_succ 2 k]
      linarith
    exact (not_lt_of_ge (le_trans hl (le_trans he hu))) hs
