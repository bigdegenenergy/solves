import OMAStatements.S_oeis_a133058_c2
import Mathlib

open OMA.S_oeis_a133058_c2

private theorem adjacent_gcd (n : Nat) : Nat.gcd (n + 1) n = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  simp

private theorem block_step (u : Nat → Nat) (hu : follows u)
    (m : Nat) (hm : 0 < m) (he : 2 ∣ m) (h : u m = 1) :
    block u m ∧ u (m + 4) = 1 := by
  have h1 : u (m + 1) = m + 3 := by
    rw [hu m hm, h]
    simp [step]
    omega
  have h2 : u (m + 2) = 2 * (m + 3) := by
    rw [show m + 2 = (m + 1) + 1 by omega, hu (m + 1) (by omega), h1]
    unfold step
    rw [if_pos (adjacent_gcd (m + 2))]
    omega
  have h3 : u (m + 3) = 2 := by
    rw [show m + 3 = (m + 2) + 1 by omega, hu (m + 2) (by omega), h2]
    change step (2 * (m + 3)) (m + 3) = 2
    have hd : m + 3 ∣ 2 * (m + 3) := ⟨2, by omega⟩
    unfold step
    have hg := Nat.gcd_eq_right hd
    rw [if_neg (fun he => (show m + 3 ≠ 1 by omega) (hg.symm.trans he)), hg]
    exact Nat.mul_div_cancel _ (by omega)
  have h4 : u (m + 4) = 1 := by
    rw [show m + 4 = (m + 3) + 1 by omega, hu (m + 3) (by omega), h3]
    change step 2 (m + 4) = 1
    have hd : 2 ∣ m + 4 := dvd_add he (by decide)
    unfold step
    have hg := Nat.gcd_eq_left hd
    rw [if_neg (show Nat.gcd 2 (m + 4) ≠ 1 by rw [hg]; decide), hg]
  exact ⟨⟨h, h1, h2, h3⟩, h4⟩

private theorem all_blocks (u : Nat → Nat) (hu : follows u)
    (m : Nat) (hm : 0 < m) (he : 2 ∣ m) (h : u m = 1) (t : Nat) :
    block u (m + 4 * t) := by
  have one (k : Nat) : u (m + 4 * k) = 1 := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have hd : 2 ∣ m + 4 * k := dvd_add he (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) k)
      have hn := (block_step u hu (m + 4 * k) (by omega) hd ih).2
      simpa only [Nat.mul_succ, ← Nat.add_assoc] using hn
  exact (block_step u hu _ (by omega)
    (dvd_add he (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) t)) (one t)).1

private theorem segment_end (u : Nat → Nat) (hu : follows u)
    (k i : Nat) (hi : 0 < i) (h : u i = segment i k) : u (i + k) = 1 := by
  induction k generalizing i with
  | zero => simpa [OMA.S_oeis_a133058_c2.segment] using h
  | succ k ih =>
    have hd : i + 1 ∣ segment i (k + 1) := ⟨segment (i + 1) k, rfl⟩
    have hn : u (i + 1) = segment (i + 1) k := by
      rw [hu i hi, h]
      unfold step
      have hg := Nat.gcd_eq_right hd
      rw [if_neg (fun he => (show i + 1 ≠ 1 by omega) (hg.symm.trans he)), hg]
      rw [OMA.S_oeis_a133058_c2.segment, Nat.mul_comm]
      exact Nat.mul_div_cancel _ (by omega)
    have hend := ih (i + 1) (by omega) hn
    rwa [show i + (k + 1) = (i + 1) + k by omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem a_at_638 : a 638 = 1 := by decide

theorem OMA.solution : type_of% @OMA.S_oeis_a133058_c2.main := by
  refine ⟨all_blocks, ?_, ?_⟩
  · intro u hu m hm he h
    have hend := segment_end u hu (m - 1) 1 (by omega) h
    rw [show 1 + (m - 1) = m by omega] at hend
    exact all_blocks u hu m (by omega) he hend
  · have ha : follows a := by
      intro n hn
      rw [a, if_neg (by omega : n ≠ 0)]
    exact all_blocks a ha 638 (by decide) (by decide) a_at_638
