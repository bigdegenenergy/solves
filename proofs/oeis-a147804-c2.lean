import OMAStatements.S_oeis_a147804_c2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open OMA.S_oeis_a147804_c2

private theorem through_stable {x k : Nat} (hx : 0 < x) (hk : x ≤ k) :
    through x k = through x x := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : x = k + 1
    · simpa [he]
    · have hlt : x < k + 1 := by omega
      have hn : ¬ (k + 1) ∣ x := fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hx hd)
      rw [through, if_neg (fun h => hn h.2), one_mul, ih (by omega)]

private theorem through_power (a n : Nat) (hn : 0 < n) (ha : ¬ 7 ∣ a) (k : Nat) :
    through (a * 7^n) k = (if 7 ≤ k then 7 else 1) * through a k := by
  have h7 : Nat.Prime 7 := by decide
  induction k with
  | zero => simp [through]
  | succ k ih =>
    have hp : Nat.Prime (k + 1) ∧ (k + 1) ∣ a * 7^n ↔
        (Nat.Prime (k + 1) ∧ (k + 1) ∣ a) ∨ k + 1 = 7 := by
      constructor
      · rintro ⟨hq, hd⟩
        rcases hq.dvd_mul.mp hd with hd | hd
        · exact Or.inl ⟨hq, hd⟩
        · exact Or.inr (Nat.prime_dvd_prime_iff_eq hq h7 |>.mp (hq.dvd_of_dvd_pow hd))
      · rintro (⟨hq, hd⟩ | he)
        · exact ⟨hq, dvd_mul_of_dvd_left hd _⟩
        · rw [he]
          exact ⟨h7, dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega : n ≠ 0)) _⟩
    rw [through, through, ih]
    by_cases he : k + 1 = 7
    · have hk : ¬ 7 ≤ k := by omega
      have hs : 7 ≤ k + 1 := by omega
      have hf : ¬ (Nat.Prime (k + 1) ∧ (k + 1) ∣ a) := by
        rw [he]
        exact fun h => ha h.2
      rw [if_pos (hp.mpr (Or.inr he)), if_neg hf, if_pos hs, if_neg hk]
      rw [he]
    · have hs : (7 ≤ k + 1) ↔ 7 ≤ k := by omega
      simp only [hp, he, or_false, hs]
      ac_rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a147804_c2.main := by
  intro n m hn hm hlt hc
  have he : m + (7^n - m) = 7^n := by omega
  have hcp : Nat.Coprime m (7^n) := hc.pow_right n
  have hcomp : Nat.Coprime m (7^n - m) := by
    change Nat.gcd m (7^n - m) = 1
    apply Nat.dvd_one.mp
    rw [← hcp.gcd_eq_one]
    have hd : Nat.gcd m (7^n - m) ∣ m + (7^n - m) :=
      Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rw [he] at hd
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd
  refine ⟨hcomp, ?_⟩
  have h7 : Nat.Prime 7 := by decide
  have hpow : 7 ∣ 7^n := dvd_pow_self 7 (by omega : n ≠ 0)
  have hm7 : ¬ 7 ∣ m := by
    intro hd
    have hg := Nat.dvd_gcd hd (dvd_refl 7)
    rw [hc.gcd_eq_one] at hg
    norm_num at hg
  have ha : ¬ 7 ∣ m * (7^n - m) := by
    intro hd
    rcases h7.dvd_mul.mp hd with hd | hd
    · exact hm7 hd
    · apply hm7
      have ht := Nat.dvd_sub hpow hd
      rwa [Nat.sub_sub_self (Nat.le_of_lt hlt)] at ht
  have hpos : 0 < m * (7^n - m) := Nat.mul_pos hm (by omega)
  have hbound : m * (7^n - m) ≤ m * (7^n - m) * 7^n := by
    have hp : 0 < (7 : Nat)^n := by positivity
    simpa using Nat.mul_le_mul_left (m * (7^n - m)) hp
  have hseven : 7 ≤ m * (7^n - m) * 7^n := by
    apply Nat.le_of_dvd (by positivity)
    exact dvd_mul_of_dvd_right hpow _
  unfold rad
  rw [through_power _ n hn ha, if_pos hseven, through_stable hpos hbound]
