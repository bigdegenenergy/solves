import OMAStatements.S_oeis_a147802_c2
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_oeis_a147802_c2

private theorem scan_extend {a : Nat} (ha : 0 < a) (k : Nat) :
    scan a (a + k) = scan a a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change scan a (a + k + 1) = scan a a
    rw [scan, if_neg, ih]
    intro h
    have := Nat.le_of_dvd ha h.2
    omega

private theorem scan_compare {a b : Nat} (ha : ¬ 3 ∣ a) (hb : 3 ∣ b)
    (hp : ∀ p : Nat, p.Prime → p ∣ b → p = 3) (k : Nat) :
    scan (a * b) k = (if 3 ≤ k then 3 else 1) * scan a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases he : k + 1 = 3
    · have hk : k = 2 := by omega
      subst k
      have hmul : 3 ∣ a * b := Nat.dvd_mul_left_of_dvd hb a
      change (if Nat.Prime 3 ∧ 3 ∣ a * b then 3 * scan (a * b) 2 else scan (a * b) 2) =
        3 * (if Nat.Prime 3 ∧ 3 ∣ a then 3 * scan a 2 else scan a 2)
      rw [if_pos ⟨Nat.prime_three, hmul⟩, if_neg (fun h => ha h.2)]
      rw [if_neg (by decide : ¬ 3 ≤ 2), Nat.one_mul] at ih
      exact congrArg (3 * ·) ih
    · have ht : (3 ≤ k + 1) ↔ (3 ≤ k) := by omega
      have hc : ((k + 1).Prime ∧ k + 1 ∣ a * b) ↔
          ((k + 1).Prime ∧ k + 1 ∣ a) := by
        constructor
        · rintro ⟨prime, divides⟩
          exact ⟨prime, (prime.dvd_mul.mp divides).resolve_right (fun h => he (hp _ prime h))⟩
        · rintro ⟨prime, divides⟩
          exact ⟨prime, prime.dvd_mul.mpr (Or.inl divides)⟩
      simp only [scan, hc, ih, ht]
      split <;> simp [Nat.mul_left_comm]

private theorem radical_identity (n m : Nat) (hcop : Nat.Coprime m 3) (hlt : m < 3^n) :
    rad (m * (3^n - m) * 3^n) = 3 * rad (m * (3^n - m)) := by
  have hn : n ≠ 0 := by
    intro h
    subst n
    have hm : m = 0 := by simpa using hlt
    subst m
    exact (by decide : ¬ Nat.Coprime 0 3) hcop
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    subst m
    exact (by decide : ¬ Nat.Coprime 0 3) hcop
  have hpow : 3 ∣ 3^n := dvd_pow_self 3 hn
  have hnd : ¬ 3 ∣ m := Nat.prime_three.coprime_iff_not_dvd.mp hcop.symm
  have hsub : ¬ 3 ∣ 3^n - m := by
    intro hd
    have hs : (3^n - m) + m = 3^n := Nat.sub_add_cancel hlt.le
    have hadd : 3 ∣ (3^n - m) + m := by rwa [hs]
    exact hnd ((Nat.dvd_add_iff_right hd).mpr hadd)
  have hpos : 0 < m * (3^n - m) := Nat.mul_pos hm (Nat.sub_pos_of_lt hlt)
  have hpPos : 0 < (3 : Nat)^n := Nat.pow_pos (by decide)
  have hbound : 3 ≤ m * (3^n - m) * 3^n :=
    Nat.le_of_dvd (Nat.mul_pos hpos hpPos) (Nat.dvd_mul_left_of_dvd hpow _)
  have hle : m * (3^n - m) ≤ m * (3^n - m) * 3^n :=
    Nat.le_mul_of_pos_right _ hpPos
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  unfold rad
  rw [scan_compare (Nat.prime_three.not_dvd_mul hnd hsub) hpow
    (fun p hp hd => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hd)),
    if_pos hbound, hk, scan_extend hpos]

theorem OMA.solution : type_of% @OMA.S_oeis_a147802_c2.main := by
  refine ⟨radical_identity, ?_⟩
  intro n m
  unfold minimal
  constructor <;> rintro ⟨hcop, hlt, hmin⟩ <;> refine ⟨hcop, hlt, ?_⟩ <;>
    intro j hc hj
  · dsimp only
    rw [radical_identity n m hcop hlt, radical_identity n j hc hj]
    exact Nat.mul_le_mul_left _ (hmin j hc hj)
  · have h := hmin j hc hj
    dsimp only at h ⊢
    rw [radical_identity n m hcop hlt, radical_identity n j hc hj] at h
    omega
