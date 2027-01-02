import OMAStatements.S_mo_126366_c2

open OMA.S_mo_126366_c2

private theorem ladderCount (n a e : ℕ) :
    (ladder n a e).2 = if e = 0 then 0 else Nat.log 2 e + 1 := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [ladder]
    split
    · rename_i h
      simp [h]
    · rename_i h
      have hrec := ih (e / 2) (by omega)
      split <;> simp only [hrec, if_neg h]
      all_goals
        by_cases he : e / 2 = 0
        · have : e = 1 := by omega
          simp [this]
        · rw [if_neg he, Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ e)]

private theorem mrCount (n : ℕ) (bs : List (Fin (n - 3))) (hn : 5 ≤ n) :
    (millerRabin n bs).2 = bs.length * Nat.log 2 n := by
  induction bs with
  | nil => simp [millerRabin]
  | cons a bs ih =>
    simp only [millerRabin, ladderCount, if_neg (by omega : n / 2 ≠ 0), ih,
      List.length_cons, Nat.succ_mul]
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ n)]
    omega

private theorem loopGt (n i m k : ℕ) :
    k < (trialLoop n i m).2 ↔ k < m ∧
      ∀ j < k, ¬ (2 * (i + j) + 3) ∣ n := by
  induction m generalizing i k with
  | zero => simp [trialLoop]
  | succ m ih =>
    cases k with
    | zero => simp [trialLoop]; split <;> simp
    | succ k =>
      rw [trialLoop]
      split
      · rename_i h
        refine ⟨fun h => by omega, fun ⟨_, hs⟩ => ?_⟩
        exfalso
        exact hs 0 (by omega) (by simpa [Nat.dvd_iff_mod_eq_zero] using h)
      · rename_i h
        simp only [Nat.add_lt_add_iff_right, ih]
        constructor
        · rintro ⟨hk, hs⟩
          refine ⟨by omega, ?_⟩
          intro j hj
          cases j with
          | zero => simpa [Nat.dvd_iff_mod_eq_zero] using h
          | succ j =>
            convert hs j (by omega) using 2 <;> omega
        · rintro ⟨hk, hs⟩
          refine ⟨by omega, fun j hj => ?_⟩
          convert hs (j + 1) (by omega) using 2 <;> omega

private theorem trialGt (n k : ℕ) :
    k < (trial n).2 ↔ (2 * k + 3) ^ 2 ≤ n ∧ survives n k := by
  rw [trial, loopGt, survives, pow_two, ← Nat.le_sqrt]
  simp only [Nat.zero_add]
  constructor <;> rintro ⟨h, hs⟩ <;> exact ⟨by omega, hs⟩

private theorem primeSurvives (n k : ℕ) (hp : n.Prime)
    (hk : (2 * k + 3) ^ 2 ≤ n) : survives n k := by
  intro i hi hd
  have h := (Nat.dvd_prime hp).mp hd
  have hlt : 2 * i + 3 < n := by nlinarith
  omega

private theorem primeGt (n k : ℕ) (hp : n.Prime) :
    k < (trial n).2 ↔ (2 * k + 3) ^ 2 ≤ n :=
  (trialGt n k).trans ⟨And.left, fun h => ⟨h, primeSurvives n k hp h⟩⟩

private theorem concrete (n : ℕ) (hn : 5 ≤ n) :
    ((64 * Nat.log 2 n + 1) ^ 2 ≤ n ↔ 1640961 ≤ n) ∧
    ((64 * Nat.log 2 n + 3) ^ 2 ≤ n ↔ 1646089 ≤ n) := by
  let l := Nat.log 2 n
  have low : 2 ^ l ≤ n := Nat.pow_log_le_self 2 (by omega)
  have high : n < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide) n
  change ((64 * l + 1) ^ 2 ≤ n ↔ _) ∧ ((64 * l + 3) ^ 2 ≤ n ↔ _)
  by_cases hl : l ≤ 20
  · interval_cases l <;> norm_num at low high ⊢ <;> omega
  · have bound (t : ℕ) : (64 * (21 + t) + 3) ^ 2 ≤ 2 ^ (21 + t) := by
      induction t with
      | zero => decide
      | succ t ih =>
        rw [show 21 + (t + 1) = (21 + t) + 1 by omega, pow_succ]
        calc
          _ ≤ (64 * (21 + t) + 3) ^ 2 * 2 := by
            nlinarith only [Nat.zero_le t, Nat.zero_le (t ^ 2)]
          _ ≤ _ := Nat.mul_le_mul_right 2 ih
    have h := bound (l - 21)
    rw [show 21 + (l - 21) = l by omega] at h
    have hlbase : (64 * 21 + 3 : ℕ) ^ 2 ≤ (64 * l + 3) ^ 2 :=
      Nat.pow_le_pow_left (by omega) _
    have hn' : 1646089 ≤ n := by
      have hh := hlbase.trans (h.trans low)
      norm_num at hh
      omega
    have h' : (64 * l + 1) ^ 2 ≤ n :=
      (Nat.pow_le_pow_left (by omega) 2).trans (h.trans low)
    simp [hn', h', h.trans low, show 1640961 ≤ n by omega]

private theorem fourth (t : ℕ) : (16 + t) ^ 4 ≤ 2 ^ (16 + t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 16 + (t + 1) = (16 + t) + 1 by omega, pow_succ]
    calc
      _ ≤ (16 + t) ^ 4 * 2 := by
        nlinarith only [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3),
          Nat.zero_le (t ^ 4)]
      _ ≤ _ := Nat.mul_le_mul_right 2 ih

theorem OMA.solution : type_of% @OMA.S_mo_126366_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn _ bs _ setup bit divTime _ hd
    rw [mrTime, mrCount n bs hn, Nat.mul_comm divTime (trial n).2, ← Nat.div_lt_iff_lt_mul hd]
    exact trialGt n _
  · intro n hn _ bs hb
    rw [mrTime, mrCount n bs hn, hb]
    simp only [Nat.zero_mul, Nat.zero_add, ← Nat.mul_assoc]
    obtain ⟨c1, c2⟩ := concrete n hn
    let k := 32 * Nat.log 2 n
    change (n < 1640961 → (trial n).2 < k) ∧
      (k < (trial n).2 ↔ 1646089 ≤ n ∧ survives n k) ∧ _
    have hk : 0 < k := by
      have := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2 ^ 1 ≤ n by omega)
      dsimp [k]
      omega
    have e1 : 2 * (k - 1) + 3 = 64 * Nat.log 2 n + 1 := by dsimp [k] at *; omega
    have e2 : 2 * k + 3 = 64 * Nat.log 2 n + 3 := by dsimp [k]; omega
    have lower : k - 1 < (trial n).2 ↔ _ := trialGt n (k - 1)
    rw [e1, c1] at lower
    have upper := trialGt n k
    rw [e2, c2] at upper
    refine ⟨fun h => ?_, upper, fun hp => ?_⟩
    · by_contra h'
      exact (by omega : ¬ 1640961 ≤ n) (lower.mp (by omega)).1
    · have pl := primeGt n (k - 1) hp
      have pu := primeGt n k hp
      rw [e1, c1] at pl
      rw [e2, c2] at pu
      exact ⟨by omega, by omega, pu⟩
  · intro rounds setup bit divTime hr hb hd bound
    let A := setup * rounds
    let B := bit * rounds
    let L := 16 + (2 * A + 2 * B + 3 + divTime)
    obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (bound + 2 ^ L)
    have hpowp : 2 ^ L ≤ p := le_trans (Nat.le_add_left _ _) hpbound
    have hp9 : 9 ≤ p := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ L by dsimp [L]; omega)
      norm_num at this
      omega
    have hp5 : 5 ≤ p := by omega
    have hop : Odd p := hp.odd_of_ne_two (by omega)
    have hmod : p % 3 ≠ 0 := by
      intro h
      have h' := (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h : 3 ∣ p)
      omega
    let n := if p % 3 = 1 then p + 2 else p + 4
    have hpn : p < n ∧ n ≤ p + 4 ∧ Odd n ∧ 3 ∣ n := by
      obtain ⟨j, hj⟩ := hop
      dsimp [n]
      split <;> rename_i hh
      · exact ⟨by omega, by omega, ⟨j + 1, by omega⟩, Nat.dvd_iff_mod_eq_zero.mpr (by omega)⟩
      · exact ⟨by omega, by omega, ⟨j + 2, by omega⟩, Nat.dvd_iff_mod_eq_zero.mpr (by omega)⟩
    obtain ⟨hlt, hclose, hon, hdn⟩ := hpn
    refine ⟨p, n, le_trans (Nat.le_add_right _ _) hpbound, hp5, hlt, hclose, hop, hp, hon, hdn, ?_, ?_⟩
    · intro bs hbs
      rw [mrTime, mrCount p bs hp5, hbs, ← Nat.mul_assoc]
      change A + B * Nat.log 2 p < divTime * (trial p).2
      let l := Nat.log 2 p
      have hl : L ≤ l := Nat.le_log_of_pow_le (by decide) hpowp
      have h4 := fourth (l - 16)
      rw [show 16 + (l - 16) = l by dsimp [L] at hl; omega] at h4
      have hscale : 2 * (A + B * l) + 3 ≤ l ^ 2 := by
        dsimp [L] at hl
        have hh := Nat.mul_le_mul_right l (show 2 * A + 2 * B + 3 ≤ l by omega)
        have hh' := Nat.mul_le_mul_left (2 * A + 3) (show 1 ≤ l by omega)
        nlinarith
      have hs := Nat.pow_le_pow_left hscale 2
      have ht : A + B * l < (trial p).2 := (primeGt p _ hp).2 (by
        have hpow : 2 ^ l ≤ p := Nat.pow_log_le_self 2 (by omega)
        nlinarith only [hs, h4, hpow])
      exact ht.trans_le (by simpa using Nat.mul_le_mul_right (trial p).2 hd)
    · intro bs hbs
      have hn5 : 5 ≤ n := by omega
      have ht : (trial n).2 = 1 := by
        have hpos := (trialGt n 0).2 ⟨by norm_num; omega, by simp [survives]⟩
        have hle : ¬ 1 < (trial n).2 := fun h => (trialGt n 1).mp h |>.2 0 (by decide) (by simpa using hdn)
        omega
      rw [ht, Nat.mul_one, mrTime, mrCount n bs hn5, hbs, ← Nat.mul_assoc]
      have hl : L ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (hpowp.trans hlt.le)
      have hB : 1 ≤ bit * rounds := Nat.mul_pos hb hr
      have hmul := Nat.mul_le_mul_right (Nat.log 2 n) hB
      dsimp [L] at hl
      omega
