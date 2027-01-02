import OMAStatements.S_oeis_a202055_c2

open OMA.S_oeis_a202055_c2

private theorem noPell (b : ℕ) : ∀ a : ℕ, a ^ 2 + 1 ≠ 34 * b ^ 2 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a h
    by_cases hb : b ≤ 6
    · have ha : a ≤ 35 := by nlinarith
      interval_cases b <;> interval_cases a <;> norm_num at h
    have h1 : 204 * b ≤ 35 * a := by
      by_contra! hn
      have hh := Nat.mul_lt_mul_of_pos_right hn (show 0 < 35 * a + 204 * b by omega)
      have hs : 49 ≤ b ^ 2 := by nlinarith
      nlinarith
    have h2 : 6 * a ≤ 35 * b := by
      by_contra! hn
      have hh := Nat.mul_lt_mul_of_pos_right hn (show 0 < 6 * a + 35 * b by omega)
      nlinarith
    have h3 : 17 * b < 3 * a := by
      by_contra! hn
      have hh := Nat.mul_le_mul_right (3 * a + 17 * b) hn
      have hs : 49 ≤ b ^ 2 := by nlinarith
      nlinarith
    let a' := 35 * a - 204 * b
    let b' := 35 * b - 6 * a
    have ha' : a' + 204 * b = 35 * a := Nat.sub_add_cancel h1
    have hb' : b' + 6 * a = 35 * b := Nat.sub_add_cancel h2
    have hlt : b' < b := by omega
    apply ih b' hlt a'
    zify at h ha' hb' ⊢
    have he :
        (35 * (a : ℤ) - 204 * b) ^ 2 - 34 * (35 * (b : ℤ) - 6 * a) ^ 2 =
          (a : ℤ) ^ 2 - 34 * (b : ℤ) ^ 2 := by ring
    have ea : (a' : ℤ) = 35 * (a : ℤ) - 204 * b := by omega
    have eb : (b' : ℤ) = 35 * (b : ℤ) - 6 * a := by omega
    rw [ea, eb]
    linarith

private theorem listed34 : listed 34 := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have hb : a ≤ 6 := by nlinarith
    interval_cases a <;> norm_num at ha
  · intro p hp hd
    have hb := Nat.le_of_dvd (by decide : 0 < 34) hd
    interval_cases p <;>
      first
      | exact Or.inl (by decide)
      | exact Or.inr (by decide)
      | exact False.elim ((by decide : ¬ Nat.Prime _) hp)
      | exact False.elim ((by decide : ¬ _ ∣ (34 : ℕ)) hd)

private theorem squareDvd {a b : ℕ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a202055_c2.main) := by
  intro h
  obtain ⟨y, hy⟩ := h 34 listed34
  obtain ⟨hypos, x, d, hd, hxy, he⟩ := hy.1
  have hdiv : (54 * 34 ^ 2 : ℕ) ∣ d + 135 * 34 ^ 3 := by
    apply squareDvd
    rw [he]
    exact ⟨34 * (x + 5 * 34), by ring⟩
  obtain ⟨n, hn⟩ := hdiv
  have hns : n ^ 2 = 34 * (x + 5 * 34) := by
    rw [hn] at he
    nlinarith [he]
  have htwo : 2 ∣ n := (by decide : Nat.Prime 2).dvd_of_dvd_pow (by rw [hns]; exact ⟨17 * (x + 5 * 34), by ring⟩)
  have hseventeen : 17 ∣ n := (by decide : Nat.Prime 17).dvd_of_dvd_pow (by rw [hns]; exact ⟨2 * (x + 5 * 34), by ring⟩)
  obtain ⟨m, hm⟩ := (by decide : Nat.Coprime 2 17).mul_dvd_of_dvd_of_dvd htwo hseventeen
  change n = 34 * m at hm
  rw [hm] at hn hns
  have hmpos : 3 ≤ m := by omega
  have ha : 3 * m ≤ m ^ 2 + 1 := by nlinarith
  let A := 34 * (m ^ 2 + 1 - 3 * m)
  have hA : A + 34 * (3 * m) = 34 * (m ^ 2 + 1) := by
    dsimp [A]
    rw [← Nat.mul_add, Nat.sub_add_cancel ha]
  have hfactor : y ^ 2 = A ^ 2 * (34 * ((m + 3) ^ 2 + 1)) := by
    zify at hxy hn hns hA ⊢
    have ex : (x : ℤ) = 34 * ((m : ℤ) ^ 2 - 5) := by nlinarith
    have ed : (d : ℤ) = 27 * 34 ^ 3 * (2 * (m : ℤ) - 5) := by linarith
    have eA : (A : ℤ) = 34 * ((m : ℤ) ^ 2 + 1 - 3 * m) := by linarith
    rw [ex, ed] at hxy
    rw [eA]
    linear_combination -hxy
  have hApos : 0 < A := by
    have hh : 0 ≤ (m - 3) * m := Nat.zero_le _
    have hj : 3 * m < m ^ 2 + 1 := by nlinarith
    omega
  have hAdvd : A ∣ y := squareDvd ⟨_, hfactor⟩
  obtain ⟨v, hv⟩ := hAdvd
  have hvs : v ^ 2 = 34 * ((m + 3) ^ 2 + 1) := by
    rw [hv, mul_pow] at hfactor
    exact mul_left_cancel₀ (pow_ne_zero _ (Nat.ne_of_gt hApos)) hfactor
  have htwo' : 2 ∣ v := (by decide : Nat.Prime 2).dvd_of_dvd_pow (by rw [hvs]; exact ⟨17 * ((m + 3) ^ 2 + 1), by ring⟩)
  have hseventeen' : 17 ∣ v := (by decide : Nat.Prime 17).dvd_of_dvd_pow (by rw [hvs]; exact ⟨2 * ((m + 3) ^ 2 + 1), by ring⟩)
  obtain ⟨b, hb⟩ := (by decide : Nat.Coprime 2 17).mul_dvd_of_dvd_of_dvd htwo' hseventeen'
  change v = 34 * b at hb
  rw [hb] at hvs
  exact noPell b (m + 3) (by nlinarith)
