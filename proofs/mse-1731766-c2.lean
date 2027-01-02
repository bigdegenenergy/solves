import OMAStatements.S_mse_1731766_c2

open OMA.S_mse_1731766_c2

private theorem scaledGap (a d n : ℕ) (hd : 0 < d) :
    let x : ℝ := (a : ℝ) * n / d
    (d : ℝ) * |x - round x| =
      (|(a : ℤ) * n - (d : ℤ) * round x| : ℤ) := by
  dsimp only
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  push_cast
  rw [← abs_of_pos hdR, ← abs_mul, abs_of_pos hdR]
  congr 1
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mse_1731766_c2.main := by
  constructor
  · intro k hk m hm j
    let d := otherGcd m j
    let a := m j
    have hj : j ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j
    have hd : 0 < d := by
      have hc : 1 < (Finset.univ : Finset (Fin k)).card := by simpa using (show 1 < k by omega)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj]; omega :
        0 < ((Finset.univ : Finset (Fin k)).erase j).card)
      have hdiv : d ∣ m i := Finset.gcd_dvd hi
      by_contra! h
      have hz : d = 0 := by omega
      rw [hz, zero_dvd_iff] at hdiv
      exact (Nat.ne_of_gt (hm.2.1 i)) hdiv
    have hcop : Nat.gcd a d = 1 := by
      have he := Finset.gcd_insert (f := m) (s := Finset.univ.erase j) (b := j)
      rw [Finset.insert_erase hj, hm.2.2] at he
      exact he.symm
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    change (∃ n : ℕ, 0 < n ∧ 1 / (k : ℝ) < gap m j n) ↔ d < k * (d / 2)
    constructor
    · rintro ⟨n, _, hn⟩
      let x : ℝ := (a : ℝ) * n / d
      let z : ℤ := |(a : ℤ) * n - (d : ℤ) * round x|
      have hz : (d : ℝ) * |x - round x| = (z : ℝ) := scaledGap a d n hd
      have hb : |x - round x| ≤ 1 / 2 := abs_sub_round x
      have h2 : 2 * z ≤ (d : ℤ) := by
        have h := mul_le_mul_of_nonneg_left hb hdR.le
        rw [hz] at h
        exact_mod_cast (show (2 : ℝ) * z ≤ d by linarith)
      have hhalf : z ≤ ((d / 2 : ℕ) : ℤ) := by omega
      have hhalfR : (z : ℝ) ≤ (↑(d / 2 : ℕ) : ℝ) := by
        simpa only [Int.cast_natCast] using (Int.cast_le.mpr hhalf : (z : ℝ) ≤ (((d / 2 : ℕ) : ℤ) : ℝ))
      change 1 / (k : ℝ) < |x - round x| at hn
      have h := (div_lt_iff₀ hkR).mp hn
      have ht : (d : ℝ) < (z : ℝ) * k := by
        have hh := mul_lt_mul_of_pos_left h hdR
        rwa [mul_one, ← mul_assoc, hz] at hh
      exact_mod_cast (show (d : ℝ) < (k : ℝ) * (↑(d / 2 : ℕ) : ℝ) by
        rw [mul_comm]
        exact ht.trans_le (mul_le_mul_of_nonneg_right hhalfR hkR.le))
    · intro h
      let r : ℕ := d / 2
      let t : ℤ := Nat.gcdA a d * (r : ℤ)
      let n : ℕ := (t % (d : ℤ)).toNat + d
      have hdi : (0 : ℤ) < d := by exact_mod_cast hd
      have hn : (n : ℤ) = t % (d : ℤ) + d := by
        simp [n, Int.toNat_of_nonneg (Int.emod_nonneg _ hdi.ne')]
      have hb := Nat.gcd_eq_gcd_ab a d
      rw [hcop] at hb
      push_cast at hb
      let q : ℤ := (a : ℤ) * (1 - t / (d : ℤ)) - Nat.gcdB a d * r
      have he : (a : ℤ) * n = (d : ℤ) * q + r := by
        rw [hn]
        have hx := Int.emod_add_mul_ediv t (d : ℤ)
        have hbn := congrArg (fun y : ℤ => y * (r : ℤ)) hb
        dsimp [q]
        dsimp [t] at hx
        linear_combination (a : ℤ) * hx - hbn
      refine ⟨n, by dsimp [n]; omega, ?_⟩
      let x : ℝ := (a : ℝ) * n / d
      let w : ℤ := (a : ℤ) * n - (d : ℤ) * round x
      have hz : (d : ℝ) * |x - round x| = (|w| : ℤ) := scaledGap a d n hd
      have hw : (r : ℤ) ≤ |w| := by
        dsimp only [w]
        rw [he]
        by_cases hq : round x ≤ q
        · have hh := mul_le_mul_of_nonneg_left hq hdi.le
          exact le_trans (by linarith) (le_abs_self _)
        · have hh := mul_le_mul_of_nonneg_left (show q + 1 ≤ round x by omega) hdi.le
          rw [mul_add, mul_one] at hh
          have hr : 2 * (r : ℤ) ≤ (d : ℤ) := by dsimp [r]; omega
          exact le_trans (by linarith) (neg_le_abs _)
      have hwR : (r : ℝ) ≤ (↑(|w| : ℤ) : ℝ) := by exact_mod_cast hw
      have hh : (d : ℝ) < (k : ℝ) * (r : ℝ) := by exact_mod_cast h
      change 1 / (k : ℝ) < |x - round x|
      apply (div_lt_iff₀ hkR).mpr
      by_contra! hn'
      have hn'' := mul_le_mul_of_nonneg_left hn' hdR.le
      rw [← mul_assoc, hz, mul_one] at hn''
      have hw' := mul_le_mul_of_nonneg_right hwR hkR.le
      linarith
  · intro h
    let m : Fin 2 → ℕ := fun i => i.val + 1
    have hm : admissible m := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        apply Fin.ext
        dsimp [m] at hij
        omega
      · intro i
        dsimp [m]
        omega
      · have hdiv : Finset.univ.gcd m ∣ 1 :=
          Finset.gcd_dvd (Finset.mem_univ (0 : Fin 2))
        exact Nat.dvd_one.mp hdiv
    obtain ⟨n, _, hn⟩ := h 2 (by decide) m hm 0
    exact (not_lt_of_ge (abs_sub_round _)) hn
