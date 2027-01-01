import OMAStatements.S_oeis_a299641_c2

open OMA.S_oeis_a299641_c2
open PowerSeries

private def cut (n : ℕ) : ℕ :=
  17 * (n / 4) + 4 * (n % 4) + if n % 4 = 3 then 1 else 0

private def inv (n : ℕ) : Prop :=
  (∀ i < n, 17 * i + 9 ≤ e i ∧ e i ≤ 17 * i + 12) ∧
  ∀ x, x ∈ placed n ↔ (0 < x ∧ x ≤ cut n) ∨ ∃ i < n, e i = x

private theorem row (n : ℕ) (hn : inv n) : d n = cut (n + 1) ∧ inv (n + 1) := by
  let L := cut n
  let U := cut (n + 1)
  let k := n / 4
  let h := e k
  let p (j : ℕ) := if n % 4 = 2 ∧ h ≤ L + j then L + j + 1 else L + j
  have hh : n % 4 = 2 → 17 * k + 9 ≤ h ∧ h ≤ 17 * k + 12 := by
    intro hr
    exact hn.1 k (by dsimp [k]; omega)
  have loc :
      (n % 4 = 0 ∧ L = 17 * k ∧ U = 17 * k + 4) ∨
      (n % 4 = 1 ∧ L = 17 * k + 4 ∧ U = 17 * k + 8) ∨
      (n % 4 = 2 ∧ L = 17 * k + 8 ∧ U = 17 * k + 13) ∨
      (n % 4 = 3 ∧ L = 17 * k + 13 ∧ U = 17 * k + 17) := by
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    dsimp [L, U, k, cut]
    rcases hr with h0 | h1 | h2 | h3
    · have hq : (n + 1) / 4 = n / 4 := by omega
      have hm : (n + 1) % 4 = 1 := by omega
      simp [h0, hq, hm]
    · have hq : (n + 1) / 4 = n / 4 := by omega
      have hm : (n + 1) % 4 = 2 := by omega
      simp [h1, hq, hm]
    · have hq : (n + 1) / 4 = n / 4 := by omega
      have hm : (n + 1) % 4 = 3 := by omega
      simp [h2, hq, hm]
    · have hq : (n + 1) / 4 = n / 4 + 1 := by omega
      have hm : (n + 1) % 4 = 0 := by omega
      simp [h3, hq, hm, Nat.mul_add]
  have hs (x : ℕ) (hl : L < x) (hu : x ≤ U) :
      x ∈ placed n ↔ n % 4 = 2 ∧ x = h := by
    constructor
    · intro hx
      rcases (hn.2 x).mp hx with low | ⟨i, hi, rfl⟩
      · exact (not_lt_of_ge low.2 hl).elim
      have he := hn.1 i hi
      have hi' : i = k ∧ n % 4 = 2 := by
        clear_value L U k
        rcases loc with ⟨hr, hl', hu'⟩ | ⟨hr, hl', hu'⟩ |
          ⟨hr, hl', hu'⟩ | ⟨hr, hl', hu'⟩ <;>
          rcases lt_trichotomy i k with hi' | hi' | hi' <;> omega
      exact ⟨hi'.2, by rw [hi'.1]⟩
    · rintro ⟨hr, rfl⟩
      exact (hn.2 h).mpr (Or.inr ⟨k, by dsimp [k]; omega, rfl⟩)
  have hp (x : ℕ) (hx : 0 < x) (hu : x ≤ U) :
      x ∉ placed n ↔ x = p 1 ∨ x = p 2 ∨ x = p 3 ∨ x = p 4 := by
    by_cases hl : L < x
    · rw [hs x hl hu]
      unfold p
      clear_value L U k h
      rcases loc with ⟨hr, hl', hu'⟩ | ⟨hr, hl', hu'⟩ |
        ⟨hr, hl', hu'⟩ | ⟨hr, hl', hu'⟩
      · simp [hr] <;> omega
      · simp [hr] <;> omega
      · obtain ⟨ha, hb⟩ := hh hr
        simp only [hr, true_and]
        split_ifs <;> omega
      · simp [hr] <;> omega
    · have hx' : x ≤ L := Nat.le_of_not_gt hl
      have hm := (hn.2 x).mpr (Or.inl ⟨hx, hx'⟩)
      have pgt (j : ℕ) (hj : 0 < j) : L < p j := by
        unfold p
        split_ifs <;> omega
      have h1 := pgt 1 (by decide)
      have h2 := pgt 2 (by decide)
      have h3 := pgt 3 (by decide)
      have h4 := pgt 4 (by decide)
      constructor
      · exact fun hh' => (hh' hm).elim
      · intro hd
        omega
  have hdist : 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 3 ∧ p 3 < p 4 := by
    unfold p
    clear_value L h
    split_ifs <;> omega
  have hend : p 4 = U := by
    unfold p
    clear_value L U k h
    rcases loc with ⟨hr, hl', hu'⟩ | ⟨hr, hl', hu'⟩ |
      ⟨hr, hl', hu'⟩ | ⟨hr, hl', hu'⟩
    · simp only [hr, Nat.reduceEqDiff, false_and, if_false]
      omega
    · simp only [hr, Nat.reduceEqDiff, false_and, if_false]
      omega
    · obtain ⟨ha, hb⟩ := hh hr
      simp only [hr, true_and]
      split_ifs <;> omega
    · simp only [hr, Nat.reduceEqDiff, false_and, if_false]
      omega
  have pick (S : Finset ℕ) (y : ℕ) (hy : 0 < y)
      (hy' : y ∉ S) (hm : ∀ x, 0 < x → x < y → x ∈ S) : leastNew S = y := by
    unfold leastNew
    have hyMem : y ∈ {x : ℕ | 0 < x ∧ x ∉ S} := ⟨hy, hy'⟩
    apply le_antisymm (csInf_le (OrderBot.bddBelow _) hyMem)
    apply le_csInf ⟨y, hyMem⟩
    intro x hx
    change 0 < x ∧ x ∉ S at hx
    exact le_of_not_gt fun hlt => hx.2 (hm x hx.1 hlt)
  have hh1 : a n = p 1 := by
    change leastNew (placed n) = _
    refine pick _ _ (by omega) ?_ ?_
    · exact (hp _ (by omega) (by omega)).mpr (by omega)
    · intro x hx hlt
      by_contra hm
      have := (hp x hx (by omega)).mp hm
      omega
  have hh2 : b n = p 2 := by
    change leastNew (insert (a n) (placed n)) = _
    rw [hh1]
    refine pick _ _ (by omega) ?_ ?_
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, (hp _ (by omega) (by omega)).mpr (by omega)⟩
    · intro x hx hlt
      simp only [Finset.mem_insert]
      by_cases hm : x ∈ placed n
      · exact Or.inr hm
      · have := (hp x hx (by omega)).mp hm
        omega
  have hh3 : c n = p 3 := by
    change leastNew (insert (b n) (insert (a n) (placed n))) = _
    rw [hh2, hh1]
    refine pick _ _ (by omega) ?_ ?_
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, by omega, (hp _ (by omega) (by omega)).mpr (by omega)⟩
    · intro x hx hlt
      simp only [Finset.mem_insert]
      by_cases hm : x ∈ placed n
      · exact Or.inr (Or.inr hm)
      · have := (hp x hx (by omega)).mp hm
        omega
  have hh4 : d n = p 4 := by
    change leastNew (insert (c n) (insert (b n) (insert (a n) (placed n)))) = _
    rw [hh3, hh2, hh1]
    refine pick _ _ (by omega) ?_ ?_
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, by omega, by omega, (hp _ (by omega) (by omega)).mpr (by omega)⟩
    · intro x hx hlt
      simp only [Finset.mem_insert]
      by_cases hm : x ∈ placed n
      · exact Or.inr (Or.inr (Or.inr hm))
      · have := (hp x hx (by omega)).mp hm
        omega
  have he : 17 * n + 9 ≤ e n ∧ e n ≤ 17 * n + 12 := by
    rw [e, hh1, hh2, hh3, hh4]
    unfold p
    have nk : n = 4 * k + n % 4 := by dsimp [k]; omega
    clear_value L U k h
    rcases loc with ⟨hr, hl', hu'⟩ | ⟨hr, hl', hu'⟩ |
      ⟨hr, hl', hu'⟩ | ⟨hr, hl', hu'⟩
    · simp only [hr, Nat.reduceEqDiff, false_and, if_false]
      omega
    · simp only [hr, Nat.reduceEqDiff, false_and, if_false]
      omega
    · obtain ⟨ha, hb⟩ := hh hr
      simp only [hr, true_and]
      split_ifs <;> omega
    · simp only [hr, Nat.reduceEqDiff, false_and, if_false]
      omega
  refine ⟨hh4.trans hend, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hn.1 i hi
    · exact he
  · intro x
    change x ∈ insert (e n) (insert (d n) (insert (c n) (insert (b n)
      (insert (a n) (placed n))))) ↔
      (0 < x ∧ x ≤ U) ∨ ∃ i < n + 1, e i = x
    rw [hh1, hh2, hh3, hh4]
    simp only [Finset.mem_insert]
    have hle : cut n ≤ U := by
      change L ≤ U
      rw [← hend]
      unfold p
      split <;> omega
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | hm)
      · exact Or.inr ⟨n, by omega, rfl⟩
      all_goals try exact Or.inl ⟨by omega, by omega⟩
      rcases (hn.2 x).mp hm with hl | ⟨i, hi, hi'⟩
      · exact Or.inl ⟨hl.1, hl.2.trans hle⟩
      · exact Or.inr ⟨i, by omega, hi'⟩
    · rintro (⟨hx, hu⟩ | ⟨i, hi, rfl⟩)
      · by_cases hm : x ∈ placed n
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm))))
        · have := (hp x hx hu).mp hm
          omega
      · by_cases hEq : i = n
        · exact Or.inl (by rw [hEq])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ((hn.2 _).mpr (Or.inr ⟨i, by omega, rfl⟩))))))

private theorem all_inv (n : ℕ) : inv n := by
  induction n with
  | zero => simp [inv, placed, cut, Nat.pos_iff_ne_zero]
  | succ n ih => exact (row n ih).2

private theorem formula (n : ℕ) : d n = cut (n + 1) :=
  (row n (all_inv n)).1

theorem OMA.solution : type_of% @OMA.S_oeis_a299641_c2.main := by
  have recurrence (n : ℕ) (hn : 4 < n) :
      (d n : ℤ) = d (n - 1) + d (n - 4) - d (n - 5) := by
    simp only [formula, cut, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    split <;> split <;> split <;> split <;> omega
  refine ⟨recurrence, ?_⟩
  have c4 : (4 : PowerSeries ℤ) = C (4 : ℤ) := by simp
  have c5 : (5 : PowerSeries ℤ) = C (5 : ℤ) := by simp
  have shift (n : ℕ) (f : PowerSeries ℤ) :
      coeff n (f * X) = if 1 ≤ n then coeff (n - 1) f else 0 := by
    simpa only [pow_one] using coeff_mul_X_pow' f 1 n
  rw [c4, c5]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow',
    shift, coeff_mk, coeff_C_mul_X_pow, coeff_C]
  by_cases hn : 4 < n
  · have hr := recurrence n hn
    split_ifs <;> omega
  · interval_cases n <;> norm_num [formula, cut]
