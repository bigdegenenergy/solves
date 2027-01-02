import OMAStatements.S_mo_321862_c2

set_option maxHeartbeats 1000000 in

theorem OMA.solution : type_of% @OMA.S_mo_321862_c2.main := by
  constructor
  · constructor
    · intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn40 : n ≤ 40 := (Finset.mem_Icc.mp hn).2
      interval_cases n <;> norm_num
    · intro x hx y hy hxy
      rw [Set.mem_Icc] at hx hy
      have hx1 : 1 ≤ x := hx.1
      have hy1 : 1 ≤ y := hy.1
      have hxle : x ≤ x ^ 2 := by
        rw [sq]
        simpa using Nat.mul_le_mul (le_refl x) hx1
      have hyle : y ≤ y ^ 2 := by
        rw [sq]
        simpa using Nat.mul_le_mul (le_refl y) hy1
      have hxyInt : (x : ℤ) ^ 2 - (x : ℤ) + 41 =
          (y : ℤ) ^ 2 - (y : ℤ) + 41 := by
        have h := congrArg (fun n : ℕ => (n : ℤ)) hxy
        have hxcast : ((x ^ 2 - x + 41 : ℕ) : ℤ) =
            (x : ℤ) ^ 2 - (x : ℤ) + 41 := by
          rw [Nat.cast_add, Nat.cast_sub hxle]
          simp
        have hycast : ((y ^ 2 - y + 41 : ℕ) : ℤ) =
            (y : ℤ) ^ 2 - (y : ℤ) + 41 := by
          rw [Nat.cast_add, Nat.cast_sub hyle]
          simp
        rw [hxcast, hycast] at h
        exact h
      let A : ℤ := 2 * (x : ℤ) - 1
      let B : ℤ := 2 * (y : ℤ) - 1
      have hsq : A ^ 2 = B ^ 2 := by
        dsimp [A, B]
        nlinarith
      have hfac : (A - B) * (A + B) = 0 := by
        calc
          (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
          _ = 0 := by rw [hsq, sub_self]
      have hAB : A = B := by
        rcases mul_eq_zero.mp hfac with h | h
        · exact sub_eq_zero.mp h
        · exfalso
          have hx1z : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx1
          have hy1z : (1 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy1
          dsimp [A, B] at h
          omega
      have hxyZ : (x : ℤ) = (y : ℤ) := by
        dsimp [A, B] at hAB
        omega
      exact_mod_cast hxyZ
  · refine ⟨36, -810, 2753, ?_, 0, 45, ?_, ?_, ?_⟩
    · norm_num
    · norm_num
    · intro k hk
      have hk44 : k ≤ 44 := by omega
      interval_cases k <;> norm_num
    · intro k hk j hj hkj
      let q : ℤ → ℤ := fun z => 36 * z ^ 2 + (-810) * z + 2753
      have hkjQ : Int.natAbs (q (k : ℤ)) = Int.natAbs (q (j : ℤ)) := by
        simpa [q] using hkj
      have hq_inj : ∀ u v : ℤ, q u = q v → u = v := by
        intro u v huv
        have hprod : (u - v) * (36 * (u + v) - 810) = 0 := by
          have hdiff : q u - q v = (u - v) * (36 * (u + v) - 810) := by
            dsimp [q]
            ring
          rw [huv, sub_self] at hdiff
          exact hdiff.symm
        rcases mul_eq_zero.mp hprod with h | h
        · omega
        · omega
      have hq_not_neg : ∀ u v : ℤ, q u ≠ -q v := by
        intro u v huv
        have hdiv : ∀ z : ℤ, (18 : ℤ) ∣ q z + 1 := by
          intro z
          refine ⟨2 * z ^ 2 - 45 * z + 153, ?_⟩
          dsimp [q]
          ring
        obtain ⟨r, hr⟩ := hdiv u
        obtain ⟨s, hs⟩ := hdiv v
        have hsum : q u + q v = 0 := by omega
        omega
      rcases Int.natAbs_eq_natAbs_iff.mp hkjQ with h | h
      · have hz : (k : ℤ) = (j : ℤ) := hq_inj _ _ h
        exact_mod_cast hz
      · exact (hq_not_neg (k : ℤ) (j : ℤ) h).elim
