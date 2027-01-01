import OMAStatements.S_oeis_a377118_c2

open OMA.S_oeis_a377118_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a377118_c2.main := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  let f (v : ZMod p × ZMod p × ZMod p) :=
    (2 * v.2.1 + 2 * v.2.2, v.1 + 2 * v.2.2, v.1 + v.2.1)
  let castVec (v : ℕ × ℕ × ℕ) : ZMod p × ZMod p × ZMod p :=
    (v.1, v.2.1, v.2.2)
  let w (n : ℕ) := castVec (coords n)
  have next (n : ℕ) : w (n + 1) = f (w n) := by
    simp [w, coords, Function.iterate_succ_apply', castVec, f, step]
  have divides (n : ℕ) : p ∣ a n ↔ (w n).2.1 = 0 := by
    exact (ZMod.natCast_eq_zero_iff (a n) p).symm
  have propagate (i j : ℕ) (h : w i = w j) (k : ℕ) :
      w (i + k) = w (j + k) := by
    induction k with
    | zero => simpa using h
    | succ k ih => simpa only [Nat.add_succ, next] using congrArg f ih
  have periodic : ∃ N T : ℕ, 0 < T ∧ p ∣ a N ∧
      ∀ n : ℕ, N ≤ n → (p ∣ a (n + T) ↔ p ∣ a n) := by
    by_cases h6 : (6 : ZMod p) = 0
    · have h3 : w 3 = (0, 0, 0) := by
        change castVec (6, 6, 6) = (0, 0, 0)
        simpa [castVec] using congrArg (fun x : ZMod p => (x, x, x)) h6
      have h4 : w (3 + 1) = (0, 0, 0) := by rw [next 3, h3]; simp [f]
      refine ⟨3, 1, by decide, (divides 3).mpr (congrArg (fun v => v.2.1) h3), ?_⟩
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [divides, divides]
      have h := propagate 3 (3 + 1) (h3.trans h4.symm) k
      rw [show 3 + k + 1 = 3 + 1 + k by omega, ← h]
    · have h2 : (2 : ZMod p) ≠ 0 := by
        intro he
        apply h6
        calc
          (6 : ZMod p) = 2 * 3 := by ring
          _ = 0 := by simp [he]
      have h3 : (3 : ZMod p) ≠ 0 := by
        intro he
        apply h6
        calc
          (6 : ZMod p) = 2 * 3 := by ring
          _ = 0 := by simp [he]
      have inj : Function.Injective f := by
        rintro ⟨a, b, c⟩ ⟨d, e, g⟩ h
        have hx : 2 * b + 2 * c = 2 * e + 2 * g := congrArg Prod.fst h
        have hy : a + 2 * c = d + 2 * g := congrArg (fun v => v.2.1) h
        have hz : a + b = d + e := congrArg (fun v => v.2.2) h
        have ha : a = d := mul_left_cancel₀ h3 (by linear_combination hy + 2 * hz - hx)
        subst d
        have hb : b = e := add_left_cancel hz
        have hc : c = g := mul_left_cancel₀ h2 (add_left_cancel hy)
        subst e
        subst g
        rfl
      have cancel (i j : ℕ) (h : w i = w (i + j)) : w 0 = w j := by
        induction i with
        | zero => simpa using h
        | succ i ih =>
          apply ih
          apply inj
          simpa only [← next, Nat.succ_eq_add_one, Nat.add_right_comm i 1 j] using h
      obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite w
      have cycle (i j : ℕ) (hij : i < j) (heq : w i = w j) :
          ∃ T : ℕ, 0 < T ∧ w 0 = w T := by
        refine ⟨j - i, by omega, cancel i (j - i) ?_⟩
        rwa [show i + (j - i) = j by omega]
      obtain ⟨T, hT, hcycle⟩ := (lt_or_gt_of_ne hij).elim
        (fun h => cycle i j h heq) (fun h => cycle j i h heq.symm)
      refine ⟨0, T, hT, (divides 0).mpr (by simp [w, castVec, coords]), ?_⟩
      intro n _
      rw [divides, divides]
      have h := propagate 0 T hcycle n
      rw [Nat.zero_add, Nat.add_comm T n] at h
      rw [← h]
  obtain ⟨N, T, hT, hN, hperiod⟩ := periodic
  refine ⟨?_, N, T, hT, hperiod⟩
  have hmul (k : ℕ) : p ∣ a (N + k * T) := by
    induction k with
    | zero => simpa using hN
    | succ k ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact (hperiod _ (Nat.le_add_right _ _)).mpr ih
  have hinj : Function.Injective (fun k : ℕ => N + k * T) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hT (Nat.add_left_cancel h)
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨k, rfl⟩
    exact hmul k)
