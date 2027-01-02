import OMAStatements.S_oeis_a179180_c2

open OMA.S_oeis_a179180_c2

private def f (j : ℕ) := Nat.fib (j + 2)

private theorem fs (j : ℕ) : f (j+2) = f (j+1) + f j := by
  exact Nat.fib_add_two.trans (Nat.add_comm _ _)

private theorem zstep (j r : ℕ) (hr : r < f (j+1) - f j) :
    z (f j + r) = 1 + z r := by
  have hp : 0 < f j := Nat.fib_pos.mpr (by omega)
  have h : Nat.greatestFib (f j + r) = j+2 := by
    apply Nat.le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply Nat.greatestFib_lt.mpr
      change f j + r < f (j+1)
      omega
    · exact Nat.le_greatestFib.mpr (by change f j ≤ f j+r; omega)
  unfold z
  rw [Nat.zeckendorf_of_pos (by omega), h, List.length_cons]
  change z (f j + r - f j) + 1 = 1 + z r
  rw [show f j+r-f j = r by omega, Nat.add_comm]

private theorem vstep (j r : ℕ) (hr : r ≤ f (j+1) - f j) :
    V (f j + r) = V (f j) + r + V r := by
  induction r with
  | zero => simp [V]
  | succ r ih =>
    have he := zstep j r (by omega)
    change V (f j + r + 1) = V (f j) + (r + 1) + V (r + 1)
    have ih' := ih (by omega)
    simp only [V, Finset.sum_range_succ] at ih' ⊢
    omega

private theorem vs (j r : ℕ) (hr : r ≤ f j) :
    V (f (j+1)+r) = V (f (j+1)) + r + V r := by
  apply vstep
  change r ≤ f (j+2)-f (j+1)
  have := fs j
  omega

private def b (j : ℕ) := basis (j+4)

private theorem bval (j : ℕ) : b j = f (j+3) + f (j+1) := rfl

private theorem bnext (j : ℕ) : b (j+1) = b j + (f (j+2) + f j) := by
  rw [bval, bval]
  have := fs j
  have h : f (j+4) = f (j+3) + f (j+2) := fs (j+2)
  change f (j+4) + f (j+2) = _
  omega

private theorem inc : StrictMono basis := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ i =>
      change Nat.fib (i+3) + Nat.fib (i+1) < Nat.fib (i+4) + Nat.fib (i+2)
      have h := Nat.fib_mono (show i+1 ≤ i+2 by omega)
      have h' : Nat.fib (i+3) < Nat.fib (i+4) :=
        Nat.fib_add_two_strictMono (show i+1 < i+2 by omega)
      omega

private theorem ustep (j r : ℕ) (hr : r ≤ f (j+2)+f j) :
    U (b j + r) = U (b j) + r + U r := by
  induction r with
  | zero => simp [U]
  | succ r ih =>
    have hi : j+4 ≤ b j := by
      have aux (i : ℕ) : i ≤ basis i := by
        induction i with
        | zero => omega
        | succ i ih =>
          change i+1 ≤ basis (i+1)
          have hs : basis i < basis (i+1) := inc (Nat.lt_succ_self i)
          omega
      exact aux _
    have he : Nat.findGreatest (fun i => basis i ≤ b j+r) (b j+r) = j+4 := by
      apply Nat.le_antisymm
      · by_contra! h
        have hp := Nat.findGreatest_spec (P := fun i => basis i ≤ b j+r)
          (show j+4 ≤ b j+r by omega) (show b j ≤ b j+r by omega)
        have hm := inc.monotone (show j+5 ≤ Nat.findGreatest (fun i => basis i ≤ b j+r) (b j+r) by omega)
        have hn := bnext j
        change b (j+1) ≤ _ at hm
        change r+1 ≤ _ at hr
        omega
      · exact Nat.le_findGreatest (by omega) (show b j ≤ b j+r by omega)
    have hl : lucasCount (b j + r) = lucasCount r + 1 := by
      rw [lucasCount, if_neg (by omega), he]
      rw [show b j + r - basis (j+4) = r by change b j + r - b j = r; omega]
    change U (b j + r + 1) = U (b j) + (r+1) + U (r+1)
    have ih' := ih (by omega)
    simp only [U, Finset.sum_range_succ] at ih' ⊢
    omega

private theorem lcalc (n i : ℕ) (hp : n ≠ 0)
    (hi : Nat.findGreatest (fun k => basis k ≤ n) n = i) :
    lucasCount n = lucasCount (n - basis i) + 1 := by
  rw [lucasCount, if_neg hp, hi]

private theorem small : (U 7 = V 7 ∧ U 4 = V 4 ∧ ∀ n ≤ 7, U n ≤ V n) ∧
    ∀ j ≤ 1, ∀ t ≤ f (j+2), V (t+f j) ≤ V t + f j + V (f j) := by
  have l0 : lucasCount 0 = 0 := by rw [lucasCount]; rfl
  have l1 : lucasCount 1 = 1 := by
    have h := lcalc 1 0 (by decide) (by decide)
    change lucasCount 1 = lucasCount 0 + 1 at h
    omega
  have l2 : lucasCount 2 = 1 := by
    have h := lcalc 2 1 (by decide) (by decide)
    change lucasCount 2 = lucasCount 0 + 1 at h
    omega
  have l3 : lucasCount 3 = 1 := by
    have h := lcalc 3 2 (by decide) (by decide)
    change lucasCount 3 = lucasCount 0 + 1 at h
    omega
  have l4 : lucasCount 4 = 1 := by
    have h := lcalc 4 3 (by decide) (by decide)
    change lucasCount 4 = lucasCount 0 + 1 at h
    omega
  have l5 : lucasCount 5 = 2 := by
    have h := lcalc 5 3 (by decide) (by decide)
    change lucasCount 5 = lucasCount 1 + 1 at h
    omega
  have l6 : lucasCount 6 = 2 := by
    have h := lcalc 6 3 (by decide) (by decide)
    change lucasCount 6 = lucasCount 2 + 1 at h
    omega
  have z0 : z 0 = 0 := by simp [z]
  have z1 : z 1 = 1 := by
    have h := zstep 0 0 (by decide)
    change z 1 = 1 + z 0 at h
    omega
  have z2 : z 2 = 1 := by
    have h := zstep 1 0 (by decide)
    change z 2 = 1 + z 0 at h
    omega
  have z3 : z 3 = 1 := by
    have h := zstep 2 0 (by decide)
    change z 3 = 1 + z 0 at h
    omega
  have z4 : z 4 = 2 := by
    have h := zstep 2 1 (by decide)
    change z 4 = 1 + z 1 at h
    omega
  have z5 : z 5 = 1 := by
    have h := zstep 3 0 (by decide)
    change z 5 = 1 + z 0 at h
    omega
  have z6 : z 6 = 2 := by
    have h := zstep 3 1 (by decide)
    change z 6 = 1 + z 1 at h
    omega
  have us (n : ℕ) : U (n+1) = U n + lucasCount n := Finset.sum_range_succ _ _
  have vs (n : ℕ) : V (n+1) = V n + z n := Finset.sum_range_succ _ _
  have u0 : U 0 = 0 := rfl
  have v0 : V 0 = 0 := rfl
  have h0 := us 0
  have h1 := us 1
  have h2 := us 2
  have h3 := us 3
  have h4 := us 4
  have h5 := us 5
  have h6 := us 6
  have g0 := vs 0
  have g1 := vs 1
  have g2 := vs 2
  have g3 := vs 3
  have g4 := vs 4
  have g5 := vs 5
  have g6 := vs 6
  change U 1 = _ at h0
  change U 2 = _ at h1
  change U 3 = _ at h2
  change U 4 = _ at h3
  change U 5 = _ at h4
  change U 6 = _ at h5
  change U 7 = _ at h6
  change V 1 = _ at g0
  change V 2 = _ at g1
  change V 3 = _ at g2
  change V 4 = _ at g3
  change V 5 = _ at g4
  change V 6 = _ at g5
  change V 7 = _ at g6
  constructor
  · refine ⟨by omega, by omega, ?_⟩
    intro n hn
    interval_cases n <;> omega
  · intro j hj t ht
    interval_cases j
    · change t ≤ 3 at ht
      change V (t+1) ≤ V t + 1 + V 1
      interval_cases t <;> simp only [Nat.reduceAdd] <;> omega
    · change t ≤ 5 at ht
      change V (t+2) ≤ V t + 2 + V 2
      interval_cases t <;> simp only [Nat.reduceAdd] <;> omega

private theorem win (j t : ℕ) (ht : t ≤ f (j+2)) :
    V (t + f j) ≤ V t + f j + V (f j) := by
  induction j using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    cases k with
    | zero => exact small.2 0 (by decide) t ht
    | succ k =>
      cases k with
      | zero => exact small.2 1 (by decide) t ht
      | succ j =>
        change t ≤ f (j+4) at ht
        change V (t + f (j+2)) ≤ V t + f (j+2) + V (f (j+2))
        have ha := fs j
        have hb : f (j+3) = f (j+2) + f (j+1) := fs (j+1)
        have hc : f (j+4) = f (j+3) + f (j+2) := fs (j+2)
        have pv := vs (j+1) (f (j+1)) (by omega)
        rw [show f (j+2)+f (j+1) = f (j+3) by omega] at pv
        by_cases h₁ : t ≤ f (j+1)
        · have hv := vs (j+1) t h₁
          rw [Nat.add_comm (f (j+2))] at hv
          simp only [Nat.add_assoc, Nat.reduceAdd] at hv
          omega
        · by_cases h₂ : t ≤ f (j+2)
          · have hv := vs j (t-f (j+1)) (by omega)
            have hw := vs (j+2) (t-f (j+1)) (by omega)
            rw [show f (j+1)+(t-f (j+1)) = t by omega] at hv
            rw [show f (j+3)+(t-f (j+1)) = t+f (j+2) by omega] at hw
            simp only [Nat.add_assoc, Nat.reduceAdd] at pv hw
            omega
          · by_cases h₃ : t ≤ f (j+3)
            · have hv := vs (j+1) (t-f (j+2)) (by omega)
              have hw := vs (j+2) ((t-f (j+2))+f j) (by omega)
              have hi := ih j (by omega) (t-f (j+2)) (by omega)
              have px := vs j (f j) (by omega)
              rw [show f (j+1)+f j = f (j+2) by omega] at px
              rw [show f (j+2)+(t-f (j+2)) = t by omega] at hv
              rw [show f (j+3)+((t-f (j+2))+f j) = t+f (j+2) by omega] at hw
              simp only [Nat.add_assoc, Nat.reduceAdd] at pv hv hw px
              omega
            · have hv := vs (j+2) (t-f (j+3)) (by omega)
              have hw := vs (j+3) (t-f (j+3)) (by omega)
              have px := vs (j+2) (f (j+2)) (by omega)
              rw [show f (j+3)+f (j+2) = f (j+4) by omega] at px
              rw [show f (j+3)+(t-f (j+3)) = t by omega] at hv
              rw [show f (j+4)+(t-f (j+3)) = t+f (j+2) by omega] at hw
              simp only [Nat.add_assoc, Nat.reduceAdd] at pv hv hw px
              omega

private theorem blocks (j : ℕ) : U (b j) = V (b j) ∧
    ∀ n ≤ b j, U n ≤ V n := by
  induction j using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => exact ⟨small.1.1, fun n hn => small.1.2.2 n hn⟩
    | succ j =>
     have ij := ih j (Nat.lt_succ_self j)
     have eq := ij.1
     have h₁ := fs j
     have h₂ : f (j+3) = f (j+2) + f (j+1) := fs (j+1)
     have h₃ : f (j+4) = f (j+3) + f (j+2) := fs (j+2)
     have hn := bnext j
     have hb := bval j
     have hm : f j ≤ f (j+1) := Nat.fib_mono (by omega)
     have hbound : f (j+2)+f j ≤ b j := by omega
     have hv := vs (j+2) (f (j+1)) (by omega)
     rw [← hb] at hv
     have hc := vs (j+2) (f (j+2)) (by omega)
     rw [show f (j+3) + f (j+2) = f (j+4) by omega] at hc
     have hd := vs j (f j) (by omega)
     rw [show f (j+1) + f j = f (j+2) by omega] at hd
     have low (r : ℕ) (hr : r ≤ f j) :
         V (b j + r) = V (b j) + 2*r + V r := by
       have he := vs (j+2) (f (j+1)+r) (by omega)
       have hf := vs j r (by omega)
       rw [← Nat.add_assoc, ← hb] at he
       omega
     have high (t : ℕ) (ht : t ≤ f (j+2)) :
         V (b j + (t+f j)) = V (b j) + (t+f j) + f j + V (f j) + V t := by
       have he := vs (j+3) t (by omega)
       rw [show f (j+4) + t = b j + (t+f j) by omega] at he
       simp only [Nat.add_assoc, Nat.reduceAdd] at hv hc he ⊢
       omega
     constructor
     · rw [hn]
       have hu := ustep j (f (j+2)+f j) (by omega)
       have hve := high (f (j+2)) (by omega)
       have hw : V (f (j+2)+f j) = V (f (j+2)) + f j + V (f j) :=
         vs (j+1) (f j) hm
       have he : U (f (j+2)+f j) = V (f (j+2)+f j) := by
         cases j with
         | zero => exact small.1.2.1
         | succ j =>
           exact (ih j (by omega)).1
       rw [hu, hve, eq, he, hw]
       omega
     · intro n h
       by_cases hn' : n ≤ b j
       · exact ij.2 n hn'
       let r := n-b j
       have hr : r ≤ f (j+2)+f j := by dsimp [r]; omega
       have he : n = b j+r := by dsimp [r]; omega
       rw [he]
       have hu := ustep j r hr
       have hvr := ij.2 r (hr.trans hbound)
       by_cases h : r ≤ f j
       · have := low r h
         omega
       · let t := r-f j
         have ht : t ≤ f (j+2) := by dsimp [t]; omega
         have ht' : r = t+f j := by dsimp [t]; omega
         have hh := high t ht
         have hw := win j t ht
         rw [← ht'] at hh hw
         omega

theorem OMA.solution : type_of% @OMA.S_oeis_a179180_c2.main := by
  have hi (j : ℕ) : j+4 ≤ b j := by
    have h (i : ℕ) : i ≤ basis i := by
      induction i with
      | zero => omega
      | succ i ih =>
        change i+1 ≤ basis (i+1)
        have hs : basis i < basis (i+1) := inc (Nat.lt_succ_self i)
        omega
    exact h _
  constructor
  · intro n _
    exact (blocks (n+1)).2 (n+1) (by have := hi (n+1); omega)
  · apply Set.infinite_of_forall_exists_gt
    intro n
    refine ⟨b (n+1)-1, ?_, by have := hi (n+1); omega⟩
    have h := hi (n+1)
    have he : b (n+1)-1+1 = b (n+1) := by omega
    exact ⟨by omega, by rw [he]; exact (blocks (n+1)).1⟩
