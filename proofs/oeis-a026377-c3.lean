import OMAStatements.S_oeis_a026377_c3

/-!
The triangle lemmas from oeis-a026377-c2 give the recurrence in the
entry's labels. Growth of the diagonal also gives eventual failure of
the printed coefficients in those labels.
-/

namespace OMA.P_oeis_a026377_c3

open OMA.S_oeis_a026377_c3

private lemma oddRow (m : ℕ) (k : ℤ) :
    T (2*m+1) k = T (2*m) (k-1) + T (2*m) k := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [Nat.mul_succ, T, if_neg (by omega)]
    ring

private def C (m : ℕ) (j : ℤ) := T (2*m) (m+j)

private lemma step (m : ℕ) (j : ℤ) :
    C (m+1) j = C m (j-1) + 3*C m j + C m (j+1) := by
  unfold C
  rw [Nat.mul_succ, T, if_pos (by omega), oddRow, oddRow]
  push_cast
  ring_nf

private lemma moment (m : ℕ) (j : ℤ) :
    j * C (m+1) j = (m+1 : ℤ) * (C m (j-1) - C m (j+1)) := by
  induction m generalizing j with
  | zero =>
    rw [step]
    simp [C, T]
    split_ifs <;> omega
  | succ m ih =>
    rw [step (m+1)]
    push_cast
    linear_combination (norm := (simp only [sub_add_cancel]; ring))
      ih (j-1) + 3 * ih j + ih (j+1) -
      ((m : ℤ)+1) * step m (j-1) + ((m : ℤ)+1) * step m (j+1)

private lemma diagonal (m : ℕ) : a (m + 2) = C (m + 2) (-2) := rfl

private lemma translated (m : ℕ) :
    ((m : ℤ) + 2) * (m + 6) * a (m + 4) -
      3 * ((m : ℤ) + 4) * (2 * m + 7) * a (m + 3) +
      5 * ((m : ℤ) + 4) * (m + 3) * a (m + 2) = 0 := by
  rw [show m + 4 = (m + 2) + 2 by rfl, show m + 3 = (m + 1) + 2 by rfl]
  simp only [diagonal]
  have h := moment (m+3) (-2)
  have l := moment (m+2) (-2-1)
  have r := moment (m+2) (-2+1)
  simp only [show m+4 = (m+3)+1 by rfl, step] at h l r ⊢
  push_cast at *
  linear_combination 2 * h - ((m : ℤ)+4) * l + ((m : ℤ)+4) * r

private lemma row_nonneg (m : ℕ) (j : ℤ) : 0 ≤ C m j := by
  induction m generalizing j with
  | zero =>
    change 0 ≤ if 0 + j = 0 then (1 : ℤ) else 0
    split <;> norm_num
  | succ m ih =>
    rw [step]
    linarith [ih (j-1), ih j, ih (j+1)]

private lemma growth (m : ℕ) : 3 * a (m + 2) ≤ a (m + 3) := by
  change 3 * a (m + 2) ≤ a ((m + 1) + 2)
  rw [diagonal, diagonal, step (m+2) (-2)]
  linarith [row_nonneg (m+2) (-2-1), row_nonneg (m+2) (-2+1)]

private lemma diagonal_pos (m : ℕ) : 0 < a (m + 2) := by
  induction m with
  | zero => norm_num [a, T]
  | succ m ih => linarith [growth m]

private lemma eventual (m : ℕ) (hm : 21 ≤ m) : OMA.S_oeis_a026377_c3.residual (m + 4) < 0 := by
  let x : ℤ := (m : ℤ) + 4
  let p : ℤ := -6 * (x^2 - 14*x - 12)
  let q : ℤ := 10 * (x^2 - 6*x - 4)
  have hx : 25 ≤ x := by
    dsimp [x]
    exact_mod_cast (show 25 ≤ m + 4 by omega)
  have hp : p ≤ 0 := by
    dsimp [p]
    nlinarith only [hx, sq_nonneg (x - 25)]
  have hpq : 3*p + q < 0 := by
    dsimp [p, q]
    nlinarith only [hx, sq_nonneg (x - 25)]
  have hsum :
      (x-2) * (x+2) * OMA.S_oeis_a026377_c3.residual (m+4) = p * a (m+3) + q * a (m+2) := by
    unfold OMA.S_oeis_a026377_c3.residual
    rw [show m+4-1 = m+3 by omega, show m+4-2 = m+2 by omega]
    dsimp [p, q, x]
    linear_combination ((m : ℤ)+4) * (m+8) * translated m
  have hneg := mul_neg_of_neg_of_pos hpq (diagonal_pos m)
  have hnon := mul_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr (growth m))
  by_contra! h
  have hcoeff : 0 ≤ (x-2) * (x+2) :=
    mul_nonneg (by linarith) (by linarith)
  have hnon' := mul_nonneg hcoeff h
  linarith only [hsum, hneg, hnon, hnon']

end OMA.P_oeis_a026377_c3

open OMA.P_oeis_a026377_c3 OMA.S_oeis_a026377_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a026377_c3.main := by
  refine ⟨translated, ?_, ?_⟩
  · norm_num [OMA.S_oeis_a026377_c3.residual, a, T]
  · intro n hn
    have h : 21 ≤ n - 4 := by omega
    simpa only [Nat.sub_add_cancel (show 4 ≤ n by omega)] using eventual (n - 4) h

