import OMAStatements.S_oeis_a380049_c2
import Mathlib.Tactic

open OMA.S_oeis_a380049_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a380049_c2.main := by
  have ha (n : Nat) : a (n+1) = a n + diff (n+1) := rfl
  have hd (n : Nat) : diff (n+1) = diff n + (if n+1 = 1 then 0 else sign (n+1)) := rfl
  have hm (n : Nat) : moment (n+1) = moment n +
      (if n+1 = 1 then 0 else (↑(n+1) : Int) * sign (n+1)) := rfl
  have hd' (n : Nat) : diff (n+2) = diff (n+1) + sign (n+2) := by
    rw [hd (n+1), if_neg (by omega)]
  have hs (j : Nat) : sign j % 2 = 1 := by
    unfold sign
    split <;> decide
  have weighted (n : Nat) : a n = ((n : Int)+1) * diff n - moment n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ha, ih, hd, hm]
      push_cast
      split <;> simp_all <;> ring
  have dp (n : Nat) : diff (n+1) % 2 = (n : Int) % 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [hd' n, Int.add_emod, ih, hs]
      push_cast
      omega
  have ap (n : Nat) : a (n+1) % 2 = total (fun j => (j : Int)) n % 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [ha, Int.add_emod, ih, dp]
      conv_rhs => rw [show total (fun j => (j : Int)) (n+1) =
        total (fun j => (j : Int)) n + (↑(n+1) : Int) from rfl, Int.add_emod]
  intro n
  refine ⟨weighted n, ?_, ap n⟩
  rw [ha (n+1), hd' n, ha n]
  ring
