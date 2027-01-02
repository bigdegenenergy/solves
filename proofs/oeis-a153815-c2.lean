import OMAStatements.S_oeis_a153815_c2
import Mathlib.Tactic

open OMA.S_oeis_a153815_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a153815_c2.main := by
  intro R _ _ _ n m c s a b v hunit hv him hs hn hlo hhi
  have ha : a = -(s*v) := by
    calc
      a = a * (c*c + s*s) := by rw [hunit, mul_one]
      _ = c * (c*a - s*b) + s * (s*a + c*b) := by ring
      _ = -(s*v) := by rw [him, hv]; ring
  refine ⟨ha, ?_⟩
  rw [ha, neg_lt_zero]
  unfold paritySign at hs hn
  rcases hs with ⟨hm, hs⟩ | ⟨hm, hs⟩ <;>
    rcases hn with ⟨hk, hn⟩ | ⟨hk, hn⟩
  · have hends : m-n+1 = -1 ∨ m-n+1 = 1 := by omega
    exact ⟨fun _ => hends, fun _ => mul_pos hs hn⟩
  · have hmid : m-n+1 = 0 := by omega
    simp [hmid, not_lt_of_ge (le_of_lt (mul_neg_of_pos_of_neg hs hn))]
  · have hmid : m-n+1 = 0 := by omega
    simp [hmid, not_lt_of_ge (le_of_lt (mul_neg_of_neg_of_pos hs hn))]
  · have hends : m-n+1 = -1 ∨ m-n+1 = 1 := by omega
    exact ⟨fun _ => hends, fun _ => mul_pos_of_neg_of_neg hs hn⟩
