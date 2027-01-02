import OMAStatements.S_mse_4238053_c2

open OMA.S_mse_4238053_c2

private theorem rational_identity (m d b c t : ℚ)
    (hm : m ≠ 0) (hd : d ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    (4 / (m*t) = 1 / (d*t) + 1 / (b*(m*t)) + 1 / (c*(m*t))) ↔
      m*b*c + d*c + d*b = 4*d*b*c := by
  have h :
      4 / (m*t) - (1 / (d*t) + 1 / (b*(m*t)) + 1 / (c*(m*t))) =
        (4*d*b*c - (m*b*c + d*c + d*b)) / (m*d*b*c*t) := by
    field_simp [hm, hd, hb, hc, ht] <;> ring
  have hden : m*d*b*c*t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm hd) hb) hc) ht
  rw [← sub_eq_zero, h, div_eq_zero_iff]
  simp only [hden, or_false, sub_eq_zero] <;> exact eq_comm

private theorem family_iff (m d b c : ℕ)
    (hm : 0 < m) (hd : 0 < d) (hb : 0 < b) (hc : 0 < c) :
    Family m d b c ↔ m*b*c + d*c + d*b = 4*d*b*c := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
  constructor
  · intro h
    have hOne := (h 1 Nat.one_pos).2.2.2
    push_cast at hOne
    have hRat := (rational_identity m d b c 1 hm' hd' hb' hc' one_ne_zero).1 hOne
    exact_mod_cast hRat
  · intro h t ht
    have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
    refine ⟨Nat.mul_pos hd ht, Nat.mul_pos hb (Nat.mul_pos hm ht),
      Nat.mul_pos hc (Nat.mul_pos hm ht), ?_⟩
    push_cast
    apply (rational_identity m d b c t hm' hd' hb' hc' ht').2
    exact_mod_cast h

theorem OMA.solution : type_of% @OMA.S_mse_4238053_c2.main := by
  refine ⟨family_iff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact (family_iff _ _ _ _ (by decide) (by decide) (by decide) (by decide)).2
        (by decide)
    | intro k
      apply (family_iff _ _ _ _ (by omega) (by omega) (by omega) (by omega)).2
      ring
    | intro k
      dsimp only
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      apply (family_iff _ _ _ _ (by omega) (by omega) (by omega) (by omega)).2
      ring
