import OMAStatements.S_oeis_a143898_c2
import Mathlib

open OMA.S_oeis_a143898_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a143898_c2.main := by
  have h₁ : (94 : Nat)^65 ≤ 1151^42 := by norm_num
  have h₂ : (1151 : Nat)^73 ≤ 96^113 := by norm_num
  have h₃ : (1153 : Nat)^73 ≤ 96^113 := by norm_num
  have h₄ : (1163 : Nat)^73 ≤ 96^113 := by norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
    by norm_num, by norm_num, by norm_num⟩
  · intro p hp
    constructor
    · rintro ⟨hl, hu⟩
      have hb : 1132 ≤ p := by
        by_contra hn
        have hm : p ≤ 1131 := by omega
        have hpow : p^42 ≤ (1131 : Nat)^42 := by gcongr
        have hc : (1131 : Nat)^42 < 94^65 := by norm_num
        exact (not_lt_of_ge hl) (lt_of_le_of_lt hpow hc)
      interval_cases p <;> (first | omega | (exfalso; revert hp; norm_num))
    · rintro rfl
      exact ⟨h₁, le_rfl⟩
  · intro p hp
    constructor
    · rintro ⟨hl, hu⟩
      have hb : p ≤ 1170 := by
        by_contra hn
        have hm : 1171 ≤ p := by omega
        have hpow : (1171 : Nat)^73 ≤ p^73 := by gcongr
        have hc : (96 : Nat)^113 < 1171^73 := by norm_num
        exact (not_lt_of_ge hu) (lt_of_lt_of_le hc hpow)
      interval_cases p <;> (first | omega | (exfalso; revert hp; norm_num))
    · rintro (rfl | rfl | rfl)
      · exact ⟨le_rfl, h₂⟩
      · exact ⟨by norm_num, h₃⟩
      · exact ⟨by norm_num, h₄⟩
