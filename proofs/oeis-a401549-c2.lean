import OMAStatements.S_oeis_a401549_c2
import Mathlib.Tactic

open OMA.S_oeis_a401549_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a401549_c2.main := by
  have distance (i j : I) : sq i j = if i = j then 0 else 8 := by
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro q
    have htables : q ∈ tables := by
      rcases q with ⟨a, b, c, d⟩
      have mem (i : I) : i ∈ List.finRange 4 := by
        fin_cases i <;> decide
      unfold tables
      exact List.mem_flatMap.mpr ⟨a, mem a, List.mem_flatMap.mpr ⟨b, mem b,
        List.mem_flatMap.mpr ⟨c, mem c, List.mem_map.mpr ⟨d, mem d, rfl⟩⟩⟩⟩
    simp only [symmetries, List.mem_filter, htables, true_and, decide_eq_true_eq]
    constructor
    · intro h i j
      rw [distance, distance]
      by_cases hij : i = j
      · subst j
        simp
      · have hact : act q i ≠ act q j := fun he => hij (h i j he)
        simp [hij, hact]
    · intro h i j he
      have hh := h i j
      rw [he, distance, distance] at hh
      by_contra hn
      simpa [hn] using hh
  · decide
  · decide
