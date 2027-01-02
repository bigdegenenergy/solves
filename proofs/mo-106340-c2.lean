import OMAStatements.S_mo_106340_c2

open OMA.S_mo_106340_c2

theorem OMA.solution : type_of% @OMA.S_mo_106340_c2.main := by
  classical
  intro n r B hB
  constructor
  · intro H
    let s : Set ℚ := {q | q.num ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) ∧
      q.den ∈ Finset.range (H + 1)}
    have hs : s.Finite := by
      let t := (Finset.Icc (-(H : ℤ)) (H : ℤ)).product (Finset.range (H + 1))
      apply (t.finite_toSet.image (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))).subset
      intro q hq
      change q.num ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) ∧
        q.den ∈ Finset.range (H + 1) at hq
      exact ⟨(q.num, q.den), Finset.mem_product.mpr hq, Rat.num_div_den q⟩
    letI : Finite s := hs.to_subtype
    let f : (Fin n → s) → (Fin n → ℚ) := fun v i => v i
    apply (Set.finite_range f).subset
    intro v hv
    change height v ≤ H at hv
    have hvs (i : Fin n) : v i ∈ s := by
      have hi : max (v i).num.natAbs (v i).den ≤ H := by
        apply le_trans _ hv
        unfold height
        exact Finset.single_le_sum (fun j _ => Nat.zero_le (max (v j).num.natAbs (v j).den)) (Finset.mem_univ i)
      have hn := le_trans (le_max_left (v i).num.natAbs (v i).den) hi
      have hd := le_trans (le_max_right (v i).num.natAbs (v i).den) hi
      refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_range.mpr (by omega)⟩ <;> omega
    exact ⟨fun i => ⟨v i, hvs i⟩, rfl⟩
  · let e : Fin (r + 1) → ℚ := Pi.single 0 1
    have he : e ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simpa [e] using h0
    have hne : B.mulVec e ≠ 0 := by
      intro h
      apply he
      apply hB
      simpa using h
    have hmem : inLattice B (B.mulVec e) := by
      refine ⟨Pi.single 0 1, ?_⟩
      congr 1
      funext i
      by_cases hi : i = 0
      · subst i
        simp [e]
      · simp [e, Pi.single_eq_of_ne hi]
    let P : ℕ → Prop := fun k =>
      ∃ v : Fin n → ℚ, v ≠ 0 ∧ inLattice B v ∧ height v = k
    have hex : ∃ k, P k := ⟨_, B.mulVec e, hne, hmem, rfl⟩
    obtain ⟨v, hv, hl, hheight⟩ := Nat.find_spec hex
    refine ⟨v, hv, hl, ?_, ?_⟩
    · rw [hheight]
      exact Nat.find_min' hex ⟨B.mulVec e, hne, hmem, rfl⟩
    · intro w hw hwL
      rw [hheight]
      exact Nat.find_min' hex ⟨w, hw, hwL, rfl⟩
