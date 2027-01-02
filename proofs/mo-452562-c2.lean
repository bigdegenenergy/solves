import OMAStatements.S_mo_452562_c2

open OMA.S_mo_452562_c2
open FirstOrder Language Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_452562_c2.main := by
  intro Sig Pi φ K H hH hK A instA hA κ hω hPi hSize
  obtain ⟨instP, hExp, hHA⟩ := (hK A).mp hA
  letI := instP
  letI : φ.IsExpansionOn A := hExp
  obtain ⟨U, _, hU⟩ := Pi.exists_elementarySubstructure_card_eq (∅ : Set A) κ hω
    (by simp) (by simpa using hPi) (by simpa using hSize)
  let T := U.toSubstructure
  let S := φ.substructureReduct T
  refine ⟨S, ?_, (hK S).mpr ?_⟩
  · change #U = κ
    simpa using hU
  · letI instT : Pi.Structure S := (inferInstance : Pi.Structure T)
    have hST : φ.IsExpansionOn S := by
      refine ⟨?_, ?_⟩
      · intro n f x
        apply Subtype.ext
        exact φ.map_onFunction f (fun i => (x i : A))
      · intro n r x
        exact φ.map_onRelation r (fun i => (x i : A))
    exact ⟨instT, hST, hH A T hHA⟩
