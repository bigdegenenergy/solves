import OMAStatements.S_mo_62_c2

open OMA.S_mo_62_c2

theorem OMA.solution : type_of% @OMA.S_mo_62_c2.main := by
  intro k K _ _ _ _ H h
  have hc : IsClosed (H : Set (K ≃ₐ[k] K)) := by
    let C := H.topologicalClosure
    have ho : IsOpen (H.subgroupOf C : Set C) :=
      h.isOpen_preimage_val_closure
    have hz := (H.subgroupOf C).isClosed_of_isOpen ho
    have hi : IsClosed (((↑) : C → K ≃ₐ[k] K) '' (H.subgroupOf C : Set C)) :=
      isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ hz
    convert hi using 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, subset_closure hx⟩, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have hf : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩
  refine ⟨hc, hf, IntermediateField.fixedField H, hf, ?_⟩
  intro L hL
  rw [← hL, InfiniteGalois.fixedField_fixingSubgroup]
