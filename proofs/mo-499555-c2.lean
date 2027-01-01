import OMAStatements.S_mo_499555_c2

open OMA.S_mo_499555_c2
open CategoryTheory CategoryTheory.Bicategory

theorem OMA.solution : type_of% @OMA.S_mo_499555_c2.main := by
  constructor
  · intro B _ a b f u η t
    constructor
    · constructor
      · rintro ⟨adj, rfl⟩
        exact ⟨adj.isAbsoluteLeftKan⟩
      · rintro ⟨h⟩
        exact ⟨h.adjunction t, rfl⟩
    · constructor
      · rintro ⟨h⟩
        exact ⟨⟨h.isKan⟩, ⟨h f⟩⟩
      · rintro ⟨⟨h⟩, ⟨hf⟩⟩
        exact ⟨(h.adjunction hf).isAbsoluteLeftKan⟩
  · intro C D _ _ X Y e i p hip hpi F
    have hs : F.map i ≫ F.map p = 𝟙 (F.obj Y) := by
      rw [← F.map_comp, hip, F.map_id]
    have he : F.map p ≫ F.map i = F.map e := by
      rw [← F.map_comp, hpi]
    constructor
    · refine ⟨?_, ?_⟩
      · rw [← he, ← Category.assoc, hs, Category.id_comp]
      · intro Z g hg
        refine ⟨g ≫ F.map p, ?_, ?_⟩
        · dsimp only
          rwa [Category.assoc, he]
        · intro h hh
          rw [← hh, Category.assoc, hs, Category.comp_id]
    · refine ⟨?_, ?_⟩
      · rw [← he, Category.assoc, hs, Category.comp_id]
      · intro Z g hg
        refine ⟨F.map i ≫ g, ?_, ?_⟩
        · dsimp only
          rwa [← Category.assoc, he]
        · intro h hh
          rw [← hh, ← Category.assoc, hs, Category.id_comp]
