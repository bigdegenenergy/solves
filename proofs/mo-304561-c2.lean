import OMAStatements.S_mo_304561_c2

open OMA.S_mo_304561_c2

private theorem pack_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (b : Fin 3 → ℕ) (L : List G.Subgraph) (hL : L.Nodup)
    (F : Finset G.Subgraph) :
    F ∈ pack b L ↔
      (∀ H ∈ F, H ∈ L) ∧
      (F : Set G.Subgraph).PairwiseDisjoint (fun H => H.verts) ∧
      ∀ k, total F k ≤ b k := by
  classical
  induction L generalizing F with
  | nil =>
    constructor
    · intro h
      have he : F = ∅ := by simpa [pack] using h
      subst F
      simp [total, Set.PairwiseDisjoint, Set.Pairwise]
    · rintro ⟨h, _, _⟩
      have he : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun H hH => by simpa using h H hH)
      simp [he, pack]
  | cons H L ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp hL
    simp only [pack, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (hf | ⟨E, ⟨he, hd, hb⟩, rfl⟩)
      · obtain ⟨hs, hd, hb⟩ := (ih hnd F).mp hf
        exact ⟨fun K hK => List.mem_cons_of_mem H (hs K hK), hd, hb⟩
      · obtain ⟨hs, hp, _⟩ := (ih hnd E).mp he
        have hHE : H ∉ E := fun h => hn (hs H h)
        refine ⟨?_, ?_, ?_⟩
        · intro K hK
          rcases Finset.mem_insert.mp hK with rfl | hK
          · simp
          · exact List.mem_cons_of_mem H (hs K hK)
        · intro X hX Y hY hXY
          change X ∈ insert H E at hX
          change Y ∈ insert H E at hY
          rcases Finset.mem_insert.mp hX with rfl | hX
          · rcases Finset.mem_insert.mp hY with rfl | hY
            · exact (hXY rfl).elim
            · exact hd Y hY
          · rcases Finset.mem_insert.mp hY with hYeq | hY
            · rw [hYeq]
              exact (hd X hX).symm
            · exact hp hX hY hXY
        · intro k
          simpa only [total, Finset.sum_insert hHE] using hb k
    · rintro ⟨hs, hp, hb⟩
      by_cases hHF : H ∈ F
      · let E := F.erase H
        have hHE : H ∉ E := Finset.notMem_erase H F
        have hEq : insert H E = F := Finset.insert_erase hHF
        have hsub : E ⊆ F := Finset.erase_subset H F
        have hsum (k : Fin 3) : total F k = subInertia H k + total E k := by
          rw [← hEq]
          simp only [total, Finset.sum_insert hHE]
        right
        refine ⟨E, ⟨(ih hnd E).mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩, hEq⟩
        · intro K hK
          rcases List.mem_cons.mp (hs K (hsub hK)) with rfl | h
          · exact (hHE hK).elim
          · exact h
        · exact fun X hX Y hY hXY => hp (hsub hX) (hsub hY) hXY
        · intro k
          have h := hb k
          rw [hsum] at h
          omega
        · intro K hK
          exact hp hHF (hsub hK) (fun h => hHE (h ▸ hK))
        · intro k
          rw [← hsum]
          exact hb k
      · left
        refine (ih hnd F).mpr ⟨?_, hp, hb⟩
        intro K hK
        rcases List.mem_cons.mp (hs K hK) with rfl | h
        · exact (hHF hK).elim
        · exact h

theorem OMA.solution : type_of% @OMA.S_mo_304561_c2.main := by
  classical
  intro n G inst
  letI : Fintype G.Subgraph := Fintype.ofFinite _
  constructor
  · let S : Finset G.Subgraph := Finset.univ.filter (fun H => H ≠ ⊤)
    refine ⟨S.toList, Finset.nodup_toList S, ?_⟩
    intro H
    simp [S]
  · intro L hn hL F
    rw [solve, Finset.mem_filter, pack_spec _ _ hn]
    constructor
    · rintro ⟨⟨hs, hp, _⟩, ht⟩
      exact ⟨hp, fun H hH => (hL H).mp (hs H hH), fun k => (ht k).symm⟩
    · rintro ⟨hp, hs, ht⟩
      have he (k : Fin 3) : total F k = inertia G k := (ht k).symm
      exact ⟨⟨fun H hH => (hL H).mpr (hs H hH), hp, fun k => (he k).le⟩, he⟩
