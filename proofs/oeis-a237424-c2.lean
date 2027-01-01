import OMAStatements.S_oeis_a237424_c2

open OMA.S_oeis_a237424_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a237424_c2.main) := by
  intro h
  let S : Set (Set ℕ) := {s | HasProperty s ∧ 3 ∈ s}
  have hseed : ({3} : Set ℕ) ∈ S := by
    change HasProperty ({3} : Set ℕ) ∧ 3 ∈ ({3} : Set ℕ)
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · intro a ha
      have ha' : a = 3 := by simpa using ha
      subst a
      decide
    · intro a ha b hb
      have ha' : a = 3 := by simpa using ha
      have hb' : b = 3 := by simpa using hb
      subst a
      subst b
      unfold IncreasingDigits
      decide
  have hbound : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ u ∈ S, ∀ t ∈ c, t ⊆ u := by
    intro c hc hchain hne
    obtain ⟨t, ht⟩ := hne
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨u, hu, hau⟩ := Set.mem_sUnion.mp ha
      exact (hc hu).1.1 a hau
    · intro a ha b hb
      obtain ⟨u, hu, hau⟩ := Set.mem_sUnion.mp ha
      obtain ⟨v, hv, hbv⟩ := Set.mem_sUnion.mp hb
      rcases hchain.total hu hv with huv | hvu
      · exact (hc hv).1.2 a (huv hau) b hbv
      · exact (hc hu).1.2 a hau b (hvu hbv)
    · exact Set.mem_sUnion.mpr ⟨t, ht, (hc ht).2⟩
    · intro u hu a ha
      exact Set.mem_sUnion.mpr ⟨u, hu, ha⟩
  obtain ⟨s, _, hs⟩ := zorn_subset_nonempty S hbound {3} hseed
  have hs' : HasProperty s ∧ 3 ∈ s := hs.1
  have hmax : Maximal HasProperty s := by
    refine ⟨hs'.1, ?_⟩
    intro t ht hst
    exact hs.2 (show t ∈ S from ⟨ht, hst hs'.2⟩) hst
  have h34 : 34 ∉ s := fun hm =>
    (show ¬ IncreasingDigits (3 * 34) by unfold IncreasingDigits; decide) (hs'.1.2 3 hs'.2 34 hm)
  have h7 : 7 ∉ s := fun hm =>
    (show ¬ IncreasingDigits (3 * 7) by unfold IncreasingDigits; decide) (hs'.1.2 3 hs'.2 7 hm)
  have hl : 34 ∈ leftFamily := ⟨2, by decide⟩
  have hr : 7 ∈ rightFamily := ⟨1, by decide⟩
  rcases h s hmax with hwhole | ⟨e, _, he⟩ | ⟨e, _, he⟩ | ⟨e, _, he⟩
  · exact h34 (hwhole.symm ▸ (show 34 ∈ whole from ⟨2, 0, by decide⟩))
  · exact h34 (he.symm ▸ Set.mem_union_right e hl)
  · exact h7 (he.symm ▸ Set.mem_union_right e hr)
  · exact h34 (he.symm ▸ Set.mem_union_right e (Set.mem_union_left rightFamily hl))
