import OMAStatements.S_mo_509860_c2

open OMA.S_mo_509860_c2
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_509860_c2.main := by
  intro N _ _ _ m f g
  have hs (p : N) : IsOpen ({p} : Set N) := by
    let he := chartAt (Rn 0) p
    have hp : p ∈ he.source := mem_chart_source (Rn 0) p
    have hsource : he.source = {p} := by
      ext q
      constructor
      · intro hq
        exact Set.mem_singleton_iff.mpr
          (he.injOn hq hp (Subsingleton.elim (he q) (he p)))
      · intro hq
        simpa only [Set.mem_singleton_iff.mp hq] using hp
    rw [← hsource]
    exact he.open_source
  letI : DiscreteTopology N := discreteTopology_iff_isOpen_singleton.mpr hs
  haveI : Subsingleton N := by
    constructor
    intro p q
    have hc : IsClopen ({q} : Set N) := ⟨isClosed_singleton, hs q⟩
    have hu := hc.eq_univ ⟨q, Set.mem_singleton q⟩
    exact Set.mem_singleton_iff.mp (hu.symm ▸ Set.mem_univ p)
  refine ⟨inferInstance, ?_⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty N)
  let v := g p - f p
  refine ⟨fun z => z.2 + z.1 • v, fun z => z.2 - z.1 • v, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_snd.add (contDiff_fst.smul contDiff_const)
  · exact contDiff_snd.sub (contDiff_fst.smul contDiff_const)
  · intro t x
    exact ⟨sub_add_cancel _ _, add_sub_cancel_right _ _⟩
  · intro x
    simp
  · intro q
    rw [Subsingleton.elim q p]
    simp [v, add_comm (f p)]
