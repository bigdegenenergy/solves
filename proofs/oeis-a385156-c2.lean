import OMAStatements.S_oeis_a385156_c2

open OMA.S_oeis_a385156_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a385156_c2.main := by
  classical
  intro V G loop sym
  have involutive : compl (compl G) = G := by
    funext x y
    apply propext
    constructor
    · intro h
      apply Classical.byContradiction
      intro hn
      exact h.2 ⟨h.1, hn⟩
    · intro h
      have hxy : x ≠ y := by
        intro e
        subst y
        exact loop x h
      exact ⟨hxy, fun hc => hc.2 h⟩
  have prime : ∀ H : Rel V, primeGraph H → primeGraph (compl H) := by
    intro H hp S pair outside uniform
    apply hp S pair outside
    intro w hw u v hu hv
    have hwu : w ≠ u := fun e => hw (e.symm ▸ hu)
    have hwv : w ≠ v := fun e => hw (e.symm ▸ hv)
    have he := uniform w hw u v hu hv
    constructor
    · intro h
      apply Classical.byContradiction
      intro hn
      exact (he.mpr ⟨hwv, hn⟩).2 h
    · intro h
      apply Classical.byContradiction
      intro hn
      exact (he.mp ⟨hwu, hn⟩).2 h
  have split : ∀ H : Rel V, splitGraph H → splitGraph (compl H) := by
    intro H h
    obtain ⟨S, hs⟩ := h
    refine ⟨fun x => ¬ S x, ?_⟩
    intro x y hxy
    obtain ⟨hc, hi⟩ := hs x y hxy
    exact ⟨fun hx hy => ⟨hxy, hi hx hy⟩,
      fun hx hy hxy' => hxy'.2 (hc (Classical.not_not.mp hx) (Classical.not_not.mp hy))⟩
  refine ⟨fun x h => h.1 rfl, fun x y h => ⟨Ne.symm h.1, fun h' => h.2 (sym y x h')⟩, ?_⟩
  change (primeGraph G ∧ ¬splitGraph G ∧ avoids G ∧ avoids (compl G)) ↔
    (primeGraph (compl G) ∧ ¬splitGraph (compl G) ∧ avoids (compl G) ∧ avoids (compl (compl G)))
  rw [involutive]
  constructor
  · intro hgood
    obtain ⟨hp, hs, ha, hb⟩ := hgood
    refine ⟨prime G hp, ?_, hb, ha⟩
    intro h
    apply hs
    have hh := split (compl G) h
    rw [involutive] at hh
    exact hh
  · intro hgood
    obtain ⟨hp, hs, hb, ha⟩ := hgood
    refine ⟨?_, fun h => hs (split G h), ha, hb⟩
    have hh := prime (compl G) hp
    rw [involutive] at hh
    exact hh
