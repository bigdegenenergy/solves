import OMAStatements.S_mo_105906_c2

open OMA.S_mo_105906_c2
open Module End

private theorem commonEigen {E : Type} [AddCommGroup E] [Module ℂ E]
    [Module.Finite ℂ E] [Nontrivial E] {ι : Type*}
    (F : ι → E →ₗ[ℂ] E) (comm : ∀ i j x, F i (F j x) = F j (F i x)) :
    ∃ x : E, x ≠ 0 ∧ ∀ i, ∃ z : ℂ, F i x = z • x := by
  classical
  suffices aux : ∀ n : ℕ, ∀ U : Submodule ℂ E, U ≠ ⊥ →
      Module.finrank ℂ U = n → (∀ i x, x ∈ U → F i x ∈ U) →
      ∃ x : E, x ∈ U ∧ x ≠ 0 ∧ ∀ i, ∃ z : ℂ, F i x = z • x by
    obtain ⟨x, _, hx, he⟩ := aux _ ⊤ top_ne_bot rfl (by simp)
    exact ⟨x, hx, he⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU hn hu
    by_cases good : ∃ x : E, x ∈ U ∧ x ≠ 0 ∧ ∀ i, ∃ z : ℂ, F i x = z • x
    · exact good
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    have bad : ¬ ∀ i, ∃ z : ℂ, F i x = z • x :=
      fun h => good ⟨x, hx, hx0, h⟩
    push_neg at bad
    obtain ⟨i, hi⟩ := bad
    let f : U →ₗ[ℂ] U := (F i).restrict (hu i)
    letI : Nontrivial U := ⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue f
    obtain ⟨y, hy, hy0⟩ := hz.exists_hasEigenvector
    let K : Submodule ℂ E := (LinearMap.ker (F i - z • LinearMap.id)) ⊓ U
    have key : ∀ a : E, a ∈ K ↔ F i a = z • a ∧ a ∈ U := by
      intro a
      change a ∈ LinearMap.ker (F i - z • LinearMap.id) ∧ a ∈ U ↔ _
      simp [LinearMap.mem_ker, sub_eq_zero]
    have hy' : F i (y : E) = z • (y : E) :=
      congrArg Subtype.val (mem_eigenspace_iff.mp hy)
    have hK : K ≠ ⊥ := by
      intro h
      have mem : (y : E) ∈ K := (key _).2 ⟨hy', y.property⟩
      rw [h, Submodule.mem_bot] at mem
      exact hy0 (Subtype.ext mem)
    have lt : K < U := by
      refine lt_of_le_of_ne inf_le_right ?_
      intro h
      exact hi z ((key x).1 (h.symm ▸ hx)).1
    have inv : ∀ j a, a ∈ K → F j a ∈ K := by
      intro j a ha
      obtain ⟨he, hmem⟩ := (key a).1 ha
      exact (key _).2 ⟨by rw [comm, he, map_smul], hu j a hmem⟩
    obtain ⟨a, ha, ha0, hae⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt lt) K hK rfl inv
    exact ⟨a, lt.le ha, ha0, hae⟩

theorem OMA.solution : type_of% @OMA.S_mo_105906_c2.main := by
  classical
  intro V _ _ _ _ _ _ _ _ _ _ _
  have line (v : V) : ∀ a : V, a ∈ Submodule.span ℂ {v} ↔ ∃ z : ℂ, a = z • v := by
    intro a
    rw [Submodule.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have line_ne (v : V) (hv : v ≠ 0) : Submodule.span ℂ {v} ≠ ⊥ := by
    intro h
    have hm : v ∈ Submodule.span ℂ {v} := Submodule.subset_span (by simp)
    rw [h, Submodule.mem_bot] at hm
    exact hv hm
  constructor
  · intro A _
    constructor
    · rintro ⟨z, v, hv, he⟩
      refine ⟨Submodule.span ℂ {v}, line_ne v hv, ?_, ?_⟩
      · exact Module.Finite.span_of_finite _ (Set.finite_singleton v)
      · intro a ha
        obtain ⟨c, rfl⟩ := (line v a).1 ha
        exact (line v _).2 ⟨c * z, by rw [map_smul, he, mul_smul]⟩
    · rintro ⟨W, hW, hfin, hinv⟩
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      letI : Nontrivial W := ⟨⟨w, hw⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩
      let f : W →ₗ[ℂ] W := A.toLinearMap.restrict hinv
      obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue f
      obtain ⟨v, he, hv⟩ := hz.exists_hasEigenvector
      exact ⟨z, v, fun h => hv (Subtype.ext h), congrArg Subtype.val (mem_eigenspace_iff.mp he)⟩
  · intro G _ _ _ ρ hcont S hd
    constructor
    · rintro ⟨v, hv, he⟩
      refine ⟨Submodule.span ℂ {v}, line_ne v hv, ?_, ?_, ?_⟩
      · exact Module.Finite.span_of_finite _ (Set.finite_singleton v)
      · intro g _ a ha
        obtain ⟨c, rfl⟩ := (line v a).1 ha
        obtain ⟨z, hz⟩ := he g
        exact (line v _).2 ⟨c * z, by rw [map_smul, hz, mul_smul]⟩
      · intro g _ h _ a ha
        obtain ⟨c, rfl⟩ := (line v a).1 ha
        obtain ⟨z, hz⟩ := he g
        obtain ⟨t, ht⟩ := he h
        simp only [map_smul, hz, ht, smul_smul]
        rw [mul_right_comm c t z]
    · rintro ⟨W, hW, hfin, hinv, hcomm⟩
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      letI : Nontrivial W := ⟨⟨w, hw⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩
      let F (g : S) : W →ₗ[ℂ] W :=
        (ρ g).toLinearEquiv.toLinearMap.restrict (hinv g g.property)
      obtain ⟨v, hv, he⟩ := commonEigen F (fun g h a =>
        Subtype.ext (hcomm g g.property h h.property a a.property))
      refine ⟨v, fun h => hv (Subtype.ext h), ?_⟩
      let L := Submodule.span ℂ {(v : V)}
      let M : Submonoid G :=
        { carrier := {g | ∀ a ∈ L, ρ g a ∈ L}
          one_mem' := by
            intro a ha
            rw [map_one]
            exact ha
          mul_mem' := by
            intro g h hg hh a ha
            rw [map_mul]
            exact hg _ (hh a ha) }
      have inc : S ⊆ M := by
        intro g hg a ha
        obtain ⟨c, rfl⟩ := (line v a).1 ha
        obtain ⟨z, hz⟩ := he ⟨g, hg⟩
        have hz' : ρ g v = z • (v : V) := congrArg Subtype.val hz
        exact (line v _).2 ⟨c * z, by rw [map_smul, hz', mul_smul]⟩
      have hc : IsClosed (L : Set V) := Submodule.closed_of_finiteDimensional L
      have hall : ∀ g : G, ρ g v ∈ L := by
        intro g
        apply (closure_minimal _ (hc.preimage (hcont v))) (hd g)
        intro h hh
        exact Submonoid.closure_le.2 inc hh _ (Submodule.subset_span (by simp))
      exact fun g => (line v _).1 (hall g)
