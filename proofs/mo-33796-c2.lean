import OMAStatements.S_mo_33796_c2

open OMA.S_mo_33796_c2

theorem OMA.solution : type_of% @OMA.S_mo_33796_c2.main := by
  intro α _ p d T
  have sum_eq (l : List α) (hn : l.Nodup) :
      (l.map p).sum = ∑ i ∈ l.toFinset, p i := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have h := List.nodup_cons.mp hn
      simpa [Finset.sum_insert, h.1] using congrArg (p x + ·) (ih h.2)
  have take_left (l : List α) (x : α) (k : ℕ) (hk : k < l.length) :
      (l ++ [x]).take (k + 1) = l.take (k + 1) := by
    rw [List.take_append_of_le_length (by omega)]
  have last_test (l : List α) (x : α) (hf : Feasible p d (l ++ [x])) :
      ((l ++ [x]).map p).sum ≤ d x := by
    simpa using hf l.length (by simp)
  constructor
  · rintro ⟨l, hn, rfl, hf⟩
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l x ih =>
      intro S hS hne
      by_cases hx : x ∈ S
      · refine ⟨x, hx, le_trans ?_ (last_test l x hf)⟩
        rw [sum_eq _ hn]
        exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => Nat.zero_le _
      · apply ih (List.nodup_append.mp hn).1 ?_ S ?_ hne
        · intro k hk
          have hk' : k < (l ++ [x]).length := by simpa using Nat.lt.step hk
          have h := hf k hk'
          rw [take_left l x k hk, List.getElem_append_left hk] at h
          exact h
        · intro y hy
          have h := hS hy
          simp at h ⊢
          exact h.resolve_left (fun e => hx (e ▸ hy))
  · refine Finset.strongInductionOn T ?_
    intro T ih
    intro h
    by_cases hne : T.Nonempty
    · obtain ⟨x, hx, hd⟩ := h T (fun _ hmem => hmem) hne
      have hs := Finset.erase_subset x T
      obtain ⟨l, hn, hl, hf⟩ := ih (T.erase x) (Finset.erase_ssubset hx)
        (fun S hS => h S (hS.trans hs))
      have hx' : x ∉ l := by
        simpa [← List.mem_toFinset, hl] using (Finset.notMem_erase x T)
      have hn' : (l ++ [x]).Nodup := by
        simp [List.nodup_append, hn, hx', List.disjoint_left]
        rintro a ha rfl
        exact hx' ha
      have hl' : (l ++ [x]).toFinset = T := by
        rw [List.toFinset_append, hl]
        simpa only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
          Finset.union_comm (T.erase x) {x}, Finset.singleton_union] using Finset.insert_erase hx
      refine ⟨l ++ [x], hn', hl', ?_⟩
      intro k hk
      by_cases hkl : k < l.length
      · rw [take_left l x k hkl, List.getElem_append_left hkl]
        exact hf k hkl
      · have he : k = l.length := by simp at hk; omega
        subst k
        rw [List.take_of_length_le (by simp), sum_eq _ hn', hl']
        simpa using hd
    · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      exact ⟨[], by simp, by simp [he], by simp [Feasible]⟩
