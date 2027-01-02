import OMAStatements.S_oeis_a006415_c2

open OMA.S_oeis_a006415_c2
open scoped BigOperators


private def binTerm (n k : ℕ) : ℕ :=
  if k ≤ n then (n + 4).choose (n - k) else 0

private theorem splitTerm (n k : ℕ) :
    (if k ≤ n then (n + 5).choose (n - k) else 0) =
      binTerm n k + binTerm n (k + 1) := by
  by_cases h : k ≤ n
  · by_cases h' : k + 1 ≤ n
    · have hs : n - k = (n - (k + 1)) + 1 := by omega
      rw [if_pos h, binTerm, if_pos h, binTerm, if_pos h', hs,
        Nat.choose_succ_succ]
      exact Nat.add_comm _ _
    · have hs : n = k := by omega
      simp [binTerm, hs, h']
  · have h' : ¬ k + 1 ≤ n := by omega
    simp [binTerm, h, h']

private theorem fiberCard (n k : ℕ) :
    Nat.card (PLift (k ≤ n) × Sym (Fin 6 ⊕ Fin k) (n - k)) =
      binTerm n k + binTerm n (k + 1) := by
  rw [← splitTerm]
  classical
  rw [Nat.card_prod]
  by_cases h : k ≤ n
  · letI : Unique (PLift (k ≤ n)) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    rw [if_pos h, Nat.card_unique, one_mul, Nat.card_eq_fintype_card]
    rw [Sym.card_sym_eq_choose]
    congr 1
    simp
    omega
  · letI : IsEmpty (PLift (k ≤ n)) := ⟨fun a => h a.down⟩
    simp [h]

private def group (k : ℕ) := skeletons.toFinset.filter fun c => c.2.length = k

private theorem supportSubset {ds s : List Chord} (hs : s ∈ supports ds) :
    s ⊆ ds := by
  induction ds generalizing s with
  | nil => simpa [supports] using hs
  | cons d ds ih =>
    simp only [supports, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨t, ht, rfl⟩
    · intro x hx
      exact List.mem_cons_of_mem _ (ih hs hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (List.mem_filter.mp ht).1 hx)

private theorem supportsNodup {ds : List Chord} (hd : ds.Nodup) :
    (supports ds).Nodup := by
  induction ds with
  | nil => simp [supports]
  | cons d ds ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    rw [supports]
    apply (ih hd).append
    · exact ((List.nodup_map_iff List.cons_injective).2
        ((ih hd).filter _))
    · apply List.disjoint_left.mpr
      intro s hs ht
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ht
      exact hn (supportSubset hs List.mem_cons_self)

private theorem skeletonNodup : skeletons.Nodup := by
  apply List.Nodup.filter
  exact (show toroidal.Nodup by decide).product (supportsNodup (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem listCounts :
    skeletons.countP (fun c => decide (c.2.length = 0)) = 4 ∧
    skeletons.countP (fun c => decide (c.2.length = 1)) = 80 ∧
    skeletons.countP (fun c => decide (c.2.length = 2)) = 376 ∧
    skeletons.countP (fun c => decide (c.2.length = 3)) = 620 ∧
    skeletons.countP (fun c => decide (c.2.length = 4)) = 330 := by decide

private theorem counts :
    (group 0).card = 4 ∧ (group 1).card = 80 ∧ (group 2).card = 376 ∧
    (group 3).card = 620 ∧ (group 4).card = 330 := by
  simpa only [group, skeletonNodup.card_eq_countP] using listCounts

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem listBounded :
    skeletons.all (fun c => decide (c.2.length ≤ 4)) = true := by decide

private theorem bounded (c : List Chord × List Chord) (hc : c ∈ skeletons.toFinset) :
    c.2.length ≤ 4 :=
  of_decide_eq_true (List.all_eq_true.mp listBounded c (List.mem_toFinset.mp hc))

private theorem groupSum (f : ℕ → ℕ) :
    (∑ c ∈ skeletons.toFinset, f c.2.length) =
      4 * f 0 + 80 * f 1 + 376 * f 2 + 620 * f 3 + 330 * f 4 := by
  classical
  have part (k : ℕ) :
      (∑ c ∈ skeletons.toFinset, if c.2.length = k then f k else 0) =
        (group k).card * f k := by
    rw [← Finset.sum_filter]
    simp [group]
  have split (c : List Chord × List Chord) (hc : c ∈ skeletons.toFinset) :
      f c.2.length =
        (if c.2.length = 0 then f 0 else 0) +
        (if c.2.length = 1 then f 1 else 0) +
        (if c.2.length = 2 then f 2 else 0) +
        (if c.2.length = 3 then f 3 else 0) +
        (if c.2.length = 4 then f 4 else 0) := by
    have hb := bounded c hc
    interval_cases h : c.2.length <;> simp [h]
  rw [Finset.sum_congr rfl split]
  simp only [Finset.sum_add_distrib, part, counts.1, counts.2.1, counts.2.2.1,
    counts.2.2.2.1, counts.2.2.2.2]

theorem OMA.solution : type_of% @OMA.S_oeis_a006415_c2.main := by
  intro n
  classical
  change Nat.card (TreeRootedMap n) = _
  calc
    _ = ∑ c ∈ skeletons.toFinset, (binTerm n c.2.length + binTerm n (c.2.length + 1)) := by
      rw [Nat.card_sigma, ← Finset.sum_attach skeletons.toFinset]
      exact Finset.sum_congr rfl fun c _ => fiberCard n c.val.2.length
    _ = 4 * binTerm n 0 + 84 * binTerm n 1 + 456 * binTerm n 2 +
        996 * binTerm n 3 + 950 * binTerm n 4 + 330 * binTerm n 5 := by
      rw [groupSum (fun k => binTerm n k + binTerm n (k + 1))]
      ring
    _ = _ := by
      simp only [binTerm, Nat.zero_le, if_true, Nat.sub_zero, mul_ite, mul_zero]
