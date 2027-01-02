import OMAStatements.S_oeis_a055188_c2

open OMA.S_oeis_a055188_c2

private theorem noun {xs : List ℕ} {x : ℕ} (h : x ∈ xs) :
    x ∈ nextSegment xs := by
  exact List.mem_flatMap.mpr ⟨x, by simpa using h, by simp⟩

private theorem adjective {xs : List ℕ} {x : ℕ} (h : x ∈ xs) :
    xs.count x ∈ nextSegment xs := by
  exact List.mem_flatMap.mpr ⟨x, by simpa using h, by simp⟩

private theorem positive (n : ℕ) (x : ℕ) (h : x ∈ written n) : 0 < x := by
  induction n generalizing x with
  | zero =>
    have hx : x = 2 := by simpa [written] using h
    omega
  | succ n ih =>
    rw [written, List.mem_append] at h
    rcases h with h | h
    · exact ih x h
    · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp h
      have hy' : y ∈ written n := by simpa using hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact List.count_pos_iff.mpr hy'
      · exact ih _ hy'

private theorem count_pairs (f : ℕ → ℕ) (x : ℕ) (ys : List ℕ) :
    (ys.flatMap fun y => [f y, y]).count x ≤ ys.length + ys.count x := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.count_append, List.count_cons, List.count_nil,
      List.length_cons, beq_iff_eq]
    split <;> split <;> simp_all <;> omega

private theorem erase_nodup (xs : List ℕ) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a as =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, erase_nodup _⟩
    intro hm
    have hf := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2
    simpa using hf
termination_by xs.length
decreasing_by
  have hb := List.length_filter_le (fun b => !(b == a)) as
  simp only [List.length_cons]
  omega

private theorem count_grows (n : ℕ) : n + 1 ≤ (written n).count 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := noun (List.count_pos_iff.mp (show 0 < (written n).count 2 by omega))
    have hp := List.count_pos_iff.mpr h
    rw [written, List.count_append]
    omega

private theorem below (N : ℕ) (hN : 2 < N) (k : ℕ)
    (hk : ∀ j ≤ k, ∀ y, (written j).count y < N) :
    ∀ y ∈ written k, y < N := by
  induction k with
  | zero =>
    intro y hy
    simpa [written, show y = 2 by simpa [written] using hy] using hN
  | succ k ih =>
    intro y hy
    have hk' : ∀ j ≤ k, ∀ z, (written j).count z < N :=
      fun j hj => hk j (by omega)
    rw [written, List.mem_append] at hy
    rcases hy with hy | hy
    · exact ih hk' _ hy
    · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hk' k le_rfl z
      · exact ih hk' _ (by simpa using hz)

theorem OMA.solution : type_of% @OMA.S_oeis_a055188_c2.main := by
  refine ⟨?_, ?_, fun x n => positive n x, by decide⟩
  · intro N hN
    by_cases hs : N ≤ 2
    · interval_cases N
      · exact ⟨1, 1, by decide⟩
      · exact ⟨2, 0, by decide⟩
    have hbig : 2 < N := by omega
    classical
    let P (j : ℕ) := ∃ x, N ≤ (written j).count x
    have hex : ∃ j, P j := ⟨N, 2, by have := count_grows N; omega⟩
    have hzero : ¬ P 0 := by
      rintro ⟨x, hx⟩
      have hb := List.count_le_length (a := x) (l := written 0)
      change (written 0).count x ≤ 1 at hb
      omega
    cases hj : Nat.find hex with
    | zero => exact False.elim (hzero (hj ▸ Nat.find_spec hex))
    | succ k =>
      obtain ⟨x, hx⟩ : P (k + 1) := hj ▸ Nat.find_spec hex
      have hk : ∀ j ≤ k, ∀ y, (written j).count y < N := by
        intro j hjk y
        by_contra! hy
        apply Nat.find_min hex (show j < Nat.find hex by omega)
        exact ⟨y, hy⟩
      let ys := (written k).eraseDups
      have hn : ys.Nodup := erase_nodup _
      have hsub : ys.toFinset ⊆ Finset.Ico 1 N := by
        intro y hy
        have hm : y ∈ written k := by simpa [ys] using hy
        exact Finset.mem_Ico.mpr ⟨positive k y hm, below N hbig k hk y hm⟩
      have hlen : ys.length ≤ N - 1 := by
        simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_card hsub
      have hcnt : ys.count x ≤ 1 := (List.nodup_iff_count_le_one.mp hn) x
      have hb := count_pairs (fun y => (written k).count y) x ys
      change (nextSegment (written k)).count x ≤ ys.length + ys.count x at hb
      have hprev := hk k le_rfl x
      have hu : (written (k + 1)).count x ≤ 2 * N - 1 := by
        rw [written, List.count_append]
        omega
      have hm : x ∈ written (k + 1) := List.count_pos_iff.mp (by omega)
      refine ⟨(written (k + 1)).count x, k + 2, hx, hu, ?_⟩
      rw [show k + 2 = (k + 1) + 1 by omega, written]
      exact List.mem_append_right _ (adjective hm)
  · intro x n hx k hnk
    apply noun
    induction k, hnk using Nat.le_induction with
    | base => exact hx
    | succ j hj ih =>
      rw [written]
      exact List.mem_append_left _ ih
