import OMAStatements.S_oeis_a217626_c2

open OMA.S_oeis_a217626_c2

private def shift (c a : ℕ) : ℕ := if a < c then a else a + 2

private def expand : List ℕ → List ℕ
  | [] => []
  | c :: t => (c+2) :: (c+1) :: c :: t.map (shift c)

private theorem shift_injective (c : ℕ) : Function.Injective (shift c) := by
  intro a b h
  unfold shift at h
  split at h <;> split at h <;> omega

private theorem expand_injective : Function.Injective expand := by
  intro a b h
  cases a <;> cases b <;> simp [expand] at h ⊢
  rename_i c t d u
  rcases h with ⟨hcd, h⟩
  subst d
  exact ⟨rfl, List.map_injective_iff.mpr (shift_injective c) h⟩

private theorem mem_rows {m : ℕ} {s : List ℕ} :
    s ∈ rows m ↔ s.Perm (List.range m) := by
  simp [rows, List.mem_permutations]

private theorem expand_perm {c : ℕ} {t : List ℕ}
    (h : (c :: t).Perm (List.range 8)) :
    (expand (c :: t)).Perm (List.range 10) := by
  have hn := h.nodup_iff.mpr (List.nodup_range (n := 8))
  have ht : ∀ a, a ∈ t ↔ a < 8 ∧ a ≠ c := by
    intro a
    have he : a ∈ c :: t ↔ a < 8 := by simp [h.mem_iff]
    rw [List.nodup_cons] at hn
    constructor
    · intro ha
      refine ⟨he.mp (List.mem_cons_of_mem c ha), ?_⟩
      rintro rfl
      exact hn.1 ha
    · rintro ⟨ha, hc⟩
      simpa [hc] using he.mpr ha
  have hc : c < 8 := by
    simpa using h.mem_iff.mp List.mem_cons_self
  have hr : ∀ a ∈ t, shift c a < c ∨ c + 2 < shift c a := by
    intro a ha
    have hh := (ht a).mp ha
    unfold shift
    split <;> omega
  apply List.perm_ext_iff_of_nodup _ List.nodup_range |>.mpr
  · intro a
    simp only [expand, List.mem_cons, List.mem_map, List.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | ⟨b, hb, rfl⟩)
      · omega
      · omega
      · omega
      · have hh := (ht b).mp hb
        unfold shift
        split <;> omega
    · intro ha
      by_cases h₁ : a < c
      · exact Or.inr (Or.inr (Or.inr ⟨a, (ht a).mpr (by omega), if_pos h₁⟩))
      by_cases h₂ : c+2 < a
      · refine Or.inr (Or.inr (Or.inr ⟨a-2, (ht _).mpr (by omega), ?_⟩))
        unfold shift
        split <;> omega
      omega
  · have hnot : ∀ a, c ≤ a → a ≤ c+2 → a ∉ t.map (shift c) := by
      intro a h₁ h₂ ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have hh := hr b hb
      omega
    rw [List.nodup_cons] at hn
    have hm := hn.2.map (shift_injective c)
    simp [expand, List.nodup_cons, hnot c (by omega) (by omega),
      hnot (c+1) (by omega) (by omega), hnot (c+2) (by omega) (by omega), hm] <;> omega

private theorem expand_window (c : ℕ) (hc : c < 8) (t : List ℕ) :
    (window (3 : ℕ).factorial (expand (c :: t))).length = (3 : ℕ).factorial ∧
    word 4 (window (3 : ℕ).factorial (expand (c :: t))) = target 3 4 := by
  simp only [expand]
  generalize t.map (shift c) = u
  have htarget : target 3 4 = [-58] := by decide
  rw [htarget]
  interval_cases c <;>
    norm_num [Nat.factorial, window, advance, List.find?, List.orderedInsert,
      word, Function.iterate_succ_apply', differences, decimal, target] <;>
    ring_nf <;> norm_num

private def extra : List ℕ := [2, 0, 9, 8, 7, 6, 5, 4, 3, 1]

private theorem extra_mem : extra ∈ starts 3 10 4 := by
  rw [starts, Finset.mem_filter, mem_rows]
  constructor
  · apply List.perm_ext_iff_of_nodup (by decide) (by decide) |>.mpr
    intro a
    simp [extra, List.range_succ] <;> omega
  · decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a217626_c2.main) := by
  intro h
  let s := (rows 8).image expand
  have he : extra ∉ s := by
    intro hh
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hh
    cases a with
    | nil => simp [expand, extra] at ha
    | cons c t => simp [expand, extra] at ha
  have hs : insert extra s ⊆ starts 3 10 4 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact extra_mem
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hp := mem_rows.mp hb
    cases b with
    | nil => simp at hp
    | cons c t =>
      have hc : c < 8 := by
        simpa using hp.mem_iff.mp List.mem_cons_self
      exact Finset.mem_filter.mpr ⟨mem_rows.mpr (expand_perm hp), expand_window c hc t⟩
  have hs_card : s.card = 40320 := by
    rw [Finset.card_image_of_injective _ expand_injective, rows,
      List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
      List.length_permutations, List.length_range]
    decide
  have hbound := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem he, hs_card] at hbound
  have heq := (h 3 10 4 (by decide) (by decide) (by decide) (by decide)).1
  norm_num [Nat.factorial] at heq
  omega
