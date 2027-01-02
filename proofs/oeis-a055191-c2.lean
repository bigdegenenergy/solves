import OMAStatements.S_oeis_a055191_c2

open OMA.S_oeis_a055191_c2

private theorem segLen (xs : List ℕ) :
    (nextSegment xs).length = 2 * xs.eraseDups.length := by
  unfold nextSegment
  induction xs.eraseDups with
  | nil => rfl
  | cons x ys ih => simp [ih, Nat.mul_succ, Nat.add_comm] <;> omega

private theorem pair_mem {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    xs.count x ∈ nextSegment xs ∧ x ∈ nextSegment xs := by
  have h : x ∈ xs.eraseDups := by simpa using hx
  constructor <;> exact List.mem_flatMap.mpr ⟨x, h, by simp⟩

private theorem five_mem (t : ℕ) : 5 ∈ stage t := by
  induction t with
  | zero => simp [stage]
  | succ t ih => exact List.mem_append_left _ ih

private theorem stagePrefix {s t : ℕ} (h : s ≤ t) : stage s <+: stage t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih => exact ih.trans ⟨_, rfl⟩

private theorem stage_pos (t : ℕ) : ∀ x ∈ stage t, 0 < x := by
  induction t with
  | zero => simp [stage]
  | succ t ih =>
    intro x hx
    change x ∈ stage t ++ nextSegment (stage t) at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      have hy' : y ∈ stage t := by simpa using hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with hxy | hxy
      · rw [hxy]
        exact List.count_pos_iff.mpr hy'
      · rw [hxy]
        exact ih y hy'

private theorem stageLong (t : ℕ) : t < (stage t).length := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hp := List.length_pos_of_mem (pair_mem (five_mem t)).2
    change t + 1 < (stage t ++ nextSegment (stage t)).length
    rw [List.length_append]
    omega

private theorem getStage {n t : ℕ} (hn : 1 ≤ n) (ht : n ≤ (stage t).length) :
    a n = (stage t).getD (n - 1) 0 := by
  have same {s u : ℕ} (h : s ≤ u) (hs : n ≤ (stage s).length) :
      (stage s).getD (n - 1) 0 = (stage u).getD (n - 1) 0 := by
    obtain ⟨tail, e⟩ := stagePrefix h
    rw [← e]
    exact (List.getD_append _ _ _ _ (by omega)).symm
  rcases le_total n t with h | h
  · exact same h (by have := stageLong n; omega)
  · exact (same h ht).symm

private theorem stage_in_image {t n : ℕ} (ht : (stage t).length ≤ n)
    {x : ℕ} (hx : x ∈ stage t) : x ∈ (Finset.Icc 1 n).image a := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hx
  refine Finset.mem_image.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [getStage (t := t) (by omega) (by omega)]
  simpa [List.getD_eq_getElem, hi] using e

private theorem dedup_nodup (xs : List ℕ) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x ys =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, dedup_nodup _⟩
termination_by xs.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem dedup_card (xs : List ℕ) : xs.toFinset.card = xs.eraseDups.length := by
  have he : xs.eraseDups.toFinset = xs.toFinset := by
    ext x
    simp
  rw [← he, List.toFinset_card_of_nodup (dedup_nodup _)]

private theorem stage_card_mono {s t : ℕ} (h : s ≤ t) :
    (stage s).toFinset.card ≤ (stage t).toFinset.card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨tail, e⟩ := stagePrefix h
  rw [← e]
  exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))

private theorem stage_length_bound (t : ℕ) :
    (stage (t + 1)).length ≤ 3 + 2 * t * (stage t).toFinset.card := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hc := stage_card_mono (Nat.le_succ t)
    have hm := Nat.mul_le_mul_left (2 * t) hc
    change (stage (t + 1) ++ nextSegment (stage (t + 1))).length ≤ _
    rw [List.length_append, segLen, ← dedup_card]
    calc
      (stage (t + 1)).length + 2 * (stage (t + 1)).toFinset.card ≤
          (3 + 2 * t * (stage (t + 1)).toFinset.card) + 2 * (stage (t + 1)).toFinset.card :=
        Nat.add_le_add_right (ih.trans (Nat.add_le_add_left hm 3)) _
      _ = 3 + 2 * (t + 1) * (stage (t + 1)).toFinset.card := by ring

private def fiveCount (t : ℕ) : ℕ := (stage t).count 5

private theorem count_strict : StrictMono fiveCount := by
  apply strictMono_nat_of_lt_succ
  intro t
  have hp := List.count_pos_iff.mpr (pair_mem (five_mem t)).2
  change (stage t).count 5 < (stage t ++ nextSegment (stage t)).count 5
  rw [List.count_append]
  omega

private theorem count_mem {s t : ℕ} (h : s < t) : fiveCount s ∈ stage t := by
  have hm : fiveCount s ∈ stage (s + 1) := List.mem_append_right _ (pair_mem (five_mem s)).1
  obtain ⟨tail, e⟩ := stagePrefix (show s + 1 ≤ t by omega)
  rw [← e]
  exact List.mem_append_left _ hm

private theorem stage_card (t : ℕ) : t ≤ (stage t).toFinset.card := by
  have sub : (Finset.range t).image fiveCount ⊆ (stage t).toFinset := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (count_mem (Finset.mem_range.mp hs))
  simpa [Finset.card_image_of_injective _ count_strict.injective] using Finset.card_le_card sub

private theorem prefix_bound (n : ℕ) (hn : 1 ≤ n) :
    n ≤ 2 * ((Finset.Icc 1 n).image a).card * (((Finset.Icc 1 n).image a).card + 1) := by
  let d := ((Finset.Icc 1 n).image a).card
  have hd : 1 ≤ d := Finset.card_pos.mpr ⟨a 1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, rfl⟩⟩
  have hex : ∃ t, n ≤ (stage t).length := ⟨n, by have := stageLong n; omega⟩
  have ht := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he] at ht
    change n ≤ 1 at ht
    exact ht.trans (by nlinarith)
  | succ t =>
    rw [he] at ht
    have hlt : (stage t).length < n := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.find_min' hex h
      omega
    have hc : (stage t).toFinset.card ≤ d := Finset.card_le_card (by
      intro x hx
      exact stage_in_image (Nat.le_of_lt hlt) (List.mem_toFinset.mp hx))
    change n ≤ 2 * d * (d + 1)
    cases t with
    | zero =>
      change n ≤ 3 at ht
      have hm : 2 * 1 * (1 + 1) ≤ 2 * d * (d + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) (Nat.succ_le_succ hd)
      omega
    | succ t =>
      have hd2 : 2 ≤ d := (show 2 ≤ (stage 1).toFinset.card by decide).trans
        ((stage_card_mono (s := 1) (t := t + 1) (by omega)).trans hc)
      have hmul : 2 * (t + 1) * (stage (t + 1)).toFinset.card ≤ 2 * d * d :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ((stage_card (t + 1)).trans hc)) hc
      have hb := ht.trans ((stage_length_bound (t + 1)).trans (Nat.add_le_add_left hmul 3))
      rw [Nat.mul_succ]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a055191_c2.main := by
  have pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
    have hi : n - 1 < (stage n).length := by have := stageLong n; omega
    unfold a
    rw [List.getD_eq_getElem _ _ hi]
    exact stage_pos n _ (List.getElem_mem hi)
  refine ⟨by decide, pos, prefix_bound, ?_⟩
  intro h
  let d := h.toFinset.card
  let n := 2 * d * (d + 1) + 1
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hc : ((Finset.Icc 1 n).image a).card ≤ d := Finset.card_le_card (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := (Finset.mem_Icc.mp hi).1
    exact h.mem_toFinset.mpr ⟨pos i hi', i, hi', rfl⟩)
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) (Nat.succ_le_succ hc)
  have hb := (prefix_bound n hn).trans hm
  dsimp [n] at hb
  omega
