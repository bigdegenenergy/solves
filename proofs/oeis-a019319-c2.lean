import OMAStatements.S_oeis_a019319_c2

open OMA.S_oeis_a019319_c2

private def knightStep (p : Pos) (s t : Sq) : Pos :=
  ⟨put p.board s t (p.turn, .knight), !p.turn, rights p s t, none⟩

private def p₁ := knightStep start (6, 0) (5, 2)
private def p₂ := knightStep p₁ (6, 7) (5, 5)
private def p₃ := knightStep p₂ (5, 2) (6, 0)

private theorem knight_mem (p : Pos) (s t : Sq)
    (hs : s ∈ squares)
    (hp : p.board s = some (p.turn, .knight))
    (ht : t ∈ attacks p.board p.turn .knight s)
    (hf : ((p.board t).map Prod.fst != some p.turn) = true)
    (hc : (!inCheck (knightStep p s t).board p.turn) = true) :
    knightStep p s t ∈ next p := by
  unfold next
  refine List.mem_filter.mpr ⟨?_, hc⟩
  simp only [List.mem_append, List.mem_flatMap]
  first
  | refine Or.inl ⟨s, hs, ?_⟩
  | refine Or.inl (Or.inl ⟨s, hs, ?_⟩)
  rw [hp]
  simp only [if_pos rfl, if_neg (show Kind.knight ≠ Kind.pawn by decide)]
  exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, hf⟩, rfl⟩

private def p₄ := knightStep p₃ (5, 5) (6, 7)

private theorem advance (m n : ℕ) (p q : Pos) (hn : m + 1 = n)
    (hp : p ∈ positions m) (hq : q ∈ next p) : q ∈ positions n := by
  subst n
  rw [positions]
  exact Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hq⟩

private theorem move₁ : p₁ ∈ next start :=
  knight_mem start (6, 0) (5, 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem move₂ : p₂ ∈ next p₁ :=
  knight_mem p₁ (6, 7) (5, 5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem move₃ : p₃ ∈ next p₂ :=
  knight_mem p₂ (5, 2) (6, 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem move₄ : p₄ ∈ next p₃ :=
  knight_mem p₃ (5, 5) (6, 7) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem return_start : p₄ = start := by
  have hboard : p₄.board = start.board := by
    funext x
    obtain ⟨f, r⟩ := x
    fin_cases f <;> fin_cases r <;> rfl
  have hcastle : p₄.castle = start.castle := by
    funext c side
    cases c <;> cases side <;> rfl
  change Pos.mk p₄.board true p₄.castle none = Pos.mk start.board true start.castle none
  exact congrArg₂ (fun b c => Pos.mk b true c none) hboard hcastle

private theorem transport_mem (m n : ℕ) (p q : Pos) (hn : m = n) (hp : p = q)
    (h : p ∈ positions m) : q ∈ positions n := by
  subst n
  subst q
  exact h

private theorem cycle_at (i j k l : ℕ) (hi : 0 + 1 = i) (hj : i + 1 = j)
    (hk : j + 1 = k) (hl : k + 1 = l) : start ∈ positions l := by
  have h₀ : start ∈ positions 0 := Finset.mem_singleton_self start
  have h₁ := advance 0 i start p₁ hi h₀ move₁
  have h₂ := advance i j p₁ p₂ hj h₁ move₂
  have h₃ := advance j k p₂ p₃ hk h₂ move₃
  have h₄ := advance k l p₃ p₄ hl h₃ move₄
  exact transport_mem l l p₄ start rfl return_start h₄

private theorem initial_subset (n : ℕ) (h : start ∈ positions n) :
    positions 0 ⊆ positions n := by
  intro p hp
  have he : p = start := Finset.mem_singleton.mp hp
  exact transport_mem n n start p rfl he.symm h

private theorem cycle_subset_at (i j k l : ℕ) (hi : 0 + 1 = i) (hj : i + 1 = j)
    (hk : j + 1 = k) (hl : k + 1 = l) : positions 0 ⊆ positions l :=
  initial_subset l (cycle_at i j k l hi hj hk hl)

private theorem positions_step (n : ℕ) : positions n ⊆ positions (n + 4) := by
  induction n with
  | zero =>
      have h := cycle_subset_at 1 2 3 (0 + 4) rfl rfl rfl rfl
      with_reducible exact h
  | succ n ih =>
      intro p hp
      obtain ⟨q, hq, hm⟩ := Finset.mem_biUnion.mp hp
      change p ∈ positions ((n + 4) + 1)
      exact Finset.mem_biUnion.mpr ⟨q, ih hq, hm⟩

private theorem diagrams_step (n : ℕ) : diagrams n ⊆ diagrams (n + 4) := by
  intro d hd
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
  exact Finset.mem_image.mpr ⟨p, positions_step n hp, rfl⟩

private def kindCode : Kind → Fin 6
  | .king => 0
  | .queen => 1
  | .rook => 2
  | .bishop => 3
  | .knight => 4
  | .pawn => 5

private noncomputable instance : Fintype Kind :=
  Fintype.ofInjective kindCode (by
    intro x y h
    cases x <;> cases y <;> simp_all [kindCode, Fin.ext_iff])

private theorem stable_residue (r : ℕ) :
    ∃ k, ∀ j, k ≤ j → diagrams (4 * (j + 1) + r) = diagrams (4 * j + r) := by
  classical
  let f : ℕ → Finset Diagram := fun j => diagrams (4 * j + r)
  have hs (j : ℕ) : f j ⊆ f (j + 1) := by
    dsimp [f]
    rw [show 4 * (j + 1) + r = 4 * j + r + 4 by omega]
    exact diagrams_step (4 * j + r)
  have hm : Monotone f := monotone_nat_of_le_succ hs
  have hb : ∃ b : ℕ, ∀ j, (f j).card ≤ b :=
    ⟨Fintype.card Diagram, fun j => Finset.card_le_univ (f j)⟩
  let b := Nat.find hb
  have hbound : ∀ j, (f j).card ≤ b := Nat.find_spec hb
  have hmax : ∃ k, (f k).card = b := by
    by_contra h
    push_neg at h
    have hbpos : 0 < b := by
      have := h 0
      have := hbound 0
      omega
    have hsmall : ∀ j, (f j).card ≤ b - 1 := by
      intro j
      have := h j
      have := hbound j
      omega
    have hmin : b ≤ b - 1 := Nat.find_min' hb hsmall
    omega
  obtain ⟨k, hk⟩ := hmax
  refine ⟨k, fun j hj => ?_⟩
  have hc : b ≤ (f j).card := hk ▸ Finset.card_le_card (hm hj)
  exact (Finset.eq_of_subset_of_card_le (hs j) ((hbound (j + 1)).trans hc)).symm

private def stamp (d : Diagram) : List (Option (Bool × Kind)) :=
  (List.finRange 8).flatMap fun f => [d (f, 2), d (f, 3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 200000 in
private theorem initial_counts : a 0 = 1 ∧ a 1 = 20 := by
  constructor
  · rfl
  have hp : positions 1 = (next start).toFinset := by
    simp [positions]
  rw [a, diagrams, hp]
  have hl : (next start).length = 20 := by decide +kernel
  have hd : ((next start).map (stamp ∘ Pos.board)).toFinset.card = 20 := by decide +kernel
  have hi : ((next start).map (stamp ∘ Pos.board)).toFinset =
      (((next start).toFinset.image Pos.board).image stamp) := by
    rw [Finset.image_image]
    exact Multiset.toFinset_map (stamp ∘ Pos.board) (Multiset.ofList (next start))
  rw [hi] at hd
  apply Nat.le_antisymm
  · exact Finset.card_image_le.trans (hl ▸ List.toFinset_card_le (next start))
  · rw [← hd]
    exact Finset.card_image_le

theorem OMA.solution : type_of% @OMA.S_oeis_a019319_c2.main := by
  refine ⟨initial_counts, diagrams_step, ?_⟩
  obtain ⟨k₀, h₀⟩ := stable_residue 0
  obtain ⟨k₁, h₁⟩ := stable_residue 1
  obtain ⟨k₂, h₂⟩ := stable_residue 2
  obtain ⟨k₃, h₃⟩ := stable_residue 3
  refine ⟨4 * (k₀ + k₁ + k₂ + k₃), fun n hn => ?_⟩
  have he : diagrams (n + 4) = diagrams n := by
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    have close (r k : ℕ) (hr : n % 4 = r) (hk : k ≤ n / 4)
        (h : ∀ j, k ≤ j → diagrams (4 * (j + 1) + r) = diagrams (4 * j + r)) :
        diagrams (n + 4) = diagrams n := by
      have hstep := h (n / 4) hk
      have hx : 4 * (n / 4 + 1) + r = n + 4 := by omega
      have hy : 4 * (n / 4) + r = n := by omega
      simpa only [hx, hy] using hstep
    rcases hr with hr | hr | hr | hr
    · exact close 0 k₀ hr (by omega) h₀
    · exact close 1 k₁ hr (by omega) h₁
    · exact close 2 k₂ hr (by omega) h₂
    · exact close 3 k₃ hr (by omega) h₃
  exact ⟨he, congrArg Finset.card he⟩
