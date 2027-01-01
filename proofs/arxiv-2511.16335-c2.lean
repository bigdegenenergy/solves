import OMAStatements.S_arxiv_2511_16335_c2

namespace OMA.P_arxiv_2511_16335_c2

open OMA.S_arxiv_2511_16335_c2

/-!
Disproof of Conjecture 1.8 (and hence of the conjunction of Conjectures 1.7 and 1.8) from
arXiv:2511.16335.

We take the 12-vertex lexicographic product `C_6[2 K_1]`, realized on `Fin 12` by declaring
`u` and `v` adjacent iff `u % 6` and `v % 6` differ by `±1 (mod 6)`.
1. `counterG` is connected.
2. Its complement is connected and `counterG ≠ ⊤`, so `counterG` is not a standard fast join.
3. Each twin pair `{i, i + 6}` and each monochromatic triple `{w₀, w₂, w₄}` (with residues
   `r, r + 2, r + 4 mod 6`) is a standard fort. Consequently every standard zero forcing set
   contains at least one vertex from every fiber and completely fills at least one of the two
   other fibers in the same parity class as any white vertex, which forces every white vertex
   in round 1. Since `Set.univ \ {0}` is a forcing set, `Set.univ` is not minimal, so every
   minimal standard forcing set has propagation time 1, giving `upperStdPropTime counterG = 1`.
-/

def counterG : SimpleGraph (Fin 12) where
  Adj u v := (u.val + 1) % 6 = v.val % 6 ∨ (v.val + 1) % 6 = u.val % 6
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

private lemma adj_of_val {u v : Fin 12}
    (h : (u.val + 1) % 6 = v.val % 6 ∨ (v.val + 1) % 6 = u.val % 6) :
    counterG.Adj u v := h

private lemma not_adj_of_val {u v : Fin 12}
    (h : (u.val + 1) % 6 ≠ v.val % 6 ∧ (v.val + 1) % 6 ≠ u.val % 6) :
    ¬ counterG.Adj u v := by
  intro hadj
  rcases hadj with h1 | h2
  · exact h.1 h1
  · exact h.2 h2

lemma counterG_connected : counterG.Connected := by
  have hreach : ∀ v : Fin 12, counterG.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (adj_of_val (by decide))
    · exact (SimpleGraph.Adj.reachable (adj_of_val (u := (0 : Fin 12)) (v := 1) (by decide))).trans
        (SimpleGraph.Adj.reachable (adj_of_val (u := (1 : Fin 12)) (v := 2) (by decide)))
    · exact ((SimpleGraph.Adj.reachable (adj_of_val (u := (0 : Fin 12)) (v := 1) (by decide))).trans
        (SimpleGraph.Adj.reachable (adj_of_val (u := (1 : Fin 12)) (v := 2) (by decide)))).trans
        (SimpleGraph.Adj.reachable (adj_of_val (u := (2 : Fin 12)) (v := 3) (by decide)))
    · exact (SimpleGraph.Adj.reachable (adj_of_val (u := (0 : Fin 12)) (v := 5) (by decide))).trans
        (SimpleGraph.Adj.reachable (adj_of_val (u := (5 : Fin 12)) (v := 4) (by decide)))
    · exact SimpleGraph.Adj.reachable (adj_of_val (by decide))
    · exact (SimpleGraph.Adj.reachable (adj_of_val (u := (0 : Fin 12)) (v := 1) (by decide))).trans
        (SimpleGraph.Adj.reachable (adj_of_val (u := (1 : Fin 12)) (v := 6) (by decide)))
    · exact SimpleGraph.Adj.reachable (adj_of_val (by decide))
    · exact (SimpleGraph.Adj.reachable (adj_of_val (u := (0 : Fin 12)) (v := 1) (by decide))).trans
        (SimpleGraph.Adj.reachable (adj_of_val (u := (1 : Fin 12)) (v := 8) (by decide)))
    · exact ((SimpleGraph.Adj.reachable (adj_of_val (u := (0 : Fin 12)) (v := 1) (by decide))).trans
        (SimpleGraph.Adj.reachable (adj_of_val (u := (1 : Fin 12)) (v := 2) (by decide)))).trans
        (SimpleGraph.Adj.reachable (adj_of_val (u := (2 : Fin 12)) (v := 9) (by decide)))
    · exact (SimpleGraph.Adj.reachable (adj_of_val (u := (0 : Fin 12)) (v := 5) (by decide))).trans
        (SimpleGraph.Adj.reachable (adj_of_val (u := (5 : Fin 12)) (v := 10) (by decide)))
    · exact SimpleGraph.Adj.reachable (adj_of_val (by decide))
  exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)

lemma counterG_not_stdFastJoin : ¬ IsStdFastJoin counterG := by
  rintro ⟨_, htop | ⟨t, ht, part, hadj, hparts⟩⟩
  · have h06 : counterG.Adj (0 : Fin 12) (6 : Fin 12) := by
      rw [htop]
      decide
    exact not_adj_of_val (u := (0 : Fin 12)) (v := (6 : Fin 12)) (by decide) h06
  · have hsame : ∀ u v : Fin 12, ¬ counterG.Adj u v → part u = part v := by
      intro u v hna
      by_contra hne
      exact hna (hadj u v hne)
    have h03 : part 0 = part 3 := hsame 0 3 (not_adj_of_val (by decide))
    have h31 : part 3 = part 1 := hsame 3 1 (not_adj_of_val (by decide))
    have h14 : part 1 = part 4 := hsame 1 4 (not_adj_of_val (by decide))
    have h42 : part 4 = part 2 := hsame 4 2 (not_adj_of_val (by decide))
    have h25 : part 2 = part 5 := hsame 2 5 (not_adj_of_val (by decide))
    have h06 : part 0 = part 6 := hsame 0 6 (not_adj_of_val (by decide))
    have h17 : part 1 = part 7 := hsame 1 7 (not_adj_of_val (by decide))
    have h28 : part 2 = part 8 := hsame 2 8 (not_adj_of_val (by decide))
    have h39 : part 3 = part 9 := hsame 3 9 (not_adj_of_val (by decide))
    have h410 : part 4 = part 10 := hsame 4 10 (not_adj_of_val (by decide))
    have h511 : part 5 = part 11 := hsame 5 11 (not_adj_of_val (by decide))
    have hconst : ∀ v : Fin 12, part v = part 0 := by
      intro v
      fin_cases v
      · rfl
      · exact (h03.trans h31).symm
      · exact (h03.trans (h31.trans (h14.trans h42))).symm
      · exact h03.symm
      · exact (h03.trans (h31.trans h14)).symm
      · exact (h03.trans (h31.trans (h14.trans (h42.trans h25)))).symm
      · exact h06.symm
      · exact (h03.trans (h31.trans h17)).symm
      · exact (h03.trans (h31.trans (h14.trans (h42.trans h28)))).symm
      · exact (h03.trans h39).symm
      · exact (h03.trans (h31.trans (h14.trans h410))).symm
      · exact (h03.trans (h31.trans (h14.trans (h42.trans (h25.trans h511))))).symm
    have hnonempty : ∀ i : Fin t, ∃ u : Fin 12, part u = i := by
      intro i
      rcases hparts i with ⟨⟨u₁, _, _, hu₁, _⟩, _⟩ | ⟨_, ⟨u₁, _, _, hu₁, _, _⟩, _, _⟩
      · exact ⟨u₁, hu₁⟩
      · exact ⟨u₁, hu₁⟩
    obtain ⟨u₀, hu₀⟩ := hnonempty ⟨0, by omega⟩
    obtain ⟨u₁, hu₁⟩ := hnonempty ⟨1, by omega⟩
    have heq : (⟨0, by omega⟩ : Fin t) = ⟨1, by omega⟩ := by
      rw [← hu₀, ← hu₁, hconst u₀, hconst u₁]
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega

def IsStdFort {V : Type*} (G : SimpleGraph V) (F : Set V) : Prop :=
  ∀ u ∉ F, ∀ w ∈ F, G.Adj u w → ∃ w' ∈ F, w' ≠ w ∧ G.Adj u w'

lemma stdBlueSet_disjoint_of_fort {V : Type*} (G : SimpleGraph V) (B F : Set V)
    (hF : IsStdFort G F) (hdisj : Disjoint B F) :
    ∀ k : ℕ, Disjoint (stdBlueSet G B k) F := by
  intro k
  induction k with
  | zero => exact hdisj
  | succ k ih =>
    rw [stdBlueSet, Set.disjoint_union_left]
    refine ⟨ih, ?_⟩
    rw [Set.disjoint_left]
    intro w hw hwF
    rcases hw with ⟨_, u, huB, huw, huniq⟩
    have huF : u ∉ F := Set.disjoint_left.mp ih huB
    rcases hF u huF w hwF huw with ⟨w', hw'F, hw'ne, huw'⟩
    have hw'B : w' ∉ stdBlueSet G B k := Set.disjoint_right.mp ih hw'F
    exact hw'ne (huniq w' huw' hw'B)

lemma forcing_meets_fort {V : Type*} (G : SimpleGraph V) (B F : Set V)
    (hB : IsStdForcingSet G B) (hF : IsStdFort G F) (hne : F.Nonempty) :
    ∃ v ∈ F, v ∈ B := by
  by_contra h
  push Not at h
  have hdisj : Disjoint B F := by
    rw [Set.disjoint_right]
    exact h
  rcases hB with ⟨k, hk⟩
  have hdk := stdBlueSet_disjoint_of_fort G B F hF hdisj k
  rw [hk] at hdk
  rcases hne with ⟨v, hv⟩
  exact Set.disjoint_left.mp hdk (Set.mem_univ v) hv

private lemma twin_fort (i : Fin 6) :
    IsStdFort counterG {⟨i.val, by omega⟩, ⟨i.val + 6, by omega⟩} := by
  intro u _ w hw huw
  rcases hw with rfl | rfl
  · refine ⟨⟨i.val + 6, by omega⟩, Or.inr rfl, ?_, ?_⟩
    · intro h
      have := congrArg Fin.val h
      dsimp at this
      omega
    · dsimp [counterG] at huw ⊢
      omega
  · refine ⟨⟨i.val, by omega⟩, Or.inl rfl, ?_, ?_⟩
    · intro h
      have := congrArg Fin.val h
      dsimp at this
      omega
    · dsimp [counterG] at huw ⊢
      omega

private lemma triple_fort (w₀ w₂ w₄ : Fin 12) (r : ℕ)
    (h₀ : w₀.val % 6 = r % 6)
    (h₂ : w₂.val % 6 = (r + 2) % 6)
    (h₄ : w₄.val % 6 = (r + 4) % 6) :
    IsStdFort counterG {w₀, w₂, w₄} := by
  intro u _ w hw huw
  have hne02 : w₀ ≠ w₂ := by intro h; subst h; omega
  have hne04 : w₀ ≠ w₄ := by intro h; subst h; omega
  have hne24 : w₂ ≠ w₄ := by intro h; subst h; omega
  dsimp [counterG] at huw
  have hu_cases : u.val % 6 = (r + 1) % 6 ∨ u.val % 6 = (r + 3) % 6 ∨ u.val % 6 = (r + 5) % 6 := by
    rcases hw with rfl | rfl | rfl
    · rcases huw with h | h
      · right; right; omega
      · left; omega
    · rcases huw with h | h
      · left; omega
      · right; left; omega
    · rcases huw with h | h
      · right; left; omega
      · right; right; omega
  rcases hu_cases with hu1 | hu3 | hu5
  · by_cases hw0 : w = w₀
    · refine ⟨w₂, Or.inr (Or.inl rfl), by rw [hw0]; exact hne02.symm, ?_⟩
      dsimp [counterG]; left; omega
    · refine ⟨w₀, Or.inl rfl, Ne.symm hw0, ?_⟩
      dsimp [counterG]; right; omega
  · by_cases hw2 : w = w₂
    · refine ⟨w₄, Or.inr (Or.inr rfl), by rw [hw2]; exact hne24.symm, ?_⟩
      dsimp [counterG]; left; omega
    · refine ⟨w₂, Or.inr (Or.inl rfl), Ne.symm hw2, ?_⟩
      dsimp [counterG]; right; omega
  · by_cases hw4 : w = w₄
    · refine ⟨w₀, Or.inl rfl, by rw [hw4]; exact hne04, ?_⟩
      dsimp [counterG]; left; omega
    · refine ⟨w₄, Or.inr (Or.inr rfl), Ne.symm hw4, ?_⟩
      dsimp [counterG]; right; omega

lemma forcing_has_blue_in_fiber (B : Set (Fin 12)) (hB : IsStdForcingSet counterG B) (k : ℕ) :
    ∃ u ∈ B, u.val % 6 = k % 6 := by
  let i : Fin 6 := ⟨k % 6, Nat.mod_lt k (by omega)⟩
  have hne : ({⟨i.val, by omega⟩, ⟨i.val + 6, by omega⟩} : Set (Fin 12)).Nonempty :=
    ⟨⟨i.val, by omega⟩, Or.inl rfl⟩
  obtain ⟨v, hvF, hvB⟩ := forcing_meets_fort counterG B _ hB (twin_fort i) hne
  refine ⟨v, hvB, ?_⟩
  rcases hvF with rfl | rfl <;> dsimp [i] <;> omega

lemma forcing_unique_white_in_fiber (B : Set (Fin 12)) (hB : IsStdForcingSet counterG B)
    (w x : Fin 12) (hw : w ∉ B) (hx : x ∉ B) (hmod : x.val % 6 = w.val % 6) :
    x = w := by
  by_contra hne
  let i : Fin 6 := ⟨w.val % 6, Nat.mod_lt w.val (by omega)⟩
  have hneF : ({⟨i.val, by omega⟩, ⟨i.val + 6, by omega⟩} : Set (Fin 12)).Nonempty :=
    ⟨⟨i.val, by omega⟩, Or.inl rfl⟩
  obtain ⟨v, hvF, hvB⟩ := forcing_meets_fort counterG B _ hB (twin_fort i) hneF
  have hw_cases : w = ⟨i.val, by omega⟩ ∨ w = ⟨i.val + 6, by omega⟩ := by
    by_cases hlt : w.val < 6
    · left; ext; dsimp [i]; omega
    · right; ext; dsimp [i]; omega
  have hx_cases : x = ⟨i.val, by omega⟩ ∨ x = ⟨i.val + 6, by omega⟩ := by
    by_cases hlt : x.val < 6
    · left; ext; dsimp [i]; omega
    · right; ext; dsimp [i]; omega
  rcases hvF with rfl | rfl
  · rcases hw_cases with hw1 | hw2
    · exact hw (hw1 ▸ hvB)
    · rcases hx_cases with hx1 | hx2
      · exact hx (hx1 ▸ hvB)
      · exact hne (hx2.trans hw2.symm)
  · rcases hw_cases with hw1 | hw2
    · rcases hx_cases with hx1 | hx2
      · exact hne (hx1.trans hw1.symm)
      · exact hx (hx2 ▸ hvB)
    · exact hw (hw2 ▸ hvB)

lemma counterG_round_one (B : Set (Fin 12)) (hB : IsStdForcingSet counterG B) :
    stdBlueSet counterG B 1 = Set.univ := by
  ext w
  simp only [Set.mem_univ, iff_true]
  by_cases hw : w ∈ B
  · exact Or.inl hw
  · right
    refine ⟨hw, ?_⟩
    set r := w.val % 6
    have hnotboth : ¬ ((∃ w₂ : Fin 12, w₂ ∉ B ∧ w₂.val % 6 = (r + 2) % 6) ∧
                       (∃ w₄ : Fin 12, w₄ ∉ B ∧ w₄.val % 6 = (r + 4) % 6)) := by
      rintro ⟨⟨w₂, hw₂, hm₂⟩, ⟨w₄, hw₄, hm₄⟩⟩
      have hF := triple_fort w w₂ w₄ r (by simp [r]) hm₂ hm₄
      obtain ⟨v, hvF, hvB⟩ := forcing_meets_fort counterG B _ hB hF ⟨w, Or.inl rfl⟩
      rcases hvF with rfl | rfl | rfl
      · exact hw hvB
      · exact hw₂ hvB
      · exact hw₄ hvB
    by_cases h2 : ∀ x : Fin 12, x.val % 6 = (r + 2) % 6 → x ∈ B
    · obtain ⟨u, huB, hum⟩ := forcing_has_blue_in_fiber B hB (r + 1)
      refine ⟨u, huB, ?_, ?_⟩
      · dsimp [counterG]; right; omega
      · intro x hux hxB
        dsimp [counterG] at hux
        have hx_cases : x.val % 6 = r ∨ x.val % 6 = (r + 2) % 6 := by
          rcases hux with hux | hux
          · right; omega
          · left; omega
        rcases hx_cases with hxr | hx2
        · exact forcing_unique_white_in_fiber B hB w x hw hxB hxr
        · exact False.elim (hxB (h2 x hx2))
    · have h4 : ∀ x : Fin 12, x.val % 6 = (r + 4) % 6 → x ∈ B := by
        intro x hx4
        by_contra hxB
        push Not at h2
        rcases h2 with ⟨w₂, hm₂, hw₂⟩
        exact hnotboth ⟨⟨w₂, hw₂, hm₂⟩, ⟨x, hxB, hx4⟩⟩
      obtain ⟨u, huB, hum⟩ := forcing_has_blue_in_fiber B hB (r + 5)
      refine ⟨u, huB, ?_, ?_⟩
      · dsimp [counterG]; left; omega
      · intro x hux hxB
        dsimp [counterG] at hux
        have hx_cases : x.val % 6 = r ∨ x.val % 6 = (r + 4) % 6 := by
          rcases hux with hux | hux
          · left; omega
          · right; omega
        rcases hx_cases with hxr | hx4
        · exact forcing_unique_white_in_fiber B hB w x hw hxB hxr
        · exact False.elim (hxB (h4 x hx4))

lemma univ_diff_zero_forcing : IsStdForcingSet counterG (Set.univ \ {(0 : Fin 12)}) := by
  refine ⟨1, ?_⟩
  ext w
  simp only [Set.mem_univ, iff_true]
  by_cases hw : w = 0
  · subst hw
    right
    refine ⟨by simp [stdBlueSet], (1 : Fin 12), by simp [stdBlueSet], adj_of_val (by decide), ?_⟩
    intro x _ hx
    simp only [stdBlueSet, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, not_not] at hx
    exact hx
  · left
    exact ⟨Set.mem_univ w, hw⟩

lemma exists_minimal_stdForcingSet_aux :
    ∀ (m : ℕ) (s : Finset (Fin 12)), s.card ≤ m → IsStdForcingSet counterG (s : Set (Fin 12)) →
      ∃ B : Set (Fin 12), IsMinimalStdForcingSet counterG B := by
  intro m
  induction m with
  | zero =>
    intro s hcard hs
    refine ⟨(s : Set (Fin 12)), hs, ?_⟩
    intro B' hB'
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [hs0, Finset.coe_empty] at hB'
    exact False.elim (hB'.2 (Set.empty_subset B'))
  | succ m ih =>
    intro s hcard hs
    by_cases hmin : ∀ B', B' ⊂ (s : Set (Fin 12)) → ¬ IsStdForcingSet counterG B'
    · exact ⟨(s : Set (Fin 12)), hs, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨B', hB'sub, hB'f⟩
      classical
      let s' : Finset (Fin 12) := B'.toFinset
      have hs'eq : (s' : Set (Fin 12)) = B' := Set.coe_toFinset B'
      have hss : s' ⊂ s := by
        rw [← Finset.coe_ssubset, hs'eq]
        exact hB'sub
      have hcard' : s'.card ≤ m := by
        have := Finset.card_lt_card hss
        omega
      exact ih s' hcard' (hs'eq.symm ▸ hB'f)

lemma minimal_stdPropTime_eq_one (B : Set (Fin 12)) (hmin : IsMinimalStdForcingSet counterG B) :
    stdPropTime counterG B hmin.1 = 1 := by
  unfold stdPropTime
  exact (Nat.find_eq_iff hmin.1).mpr ⟨counterG_round_one B hmin.1, fun m hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    change B ≠ Set.univ
    intro hBuniv
    have hss : (Set.univ \ {(0 : Fin 12)} : Set (Fin 12)) ⊂ B := by
      rw [hBuniv]
      refine ⟨Set.sdiff_subset, ?_⟩
      intro hsub
      have : (0 : Fin 12) ∈ (Set.univ \ {(0 : Fin 12)} : Set (Fin 12)) := hsub (Set.mem_univ 0)
      simp at this
    exact hmin.2 _ hss univ_diff_zero_forcing⟩

lemma counterG_upperStdPropTime : upperStdPropTime counterG = 1 := by
  have hset :
      {t : ℕ | ∃ (B : Set (Fin 12)) (h : IsMinimalStdForcingSet counterG B),
        stdPropTime counterG B h.1 = t} = {1} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨B, hmin, rfl⟩
      exact minimal_stdPropTime_eq_one B hmin
    · rintro rfl
      have huniv : IsStdForcingSet counterG ((Finset.univ : Finset (Fin 12)) : Set (Fin 12)) :=
        ⟨0, by simp [stdBlueSet]⟩
      obtain ⟨B, hmin⟩ :=
        exists_minimal_stdForcingSet_aux 12 Finset.univ (by simp) huniv
      exact ⟨B, hmin, minimal_stdPropTime_eq_one B hmin⟩
  rw [upperStdPropTime, hset, csSup_singleton]

end OMA.P_arxiv_2511_16335_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_16335_c2.main) := by
  intro h
  exact OMA.P_arxiv_2511_16335_c2.counterG_not_stdFastJoin
    (h.2 12 OMA.P_arxiv_2511_16335_c2.counterG
      OMA.P_arxiv_2511_16335_c2.counterG_connected
      OMA.P_arxiv_2511_16335_c2.counterG_upperStdPropTime)
