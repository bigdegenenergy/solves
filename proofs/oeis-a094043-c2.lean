import OMAStatements.S_oeis_a094043_c2
import Mathlib.Tactic
import Mathlib.Data.List.Nodup

open OMA.S_oeis_a094043_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a094043_c2.main := by
  intro a hg
  obtain ⟨h0, hg⟩ := hg
  have hcat1 : cat a 1 = 1 := by
    simp [cat, h0]
  have h1 : a 1 = 3 := by
    obtain ⟨hop, _, hmin⟩ := hg 1
    have hop3 : opportunity a 1 3 := by
      unfold opportunity
      rw [hcat1]
      have hd : digits 3 = 1 := by rw [digits]; decide
      rw [hd]
      decide
    have hf3 : fresh a 1 3 := by
      intro j hj
      have : j = 0 := by omega
      subst j
      rw [h0]
      decide
    have hle := hmin 3 hop3 hf3
    obtain ⟨hp, hpar, hc⟩ := hop
    have hn : Nat.Prime (a 1) := hpar.mpr (by decide)
    interval_cases ha : a 1
    · exact (by decide : ¬ Nat.Prime 1) hn |>.elim
    · rcases hc with h | hc
      · omega
      · rw [hcat1] at hc
        have hd : digits 2 = 1 := by rw [digits]; decide
        rw [hd] at hc
        exact (by decide : ¬ Nat.Prime (1 * 10^1 + 2)) hc |>.elim
    · rfl
  have hcat2 : cat a 2 = 13 := by
    have hd : digits 3 = 1 := by rw [digits]; decide
    rw [cat, hcat1, h1, hd]
    decide
  have h2 : a 2 = 9 := by
    obtain ⟨hop, hf, hmin⟩ := hg 2
    have hop9 : opportunity a 2 9 := by
      unfold opportunity
      rw [hcat2]
      have hd : digits 9 = 1 := by rw [digits]; decide
      rw [hd]
      decide
    have hf9 : fresh a 2 9 := by
      intro j hj
      interval_cases j <;> simp [h0, h1]
    have hle := hmin 9 hop9 hf9
    obtain ⟨hp, hpar, hc⟩ := hop
    have hn : ¬ Nat.Prime (a 2) := fun h => by have := hpar.mp h; omega
    have hc' : Nat.Prime (cat a 2 * 10^digits (a 2) + a 2) :=
      hc.resolve_left (by decide)
    have hne := hf 0 (by decide)
    rw [h0] at hne
    have hd : digits (a 2) = 1 := by rw [digits]; simp [show a 2 < 10 by omega]
    rw [hcat2, hd] at hc'
    interval_cases ha : a 2 <;>
      first
      | rfl
      | exact (hne rfl).elim
      | exact (hn (by decide)).elim
      | exact ((by decide : ¬ Nat.Prime _) hc').elim
  refine ⟨h1, h2, ?_, ?_⟩
  · intro m
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (hg i).1, le_rfl⟩
    · rintro ⟨i, hop, hle⟩
      by_contra hn
      have hf : fresh a i m := fun j _ hj => hn ⟨j, hj⟩
      exact hn ⟨i, le_antisymm ((hg i).2.2 m hop hf) hle⟩
  · intro m hm L hL hop
    have hinj : Function.Injective a := by
      intro i j hij
      rcases lt_trichotomy i j with h | h | h
      · exact ((hg j).2.1 i h hij).elim
      · exact h
      · exact ((hg i).2.1 j h hij.symm).elim
    have hmap : (L.map a).Nodup := hL.map hinj
    have hsub : L.map a ⊆ smaller m := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hmi := hop i hi
      obtain ⟨hai, _, hmin⟩ := hg i
      have hlt : a i < m := lt_of_le_of_ne (hmin m hmi (fun j _ => hm j)) (hm i)
      unfold smaller
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr hlt, decide_eq_true ⟨hai.1, hai.2.1.trans hmi.2.1.symm⟩⟩
    simpa using hmap.length_le_of_subset hsub
