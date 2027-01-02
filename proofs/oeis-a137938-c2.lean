import OMAStatements.S_oeis_a137938_c2
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic

open OMA.S_oeis_a137938_c2

private def ends : List Chord → List Nat
  | [] => []
  | p :: L => p.1 :: p.2 :: ends L

private theorem mem_ends (x : Nat) (L : List Chord) :
    x ∈ ends L ↔ ∃ p ∈ L, x = p.1 ∨ x = p.2 := by
  induction L with
  | nil => simp [ends]
  | cons p L ih => simp [ends, ih, or_assoc]

private theorem length_ends (L : List Chord) :
    (ends L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [ends, ih]; omega

private theorem ends_nodup (L : List Chord)
    (h : ∀ p ∈ L, p.1 < p.2) (hc : L.Pairwise cross) :
    (ends L).Nodup := by
  induction L with
  | nil => simp [ends]
  | cons p L ih =>
    obtain ⟨hp, hc⟩ := List.pairwise_cons.mp hc
    have hlt := h p (by simp)
    have hd (x : Nat) (hx : x = p.1 ∨ x = p.2) : x ∉ ends L := by
      intro hm
      obtain ⟨q, hq, hqx⟩ := (mem_ends x L).mp hm
      have hcross := hp q hq
      unfold cross at hcross
      rcases hx with hx | hx <;> rcases hqx with hqx | hqx <;>
        rcases hcross with hcross | hcross <;> omega
    exact List.nodup_cons.mpr ⟨by
      simpa [ne_of_lt hlt] using hd p.1 (Or.inl rfl),
      List.nodup_cons.mpr ⟨hd p.2 (Or.inr rfl),
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hc⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a137938_c2.main := by
  have bound (n : Nat) (L : List Chord) (hf : family n L) : 2 * L.length ≤ n := by
    have hn := ends_nodup L (fun p hp => by have := (hf.1 p hp).1; omega) hf.2
    have hs : (ends L).toFinset ⊆ Finset.range n := by
      intro x hx
      obtain ⟨p, hp, hx⟩ := (mem_ends x L).mp (List.mem_toFinset.mp hx)
      have h := hf.1 p hp
      rw [Finset.mem_range]
      rcases hx with hx | hx <;> omega
    have hh := Finset.card_le_card hs
    rwa [List.toFinset_card_of_nodup hn, Finset.card_range, length_ends] at hh
  refine ⟨bound, ?_, ?_⟩
  · intro k hk
    have hl : (diameters k).length = k := by simp [diameters]
    refine ⟨⟨?_, ?_⟩, hl⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi' := List.mem_range.mp hi
      simp only [Prod.fst, Prod.snd]
      omega
    · unfold diameters
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hjk : j < k := by simpa using hj
      simp only [List.getElem_map, List.getElem_range, List.length_map,
        List.length_range] at *
      left
      exact ⟨hij, by omega, by omega⟩
  · intro L h
    have := bound 6 L h
    omega
