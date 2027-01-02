import OMAStatements.S_oeis_a131388_c2
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

open OMA.S_oeis_a131388_c2

private theorem list_bound (l : List Int) :
    ∃ b : Int, ∀ z ∈ l, z ≤ b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max x b, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_max_left _ _
    · exact (hb z hz).trans (le_max_right _ _)

private theorem up_exists (s : State) : ∃ h, up s h := by
  obtain ⟨b, hb⟩ := list_bound s.deltas
  obtain ⟨c, hc⟩ := list_bound s.positions
  let h := max 0 (max b (c - s.x)) + 1
  have h0 : 0 ≤ max 0 (max b (c - s.x)) := le_max_left _ _
  have h1 : b ≤ max 0 (max b (c - s.x)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h2 : c - s.x ≤ max 0 (max b (c - s.x)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨h, ?_, ?_, ?_⟩
  · dsimp [h]
    omega
  · intro hm
    have := hb h hm
    dsimp [h] at this
    omega
  · intro hm
    have := hc (s.x + h) hm
    dsimp [h] at this
    omega

private theorem chosen_exists (s : State) : ∃ h, chosen s h := by
  classical
  by_cases hd : ∃ k, down s k
  · have ex : ∃ n : Nat, down s (-((n : Int) + 1)) := by
      obtain ⟨k, hk⟩ := hd
      have hk0 := hk.2.1
      refine ⟨(-k - 1).toNat, ?_⟩
      have he : -(((-k - 1).toNat : Int) + 1) = k := by omega
      rwa [he]
    refine ⟨-((Nat.find ex : Int) + 1), Or.inl ⟨Nat.find_spec ex, ?_⟩⟩
    intro k hk
    have hk0 := hk.2.1
    have he : -(((-k - 1).toNat : Int) + 1) = k := by omega
    have hp : down s (-(((-k - 1).toNat : Int) + 1)) := he.symm ▸ hk
    have hm := Nat.find_min' ex hp
    omega
  · have ex : ∃ n : Nat, up s ((n : Int) + 1) := by
      obtain ⟨k, hk⟩ := up_exists s
      have hk0 := hk.1
      refine ⟨(k - 1).toNat, ?_⟩
      have he : ((k - 1).toNat : Int) + 1 = k := by omega
      rwa [he]
    refine ⟨(Nat.find ex : Int) + 1, Or.inr ⟨hd, Nat.find_spec ex, ?_⟩⟩
    intro k hk
    have hk0 := hk.1
    have he : ((k - 1).toNat : Int) + 1 = k := by omega
    have hp : up s (((k - 1).toNat : Int) + 1) := he.symm ▸ hk
    have hm := Nat.find_min' ex hp
    omega

private theorem chosen_unique {s : State} {h k : Int}
    (hh : chosen s h) (hk : chosen s k) : h = k := by
  rcases hh with ⟨hh, hmax⟩ | ⟨hn, hh, hmin⟩
  · rcases hk with ⟨hk, kmax⟩ | ⟨kn, hk, kmin⟩
    · exact le_antisymm (kmax _ hh) (hmax _ hk)
    · exact (kn ⟨h, hh⟩).elim
  · rcases hk with ⟨hk, kmax⟩ | ⟨kn, hk, kmin⟩
    · exact (hn ⟨k, hk⟩).elim
    · exact le_antisymm (hmin _ hk) (kmin _ hh)

theorem OMA.solution : type_of% @OMA.S_oeis_a131388_c2.main := by
  classical
  intro a d
  let step (s : State) := Classical.choose (chosen_exists s)
  have hs (s : State) : chosen s (step s) := Classical.choose_spec (chosen_exists s)
  let u : Nat → State := Nat.rec ⟨a, d, [a], [d]⟩ (fun _ s => advance s (step s))
  have hu (n : Nat) : u (n+1) = advance (u n) (step (u n)) := rfl
  have hf (n : Nat) : fresh (u n) (step (u n)) := by
    rcases hs (u n) with ⟨hd, _⟩ | ⟨_, hp, _⟩
    · exact hd.2.2
    · exact hp.2
  refine ⟨u, ⟨rfl, fun n => ⟨_, hs (u n), hu n⟩⟩, ?_, ?_, ?_⟩
  · intro v hv
    funext n
    induction n with
    | zero => exact hv.1
    | succ n ih =>
      obtain ⟨k, hk, he⟩ := hv.2 n
      rw [ih] at hk he
      rw [he, hu, chosen_unique hk (hs (u n))]
  · intro n
    induction n with
    | zero =>
      rw [hu]
      change 0 < (a : Int) + step (u 0)
      rcases hs (u 0) with ⟨hd, _⟩ | ⟨_, hp, _⟩
      · have hh : -(a : Int) < step (u 0) := hd.1
        omega
      · have hh := hp.1
        omega
    | succ n ih =>
      rw [hu (n+1)]
      change 0 < (u (n+1)).x + step (u (n+1))
      rcases hs (u (n+1)) with ⟨hd, _⟩ | ⟨_, hp, _⟩
      · have hh := hd.1
        omega
      · have hh := hp.1
        omega
  · have hist (i n : Nat) (hin : i ≤ n) :
        (u i).x ∈ (u n).positions ∧ (u i).d ∈ (u n).deltas := by
      induction n with
      | zero =>
        have he : i = 0 := by omega
        subst i
        change (a : Int) ∈ ([a] : List Int) ∧ d ∈ [d]
        simp
      | succ n ih =>
        rcases Nat.eq_or_lt_of_le hin with he | hlt
        · subst i
          rw [hu]
          simp [advance]
        · obtain ⟨hx, hd⟩ := ih (by omega)
          rw [hu]
          exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hd⟩
    intro i j hij
    cases j with
    | zero => omega
    | succ n =>
      obtain ⟨hx, hd⟩ := hist i n (by omega)
      obtain ⟨nd, nx⟩ := hf n
      rw [hu]
      change (u i).x ≠ (u n).x + step (u n) ∧ (u i).d ≠ step (u n)
      exact ⟨fun he => nx (he ▸ hx), fun he => nd (he ▸ hd)⟩
