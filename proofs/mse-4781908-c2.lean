import OMAStatements.S_mse_4781908_c2

open Finset OMA.S_mse_4781908_c2

namespace OMA

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private theorem pick_max (U : Finset (Fin n)) (h : U.Nonempty) (a : Fin n) :
    (hit G U a).card ≤ (hit G U (pick G U h)).card := by
  have hp : pick G U h ∈ univ.filter
      (fun u => (hit G U u).card = univ.sup (fun v => (hit G U v).card)) :=
    Finset.min'_mem _ _
  rw [(mem_filter.mp hp).2]
  exact Finset.le_sup (f := fun v => (hit G U v).card) (mem_univ a)

private theorem hit_sub (U : Finset (Fin n)) (a : Fin n) : hit G U a ⊆ U :=
  filter_subset _ _

private theorem hit_pos (U : Finset (Fin n)) (h : U.Nonempty) :
    0 < (hit G U (pick G U h)).card := by
  have ⟨a, ha⟩ := h
  have hh : 0 < (hit G U a).card :=
    Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, Or.inl rfl⟩⟩
  exact hh.trans_le (pick_max G U h a)

private theorem covers (m : ℕ) (U : Finset (Fin n)) (hU : U.card ≤ m) :
    ∀ v ∈ U, ∃ a ∈ greedy G m U, a = v ∨ G.Adj a v := by
  induction m generalizing U with
  | zero =>
    have he : U = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he]
  | succ m ih =>
    intro v hv
    have h : U.Nonempty := ⟨v, hv⟩
    let a := pick G U h
    have hg : greedy G (m+1) U = insert a (greedy G m (U \ hit G U a)) := by
      simp [greedy, h, a]
    rw [hg]
    by_cases hh : v ∈ hit G U a
    · exact ⟨a, mem_insert_self _ _, (mem_filter.mp hh).2⟩
    · have hc := card_sdiff_add_card_eq_card (hit_sub G U a)
      have hp := hit_pos G U h
      change 0 < (hit G U a).card at hp
      obtain ⟨b, hb, hbv⟩ := ih (U \ hit G U a) (by omega) v (mem_sdiff.mpr ⟨hv, hh⟩)
      exact ⟨b, mem_insert_of_mem hb, hbv⟩

private theorem average (A U : Finset (Fin n)) (hA : dominates G A) (h : U.Nonempty) :
    U.card ≤ A.card * (hit G U (pick G U h)).card := by
  classical
  calc
    U.card ≤ (A.biUnion (hit G U)).card := by
      apply card_le_card
      intro v hv
      obtain ⟨a, ha, hav⟩ := hA v
      exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hv, hav⟩⟩
    _ ≤ ∑ a ∈ A, (hit G U a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ A, (hit G U (pick G U h)).card := by
      exact sum_le_sum fun a _ => pick_max G U h a
    _ = _ := by simp

private theorem bound (A : Finset (Fin n)) (hA : dominates G A) (j : ℕ) :
    ∀ m (U : Finset (Fin n)), U.card < 2^j →
      (greedy G m U).card ≤ A.card * j := by
  induction j with
  | zero =>
    intro m U hu
    have he : U = ∅ := card_eq_zero.mp (by simpa using hu)
    cases m <;> simp [he, greedy]
  | succ j ih =>
    let t := 2^j
    let d := (t + A.card - 1) / A.card
    have aux : ∀ b m (U : Finset (Fin n)), U.card < t + b*d →
        (greedy G m U).card ≤ A.card*j + b := by
      intro b
      induction b with
      | zero =>
        intro m U hu
        simpa [t] using ih m U (by simpa [t] using hu)
      | succ b ib =>
        intro m U hu
        by_cases ht : U.card < t
        · exact (ih m U ht).trans (Nat.le_add_right ..)
        cases m with
        | zero => simp [greedy]
        | succ m =>
          have tp : 0 < t := pow_pos (by decide) _
          have h : U.Nonempty := card_pos.mp (by omega)
          let a := pick G U h
          have hh := average G A U hA h
          change U.card ≤ A.card * (hit G U a).card at hh
          have hd : d ≤ (hit G U a).card := by
            by_cases hk : A.card = 0
            · simp [d, hk]
            · by_contra! hf
              have hx := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hk)).mpr
                (show t + A.card - 1 < ((hit G U a).card + 1) * A.card by
                  rw [Nat.add_mul, Nat.mul_comm (hit G U a).card]
                  omega)
              omega
          have hc := card_sdiff_add_card_eq_card (hit_sub G U a)
          have hr : (U \ hit G U a).card < t + b*d := by
            rw [Nat.succ_mul] at hu
            omega
          rw [greedy, dif_pos h]
          change (insert a (greedy G m (U \ hit G U a))).card ≤ A.card*j + (b+1)
          exact (card_insert_le _ _).trans (by have := ib m _ hr; omega)
    intro m U hu
    by_cases hk : A.card = 0
    · have he : U = ∅ := by
        apply card_eq_zero.mp
        by_contra! hh
        have hc := average G A U hA (card_pos.mp (Nat.pos_of_ne_zero hh))
        rw [hk, Nat.zero_mul] at hc
        exact hh (Nat.eq_zero_of_le_zero hc)
      cases m <;> simp [he, greedy]
    have htd : t ≤ A.card * d := by
      have hmod := Nat.mod_lt (t + A.card - 1) (Nat.pos_of_ne_zero hk)
      have heq := Nat.mod_add_div (t + A.card - 1) A.card
      change (t + A.card - 1) % A.card + A.card * d = t + A.card - 1 at heq
      omega
    rw [pow_succ, Nat.mul_two] at hu
    exact (aux A.card m U (by change U.card < t + t at hu; omega)).trans
      (by rw [Nat.mul_succ])

end OMA

theorem OMA.solution : type_of% @OMA.S_mse_4781908_c2.main := by
  intro n G _
  let S := greedy G n univ
  have hd : dominates G S := by
    intro v
    exact covers G n univ (by simp) v (mem_univ v)
  refine ⟨hd, hd, ?_⟩
  intro A B hA hB
  let j := Nat.log 2 n + 1
  have hn : n < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have ha := bound G A hA j n univ (by simpa using hn)
  have hb := bound G B hB j n univ (by simpa using hn)
  change S.card ≤ A.card*j at ha
  change S.card ≤ B.card*j at hb
  change 2 * cost S S ≤ 3 * j * cost A B
  simp only [cost, inter_self]
  simp only [Nat.mul_assoc, Nat.mul_add]
  rw [Nat.mul_comm j A.card, Nat.mul_comm j B.card]
  omega

