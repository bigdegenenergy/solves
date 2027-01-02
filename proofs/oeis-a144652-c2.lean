import OMAStatements.S_oeis_a144652_c2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open OMA.S_oeis_a144652_c2

private theorem composite_factors (k : Nat) (hk : 1 < k)
    (hc : ¬ k.Prime) : ∃ a b : Nat, 1 < a ∧ 1 < b ∧ a * b = k := by
  classical
  by_contra hn
  apply hc
  rw [Nat.prime_def_lt]
  refine ⟨by omega, ?_⟩
  intro a ha hd
  obtain ⟨b, hb⟩ := hd
  by_contra hne
  have ha' : 1 < a := by
    by_contra h
    have : a = 0 := by omega
    simp [this] at hb
    omega
  have hb' : 1 < b := by
    by_contra h
    have : b = 0 ∨ b = 1 := by omega
    rcases this with h0 | h1
    · simp [h0] at hb
      omega
    · simp [h1] at hb
      omega
  exact hn ⟨a, b, ha', hb', hb.symm⟩

private theorem factor_occurs (h a b : Nat) (ha : 1 < a) (hb : 1 < b)
    (hab : a ≤ b) (he : a * b = 4*h+1 ∨ a * b = 4*h+3) : occurs h := by
  have ho : (a * b) % 2 = 1 := by rcases he with he | he <;> rw [he] <;> omega
  rw [Nat.mul_mod] at ho
  have ha' : a % 2 = 1 := by
    by_contra hne
    have hz : a % 2 = 0 := by omega
    simp [hz] at ho
  have hb' : b % 2 = 1 := by
    by_contra hne
    have hz : b % 2 = 0 := by omega
    simp [hz] at ho
  let n := a / 2
  let m := b / 2
  refine ⟨m, n, by dsimp [n]; omega, by dsimp [n, m]; omega, ?_⟩
  have hna : a = 2*n+1 := by dsimp [n]; omega
  have hmb : b = 2*m+1 := by dsimp [m]; omega
  have hid : a*b = 2*(2*m*n+m+n)+1 := by rw [hna, hmb]; ring
  unfold entry
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a144652_c2.main := by
  intro h hh
  constructor
  · intro hm
    have hp : ∀ k : Nat, (k = 4*h+1 ∨ k = 4*h+3) → k.Prime := by
      intro k hk
      by_contra hc
      obtain ⟨a, b, ha, hb, he⟩ := composite_factors k (by omega) hc
      have he' : a*b = 4*h+1 ∨ a*b = 4*h+3 := he ▸ hk
      apply hm
      rcases le_total a b with hab | hba
      · exact factor_occurs h a b ha hb hab he'
      · exact factor_occurs h b a hb ha hba (by simpa only [Nat.mul_comm b a] using he')
    exact ⟨hp _ (Or.inl rfl), hp _ (Or.inr rfl)⟩
  · rintro ⟨hp, hq⟩ ⟨m, n, hn, hnm, he⟩
    have hid : (2*n+1)*(2*m+1) = 2*(2*m*n+m+n)+1 := by ring
    unfold entry at he
    have hef : (2*n+1)*(2*m+1) = 4*h+1 ∨ (2*n+1)*(2*m+1) = 4*h+3 := by
      omega
    have hlt : 2*n+1 < (2*n+1)*(2*m+1) := by
      nlinarith
    have hnp : ¬ ((2*n+1)*(2*m+1)).Prime := by
      intro hprime
      have hone := (Nat.prime_def_lt.mp hprime).2 (2*n+1) hlt
        (dvd_mul_right (2*n+1) (2*m+1))
      omega
    rcases hef with hef | hef
    · exact hnp (hef.symm ▸ hp)
    · exact hnp (hef.symm ▸ hq)
