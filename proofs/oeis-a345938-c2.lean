import OMAStatements.S_oeis_a345938_c2
import Mathlib

open OMA.S_oeis_a345938_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a345938_c2.main := by
  have factors : ∀ (xs : Blocks) (p e : Nat), (p, e) ∈ xs →
      p ^ e ∣ number xs ∧ p ^ e ∣ phi xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons b xs ih =>
      obtain ⟨q, f⟩ := b
      intro p e h
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact ⟨dvd_mul_of_dvd_left (by rw [pow_succ]; exact dvd_mul_right _ _) _,
          dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩
      · obtain ⟨hn, hp⟩ := ih p e h
        exact ⟨dvd_mul_of_dvd_right hn _, dvd_mul_of_dvd_right hp _⟩
  have positive : ∀ xs : Blocks, (∀ b ∈ xs, 1 < b.1) →
      0 < number xs ∧ 0 < uphi xs := by
    intro xs
    induction xs with
    | nil => decide
    | cons b xs ih =>
      obtain ⟨p, e⟩ := b
      intro h
      have hp : 1 < p := h (p, e) (by simp)
      obtain ⟨hn, hu⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have hpow : 1 < p ^ (e + 1) := by
        rw [pow_succ]
        have hbase : 0 < p := by omega
        have he : 0 < p ^ e := pow_pos hbase _
        calc
          1 < p := hp
          _ ≤ p ^ e * p := by simpa using Nat.mul_le_mul_right p (show 1 ≤ p ^ e by omega)
      exact ⟨Nat.mul_pos (by omega) hn, Nat.mul_pos (by omega) hu⟩
  have eqProducts : ∀ xs : Blocks, (∀ b ∈ xs, b.2 = 0) → uphi xs = phi xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons b xs ih =>
      obtain ⟨p, e⟩ := b
      intro h
      have he : e = 0 := h (p, e) (by simp)
      simp [uphi, phi, he, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
  intro xs hb
  refine ⟨eqProducts xs, ?_⟩
  intro hd
  obtain ⟨hn, hu⟩ := positive xs hb
  have hz : ∀ b ∈ xs, b.2 = 0 := by
    rintro ⟨p, e⟩ hm
    cases e with
    | zero => rfl
    | succ e =>
      obtain ⟨haf, hbf⟩ := factors xs p (e + 1) hm
      have hpow : p ∣ p ^ (e + 1) := by
        rw [pow_succ]
        exact dvd_mul_left _ _
      have hpn := hpow.trans haf
      have hpd := hpow.trans (hbf.trans hd)
      have hone : p ∣ 1 := by
        have h := Nat.dvd_sub hpn hpd
        rwa [show number xs - (number xs - 1) = 1 by omega] at h
      have hp : 1 < p := hb (p, e + 1) hm
      have hle := Nat.le_of_dvd (by decide : 0 < 1) hone
      omega
  refine ⟨hz, ?_⟩
  have hd' : uphi xs ∣ number xs - 1 := by
    rw [eqProducts xs hz]
    exact hd
  have hg : Nat.gcd (number xs - 1) (uphi xs) = uphi xs := by
    exact Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd hd' (dvd_refl _))
  unfold quotient
  rw [hg, Nat.div_self hu]
