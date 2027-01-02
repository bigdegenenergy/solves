import OMAReductions.R_mo_439170_c2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Idea: `P a = P (a^(p-1))` and `a^(p-1)` is `1` modulo `p`. Every positive integer that is
`±2^i` modulo `p` is connected to the empty set: the odd representatives below `p` are linked by
`r ↦ |2r - p|`, and larger numbers descend by `N ↦ N / 2` (same support) and `N ↦ N - p` (an edge).
-/

namespace OMA.P_mo_439170_c2_R1_H3
open OMA.S_mo_439170_c2

private def Adj (p : OddPrime) (A B : Vertex) : Prop :=
  A.Finite ∧ B.Finite ∧ A ≠ {p} ∧ B ≠ {p} ∧ A ≠ B ∧ Realizes {p} A B

private def Reach (p : OddPrime) (z : ℤ) : Prop :=
  Relation.ReflTransGen (Adj p) ∅ (P z)

private lemma P_neg' (a : ℤ) : P (-a) = P a := by
  ext p
  simp [P, dvd_neg]

private lemma prime_int (q : OddPrime) : Prime (q.val : ℤ) :=
  Nat.prime_iff_prime_int.mp q.property.1

private lemma not_dvd_two (q : OddPrime) : ¬ (q.val : ℤ) ∣ 2 := by
  intro h
  have h1 := Int.le_of_dvd (by norm_num) h
  have h2 := q.property.2
  omega

private lemma not_dvd_two_pow (q : OddPrime) (i : ℕ) : ¬ (q.val : ℤ) ∣ 2 ^ i :=
  fun h => not_dvd_two q ((prime_int q).dvd_of_dvd_pow h)

private lemma P_one' : P 1 = ∅ := by
  ext q
  simp only [P, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact (prime_int q).not_dvd_one

private lemma P_two_mul (a : ℤ) : P (2 * a) = P a := by
  ext q
  simp only [P, Set.mem_setOf_eq]
  constructor
  · intro h
    exact ((prime_int q).dvd_or_dvd h).resolve_left (not_dvd_two q)
  · intro h
    exact Dvd.dvd.mul_left h 2

private lemma P_pow (a : ℤ) {k : ℕ} (hk : k ≠ 0) : P (a ^ k) = P a := by
  ext q
  simp only [P, Set.mem_setOf_eq]
  exact (prime_int q).dvd_pow_iff_dvd hk

private lemma P_self (p : OddPrime) : P (p.val : ℤ) = {p} := by
  ext q
  simp only [P, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property.1 p.property.1).mp
      (Int.natCast_dvd_natCast.mp h))
  · rintro rfl
    exact dvd_refl _

private lemma P_finite {a : ℤ} (ha : a ≠ 0) : (P a).Finite := by
  have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  refine Set.Finite.subset
    (Set.finite_Iic a.natAbs |>.preimage (Subtype.val_injective.injOn)) ?_
  intro q hq
  simp only [Set.mem_preimage, Set.mem_Iic]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hna) (Int.natCast_dvd.mp hq)

private lemma P_ne {p : OddPrime} {a : ℤ} (ha : ¬ (p.val : ℤ) ∣ a) : P a ≠ {p} := by
  intro h
  have : p ∈ P a := by rw [h]; rfl
  exact ha this

private lemma step {p : OddPrime} {s y : ℤ} (hs : P s = {p}) (hps : (p.val : ℤ) ∣ s)
    (hy : ¬ (p.val : ℤ) ∣ y) (h : Reach p y) : Reach p (s + y) := by
  have hz : ¬ (p.val : ℤ) ∣ s + y := fun h => hy ((dvd_add_right hps).mp h)
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (dvd_zero _)
  have hz0 : s + y ≠ 0 := by intro h0; rw [h0] at hz; exact hz (dvd_zero _)
  unfold Reach at *
  by_cases he : P y = P (s + y)
  · rw [← he]; exact h
  · exact h.tail ⟨P_finite hy0, P_finite hz0, P_ne hy, P_ne hz, he, s, y, hs, rfl, rfl⟩

private lemma seq (p : OddPrime) (i : ℕ) : ∃ r : ℤ, 0 < r ∧ r < p.val ∧ r % 2 = 1 ∧ Reach p r ∧
    ((p.val : ℤ) ∣ r - 2 ^ i ∨ (p.val : ℤ) ∣ r + 2 ^ i) := by
  have hp2 := p.property.2
  have hpo : (p.val : ℤ) % 2 = 1 := by
    have := p.property.1.eq_two_or_odd
    omega
  induction i with
  | zero =>
    refine ⟨1, by norm_num, by omega, by norm_num, ?_, Or.inl (by simp)⟩
    unfold Reach
    rw [P_one']
  | succ i ih =>
    obtain ⟨r, h0, h1, h2, h3, h4⟩ := ih
    have hnr : ¬ (p.val : ℤ) ∣ 2 * r := by
      intro h
      have h5 := ((prime_int p).dvd_or_dvd h).resolve_left (not_dvd_two p)
      have := Int.le_of_dvd h0 h5
      omega
    have h3' : Reach p (2 * r) := by
      unfold Reach at *
      rw [P_two_mul]; exact h3
    have hs : Reach p (-(p.val : ℤ) + 2 * r) :=
      step (by rw [P_neg', P_self]) (by simp) hnr h3'
    rcases lt_or_ge (p.val : ℤ) (2 * r) with hlt | hge
    · refine ⟨-(p.val : ℤ) + 2 * r, by omega, by omega, by omega, hs, ?_⟩
      rcases h4 with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inl ⟨2 * c - 1, by rw [pow_succ]; linear_combination 2 * hc⟩
      · exact Or.inr ⟨2 * c - 1, by rw [pow_succ]; linear_combination 2 * hc⟩
    · refine ⟨-(-(p.val : ℤ) + 2 * r), by omega, by omega, by omega, ?_, ?_⟩
      · unfold Reach at *
        rw [P_neg']; exact hs
      · rcases h4 with ⟨c, hc⟩ | ⟨c, hc⟩
        · exact Or.inr ⟨1 - 2 * c, by rw [pow_succ]; linear_combination -2 * hc⟩
        · exact Or.inl ⟨1 - 2 * c, by rw [pow_succ]; linear_combination -2 * hc⟩

private lemma small {p : OddPrime} {n : ℤ} (h0 : 0 < n) (h1 : n < p.val) (h2 : n % 2 = 1)
    (h : ∃ i : ℕ, (p.val : ℤ) ∣ n - 2 ^ i ∨ (p.val : ℤ) ∣ n + 2 ^ i) : Reach p n := by
  have hpo : (p.val : ℤ) % 2 = 1 := by
    have := p.property.1.eq_two_or_odd
    have := p.property.2
    omega
  obtain ⟨i, hi⟩ := h
  obtain ⟨r, r0, r1, r2, r3, r4⟩ := seq p i
  have key : (p.val : ℤ) ∣ n - r ∨ (p.val : ℤ) ∣ n + r := by
    rcases hi with hi | hi <;> rcases r4 with r4 | r4
    · left; have := dvd_sub hi r4; ring_nf at this ⊢; exact this
    · right; have := dvd_add hi r4; ring_nf at this ⊢; exact this
    · right; have := dvd_add hi r4; ring_nf at this ⊢; exact this
    · left; have := dvd_sub hi r4; ring_nf at this ⊢; exact this
  have hnr : n = r := by
    rcases key with key | key
    · have := Int.eq_zero_of_abs_lt_dvd key (by rw [abs_lt]; constructor <;> omega)
      omega
    · exfalso
      obtain ⟨c, hc⟩ := key
      have hc1 : 0 < c := by
        by_contra hcon
        nlinarith
      have hc2 : c < 2 := by
        by_contra hcon
        nlinarith
      have : c = 1 := by omega
      subst this
      omega
  rw [hnr]; exact r3

private lemma big (p : OddPrime) (n : ℕ) : 0 < n →
    (∃ i : ℕ, (p.val : ℤ) ∣ (n : ℤ) - 2 ^ i ∨ (p.val : ℤ) ∣ (n : ℤ) + 2 ^ i) →
    Reach p (n : ℤ) := by
  have hp2 := p.property.2
  have hpo : p.val % 2 = 1 := by
    have := p.property.1.eq_two_or_odd
    omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h0 h
    have hnd : ¬ (p.val : ℤ) ∣ (n : ℤ) := by
      intro hd
      obtain ⟨i, hi | hi⟩ := h
      · exact not_dvd_two_pow p i ((dvd_sub_right hd).mp hi)
      · exact not_dvd_two_pow p i ((dvd_add_right hd).mp hi)
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · have hr : Reach p (m : ℤ) := by
        refine ih m (by omega) (by omega) ?_
        obtain ⟨i, hi⟩ := h
        have hf : (p.val : ℤ) ∣ 2 ^ (p.val - 1) - 1 := by
          haveI : Fact p.val.Prime := ⟨p.property.1⟩
          have hcop : IsCoprime (2 : ℤ) (p.val : ℤ) :=
            ((prime_int p).coprime_iff_not_dvd.mpr (not_dvd_two p)).symm
          exact (Int.ModEq.pow_card_sub_one_eq_one p.property.1 hcop).symm.dvd
        have hpw : (2 : ℤ) ^ (p.val - 1) = 2 * 2 ^ (p.val - 2) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpw] at hf
        obtain ⟨c, hc⟩ := hf
        have hn : (n : ℤ) = 2 * m := by exact_mod_cast hm
        rw [hn] at hi
        refine ⟨i + (p.val - 2), ?_⟩
        rw [pow_add]
        rcases hi with ⟨d, hd⟩ | ⟨d, hd⟩
        · exact Or.inl ⟨d * 2 ^ (p.val - 2) - m * c, by
            linear_combination (2 : ℤ) ^ (p.val - 2) * hd - (m : ℤ) * hc⟩
        · exact Or.inr ⟨d * 2 ^ (p.val - 2) - m * c, by
            linear_combination (2 : ℤ) ^ (p.val - 2) * hd - (m : ℤ) * hc⟩
      have hn : (n : ℤ) = 2 * m := by exact_mod_cast hm
      unfold Reach at *
      rw [hn, P_two_mul]; exact hr
    · rcases lt_trichotomy n p.val with hlt | heq | hgt
      · exact small (by omega) (by omega) (by omega) h
      · exact absurd (by rw [heq]) hnd
      · have hc : ((n - p.val : ℕ) : ℤ) = (n : ℤ) - p.val := by
          rw [Nat.cast_sub hgt.le]
        have hr : Reach p ((n - p.val : ℕ) : ℤ) := by
          refine ih (n - p.val) (by omega) (by omega) ?_
          obtain ⟨i, hi⟩ := h
          refine ⟨i, ?_⟩
          rw [hc]
          rcases hi with ⟨d, hd⟩ | ⟨d, hd⟩
          · exact Or.inl ⟨d - 1, by linear_combination hd⟩
          · exact Or.inr ⟨d - 1, by linear_combination hd⟩
        rw [hc] at hr
        have hnd' : ¬ (p.val : ℤ) ∣ (n : ℤ) - p.val := by
          intro hd
          exact hnd ((dvd_sub_left (dvd_refl _)).mp hd)
        have := step (P_self p) (dvd_refl _) hnd' hr
        rwa [add_sub_cancel] at this

private theorem reach_small (p : OddPrime) (a : ℕ) (h1 : 1 < a) (h2 : a < p.val) :
    Reach p (a : ℤ) := by
  have hp2 := p.property.2
  have hnd : ¬ (p.val : ℤ) ∣ (a : ℤ) := by
    intro h
    have := Int.le_of_dvd (by omega) h
    omega
  have hcop : IsCoprime (a : ℤ) (p.val : ℤ) :=
    ((prime_int p).coprime_iff_not_dvd.mpr hnd).symm
  have hf : (p.val : ℤ) ∣ (a : ℤ) ^ (p.val - 1) - 1 :=
    (Int.ModEq.pow_card_sub_one_eq_one p.property.1 hcop).symm.dvd
  have hb := big p (a ^ (p.val - 1)) (by positivity) ⟨0, Or.inl (by push_cast; simpa using hf)⟩
  unfold Reach at *
  push_cast at hb
  rwa [P_pow _ (by omega)] at hb

end OMA.P_mo_439170_c2_R1_H3

theorem OMA.solution : OMA.R_mo_439170_c2_R1.H3 := by
  intro p a h1 h2 _
  exact OMA.P_mo_439170_c2_R1_H3.reach_small p a h1 h2
