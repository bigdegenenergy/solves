import OMAStatements.S_oeis_a377115_c2

open OMA.S_oeis_a377115_c2

namespace A377115

private abbrev V (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

private def f {p : ℕ} (v : V p) : V p :=
  (3 * v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + 3 * v.2.1 + 3 * v.2.2.2,
    v.1 + 3 * v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + 3 * v.2.2.2)

private def s (p n : ℕ) : V p :=
  ((coords n).1, (coords n).2.1, (coords n).2.2.1, (coords n).2.2.2)

private theorem succ (p n : ℕ) : s p (n + 1) = f (s p n) := by
  unfold s coords
  rw [Function.iterate_succ_apply']
  simp [step, f]

private theorem div_iff (p n : ℕ) : p ∣ a n ↔ (s p n).2.2.1 = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).symm

private theorem propagate {p i j : ℕ} (h : s p i = s p j) (k : ℕ) :
    s p (i + k) = s p (j + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa only [Nat.add_succ, succ] using congrArg f ih

private theorem injective {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Function.Injective (@f p) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hprime : p.Prime := Fact.out
    exact hp ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hprime.ne_one)
  have h8 : (-8 : ZMod p) ≠ 0 := by
    convert neg_ne_zero.mpr (pow_ne_zero 3 htwo) using 1 <;> norm_num
  rintro ⟨a₁,b₁,c₁,d₁⟩ ⟨a₂,b₂,c₂,d₂⟩ h
  have ha := congrArg Prod.fst h
  have hb := congrArg (fun v : V p => v.2.1) h
  have hc := congrArg (fun v : V p => v.2.2.1) h
  have hd := congrArg (fun v : V p => v.2.2.2) h
  simp only [f, Prod.fst, Prod.snd] at ha hb hc hd
  have e₁ : (-8 : ZMod p) * a₁ = -8 * a₂ := by
    linear_combination 12 * ha - 20 * hb - 24 * hc + 36 * hd
  have e₂ : (-8 : ZMod p) * b₁ = -8 * b₂ := by
    linear_combination -10 * ha + 12 * hb + 18 * hc - 24 * hd
  have e₃ : (-8 : ZMod p) * c₁ = -8 * c₂ := by
    linear_combination -8 * ha + 12 * hb + 12 * hc - 20 * hd
  have e₄ : (-8 : ZMod p) * d₁ = -8 * d₂ := by
    linear_combination 6 * ha - 8 * hb - 10 * hc + 12 * hd
  simp [mul_left_cancel₀ h8 e₁, mul_left_cancel₀ h8 e₂,
    mul_left_cancel₀ h8 e₃, mul_left_cancel₀ h8 e₄]

private theorem cancel {p : ℕ} (hf : Function.Injective (@f p)) (N T : ℕ)
    (h : s p N = s p (T + N)) : s p 0 = s p T := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    apply ih
    apply hf
    simpa only [Nat.add_succ, succ] using h

private theorem many {p N T : ℕ} (hT : 0 < T)
    (h : ∀ n, N ≤ n → (p ∣ a (n + T) ↔ p ∣ a n))
    (hN : p ∣ a N) : {n : ℕ | p ∣ a n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  have hm (k : ℕ) : p ∣ a (N + k * T) := by
    induction k with
    | zero => simpa using hN
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (h _ (Nat.le_add_right _ _)).mpr ih
  refine ⟨N + (b + 1) * T, hm _, ?_⟩
  calc
    b < b + 1 := Nat.lt_succ_self _
    _ = (b + 1) * 1 := by simp
    _ ≤ (b + 1) * T := Nat.mul_le_mul_left _ hT
    _ ≤ N + (b + 1) * T := Nat.le_add_left _ _

end A377115

open A377115 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377115_c2.main := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h₂ : p = 2
  · subst p
    have e : s 2 2 = s 2 3 := by decide
    have h (n : ℕ) (hn : 2 ≤ n) : 2 ∣ a (n + 1) ↔ 2 ∣ a n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [div_iff, div_iff]
      rw [show 2 + k + 1 = 3 + k by omega, ← propagate e k]
    exact ⟨many (by decide : 0 < 1) h (by decide), 2, 1, by decide, h⟩
  · have hn : ¬ Function.Injective (s p) := by
      intro hi
      letI : Finite ℕ := Finite.of_injective _ hi
      exact not_finite ℕ
    obtain ⟨i, j, e, hij⟩ : ∃ i j, s p i = s p j ∧ i ≠ j := by
      simpa [Function.Injective] using hn
    have ordered (i j : ℕ) (hij : i < j) (e : s p i = s p j) :
        ∃ T, 0 < T ∧ s p 0 = s p T := by
      refine ⟨j - i, Nat.sub_pos_of_lt hij, cancel (injective h₂) i _ ?_⟩
      rwa [Nat.sub_add_cancel hij.le]
    obtain ⟨T, hT, h0⟩ := (lt_or_gt_of_ne hij).elim
      (fun h => ordered i j h e) (fun h => ordered j i h e.symm)
    have h (n : ℕ) (_ : 0 ≤ n) : p ∣ a (n + T) ↔ p ∣ a n := by
      rw [div_iff, div_iff, Nat.add_comm n T, ← propagate h0 n, Nat.zero_add]
    exact ⟨many hT h (dvd_zero _), 0, T, hT, h⟩
