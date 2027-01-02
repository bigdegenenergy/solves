import OMAStatements.S_oeis_a377117_c3
import Mathlib

/-!
Proof of the corrected OEIS A377117 conjecture (`oeis-a377117-c3`).

Method (adapting the finite-state cycle and gap-periodicity approach of
`oeis-a377117-c2` and `oeis-a377119-c2`):
- Reduce the coordinate vectors `coords n` modulo `p` to obtain a sequence in the finite
  type `ZMod p × ZMod p × ZMod p`.
- For `p = 2` and `p = 3`, `coords 3 = (6, 6, 6)` and `coords 4 = (24, 18, 12)` both
  vanish modulo `p`, so `p ∣ a n` for every `n ≥ 3`. Hence the indicator of `p ∣ a n` is
  periodic of period `1` from `N = 3` onward and holds at `n = 3`.
- For any prime `p` with `p ≠ 2` and `p ≠ 3`, `6` is a unit in `ZMod p`. Since
  `backMod p (stepMod p v) = (6 * v.1, 6 * v.2.1, 6 * v.2.2)`, the transition map
  `stepMod p` is injective. By pigeonhole on the finite state space, two states agree and
  pull back to `stateMod p 0 = stateMod p T` for some `T > 0`. Thus `p ∣ a n` is periodic
  of period `T` from `N = 0` onward, and it holds at `n = 1` because `a 1 = 0`.
- In every case, `gap_of_eventually_periodic` converts eventual periodicity of `p ∣ a n`
  with a witness `n0 ≥ N` into infinitude of `{n | p ∣ a n}` and eventual periodicity of
  the successive gaps `gap p`.
-/

namespace OMA.P_oeis_a377117_c3

open OMA.S_oeis_a377117_c3

private theorem gap_of_eventually_periodic (P : ℕ → Prop) [DecidablePred P]
    (N T n0 : ℕ) (hT : 0 < T)
    (hper : ∀ n, N ≤ n → (P (n + T) ↔ P n)) (hn0 : N ≤ n0) (h0 : P n0) :
    (Set.ofPred P).Infinite ∧
    ∃ K L : ℕ, 0 < L ∧ ∀ i ≥ K,
      Nat.nth P (i + L + 1) - Nat.nth P (i + L) = Nat.nth P (i + 1) - Nat.nth P i := by
  have hits : ∀ k : ℕ, P (n0 + k * T) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hstep := (hper (n0 + k * T) (by omega)).mpr ih
      rw [show n0 + (k + 1) * T = n0 + k * T + T by ring]
      exact hstep
  have hinf : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    refine ⟨n0 + (b + 1) * T, hits (b + 1), ?_⟩
    have hmul : b + 1 ≤ (b + 1) * T := Nat.le_mul_of_pos_right (b + 1) hT
    omega
  refine ⟨hinf, ?_⟩
  have hmono : Nat.count P N ≤ Nat.count P (N + T) := Nat.count_monotone P (by omega)
  obtain ⟨L, hL⟩ := Nat.exists_eq_add_of_le hmono
  have hcount : ∀ m : ℕ, Nat.count P (N + m + T) = Nat.count P (N + m) + L := by
    intro m
    induction m with
    | zero => simpa using hL
    | succ m ih =>
      have e1 : N + (m + 1) + T = (N + m + T) + 1 := by omega
      have e2 : N + (m + 1) = (N + m) + 1 := by omega
      rw [e1, e2, Nat.count_succ, Nat.count_succ, ih]
      have hiff := hper (N + m) (by omega)
      by_cases hP : P (N + m)
      · rw [if_pos hP, if_pos (hiff.mpr hP)]
        omega
      · rw [if_neg hP, if_neg (fun h => hP (hiff.mp h))]
        omega
  have hLpos : 0 < L := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn0
    have h1 := hcount m
    have h2 : Nat.count P (N + m + 1) ≤ Nat.count P (N + m + T) :=
      Nat.count_monotone P (by omega)
    rw [Nat.count_succ, if_pos h0] at h2
    omega
  have hshift : ∀ i, Nat.count P N ≤ i → Nat.nth P (i + L) = Nat.nth P i + T := by
    intro i hi
    have hx : P (Nat.nth P i) := Nat.nth_mem_of_infinite hinf i
    have hcx : Nat.count P (Nat.nth P i) = i := Nat.count_nth_of_infinite hinf i
    have hNx : N ≤ Nat.nth P i := by
      by_contra hlt
      have h2 : Nat.count P (Nat.nth P i + 1) ≤ Nat.count P N :=
        Nat.count_monotone P (by omega)
      rw [Nat.count_succ, if_pos hx] at h2
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hNx
    have hxT : P (Nat.nth P i + T) := (hper _ hNx).mpr hx
    have h3 : Nat.count P (Nat.nth P i + T) = i + L := by
      rw [hm, hcount m, ← hm, hcx]
    have h4 := Nat.nth_count hxT
    rw [h3] at h4
    exact h4
  refine ⟨Nat.count P N, L, hLpos, ?_⟩
  intro i hi
  have s1 := hshift i hi
  have s2 := hshift (i + 1) (by omega)
  rw [show i + L + 1 = i + 1 + L by omega, s1, s2]
  omega

private def stepMod (p : ℕ) (v : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p :=
  (2 * v.2.1 + 2 * v.2.2, v.1 + 2 * v.2.2, v.1 + v.2.1)

private def backMod (p : ℕ) (v : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p :=
  (-2 * v.1 + 2 * v.2.1 + 4 * v.2.2,
    2 * v.1 - 2 * v.2.1 + 2 * v.2.2,
    v.1 + 2 * v.2.1 - 2 * v.2.2)

private theorem back_stepMod (p : ℕ) (v : ZMod p × ZMod p × ZMod p) :
    backMod p (stepMod p v) = (6 * v.1, 6 * v.2.1, 6 * v.2.2) := by
  unfold backMod stepMod
  ext <;> simp <;> ring

private def stateMod (p n : ℕ) : ZMod p × ZMod p × ZMod p :=
  ((coords n).1, (coords n).2.1, (coords n).2.2)

private theorem stateMod_succ (p n : ℕ) : stateMod p (n + 1) = stepMod p (stateMod p n) := by
  unfold stateMod
  rw [show coords (n + 1) = step (coords n) from rfl]
  rcases coords n with ⟨c0, c1, c2⟩
  simp [step, stepMod]

private theorem stateMod_add (p i j : ℕ) (h : stateMod p i = stateMod p j) (m : ℕ) :
    stateMod p (i + m) = stateMod p (j + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, stateMod_succ, stateMod_succ, ih]

private theorem dvd_a_iff (p n : ℕ) : p ∣ a n ↔ (stateMod p n).1 = 0 := by
  unfold a stateMod
  exact (ZMod.natCast_eq_zero_iff _ p).symm

private theorem from_repeat (p N T n0 : ℕ) (hT : 0 < T)
    (hrep : stateMod p N = stateMod p (N + T)) (hn0 : N ≤ n0) (hdvd : p ∣ a n0) :
    {n : ℕ | p ∣ a n}.Infinite ∧
    ∃ K L : ℕ, 0 < L ∧ ∀ i ≥ K, gap p (i + L) = gap p i := by
  have hper : ∀ n, N ≤ n → (p ∣ a (n + T) ↔ p ∣ a n) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hm := stateMod_add p N (N + T) hrep m
    rw [dvd_a_iff, dvd_a_iff, show N + m + T = N + T + m by omega, hm]
  obtain ⟨hinf, K, L, hL, hgap⟩ :=
    gap_of_eventually_periodic (fun n => p ∣ a n) N T n0 hT hper hn0 hdvd
  refine ⟨hinf, K, L, hL, ?_⟩
  intro i hi
  unfold gap
  exact hgap i hi

private theorem stateMod_back (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (i j : ℕ)
    (h : stateMod p (i + 1) = stateMod p (j + 1)) : stateMod p i = stateMod p j := by
  have hp := (Fact.out : p.Prime)
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h0
    have hcast : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at hcast
    have h23 : p ∣ 2 * 3 := by simpa using hcast
    rcases (Nat.Prime.dvd_mul hp).mp h23 with h2 | h3
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
  rw [stateMod_succ, stateMod_succ] at h
  have hb := congrArg (backMod p) h
  rw [back_stepMod, back_stepMod] at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨e1, e2, e3⟩ := hb
  ext
  · exact mul_left_cancel₀ h6 e1
  · exact mul_left_cancel₀ h6 e2
  · exact mul_left_cancel₀ h6 e3

private theorem stateMod_zero_rep (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ∀ i d : ℕ, stateMod p i = stateMod p (i + d) → stateMod p 0 = stateMod p d := by
  intro i
  induction i with
  | zero =>
    intro d h
    simpa using h
  | succ i ih =>
    intro d h
    apply ih
    apply stateMod_back p hp2 hp3
    rw [h]
    congr 1
    omega

theorem main_proof : type_of% @OMA.S_oeis_a377117_c3.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2
    refine from_repeat 2 3 1 3 (by decide) ?_ (le_refl 3) ?_
    · unfold stateMod
      simp only [coords, step]
      decide
    · unfold a
      simp only [coords, step]
      decide
  by_cases hp3 : p = 3
  · subst hp3
    refine from_repeat 3 3 1 3 (by decide) ?_ (le_refl 3) ?_
    · unfold stateMod
      simp only [coords, step]
      decide
    · unfold a
      simp only [coords, step]
      decide
  · obtain ⟨i, j, hij, hS⟩ := Finite.exists_ne_map_eq_of_infinite (stateMod p)
    have hcycle : ∃ T, 0 < T ∧ stateMod p 0 = stateMod p T := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · refine ⟨j - i, by omega, stateMod_zero_rep p hp2 hp3 i (j - i) ?_⟩
        rw [hS]
        congr 1
        omega
      · refine ⟨i - j, by omega, stateMod_zero_rep p hp2 hp3 j (i - j) ?_⟩
        rw [← hS]
        congr 1
        omega
    obtain ⟨T, hT, h0⟩ := hcycle
    refine from_repeat p 0 T 1 hT ?_ (Nat.zero_le 1) ?_
    · simpa using h0
    · unfold a
      simp [coords, step]

end OMA.P_oeis_a377117_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a377117_c3.main :=
  OMA.P_oeis_a377117_c3.main_proof
