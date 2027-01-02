import OMAStatements.S_mse_282747_c2

open OMA.S_mse_282747_c2
open Nat

private theorem pref_succ (a : ℕ → ℕ) (n : ℕ) :
    F a (n+1) = F a n * a n := by
  exact Finset.prod_range_succ a n

private theorem pref_pos (a : ℕ → ℕ) (ha : Positive a) (n : ℕ) :
    0 < F a n := by
  induction n with
  | zero => simp [F]
  | succ n ih => rw [pref_succ]; exact Nat.mul_pos ih (ha n)

private theorem pref_congr (a c : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, a i = c i) : F a n = F c n := by
  unfold F
  exact Finset.prod_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

private theorem bound_congr (a c : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, a i = c i) : bound a n = bound c n := by
  unfold bound
  rw [pref_congr a c n h]
  congr 1
  apply Finset.lcm_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [pref_congr a c (i+1) (fun j hj => h j (by omega)),
      pref_congr a c (n-i) (fun j hj => h j (by omega))]

private theorem pref_dvd_bound (a : ℕ → ℕ) (n : ℕ) :
    F a n ∣ bound a n := Nat.dvd_lcm_left _ _

private theorem bound_factor (a : ℕ → ℕ) (n : ℕ) :
    F a n * (bound a n / F a n) = bound a n :=
  Nat.mul_div_cancel' (pref_dvd_bound a n)

private theorem split_condition (a : ℕ → ℕ) :
    IntegralBinomials a ↔ ∀ n, bound a n ∣ F a (n+1) := by
  constructor
  · intro h n
    unfold bound
    apply Nat.lcm_dvd
    · rw [pref_succ]; exact dvd_mul_right _ _
    · apply Finset.lcm_dvd
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hh := h (i+1) (n-i)
      rwa [show i+1+(n-i) = n+1 by omega] at hh
  · intro h m k
    by_cases hm : m = 0
    · simp [hm, F]
    by_cases hk : k = 0
    · simp [hk, F]
    have hi : m-1 ∈ Finset.range (m+k-1) := Finset.mem_range.mpr (by omega)
    have hd : F a (m-1+1) * F a (m+k-1-(m-1)) ∣
        (Finset.range (m+k-1)).lcm
          (fun i => F a (i+1) * F a (m+k-1-i)) := Finset.dvd_lcm hi
    rw [show m-1+1 = m by omega, show m+k-1-(m-1) = k by omega] at hd
    have he := hd.trans (Nat.dvd_lcm_right (F a (m+k-1)) _)
    have hh := he.trans (h (m+k-1))
    rwa [show m+k-1+1 = m+k by omega] at hh

private theorem quotient_condition (a : ℕ → ℕ) (ha : Positive a) (n : ℕ) :
    bound a n ∣ F a (n+1) ↔ bound a n / F a n ∣ a n := by
  nth_rw 1 [← bound_factor a n]
  rw [pref_succ]
  exact Nat.mul_dvd_mul_iff_left (pref_pos a ha n)

private noncomputable def build (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  (bound (fun i => if i < n then build b i else 1) n /
    F (fun i => if i < n then build b i else 1) n) * b n
termination_by n

private theorem build_gen (b : ℕ → ℕ) : Generates b (build b) := by
  intro n
  have h : ∀ i < n, (if i < n then build b i else 1) = build b i :=
    fun i hi => if_pos hi
  conv_lhs => rw [build]
  rw [bound_congr _ _ n h, pref_congr _ _ n h]

private theorem quotient_pos (a : ℕ → ℕ) (n : ℕ) (ha : ∀ i < n, 0 < a i) :
    0 < bound a n / F a n := by
  let c := fun i => if i < n then a i else 1
  have hc : Positive c := by
    intro i
    by_cases hi : i < n
    · simpa [c, hi] using ha i hi
    · simp [c, hi]
  have h : ∀ i < n, c i = a i := fun i hi => if_pos hi
  rw [← bound_congr c a n h, ← pref_congr c a n h]
  have hp : 0 < bound c n := by
    unfold bound
    apply Nat.lcm_pos (pref_pos c hc n)
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    exact Nat.ne_of_gt (Nat.mul_pos (pref_pos c hc _) (pref_pos c hc _))
  apply Nat.pos_of_ne_zero
  intro hz
  have hf := bound_factor c n
  rw [hz, Nat.mul_zero] at hf
  omega

private theorem stair_pref (t r d n : ℕ) :
    F (staircase t r d) n = t ^ (n*r/d) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    rw [pref_succ, ih, staircase, ← pow_add,
      Nat.add_sub_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right r (by omega)))]

theorem OMA.solution : type_of% @OMA.S_mse_282747_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [split_condition]
    constructor
    · intro h
      let b := fun n => a n / (bound a n / F a n)
      have hb : Generates b a := by
        intro n
        exact (Nat.mul_div_cancel' ((quotient_condition a ha n).mp (h n))).symm
      refine ⟨b, ⟨?_, hb⟩, ?_⟩
      · intro n
        have hn := hb n
        have hp := ha n
        by_contra hf
        rw [show b n = 0 by omega, Nat.mul_zero] at hn
        omega
      · intro c hc
        funext n
        apply Nat.eq_of_mul_eq_mul_left (quotient_pos a n (fun i _ => ha i))
        exact (hc.2 n).symm.trans (hb n)
    · rintro ⟨b, ⟨_, hb⟩, _⟩ n
      exact (quotient_condition a ha n).mpr ⟨b n, hb n⟩
  · intro b hb
    refine ⟨build b, ⟨?_, build_gen b⟩, ?_⟩
    · intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rw [build_gen b n]
        exact Nat.mul_pos (quotient_pos _ n ih) (hb n)
    · intro a ha
      funext n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rw [ha.2 n, build_gen b n, bound_congr _ _ n ih, pref_congr _ _ n ih]
  · intro t r d ht hr hd
    have hd0 : 0 < d := by omega
    refine ⟨fun i => pow_pos (by omega) _, ?_, ?_⟩
    · intro m n
      simp only [stair_pref, ← pow_add, Nat.add_mul]
      apply pow_dvd_pow
      exact Nat.add_div_le_add_div _ _ _
    · intro hs
      have h1 : r / d = 0 := Nat.div_eq_of_lt hr
      have h2 : 2*r/d = 1 := by
        apply (Nat.div_eq_iff hd0).mpr
        omega
      have h3 : 3*r/d = 2 := by
        apply (Nat.div_eq_iff hd0).mpr
        omega
      have hh := hs 2 3 (by omega) (by omega)
      rw [show Nat.gcd 2 3 = 1 by decide] at hh
      change Nat.gcd (t ^ (2*r/d-1*r/d)) (t ^ (3*r/d-2*r/d)) =
        t ^ (1*r/d-(0*r)/d) at hh
      simp [h1, h2, h3] at hh
      omega
