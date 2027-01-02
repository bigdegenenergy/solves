import OMAStatements.S_oeis_a132827_c3
import Mathlib

/-!
Proof of OEIS A132827 (insertion-point array of A132828 equals dispersion of `⌊n*φ + n + 1⌋`)

Reuses the Beatty and dispersion lemmas for `A`, `f`, `start`, and `T` from `oeis-a132827-c2`,
and establishes:
1. The morphism-defined infinite Fibonacci word `fibWord` (A005614) equals the Sturmian word
   `s n = ⌊(n + 2) / φ⌋₊ - ⌊(n + 1) / φ⌋₊`.
2. The dyadic suffix values `truncVal n` have the exact same strict order on positive integers as
   the fractional parts `Int.fract (n * φ)`.
3. For every entry `A i (j + 1)`, `Int.fract (A i (j + 1) * φ) = 1 - ψ^(2j + 2) * (i + 1 - q i * φ)`,
   which lies in `(1 - ψ^(2j), 1 - ψ^(2j + 2)]`, showing `insPoint (A i (j + 1)) = F(2(j + 1))`.
4. Consequently `colPos j = F(2(j + 1))`, `M i j = A i (j + 1) = T i j`, the left-smaller counts
   in `perm N` equal `insPoint n - 1`, and a computable `permComp` agrees with `perm` and verifies
   `perm 8` and the first 51 terms of `perm 255` (A132828).
-/

namespace OMA.P_oeis_a132827_c3

open OMA.S_oeis_a132827_c3 Real goldenRatio

/-! Part 1: Dispersion and closed-form array `A` (reused from `oeis-a132827-c2`) -/

/-- The floor in the definition of `b`. -/
noncomputable def q (i : ℕ) : ℕ := ⌊(i : ℝ) / φ⌋₊

lemma q_le_self (i : ℕ) : q i ≤ i :=
  Nat.floor_le_of_le (div_le_self (by positivity) one_lt_goldenRatio.le)

lemma A_eq (i j : ℕ) :
    A i j = (i - q i + 1) * Nat.fib (2 * j) + q i * Nat.fib (2 * j + 1) := by
  unfold A
  rw [show b i = i - q i from rfl, Nat.sub_sub_self (q_le_self i)]

lemma A_one (i : ℕ) : A i 1 = ⌊(i : ℝ) * φ⌋₊ + 1 := by
  have h : i ≤ ⌊(i : ℝ) * φ⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_right (by positivity) one_lt_goldenRatio.le)
  have e : q i = ⌊(i : ℝ) * φ⌋₊ - i := by
    rw [q, ← Nat.floor_sub_natCast, div_eq_mul_inv, inv_goldenRatio]
    congr 1
    linear_combination -(i : ℝ) * goldenRatio_add_goldenConj
  have := q_le_self i
  simp [A_eq, Nat.fib_add_two]
  omega

lemma f_eq (n : ℕ) : f n = ⌊(n : ℝ) * (φ + 1)⌋₊ + 1 := by
  rw [← Nat.floor_add_one (by positivity), mul_add_one]
  rfl

lemma mono {r : ℝ} (h : 1 ≤ r) : StrictMono fun n : ℕ => ⌊(n : ℝ) * r⌋₊ + 1 :=
  strictMono_nat_of_lt_succ fun n => Nat.succ_lt_succ <| Nat.le_floor <| by
    push_cast
    linarith [Nat.floor_le (mul_nonneg n.cast_nonneg (zero_le_one.trans h))]

lemma f_strictMono : StrictMono f :=
  funext f_eq ▸ mono (by linarith [one_lt_goldenRatio])

lemma f_gt (n : ℕ) : n < f n :=
  f_eq n ▸ Nat.lt_succ_of_le (Nat.le_floor
    (le_mul_of_one_le_right (by positivity) (by linarith [one_lt_goldenRatio])))

lemma f_A (i j : ℕ) : f (A i (j + 1)) = A i (j + 2) := by
  have key (n : ℕ) : (Nat.fib (n + 2) : ℝ) - (φ + 1) * Nat.fib n = ψ ^ n := by
    rw [← fib_succ_sub_goldenRatio_mul_fib, Nat.fib_add_two]
    push_cast
    ring
  have h0 : q i * φ ≤ i := (le_div_iff₀ goldenRatio_pos).1 (Nat.floor_le (by positivity))
  have h1 : i < (q i + 1) * φ := (div_lt_iff₀ goldenRatio_pos).1 (Nat.lt_floor_add_one _)
  have e : (A i (j + 2) : ℝ) - (φ + 1) * A i (j + 1) = ψ ^ (2 * j + 2) * (i + 1 - q i * φ) := by
    simp only [A_eq]
    push_cast [q_le_self]
    linear_combination (norm := ring_nf) ((i : ℝ) - q i + 1) * key (2 * j + 2) +
      q i * key (2 * j + 3) + q i * ψ ^ (2 * j + 2) * goldenRatio_add_goldenConj
  have h2 : ψ ^ 2 * (φ + 1) = 1 := by simp [← goldenRatio_sq, ← mul_pow, -goldenConj_sq]
  have h3 : 0 < ψ ^ 2 := sq_pos_of_ne_zero goldenConj_ne_zero
  have h4 : (ψ ^ 2) ^ (j + 1) ≤ ψ ^ 2 :=
    pow_le_of_le_one h3.le (by nlinarith [one_lt_goldenRatio]) j.succ_ne_zero
  have h5 : (0 : ℝ) < i + 1 - q i * φ := by linarith
  have h6 := (mul_lt_mul' h4 (show i + 1 - q i * φ < φ + 1 by linarith) h5.le h3).trans_eq h2
  have h7 := mul_pos (pow_pos h3 (j + 1)) h5
  rw [← mul_add_one, pow_mul] at e
  rw [← e] at h6 h7
  rw [f_eq, ← Nat.floor_add_one (by positivity), Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

lemma col_iff (m : ℕ) : (0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m) ↔ ∃ i, A i 1 = m := by
  rcases m with _ | _ | k
  · simp [A_one]
  · exact iff_of_true ⟨one_pos, fun ⟨n, _, _⟩ => by have := f_gt n; omega⟩ ⟨0, by simp [A_one]⟩
  have e (r : ℝ) (n : ℕ) : ⌊(n : ℝ) * r⌋₊ + 1 = k + 2 ↔ beattySeq r n = k + 1 := by
    simp [beattySeq, ← Int.floor_toNat]
    omega
  have hc : HolderConjugate φ (φ + 1) := holderConjugate_iff.2 ⟨one_lt_goldenRatio, by
    rw [← goldenRatio_sq, ← inv_pow, inv_goldenRatio]
    linear_combination goldenConj_sq⟩
  have h := (Set.ext_iff.1 (goldenRatio_irrational.beattySeq_symmDiff_beattySeq_pos hc) (k + 1)).2
    (by omega : (0 : ℤ) < k + 1)
  constructor
  · rintro ⟨-, hn⟩
    obtain ⟨⟨i, hi, hk⟩, -⟩ | ⟨⟨i, hi, hk⟩, -⟩ := h <;> lift i to ℕ using hi.le
    · exact ⟨i, (A_one i).trans ((e _ _).2 hk)⟩
    · exact (hn ⟨i, by omega, (f_eq i).trans ((e _ _).2 hk)⟩).elim
  · rintro ⟨i, hi⟩
    have h0 : i ≠ 0 := by rintro rfl; simp [A_one] at hi
    rw [A_one, e] at hi
    refine ⟨by omega, fun ⟨n, hn, hf⟩ => ?_⟩
    rw [f_eq, e] at hf
    obtain ⟨-, h2⟩ | ⟨-, h2⟩ := h
    · exact h2 ⟨n, by omega, hf⟩
    · exact h2 ⟨i, by omega, hi⟩

lemma col_mono : StrictMono fun i => A i 1 := funext A_one ▸ mono one_lt_goldenRatio.le

lemma start_eq (i : ℕ) : start i = A i 1 := by
  have h := Set.infinite_range_of_injective col_mono.injective
  unfold start
  simp only [col_iff]
  exact congrFun (((Nat.nth_strictMono h).range_inj col_mono).1 (Nat.range_nth_of_infinite h)) i

lemma T_eq (i j : ℕ) : A i (j + 1) = T i j := by
  unfold T
  induction j with
  | zero => exact (start_eq i).symm
  | succ j ih => rw [Function.iterate_succ_apply', ← ih, f_A]

lemma A_strictMono_row (j : ℕ) : StrictMono fun i => A i (j + 1) := by
  induction j with
  | zero => exact col_mono
  | succ j ih =>
    intro i₁ i₂ h
    change A i₁ (j + 2) < A i₂ (j + 2)
    rw [← f_A, ← f_A]
    exact f_strictMono (ih h)

lemma A_zero (j : ℕ) : A 0 (j + 1) = Nat.fib (2 * (j + 1)) := by
  simp [A_eq, q]

lemma A_pos (i j : ℕ) : 0 < A i (j + 1) := by
  rw [A_eq]
  exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (Nat.fib_pos.2 (by omega))) _

lemma fib_two_succ_strictMono : StrictMono fun j : ℕ => Nat.fib (2 * (j + 1)) :=
  strictMono_nat_of_lt_succ fun j => by
    rw [show 2 * (j + 1 + 1) = 2 * (j + 1) + 2 by ring, Nat.fib_add_two]
    have := Nat.fib_pos.2 (show 0 < 2 * (j + 1) + 1 by omega)
    omega

lemma q_val (i : ℕ) : q i = (Nat.sqrt (5 * i ^ 2) - i) / 2 := by
  have e : (i : ℝ) / φ = (√(5 * i ^ 2 : ℕ) - i) / (2 : ℕ) := by
    rw [div_eq_mul_inv, inv_goldenRatio, goldenConj]
    simp [sqrt_mul]
    ring
  rw [q, e, Nat.floor_div_natCast, Nat.floor_sub_natCast, nat_floor_real_sqrt_eq_nat_sqrt]

lemma unique_pos (m : ℕ) (hm : 0 < m) : ∃! p : ℕ × ℕ, A p.1 (p.2 + 1) = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : ∃ n, 0 < n ∧ f n = m
    · obtain ⟨n, hn, rfl⟩ := h
      obtain ⟨⟨i, j⟩, h, u⟩ := ih n (f_gt n) hn
      refine ⟨(i, j + 1), (f_A i j).symm.trans (congrArg f h), ?_⟩
      rintro ⟨i', _ | j'⟩ h'
      · exact (((col_iff _).2 ⟨i', h'⟩).2 ⟨n, hn, rfl⟩).elim
      · cases u (i', j') (f_strictMono.injective ((f_A i' j').trans h'))
        rfl
    · obtain ⟨i, hi⟩ := (col_iff m).1 ⟨hm, h⟩
      refine ⟨(i, 0), hi, ?_⟩
      rintro ⟨i', _ | j'⟩ h'
      · exact congrArg (·, 0) (col_mono.injective (h'.trans hi.symm))
      · exact (h ⟨A i' (j' + 1), A_pos i' j', (f_A i' j').trans h'⟩).elim

/-! Part 2: Fractional parts of `A i (j + 1) * φ` -/

lemma psi_sq_pos : 0 < ψ ^ 2 := sq_pos_of_ne_zero goldenConj_ne_zero

lemma psi_sq_mul_phi_add_one : ψ ^ 2 * (φ + 1) = 1 := by
  simp [← goldenRatio_sq, ← mul_pow, -goldenConj_sq]

lemma psi_sq_lt_one : ψ ^ 2 < 1 := by
  have h1 := one_lt_goldenRatio
  nlinarith [psi_sq_mul_phi_add_one, psi_sq_pos]

lemma fract_A_eq (i j : ℕ) :
    Int.fract ((A i (j + 1) : ℝ) * φ) = 1 - ψ ^ (2 * (j + 1)) * ((i : ℝ) + 1 - q i * φ) := by
  set K : ℕ := (i - q i + 1) * Nat.fib (2 * j + 3) + q i * Nat.fib (2 * j + 4)
  set ε : ℝ := ψ ^ (2 * (j + 1)) * ((i : ℝ) + 1 - q i * φ)
  have h0 : (q i : ℝ) * φ ≤ i := (le_div_iff₀ goldenRatio_pos).1 (Nat.floor_le (by positivity))
  have h1 : (i : ℝ) < (q i + 1) * φ := (div_lt_iff₀ goldenRatio_pos).1 (Nat.lt_floor_add_one _)
  have hK : (K : ℝ) - (A i (j + 1) : ℝ) * φ = ε := by
    simp only [K, A_eq, ε]
    push_cast [q_le_self]
    have e1 := fib_succ_sub_goldenRatio_mul_fib (2 * j + 2)
    have e2 := fib_succ_sub_goldenRatio_mul_fib (2 * j + 3)
    linear_combination (norm := ring_nf)
      ((i : ℝ) - q i + 1) * e1 + (q i : ℝ) * e2 +
      (q i : ℝ) * ψ ^ (2 * j + 2) * goldenRatio_add_goldenConj
  have hψpow_pos : 0 < ψ ^ (2 * (j + 1)) := by
    rw [pow_mul]
    exact pow_pos psi_sq_pos (j + 1)
  have hε_pos : 0 < ε := mul_pos hψpow_pos (by linarith)
  have hε_lt_pow : ε < ψ ^ (2 * j) := by
    have hpow : ψ ^ (2 * (j + 1)) = ψ ^ (2 * j) * ψ ^ 2 := by ring
    have hbase : 0 < ψ ^ (2 * j) := by rw [pow_mul]; exact pow_pos psi_sq_pos j
    have hmul : ψ ^ 2 * ((i : ℝ) + 1 - q i * φ) < 1 := by
      calc ψ ^ 2 * ((i : ℝ) + 1 - q i * φ) < ψ ^ 2 * (φ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) psi_sq_pos
        _ = 1 := psi_sq_mul_phi_add_one
    calc ε = ψ ^ (2 * (j + 1)) * ((i : ℝ) + 1 - q i * φ) := rfl
      _ = ψ ^ (2 * j) * (ψ ^ 2 * ((i : ℝ) + 1 - q i * φ)) := by rw [hpow]; ring
      _ < ψ ^ (2 * j) * 1 := mul_lt_mul_of_pos_left hmul hbase
      _ = ψ ^ (2 * j) := mul_one _
  have hψj_le_one : ψ ^ (2 * j) ≤ 1 := by
    rw [pow_mul]
    exact pow_le_one₀ psi_sq_pos.le psi_sq_lt_one.le
  have hε_lt_one : ε < 1 := hε_lt_pow.trans_le hψj_le_one
  have hdecomp : (A i (j + 1) : ℝ) * φ = (1 - ε) + (((K : ℤ) - 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [hdecomp, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]

lemma fract_fib_even (j : ℕ) :
    Int.fract ((Nat.fib (2 * (j + 1)) : ℝ) * φ) = 1 - ψ ^ (2 * (j + 1)) := by
  have h := fract_A_eq 0 j
  rw [A_zero] at h
  simp [q] at h
  exact h

lemma fract_A_le (i j : ℕ) :
    Int.fract ((A i (j + 1) : ℝ) * φ) ≤ Int.fract ((Nat.fib (2 * (j + 1)) : ℝ) * φ) := by
  rw [fract_A_eq, fract_fib_even]
  have h0 : (q i : ℝ) * φ ≤ i := (le_div_iff₀ goldenRatio_pos).1 (Nat.floor_le (by positivity))
  have hψ : 0 < ψ ^ (2 * (j + 1)) := by rw [pow_mul]; exact pow_pos psi_sq_pos (j + 1)
  have : ψ ^ (2 * (j + 1)) * 1 ≤ ψ ^ (2 * (j + 1)) * ((i : ℝ) + 1 - q i * φ) :=
    mul_le_mul_of_nonneg_left (by linarith) hψ.le
  linarith

lemma fract_A_lt_of_lt {i' j' i j : ℕ} (h : j' < j) :
    Int.fract ((A i' (j' + 1) : ℝ) * φ) < Int.fract ((A i (j + 1) : ℝ) * φ) := by
  have h1 : Int.fract ((A i' (j' + 1) : ℝ) * φ) ≤ 1 - ψ ^ (2 * (j' + 1)) := by
    rw [← fract_fib_even]
    exact fract_A_le i' j'
  have h2 : ψ ^ (2 * j) ≤ ψ ^ (2 * (j' + 1)) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_of_le_one psi_sq_pos.le psi_sq_lt_one.le h
  have h3 : 1 - ψ ^ (2 * j) < Int.fract ((A i (j + 1) : ℝ) * φ) := by
    rw [fract_A_eq]
    have hlt : (i : ℝ) < (q i + 1) * φ :=
      (div_lt_iff₀ goldenRatio_pos).1 (Nat.lt_floor_add_one _)
    have hpow : ψ ^ (2 * (j + 1)) = ψ ^ (2 * j) * ψ ^ 2 := by ring
    have hbase : 0 < ψ ^ (2 * j) := by rw [pow_mul]; exact pow_pos psi_sq_pos j
    have hmul : ψ ^ 2 * ((i : ℝ) + 1 - q i * φ) < 1 := by
      calc ψ ^ 2 * ((i : ℝ) + 1 - q i * φ) < ψ ^ 2 * (φ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) psi_sq_pos
        _ = 1 := psi_sq_mul_phi_add_one
    have : ψ ^ (2 * (j + 1)) * ((i : ℝ) + 1 - q i * φ) < ψ ^ (2 * j) := by
      calc ψ ^ (2 * (j + 1)) * ((i : ℝ) + 1 - q i * φ)
          = ψ ^ (2 * j) * (ψ ^ 2 * ((i : ℝ) + 1 - q i * φ)) := by rw [hpow]; ring
        _ < ψ ^ (2 * j) * 1 := mul_lt_mul_of_pos_left hmul hbase
        _ = ψ ^ (2 * j) := mul_one _
    linarith
  linarith

/-! Part 3: Sturmian characterization of the Fibonacci word `fibWord` (A005614) -/

/-- The Sturmian word `s n = ⌊(n + 2) / φ⌋₊ - ⌊(n + 1) / φ⌋₊`. -/
noncomputable def s (n : ℕ) : ℕ :=
  ⌊((n + 2 : ℕ) : ℝ) / φ⌋₊ - ⌊((n + 1 : ℕ) : ℝ) / φ⌋₊

/-- Cumulative image length under `fibStep`: `p n = ⌊(n + 1) * φ⌋₊ - 1`. -/
noncomputable def p (n : ℕ) : ℕ :=
  ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊ - 1

lemma inv_phi_eq : (1 : ℝ) / φ = φ - 1 := by
  rw [one_div, inv_goldenRatio]
  linarith [goldenRatio_add_goldenConj]

lemma div_phi_eq (n : ℕ) : (n : ℝ) / φ = (n : ℝ) * φ - (n : ℝ) := by
  rw [div_eq_mul_inv, inv_goldenRatio]
  linear_combination -(n : ℝ) * goldenRatio_add_goldenConj

lemma fract_div_phi (n : ℕ) : Int.fract ((n : ℝ) / φ) = Int.fract ((n : ℝ) * φ) := by
  rw [div_phi_eq, show (n : ℝ) * φ - (n : ℝ) = (n : ℝ) * φ - (n : ℤ) by simp,
    Int.fract_sub_intCast]

lemma phi_bounds : (3 : ℝ) / 2 < φ ∧ φ < 2 := by
  have h5lo : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h5hi : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [goldenRatio]
  constructor <;> linarith

lemma floor_div_phi_step (n : ℕ) :
    ⌊((n + 2 : ℕ) : ℝ) / φ⌋₊ =
      if Int.fract (((n + 1 : ℕ) : ℝ) * φ) < 2 - φ then ⌊((n + 1 : ℕ) : ℝ) / φ⌋₊
      else ⌊((n + 1 : ℕ) : ℝ) / φ⌋₊ + 1 := by
  set x : ℝ := ((n + 1 : ℕ) : ℝ) / φ
  have hx0 : 0 ≤ x := by positivity
  have hfx : Int.fract x = Int.fract (((n + 1 : ℕ) : ℝ) * φ) := fract_div_phi (n + 1)
  have hstep : ((n + 2 : ℕ) : ℝ) / φ = (⌊x⌋₊ : ℝ) + (Int.fract x + (φ - 1)) := by
    have hfloor_eq : ⌊x⌋ = (⌊x⌋₊ : ℤ) :=
      Int.floor_eq_iff.2 ⟨by exact_mod_cast Nat.floor_le hx0, by exact_mod_cast Nat.lt_floor_add_one x⟩
    have hfl : (⌊x⌋₊ : ℝ) + Int.fract x = x := by
      rw [Int.fract, hfloor_eq]
      push_cast
      ring
    have hadd : ((n + 2 : ℕ) : ℝ) / φ = x + (φ - 1) := by
      have h1 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h1, add_div, inv_phi_eq]
    linarith
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  have hphi := phi_bounds
  split_ifs with hlt
  · rw [Nat.floor_eq_iff (by positivity), hstep]
    constructor <;> linarith
  · push Not at hlt
    rw [Nat.floor_eq_iff (by positivity), hstep]
    push_cast
    constructor <;> linarith

lemma s_eq_zero_iff (n : ℕ) : s n = 0 ↔ Int.fract (((n + 1 : ℕ) : ℝ) * φ) < 2 - φ := by
  unfold s
  rw [floor_div_phi_step]
  split_ifs with h
  · exact iff_of_true (Nat.sub_self _) h
  · exact iff_of_false (by omega) h

lemma s_eq_one_iff (n : ℕ) : s n = 1 ↔ 2 - φ ≤ Int.fract (((n + 1 : ℕ) : ℝ) * φ) := by
  unfold s
  rw [floor_div_phi_step]
  split_ifs with h
  · exact iff_of_false (by omega) (not_le.2 h)
  · exact iff_of_true (by omega) (not_lt.1 h)

lemma s_eq_zero_or_one (n : ℕ) : s n = 0 ∨ s n = 1 := by
  by_cases h : Int.fract (((n + 1 : ℕ) : ℝ) * φ) < 2 - φ
  · exact Or.inl ((s_eq_zero_iff n).2 h)
  · exact Or.inr ((s_eq_one_iff n).2 (not_lt.1 h))

lemma mul_phi_ne_nat {k m : ℕ} (hk : 0 < k) : (k : ℝ) * φ ≠ (m : ℝ) := by
  intro h
  have hrat : (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) = φ := by
    push_cast
    rw [div_eq_iff (show (k : ℝ) ≠ 0 by positivity)]
    linarith
  exact goldenRatio_irrational ⟨(m : ℚ) / (k : ℚ), hrat⟩

lemma s_eq_one_iff_beatty (n : ℕ) : s n = 1 ↔ ∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * φ⌋₊ = n + 1 := by
  constructor
  · intro hs
    unfold s at hs
    set k : ℕ := ⌊((n + 2 : ℕ) : ℝ) / φ⌋₊
    have hk_gt : ⌊((n + 1 : ℕ) : ℝ) / φ⌋₊ < k := by omega
    have hk_pos : 0 < k := by omega
    have hlo : ((n + 1 : ℕ) : ℝ) / φ < (k : ℝ) := by
      have := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) / φ)
      have : (⌊((n + 1 : ℕ) : ℝ) / φ⌋₊ + 1 : ℕ) ≤ k := hk_gt
      have hcast : ((⌊((n + 1 : ℕ) : ℝ) / φ⌋₊ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hhi_le : (k : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / φ := Nat.floor_le (by positivity)
    have hmul_lo : ((n + 1 : ℕ) : ℝ) < (k : ℝ) * φ := (div_lt_iff₀ goldenRatio_pos).1 hlo
    have hmul_hi_le : (k : ℝ) * φ ≤ ((n + 2 : ℕ) : ℝ) := (le_div_iff₀ goldenRatio_pos).1 hhi_le
    have hmul_hi : (k : ℝ) * φ < ((n + 2 : ℕ) : ℝ) :=
      lt_of_le_of_ne hmul_hi_le (mul_phi_ne_nat hk_pos)
    refine ⟨k, hk_pos, (Nat.floor_eq_iff (by positivity)).2 ⟨by push_cast at hmul_lo ⊢; linarith,
      by push_cast at hmul_hi ⊢; linarith⟩⟩
  · rintro ⟨k, hk_pos, hk_eq⟩
    have hfl := (Nat.floor_eq_iff (by positivity)).1 hk_eq
    have hlo : ((n + 1 : ℕ) : ℝ) < (k : ℝ) * φ :=
      lt_of_le_of_ne hfl.1 (mul_phi_ne_nat hk_pos).symm
    have hhi : (k : ℝ) * φ < ((n + 2 : ℕ) : ℝ) := by
      push_cast; push_cast at hfl; linarith [hfl.2]
    have h1 : ((n + 1 : ℕ) : ℝ) / φ < (k : ℝ) := (div_lt_iff₀ goldenRatio_pos).2 hlo
    have h2 : (k : ℝ) < ((n + 2 : ℕ) : ℝ) / φ := (lt_div_iff₀ goldenRatio_pos).2 hhi
    have hfl1 : ⌊((n + 1 : ℕ) : ℝ) / φ⌋₊ < k := (Nat.floor_lt (by positivity)).2 h1
    have hfl2 : k ≤ ⌊((n + 2 : ℕ) : ℝ) / φ⌋₊ := Nat.le_floor h2.le
    rcases s_eq_zero_or_one n with h0 | h1'
    · unfold s at h0; omega
    · exact h1'

lemma floor_mul_phi (m : ℕ) : ⌊(m : ℝ) * φ⌋₊ = m + ⌊(m : ℝ) / φ⌋₊ := by
  have heq : (m : ℝ) * φ = (m : ℝ) / φ + (m : ℕ) := by rw [div_phi_eq]; ring
  rw [heq, Nat.floor_add_natCast (by positivity)]
  omega

lemma p_zero : p 0 = 0 := by
  unfold p
  rw [Nat.zero_add, floor_mul_phi]
  have h1 : ⌊((1 : ℕ) : ℝ) / φ⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    rw [Nat.cast_one, inv_phi_eq]
    linarith [phi_bounds]
  omega

lemma p_succ (n : ℕ) : p (n + 1) = p n + 1 + s n := by
  unfold p s
  rw [floor_mul_phi (n + 2), floor_mul_phi (n + 1)]
  have hle : ⌊((n + 1 : ℕ) : ℝ) / φ⌋₊ ≤ ⌊((n + 2 : ℕ) : ℝ) / φ⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by push_cast; linarith) goldenRatio_pos.le)
  omega

lemma s_p (n : ℕ) : s (p n) = 1 := by
  rw [s_eq_one_iff_beatty]
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have hge : 1 ≤ ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊ := by
    rw [floor_mul_phi]; omega
  unfold p
  omega

lemma s_p_succ {n : ℕ} (hs : s n = 1) : s (p n + 1) = 0 := by
  rcases s_eq_zero_or_one (p n + 1) with h0 | h1
  · exact h0
  · exfalso
    obtain ⟨k, hk_pos, hk_eq⟩ := (s_eq_one_iff_beatty (p n + 1)).1 h1
    have hge : 1 ≤ ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊ := by rw [floor_mul_phi]; omega
    have hge2 : 1 ≤ ⌊((n + 2 : ℕ) : ℝ) * φ⌋₊ := by rw [floor_mul_phi]; omega
    have hpn1 : ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊ = p n + 1 := by unfold p; omega
    have hpn2 : ⌊((n + 2 : ℕ) : ℝ) * φ⌋₊ = p n + 3 := by
      have := p_succ n
      unfold p at this ⊢
      rw [show n + 1 + 1 = n + 2 from rfl] at this
      omega
    have hmono : StrictMono fun m : ℕ => ⌊(m : ℝ) * φ⌋₊ := by
      intro a b hab
      have := mono one_lt_goldenRatio.le hab
      dsimp only at this ⊢
      omega
    have hlt1 : n + 1 < k := hmono.lt_iff_lt.1 (by omega)
    have hlt2 : k < n + 2 := hmono.lt_iff_lt.1 (by omega)
    omega

lemma fibStep_map_s (N : ℕ) : fibStep ((List.range N).map s) = (List.range (p N)).map s := by
  induction N with
  | zero => simp [fibStep, p_zero]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, fibStep, List.flatMap_append,
      ← fibStep, ih, List.flatMap_singleton, p_succ]
    rcases s_eq_zero_or_one N with h0 | h1
    · rw [h0]
      simp [List.range_succ, s_p]
    · rw [h1]
      have h2 : p N + 1 + 1 = (p N + 1) + 1 := rfl
      rw [h2, List.range_succ, List.range_succ]
      simp [s_p, s_p_succ h1]

lemma fibIter_eq_map_s (k : ℕ) : fibIter k = (List.range (fibIter k).length).map s := by
  induction k with
  | zero =>
    have hs0 : s 0 = 1 := by simpa [p_zero] using s_p 0
    simp [fibIter, hs0]
  | succ k ih =>
    change fibStep (fibIter k) = (List.range (fibStep (fibIter k)).length).map s
    conv_lhs => rw [ih]
    rw [fibStep_map_s]
    have hlen : (fibStep (fibIter k)).length = p (fibIter k).length := by
      conv_lhs => rw [ih]
      rw [fibStep_map_s]
      simp
    rw [hlen]

lemma fibIter_add_two (k : ℕ) : fibIter (k + 2) = fibIter (k + 1) ++ fibIter k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change fibStep (fibIter (k + 2)) = fibStep (fibIter (k + 1)) ++ fibStep (fibIter k)
    rw [ih, fibStep, List.flatMap_append]
    rfl

lemma fibIter_length (k : ℕ) : (fibIter k).length = Nat.fib (k + 2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · rw [fibIter_add_two, List.length_append, ih (k + 1) (by omega), ih k (by omega)]
      change Nat.fib (k + 3) + Nat.fib (k + 2) = Nat.fib ((k + 2) + 2)
      rw [Nat.fib_add_two (n := k + 2), add_comm]

lemma lt_fib_add_three (n : ℕ) : n < Nat.fib (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 2) + 2 by omega, Nat.fib_add_two,
      show n + 2 + 1 = n + 3 by omega]
    have hpos := Nat.fib_pos.2 (show 0 < n + 2 by omega)
    omega

lemma fibWord_eq_s (n : ℕ) : fibWord n = s n := by
  unfold fibWord
  have hlt : n < (fibIter (n + 1)).length := by
    rw [fibIter_length]
    exact lt_fib_add_three n
  rw [fibIter_eq_map_s (n + 1)]
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp

lemma s_no_zero_zero (n : ℕ) (h : s n = 0) : s (n + 1) = 1 := by
  rw [s_eq_zero_iff] at h
  rw [s_eq_one_iff]
  have hstep : ((n + 2 : ℕ) : ℝ) * φ = (((n + 1 : ℕ) : ℝ) * φ + (φ - 1)) + (1 : ℤ) := by
    push_cast; ring
  have hfr0 := Int.fract_nonneg (((n + 1 : ℕ) : ℝ) * φ)
  have hphi := phi_bounds
  have hdecomp : ((n + 2 : ℕ) : ℝ) * φ =
      (Int.fract (((n + 1 : ℕ) : ℝ) * φ) + (φ - 1)) +
        ((⌊((n + 1 : ℕ) : ℝ) * φ⌋ + 1 : ℤ) : ℝ) := by
    push_cast
    rw [Int.fract]
    ring
  rw [hdecomp, Int.fract_add_intCast,
    Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
  linarith

/-! Part 4: Order isomorphism between `truncVal` and `Int.fract (n * φ)` -/

lemma fract_step {r : ℕ} (hr : 0 < r) :
    Int.fract (((r + 1 : ℕ) : ℝ) * φ) =
      if s (r - 1) = 0 then Int.fract ((r : ℝ) * φ) + (φ - 1)
      else Int.fract ((r : ℝ) * φ) + (φ - 1) - 1 := by
  have hr1 : r - 1 + 1 = r := by omega
  have hfr0 := Int.fract_nonneg ((r : ℝ) * φ)
  have hfr1 := Int.fract_lt_one ((r : ℝ) * φ)
  have hphi := phi_bounds
  split_ifs with h0
  · have hlt : Int.fract ((r : ℝ) * φ) < 2 - φ := by
      rw [s_eq_zero_iff, hr1] at h0; exact h0
    have hdecomp : ((r + 1 : ℕ) : ℝ) * φ =
        (Int.fract ((r : ℝ) * φ) + (φ - 1)) + ((⌊(r : ℝ) * φ⌋ + 1 : ℤ) : ℝ) := by
      push_cast; rw [Int.fract]; ring
    rw [hdecomp, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
  · have hle : 2 - φ ≤ Int.fract ((r : ℝ) * φ) := by
      rcases s_eq_zero_or_one (r - 1) with hz | ho
      · exact (h0 hz).elim
      · rw [s_eq_one_iff, hr1] at ho; exact ho
    have hdecomp : ((r + 1 : ℕ) : ℝ) * φ =
        (Int.fract ((r : ℝ) * φ) + (φ - 1) - 1) + ((⌊(r : ℝ) * φ⌋ + 2 : ℤ) : ℝ) := by
      push_cast; rw [Int.fract]; ring
    rw [hdecomp, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]

lemma exists_s_ne {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : Int.fract ((m : ℝ) * φ) < Int.fract ((n : ℝ) * φ)) :
    ∃ k : ℕ, s (m - 1 + k) ≠ s (n - 1 + k) := by
  by_contra hall
  push Not at hall
  set Δ : ℝ := Int.fract ((n : ℝ) * φ) - Int.fract ((m : ℝ) * φ)
  have hΔ : 0 < Δ := sub_pos.2 h
  have hdiff : ∀ k : ℕ,
      Int.fract (((n + k : ℕ) : ℝ) * φ) = Int.fract (((m + k : ℕ) : ℝ) * φ) + Δ := by
    intro k
    induction k with
    | zero => simp [Δ]
    | succ k ih =>
      have h1 := fract_step (show 0 < m + k by omega)
      have h2 := fract_step (show 0 < n + k by omega)
      have hm1 : m + k - 1 = m - 1 + k := by omega
      have hn1 : n + k - 1 = n - 1 + k := by omega
      rw [hm1] at h1
      rw [hn1] at h2
      rw [show n + (k + 1) = (n + k) + 1 by omega, show m + (k + 1) = (m + k) + 1 by omega,
        h1, h2, hall k]
      split_ifs <;> linarith
  have hnegψ_pos : 0 < -ψ := by
    have := goldenRatio_add_goldenConj
    have := one_lt_goldenRatio
    linarith
  have hnegψ_lt_one : -ψ < 1 := by
    have := goldenRatio_add_goldenConj
    have := phi_bounds.2
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hΔ hnegψ_lt_one
  set j : ℕ := N
  set δ : ℝ := (-ψ) ^ (2 * j + 1)
  have hδ_pos : 0 < δ := pow_pos hnegψ_pos _
  have hδ_lt_Δ : δ < Δ := by
    calc δ = (-ψ) ^ (2 * j + 1) := rfl
      _ ≤ (-ψ) ^ N := pow_le_pow_of_le_one hnegψ_pos.le hnegψ_lt_one.le (by omega)
      _ < Δ := hN
  set r : ℕ := Nat.fib (2 * j + 1)
  have hr_phi : (r : ℝ) * φ = (Nat.fib (2 * j + 2) : ℝ) + δ := by
    have e := fib_succ_sub_goldenRatio_mul_fib (2 * j + 1)
    have hpow : ψ ^ (2 * j + 1) = -δ := by
      simp only [δ, neg_pow, Odd.neg_one_pow (⟨j, rfl⟩ : Odd (2 * j + 1))]
      ring
    linarith
  set a₀ : ℝ := Int.fract ((m : ℝ) * φ)
  have ha₀_lt : a₀ < 1 := Int.fract_lt_one _
  have ha₀_nn : 0 ≤ a₀ := Int.fract_nonneg _
  set t : ℕ := ⌊(1 - a₀) / δ⌋₊
  have ht_le : (t : ℝ) * δ ≤ 1 - a₀ := (le_div_iff₀ hδ_pos).1 (Nat.floor_le (by positivity))
  have ht_gt : 1 - a₀ < ((t : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).1 (Nat.lt_floor_add_one _)
  have hsum_ne_one : a₀ + (t : ℝ) * δ ≠ 1 := by
    intro heq
    have htot : ((m + t * r : ℕ) : ℝ) * φ =
        ((⌊(m : ℝ) * φ⌋ + 1 + (t : ℤ) * (Nat.fib (2 * j + 2) : ℤ) : ℤ) : ℝ) := by
      push_cast
      have hm_fl : (m : ℝ) * φ = (⌊(m : ℝ) * φ⌋ : ℝ) + a₀ := by simp only [a₀, Int.fract]; ring
      have h1 : ((m : ℝ) + (t : ℝ) * (r : ℝ)) * φ =
          (m : ℝ) * φ + (t : ℝ) * ((Nat.fib (2 * j + 2) : ℝ) + δ) := by
        rw [add_mul, mul_assoc, hr_phi]
      linarith
    set z : ℤ := ⌊(m : ℝ) * φ⌋ + 1 + (t : ℤ) * (Nat.fib (2 * j + 2) : ℤ)
    have hz_nonneg : 0 ≤ z := by
      have : (0 : ℝ) ≤ (z : ℝ) := by rw [← htot]; positivity
      exact_mod_cast this
    obtain ⟨z', hz'⟩ := Int.eq_ofNat_of_zero_le hz_nonneg
    rw [hz'] at htot
    exact mul_phi_ne_nat (show 0 < m + t * r by omega) (by exact_mod_cast htot)
  have hsum_lt_one : a₀ + (t : ℝ) * δ < 1 := lt_of_le_of_ne (by linarith) hsum_ne_one
  have hsum_nn : 0 ≤ a₀ + (t : ℝ) * δ := by positivity
  have hfract_m : Int.fract (((m + t * r : ℕ) : ℝ) * φ) = a₀ + (t : ℝ) * δ := by
    have hdecomp : ((m + t * r : ℕ) : ℝ) * φ =
        (a₀ + (t : ℝ) * δ) + ((⌊(m : ℝ) * φ⌋ + (t : ℤ) * (Nat.fib (2 * j + 2) : ℤ) : ℤ) : ℝ) := by
      push_cast
      have hm_fl : (m : ℝ) * φ = (⌊(m : ℝ) * φ⌋ : ℝ) + a₀ := by simp only [a₀, Int.fract]; ring
      have h1 : ((m : ℝ) + (t : ℝ) * (r : ℝ)) * φ =
          (m : ℝ) * φ + (t : ℝ) * ((Nat.fib (2 * j + 2) : ℝ) + δ) := by
        rw [add_mul, mul_assoc, hr_phi]
      linarith
    rw [hdecomp, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hsum_nn, hsum_lt_one⟩]
  have hcontra := hdiff (t * r)
  rw [hfract_m] at hcontra
  have hlt1 := Int.fract_lt_one (((n + t * r : ℕ) : ℝ) * φ)
  linarith

lemma summable_inv_two_pow : Summable fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
  have h : (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ (k + 1)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_succ]; simp only [one_div, inv_pow]; ring
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma truncVal_summable (n : ℕ) :
    Summable fun k : ℕ => (fibWord (n - 1 + k) : ℝ) / (2 : ℝ) ^ (k + 1) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_inv_two_pow
  rw [fibWord_eq_s]
  have hle : (s (n - 1 + k) : ℝ) ≤ 1 := by
    rcases s_eq_zero_or_one (n - 1 + k) with h0 | h1
    · simp [h0]
    · simp [h1]
  exact div_le_div_of_nonneg_right hle (by positivity)

lemma tsum_tail_inv_two_pow (k₀ : ℕ) :
    (∑' k : ℕ, if k₀ < k then (1 : ℝ) / (2 : ℝ) ^ (k + 1) else 0) = 1 / (2 : ℝ) ^ (k₀ + 1) := by
  set f : ℕ → ℝ := fun k => if k₀ < k then (1 : ℝ) / (2 : ℝ) ^ (k + 1) else 0
  have hsf : Summable f := summable_inv_two_pow.of_nonneg_of_le
    (fun k => by simp only [f]; split_ifs <;> positivity)
    (fun k => by simp only [f]; split_ifs; exact le_rfl; positivity)
  have hsplit := hsf.sum_add_tsum_nat_add (k₀ + 1)
  have hzero : ∑ i ∈ Finset.range (k₀ + 1), f i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : i < k₀ + 1 := Finset.mem_range.1 hi
    simp [f, show ¬ k₀ < i by omega]
  rw [hzero, zero_add] at hsplit
  rw [← hsplit]
  have hterm : (fun i : ℕ => f (i + (k₀ + 1))) =
      fun i : ℕ => (1 / (2 : ℝ) ^ (k₀ + 2)) * (1 / 2 : ℝ) ^ i := by
    ext i
    simp only [f, show k₀ < i + (k₀ + 1) by omega, ite_true]
    rw [show i + (k₀ + 1) + 1 = (k₀ + 2) + i by omega, pow_add]
    simp only [one_div, inv_pow]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_succ]
  ring

lemma truncVal_lt_of_fract_lt {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : Int.fract ((m : ℝ) * φ) < Int.fract ((n : ℝ) * φ)) :
    truncVal m < truncVal n := by
  classical
  have hex := exists_s_ne hm hn h
  set k₀ : ℕ := Nat.find hex
  have hk₀_ne : s (m - 1 + k₀) ≠ s (n - 1 + k₀) := Nat.find_spec hex
  have hlt_eq : ∀ k < k₀, s (m - 1 + k) = s (n - 1 + k) := fun k hk =>
    not_not.1 (Nat.find_min hex hk)
  have hfract_lt : ∀ k ≤ k₀,
      Int.fract (((m + k : ℕ) : ℝ) * φ) < Int.fract (((n + k : ℕ) : ℝ) * φ) := by
    intro k hk
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have hk' : k < k₀ := by omega
      have h1 := fract_step (show 0 < m + k by omega)
      have h2 := fract_step (show 0 < n + k by omega)
      rw [show m + k - 1 = m - 1 + k by omega] at h1
      rw [show n + k - 1 = n - 1 + k by omega] at h2
      rw [show m + (k + 1) = (m + k) + 1 by omega, show n + (k + 1) = (n + k) + 1 by omega,
        h1, h2, hlt_eq k hk']
      have := ih (by omega)
      split_ifs <;> linarith
  have hfk₀ := hfract_lt k₀ le_rfl
  have hsm0 : s (m - 1 + k₀) = 0 := by
    rcases s_eq_zero_or_one (m - 1 + k₀) with h0 | h1
    · exact h0
    · exfalso
      have hge : 2 - φ ≤ Int.fract (((m + k₀ : ℕ) : ℝ) * φ) := by
        rw [s_eq_one_iff, show m - 1 + k₀ + 1 = m + k₀ by omega] at h1; exact h1
      have hsn1 : s (n - 1 + k₀) = 1 := by
        rw [s_eq_one_iff, show n - 1 + k₀ + 1 = n + k₀ by omega]; linarith
      exact hk₀_ne (h1.trans hsn1.symm)
  have hsn1 : s (n - 1 + k₀) = 1 := by
    rcases s_eq_zero_or_one (n - 1 + k₀) with h0 | h1
    · exact (hk₀_ne (hsm0.trans h0.symm)).elim
    · exact h1
  have hex1 : ∃ k₁ : ℕ, k₀ < k₁ ∧ s (n - 1 + k₁) = 1 := by
    rcases s_eq_zero_or_one (n - 1 + (k₀ + 1)) with h0 | h1
    · refine ⟨k₀ + 2, by omega, ?_⟩
      simpa [show n - 1 + (k₀ + 1) + 1 = n - 1 + (k₀ + 2) by omega] using s_no_zero_zero _ h0
    · exact ⟨k₀ + 1, by omega, h1⟩
  obtain ⟨k₁, hk₁_gt, hsnk₁⟩ := hex1
  set d : ℕ → ℝ := fun k =>
    ((fibWord (n - 1 + k) : ℝ) - (fibWord (m - 1 + k) : ℝ)) / (2 : ℝ) ^ (k + 1)
  set g1 : ℕ → ℝ := fun k => if k = k₀ then (1 : ℝ) / (2 : ℝ) ^ (k₀ + 1) else 0
  set g2 : ℕ → ℝ := fun k => if k = k₁ then (1 : ℝ) / (2 : ℝ) ^ (k₁ + 1) else 0
  set g3 : ℕ → ℝ := fun k => if k₀ < k then (1 : ℝ) / (2 : ℝ) ^ (k + 1) else 0
  set g : ℕ → ℝ := fun k => g1 k + g2 k - g3 k
  have hsg1 : Summable g1 := summable_of_ne_finset_zero (s := {k₀}) (fun k hk => by simp [g1, show k ≠ k₀ by simpa using hk])
  have hsg2 : Summable g2 := summable_of_ne_finset_zero (s := {k₁}) (fun k hk => by simp [g2, show k ≠ k₁ by simpa using hk])
  have hsg3 : Summable g3 := summable_inv_two_pow.of_nonneg_of_le
    (fun k => by simp only [g3]; split_ifs <;> positivity)
    (fun k => by simp only [g3]; split_ifs; exact le_rfl; positivity)
  have hsg : Summable g := (hsg1.add hsg2).sub hsg3
  have hsd : Summable d := by
    have : d = fun k => (fibWord (n - 1 + k) : ℝ) / (2 : ℝ) ^ (k + 1) -
        (fibWord (m - 1 + k) : ℝ) / (2 : ℝ) ^ (k + 1) := by
      ext k; simp only [d]; ring
    rw [this]
    exact (truncVal_summable n).sub (truncVal_summable m)
  have hgle : ∀ k : ℕ, g k ≤ d k := by
    intro k
    simp only [g, g1, g2, g3, d, fibWord_eq_s]
    have hbm : (s (m - 1 + k) : ℝ) ≤ 1 := by
      rcases s_eq_zero_or_one (m - 1 + k) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hbn : (0 : ℝ) ≤ (s (n - 1 + k) : ℝ) := by positivity
    by_cases hk : k < k₀
    · rw [hlt_eq k hk]
      simp [show k ≠ k₀ by omega, show k ≠ k₁ by omega, show ¬ k₀ < k by omega]
    · by_cases heq : k = k₀
      · subst heq
        simp [hsm0, hsn1, show k₀ ≠ k₁ by omega]
      · have hgt : k₀ < k := by omega
        by_cases heq1 : k = k₁
        · subst heq1
          simp only [heq, ite_false, ite_true, hgt, zero_add, sub_self, hsnk₁, Nat.cast_one]
          exact div_nonneg (by linarith) (by positivity)
        · simp only [heq, heq1, ite_false, hgt, ite_true, add_zero, zero_sub]
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsum_g : ∑' k, g k = 1 / (2 : ℝ) ^ (k₁ + 1) := by
    have h1 : ∑' k, g k = (∑' k, g1 k) + (∑' k, g2 k) - (∑' k, g3 k) := by
      rw [show g = fun k => (g1 k + g2 k) - g3 k from rfl,
        (hsg1.add hsg2).tsum_sub hsg3, hsg1.tsum_add hsg2]
    rw [h1]
    have e1 : ∑' k, g1 k = 1 / (2 : ℝ) ^ (k₀ + 1) := by simp [g1]
    have e2 : ∑' k, g2 k = 1 / (2 : ℝ) ^ (k₁ + 1) := by simp [g2]
    have e3 : ∑' k, g3 k = 1 / (2 : ℝ) ^ (k₀ + 1) := tsum_tail_inv_two_pow k₀
    rw [e1, e2, e3]
    ring
  have hsum_d : ∑' k, d k = truncVal n - truncVal m := by
    have : d = fun k => (fibWord (n - 1 + k) : ℝ) / (2 : ℝ) ^ (k + 1) -
        (fibWord (m - 1 + k) : ℝ) / (2 : ℝ) ^ (k + 1) := by
      ext k; simp only [d]; ring
    rw [this, (truncVal_summable n).tsum_sub (truncVal_summable m)]
    rfl
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k₁ + 1) := by positivity
  have hle_sum : ∑' k, g k ≤ ∑' k, d k := hsg.tsum_le_tsum hgle hsd
  linarith

lemma fract_mul_phi_inj {m n : ℕ} (h : Int.fract ((m : ℝ) * φ) = Int.fract ((n : ℝ) * φ)) :
    m = n := by
  by_contra hne
  have hsub : ((m : ℝ) - (n : ℝ)) * φ = (⌊(m : ℝ) * φ⌋ - ⌊(n : ℝ) * φ⌋ : ℤ) := by
    push_cast
    have hm : (m : ℝ) * φ = (⌊(m : ℝ) * φ⌋ : ℝ) + Int.fract ((m : ℝ) * φ) := by
      rw [Int.fract]; ring
    have hn : (n : ℝ) * φ = (⌊(n : ℝ) * φ⌋ : ℝ) + Int.fract ((n : ℝ) * φ) := by
      rw [Int.fract]; ring
    linarith
  have hrat : ((((⌊(m : ℝ) * φ⌋ - ⌊(n : ℝ) * φ⌋ : ℤ) : ℚ) /
      ((m : ℤ) - (n : ℤ) : ℚ) : ℚ) : ℝ) = φ := by
    push_cast
    push_cast at hsub
    have hneR : ((m : ℝ) - (n : ℝ)) ≠ 0 := by
      intro h0; exact hne (by exact_mod_cast sub_eq_zero.1 h0)
    rw [div_eq_iff hneR]
    linarith [hsub]
  exact goldenRatio_irrational ⟨_, hrat⟩

lemma truncVal_le_iff_fract_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    truncVal m ≤ truncVal n ↔ Int.fract ((m : ℝ) * φ) ≤ Int.fract ((n : ℝ) * φ) := by
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    linarith [truncVal_lt_of_fract_lt hn hm hgt]
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (truncVal_lt_of_fract_lt hm hn hlt).le
    · rw [fract_mul_phi_inj heq]

/-! Part 5: Insertion points `insPoint`, columns `colPos`, array `M`, and `perm` -/

lemma insPoint_A (i j : ℕ) : insPoint (A i (j + 1)) = Nat.fib (2 * (j + 1)) := by
  unfold insPoint
  have hfib_pos : 0 < Nat.fib (2 * (j + 1)) := Nat.fib_pos.2 (by omega)
  have hmem : Nat.fib (2 * (j + 1)) ∈ {k : ℕ | 0 < k ∧ truncVal (A i (j + 1)) ≤ truncVal k} := by
    refine ⟨hfib_pos, (truncVal_le_iff_fract_le (A_pos i j) hfib_pos).2 (fract_A_le i j)⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro k ⟨hk_pos, hk_le⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨i', j'⟩, hk_eq, -⟩ := unique_pos k hk_pos
  have hj_lt : j' < j := by
    have hle1 : Nat.fib (2 * (j' + 1)) ≤ k := by
      rw [← A_zero, ← hk_eq]
      exact (A_strictMono_row j').monotone (Nat.zero_le i')
    exact fib_two_succ_strictMono.lt_iff_lt.1 (hle1.trans_lt hlt)
  have hfr_lt : Int.fract ((k : ℝ) * φ) < Int.fract ((A i (j + 1) : ℝ) * φ) := by
    rw [← hk_eq]
    exact fract_A_lt_of_lt hj_lt
  linarith [truncVal_lt_of_fract_lt hk_pos (A_pos i j) hfr_lt]

lemma insPoint_pos_and_le {n : ℕ} (hn : 0 < n) : 0 < insPoint n ∧ insPoint n ≤ n := by
  obtain ⟨⟨i, j⟩, rfl, -⟩ := unique_pos n hn
  rw [insPoint_A]
  refine ⟨Nat.fib_pos.2 (by omega), ?_⟩
  rw [← A_zero]
  exact (A_strictMono_row j).monotone (Nat.zero_le i)

lemma colPos_eq (j : ℕ) : colPos j = Nat.fib (2 * (j + 1)) := by
  have hset : (fun c => ∃ n : ℕ, 0 < n ∧ insPoint n = c) =
      (fun c => c ∈ Set.range (fun k : ℕ => Nat.fib (2 * (k + 1)))) := by
    ext c
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨⟨i, k⟩, rfl, -⟩ := unique_pos n hn
      exact ⟨k, (insPoint_A i k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨A 0 (k + 1), A_pos 0 k, insPoint_A 0 k⟩
  have hinf := Set.infinite_range_of_injective fib_two_succ_strictMono.injective
  unfold colPos
  rw [hset]
  exact congrFun (((Nat.nth_strictMono hinf).range_inj fib_two_succ_strictMono).1
    (Nat.range_nth_of_infinite hinf)) j

lemma M_eq_A (i j : ℕ) : M i j = A i (j + 1) := by
  have hset : (fun n => 0 < n ∧ insPoint n = colPos j) =
      (fun n => n ∈ Set.range (fun r : ℕ => A r (j + 1))) := by
    ext n
    constructor
    · rintro ⟨hn, hins⟩
      obtain ⟨⟨r, j'⟩, rfl, -⟩ := unique_pos n hn
      rw [insPoint_A, colPos_eq] at hins
      have hj : j' = j := fib_two_succ_strictMono.injective hins
      subst hj
      exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨A_pos r j, (insPoint_A r j).trans (colPos_eq j).symm⟩
  have hinf := Set.infinite_range_of_injective (A_strictMono_row j).injective
  unfold M
  rw [hset]
  exact congrFun (((Nat.nth_strictMono hinf).range_inj (A_strictMono_row j)).1
    (Nat.range_nth_of_infinite hinf)) i

lemma M_eq_T (i j : ℕ) : M i j = T i j := (M_eq_A i j).trans (T_eq i j)

lemma mAnti_eq (i j : ℕ) : mAnti ((i + j) * (i + j + 1) / 2 + i) = A i (j + 1) := by
  obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self (i + j)).two_dvd
  have h1 : 2 * (i + j) + 1 ≤ Nat.sqrt (8 * (t + i) + 1) := Nat.le_sqrt.2 (by nlinarith)
  have h2 : Nat.sqrt (8 * (t + i) + 1) < 2 * (i + j) + 3 := Nat.sqrt_lt.2 (by nlinarith)
  have hd : (Nat.sqrt (8 * (t + i) + 1) - 1) / 2 = i + j := by omega
  simp [mAnti, ht, hd, M_eq_A]

lemma listInsertAt_length (l : List ℕ) (idx x : ℕ) :
    (listInsertAt l idx x).length = l.length + 1 := by
  unfold listInsertAt
  simp
  omega

lemma mem_listInsertAt (l : List ℕ) (idx x y : ℕ) :
    y ∈ listInsertAt l idx x ↔ y = x ∨ y ∈ l := by
  unfold listInsertAt
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ((h | rfl) | h)
    · exact Or.inr (List.mem_of_mem_take h)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop h)
  · rintro (rfl | h)
    · exact Or.inl (Or.inr rfl)
    · rw [← List.take_append_drop idx l] at h
      rcases List.mem_append.1 h with ht | hd
      · exact Or.inl (Or.inl ht)
      · exact Or.inr hd

lemma perm_length (N : ℕ) : (perm N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [perm, listInsertAt_length, ih]

lemma perm_lt (N : ℕ) : ∀ y ∈ perm N, y ≤ N := by
  induction N with
  | zero => simp [perm]
  | succ N ih =>
    intro y hy
    rw [perm, mem_listInsertAt] at hy
    rcases hy with rfl | h
    · exact le_rfl
    · exact (ih y h).trans (Nat.le_succ N)

lemma takeWhile_append_of_forall {α : Type*} (p : α → Bool) (l₁ l₂ : List α)
    (h : ∀ x ∈ l₁, p x = true) :
    (l₁ ++ l₂).takeWhile p = l₁ ++ l₂.takeWhile p := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    have ha : p a = true := h a (List.mem_cons_self ..)
    simp [ha, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

lemma takeWhile_append_of_exists {α : Type*} (p : α → Bool) (l₁ l₂ : List α)
    (h : ∃ x ∈ l₁, p x = false) :
    (l₁ ++ l₂).takeWhile p = l₁.takeWhile p := by
  induction l₁ with
  | nil => obtain ⟨_, hx, _⟩ := h; cases hx
  | cons a t ih =>
    by_cases ha : p a = true
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hxt
      · simp [ha] at hpx
      · simp [ha, ih ⟨x, hxt, hpx⟩]
    · have haf : p a = false := Bool.eq_false_iff.2 ha
      simp [haf]

lemma countSmallerLeft_listInsertAt_self {l : List ℕ} {idx x : ℕ}
    (hidx : idx ≤ l.length) (hlt : ∀ y ∈ l, y < x) :
    countSmallerLeft (listInsertAt l idx x) x = idx := by
  unfold countSmallerLeft listInsertAt
  have h1 : ∀ y ∈ l.take idx, decide (y ≠ x) = true := fun y hy => by
    have := hlt y (List.mem_of_mem_take hy)
    simp [Nat.ne_of_lt this]
  rw [List.append_assoc, takeWhile_append_of_forall _ _ _ h1]
  simp only [List.cons_append, List.nil_append, List.takeWhile_cons, ne_eq, not_true_eq_false,
    decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have h2 : (l.take idx).filter (fun y => decide (y < x)) = l.take idx :=
    List.filter_eq_self.2 (fun y hy => by simp [hlt y (List.mem_of_mem_take hy)])
  rw [h2, List.length_take, Nat.min_eq_left hidx]

lemma countSmallerLeft_listInsertAt_of_lt {l : List ℕ} {idx x n : ℕ} (hnx : n < x) :
    countSmallerLeft (listInsertAt l idx x) n = countSmallerLeft l n := by
  unfold countSmallerLeft listInsertAt
  by_cases hmem : n ∈ l.take idx
  · have hex : ∃ y ∈ l.take idx, decide (y ≠ n) = false := ⟨n, hmem, by simp⟩
    rw [List.append_assoc, takeWhile_append_of_exists _ _ _ hex]
    conv_rhs => rw [← List.take_append_drop idx l]
    rw [takeWhile_append_of_exists _ _ _ hex]
  · have h1 : ∀ y ∈ l.take idx, decide (y ≠ n) = true := fun y hy => by
      simp [show y ≠ n by rintro rfl; exact hmem hy]
    have hxne : decide (x ≠ n) = true := by simp [Nat.ne_of_gt hnx]
    rw [List.append_assoc, takeWhile_append_of_forall _ _ _ h1, List.cons_append,
      List.nil_append, List.takeWhile_cons, hxne]
    simp only [↓reduceIte, List.filter_append, List.filter_cons,
      show decide (x < n) = false by simp [Nat.not_lt.2 hnx.le], Bool.false_eq_true]
    conv_rhs => rw [← List.take_append_drop idx l]
    rw [takeWhile_append_of_forall _ _ _ h1, List.filter_append]

lemma countSmallerLeft_perm (N n : ℕ) (hn : 0 < n) (hle : n ≤ N) :
    countSmallerLeft (perm N) n = insPoint n - 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [perm]
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · have hidx : insPoint (N + 1) - 1 ≤ (perm N).length := by
        rw [perm_length]
        have := (insPoint_pos_and_le (show 0 < N + 1 by omega)).2
        omega
      exact countSmallerLeft_listInsertAt_self hidx
        (fun y hy => Nat.lt_succ_of_le (perm_lt N y hy))
    · rw [countSmallerLeft_listInsertAt_of_lt hlt]
      exact ih (Nat.le_of_lt_succ hlt)

/-! Part 6: Computable `permComp` and finite checks -/

def fComp (n : ℕ) : ℕ := n + (n + Nat.sqrt (5 * n ^ 2)) / 2 + 1

def predComp (n : ℕ) : ℕ := (3 * n - 1 - Nat.sqrt (5 * n ^ 2)) / 2

def colIdxAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    let k := predComp n
    if 0 < k ∧ fComp k = n then colIdxAux fuel k + 1 else 0

def insPointComp (n : ℕ) : ℕ := Nat.fib (2 * (colIdxAux n n + 1))

def permComp : ℕ → List ℕ
  | 0 => []
  | n + 1 => listInsertAt (permComp n) (insPointComp (n + 1) - 1) (n + 1)

lemma fComp_eq (n : ℕ) : fComp n = f n := by
  have heq : (n : ℝ) * φ = ((n : ℝ) + √(5 * n ^ 2 : ℕ)) / (2 : ℕ) := by
    rw [goldenRatio]
    simp [Real.sqrt_mul]
    ring
  have hfl : ⌊(n : ℝ) * φ⌋₊ = (n + Nat.sqrt (5 * n ^ 2)) / 2 := by
    rw [heq, Nat.floor_div_natCast, add_comm, Nat.floor_add_natCast (by positivity),
      nat_floor_real_sqrt_eq_nat_sqrt, add_comm]
  rw [f_eq, show (n : ℝ) * (φ + 1) = (n : ℝ) * φ + (n : ℕ) by ring,
    Nat.floor_add_natCast (by positivity), hfl, fComp]
  omega

lemma sqrt_five_mul_sq_not_nat {n : ℕ} (hn : 0 < n) (m : ℕ) : √(5 * n ^ 2 : ℕ) ≠ (m : ℝ) := by
  intro h
  have h1 : (n : ℝ) * √5 = (m : ℝ) := by
    rw [mul_comm]
    simpa [Real.sqrt_mul, show (0 : ℝ) ≤ 5 by norm_num] using h
  have h2 : (2 * n : ℝ) * φ = (n + m : ℕ) := by
    rw [goldenRatio]; push_cast; linarith
  exact mul_phi_ne_nat (show 0 < 2 * n by omega) (by exact_mod_cast h2)

lemma predComp_f {k : ℕ} (hk : 0 < k) : predComp (f k) = k := by
  set n : ℕ := f k
  have hn : 0 < n := lt_trans hk (f_gt k)
  have hfl : n - 1 = ⌊(k : ℝ) * (φ + 1)⌋₊ := by
    simp only [n, f_eq]; omega
  have h1 : ((n - 1 : ℕ) : ℝ) ≤ (k : ℝ) * (φ + 1) := by
    rw [hfl]; exact Nat.floor_le (by positivity)
  have h2 : (k : ℝ) * (φ + 1) < (n : ℝ) := by
    have := Nat.lt_floor_add_one ((k : ℝ) * (φ + 1))
    rw [← hfl] at this
    have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    linarith
  have hphi1_pos : (0 : ℝ) < φ + 1 := by linarith [one_lt_goldenRatio]
  have hk_lt : (k : ℝ) < (n : ℝ) / (φ + 1) := (lt_div_iff₀ hphi1_pos).2 h2
  have hk_hi : (n : ℝ) / (φ + 1) < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hphi1_pos]
    have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    linarith [one_lt_goldenRatio]
  have hfl_div : ⌊(n : ℝ) / (φ + 1)⌋₊ = k :=
    (Nat.floor_eq_iff (by positivity)).2 ⟨hk_lt.le, hk_hi⟩
  have hdiv_eq : (n : ℝ) / (φ + 1) = (3 * (n : ℝ) - √(5 * n ^ 2 : ℕ)) / (2 : ℕ) := by
    have hinv : (1 : ℝ) / (φ + 1) = (3 - √5) / 2 := by
      have hsq : ψ ^ 2 = (3 - √5) / 2 := by
        rw [goldenConj]
        have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        nlinarith
      rw [← hsq, div_eq_iff hphi1_pos.ne']
      linarith [psi_sq_mul_phi_add_one]
    have hsqrt : √(5 * n ^ 2 : ℕ) = (n : ℝ) * √5 := by
      simp [Real.sqrt_mul]
      ring
    rw [div_eq_mul_one_div, hinv, hsqrt]
    push_cast
    ring
  have hsq_lt : (Nat.sqrt (5 * n ^ 2) : ℝ) < √(5 * n ^ 2 : ℕ) := by
    have hle : (Nat.sqrt (5 * n ^ 2) : ℝ) ≤ √(5 * n ^ 2 : ℕ) := by
      rw [← nat_floor_real_sqrt_eq_nat_sqrt]
      exact Nat.floor_le (by positivity)
    exact lt_of_le_of_ne hle (sqrt_five_mul_sq_not_nat hn _).symm
  have hsq_gt : √(5 * n ^ 2 : ℕ) < (Nat.sqrt (5 * n ^ 2) : ℝ) + 1 := by
    rw [← nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.lt_floor_add_one _
  have hsq_bound : Nat.sqrt (5 * n ^ 2) + 1 ≤ 3 * n := by
    have hlt : 5 * n ^ 2 < (3 * n) * (3 * n) := by nlinarith
    have := Nat.sqrt_lt.2 hlt
    omega
  have hfl_sub : ⌊3 * (n : ℝ) - √(5 * n ^ 2 : ℕ)⌋₊ = 3 * n - 1 - Nat.sqrt (5 * n ^ 2) := by
    rw [Nat.floor_eq_iff (by
      have : (Nat.sqrt (5 * n ^ 2) : ℝ) + 1 ≤ 3 * (n : ℝ) := by exact_mod_cast hsq_bound
      linarith)]
    have hcast : ((3 * n - 1 - Nat.sqrt (5 * n ^ 2) : ℕ) : ℝ) =
        3 * (n : ℝ) - 1 - (Nat.sqrt (5 * n ^ 2) : ℝ) := by
      have : 1 + Nat.sqrt (5 * n ^ 2) ≤ 3 * n := by omega
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    constructor <;> linarith
  rw [← hfl_div, hdiv_eq, Nat.floor_div_natCast, hfl_sub]
  rfl

lemma colIdxAux_A (i j : ℕ) : ∀ fuel, A i (j + 1) ≤ fuel → colIdxAux fuel (A i (j + 1)) = j := by
  induction j with
  | zero =>
    intro fuel hfuel
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by have := A_pos i 0; omega)
    unfold colIdxAux
    simp only
    split_ifs with h
    · exfalso
      obtain ⟨hk_pos, hf_eq⟩ := h
      rw [fComp_eq] at hf_eq
      exact ((col_iff (A i 1)).2 ⟨i, rfl⟩).2 ⟨_, hk_pos, hf_eq⟩
    · rfl
  | succ j ih =>
    intro fuel hfuel
    change A i (j + 2) ≤ fuel at hfuel
    have hpos : 0 < A i (j + 2) := A_pos i (j + 1)
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by omega)
    change colIdxAux (fuel' + 1) (A i (j + 2)) = j + 1
    unfold colIdxAux
    have hpred : predComp (A i (j + 2)) = A i (j + 1) := by
      rw [← f_A]
      exact predComp_f (A_pos i j)
    have hcond : 0 < predComp (A i (j + 2)) ∧ fComp (predComp (A i (j + 2))) = A i (j + 2) := by
      rw [hpred, fComp_eq, f_A]
      exact ⟨A_pos i j, rfl⟩
    dsimp only
    rw [if_pos hcond, hpred]
    have hlt : A i (j + 1) < A i (j + 2) := by
      rw [← f_A]; exact f_gt _
    rw [ih fuel' (by omega)]

lemma insPointComp_eq {n : ℕ} (hn : 0 < n) : insPointComp n = insPoint n := by
  obtain ⟨⟨i, j⟩, rfl, -⟩ := unique_pos n hn
  rw [insPointComp, colIdxAux_A i j _ le_rfl, insPoint_A]

lemma permComp_eq (N : ℕ) : permComp N = perm N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [permComp, perm, ih, insPointComp_eq (Nat.succ_pos N)]

end OMA.P_oeis_a132827_c3

open OMA.P_oeis_a132827_c3 OMA.S_oeis_a132827_c3 in
theorem OMA.solution : type_of% @OMA.S_oeis_a132827_c3.main := by
  refine ⟨M_eq_T, ?_, fun i j => (mAnti_eq i j).trans (T_eq i j), M_eq_A, colPos_eq,
    countSmallerLeft_perm, ?_, ?_, ?_, ?_⟩
  · have hm : mAnti = fun n =>
        let d := (Nat.sqrt (8 * n + 1) - 1) / 2
        let k := n - d * (d + 1) / 2
        (k - (Nat.sqrt (5 * k ^ 2) - k) / 2 + 1) * Nat.fib (2 * (d - k + 1)) +
          (Nat.sqrt (5 * k ^ 2) - k) / 2 * Nat.fib (2 * (d - k + 1) + 1) := by
      funext n
      dsimp only [mAnti]
      rw [M_eq_A, A_eq, q_val]
    rw [hm]
    decide +kernel
  · intro i j N hle
    rw [countSmallerLeft_perm N (M i j) (by rw [M_eq_A]; exact A_pos i j) hle,
      M_eq_A, insPoint_A]
  · intro m hm
    obtain ⟨p, hp, hu⟩ := unique_pos m hm
    refine ⟨p, (M_eq_A p.1 p.2).trans hp, fun q hq => hu q ((M_eq_A q.1 q.2).symm.trans hq)⟩
  · rw [← permComp_eq]
    decide +kernel
  · rw [← permComp_eq]
    decide +kernel
