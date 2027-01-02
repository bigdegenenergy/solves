import OMAStatements.S_oeis_a000111_c3

/-!
Proof of all six continued fraction expansions for OEIS A000111 in `PowerSeries ℚ`.

All six identities are established via two elementary formal power series families:
1. `T k`, the normalized tail of `sin x / x`, which yields exact rational solutions
   for expansions 2, 3, 4, and 5.
2. `Bhalf m`, the normalized Bessel-type series at `x / 2` with `Bhalf 0 = cos (x / 2)`
   and `Bhalf 1 = sin (x / 2) / (x / 2)`, which yields exact rational solutions
   for expansions 1 and 6.

Contraction in the `X`-adic valuation (`EqMod`) then transfers the exact recurrences
to the finite truncations up to the stated coefficient orders.
-/

namespace OMA.P_oeis_a000111_c3

open PowerSeries
open OMA.S_oeis_a000111_c3

/-! Part 1: Agreement modulo `X ^ r` and inverse helpers -/

def EqMod (r : ℕ) (f g : PowerSeries ℚ) : Prop :=
  ∀ m < r, coeff m f = coeff m g

lemma eqMod_refl (r : ℕ) (f : PowerSeries ℚ) : EqMod r f f :=
  fun _ _ => rfl

lemma eqMod_symm {r : ℕ} {f g : PowerSeries ℚ} (h : EqMod r f g) : EqMod r g f :=
  fun m hm => (h m hm).symm

lemma eqMod_trans {r : ℕ} {f g h : PowerSeries ℚ}
    (h1 : EqMod r f g) (h2 : EqMod r g h) : EqMod r f h :=
  fun m hm => (h1 m hm).trans (h2 m hm)

lemma eqMod_add {r : ℕ} {f1 f2 g1 g2 : PowerSeries ℚ}
    (hf : EqMod r f1 f2) (hg : EqMod r g1 g2) : EqMod r (f1 + g1) (f2 + g2) := by
  intro m hm
  simp [hf m hm, hg m hm]

lemma eqMod_sub {r : ℕ} {f1 f2 g1 g2 : PowerSeries ℚ}
    (hf : EqMod r f1 f2) (hg : EqMod r g1 g2) : EqMod r (f1 - g1) (f2 - g2) := by
  intro m hm
  simp [hf m hm, hg m hm]

lemma eqMod_mul {r : ℕ} {f1 f2 g1 g2 : PowerSeries ℚ}
    (hf : EqMod r f1 f2) (hg : EqMod r g1 g2) : EqMod r (f1 * g1) (f2 * g2) := by
  intro m hm
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hp1 : p.1 < r := by omega
  have hp2 : p.2 < r := by omega
  rw [hf p.1 hp1, hg p.2 hp2]

lemma eqMod_X_mul {r : ℕ} {f g : PowerSeries ℚ} (h : EqMod r f g) :
    EqMod (r + 1) (X * f) (X * g) := by
  intro m hm
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact h k (by omega)

lemma eqMod_X_sq_mul {r : ℕ} {f g : PowerSeries ℚ} (h : EqMod r f g) :
    EqMod (r + 2) (X ^ 2 * f) (X ^ 2 * g) := by
  have h1 : X ^ 2 * f = X * (X * f) := by ring
  have h2 : X ^ 2 * g = X * (X * g) := by ring
  rw [h1, h2]
  exact eqMod_X_mul (eqMod_X_mul h)

lemma eqMod_inv {r : ℕ} {f g : PowerSeries ℚ}
    (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) (h : EqMod r f g) :
    EqMod r f⁻¹ g⁻¹ := by
  have h1 : EqMod r (f⁻¹ * f) (f⁻¹ * g) := eqMod_mul (eqMod_refl r f⁻¹) h
  have h2 : EqMod r (f⁻¹ * f * g⁻¹) (f⁻¹ * g * g⁻¹) := eqMod_mul h1 (eqMod_refl r g⁻¹)
  rw [PowerSeries.inv_mul_cancel f hf, one_mul, mul_assoc,
    PowerSeries.mul_inv_cancel g hg, mul_one] at h2
  exact eqMod_symm h2

lemma eqMod_one_of_const {f g : PowerSeries ℚ}
    (h0 : constantCoeff f = constantCoeff g) : EqMod 1 f g := by
  intro m hm
  have hm0 : m = 0 := by omega
  subst hm0
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0

lemma eqMod_two_of_coeff {f g : PowerSeries ℚ}
    (h0 : constantCoeff f = constantCoeff g) (h1 : coeff 1 f = coeff 1 g) :
    EqMod 2 f g := by
  intro m hm
  match m with
  | 0 => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  | 1 => exact h1
  | _ + 2 => omega

lemma mul_inv_eq_of_eq_mul {a b c : PowerSeries ℚ}
    (hb : constantCoeff b ≠ 0) (h : a = c * b) : a * b⁻¹ = c := by
  rw [h, mul_assoc, PowerSeries.mul_inv_cancel b hb, mul_one]

lemma inv_eq_of_mul_eq_one {a b : PowerSeries ℚ}
    (ha : constantCoeff a ≠ 0) (h : a * b = 1) : a⁻¹ = b := by
  calc
    a⁻¹ = a⁻¹ * (a * b) := by rw [h, mul_one]
    _ = (a⁻¹ * a) * b := by ring
    _ = b := by rw [PowerSeries.inv_mul_cancel a ha, one_mul]

lemma coeff_one_mul (f g : PowerSeries ℚ) :
    coeff 1 (f * g) = constantCoeff f * coeff 1 g + coeff 1 f * constantCoeff g := by
  have hanti : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [PowerSeries.coeff_mul, hanti, Finset.sum_pair (by decide)]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

lemma coeff_one_inv_of_zero {f : PowerSeries ℚ}
    (hf0 : constantCoeff f ≠ 0) (hf1 : coeff 1 f = 0) : coeff 1 f⁻¹ = 0 := by
  have hmul : coeff 1 (f * f⁻¹) = coeff 1 (1 : PowerSeries ℚ) := by
    rw [PowerSeries.mul_inv_cancel f hf0]
  rw [coeff_one_mul, hf1, zero_mul, add_zero] at hmul
  have h1 : coeff 1 (1 : PowerSeries ℚ) = 0 := by simp
  rw [h1] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hf0

lemma coeff_one_mul_of_zero {f g : PowerSeries ℚ}
    (hf1 : coeff 1 f = 0) (hg1 : coeff 1 g = 0) : coeff 1 (f * g) = 0 := by
  rw [coeff_one_mul, hf1, hg1, mul_zero, zero_mul, add_zero]

lemma coeff_zero_X_sq_mul (f : PowerSeries ℚ) : coeff 0 (X ^ 2 * f) = 0 := by
  have h : X ^ 2 * f = X * (X * f) := by ring
  rw [h, PowerSeries.coeff_zero_X_mul]

lemma coeff_one_X_sq_mul (f : PowerSeries ℚ) : coeff 1 (X ^ 2 * f) = 0 := by
  have h : X ^ 2 * f = X * (X * f) := by ring
  rw [h, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]

lemma coeff_add_two_X_sq_mul (n : ℕ) (f : PowerSeries ℚ) :
    coeff (n + 2) (X ^ 2 * f) = coeff n f := by
  have h : X ^ 2 * f = X * (X * f) := by ring
  rw [h, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]

lemma constantCoeff_X_sq : constantCoeff (X ^ 2 : PowerSeries ℚ) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X]
  norm_num

/-! Part 2: Basic properties of `trigCycle`, `sinSeries`, and `cosSeries` -/

lemma trigCycle_two_mul (n : ℕ) : trigCycle (2 * n) = (0, (-1 : ℚ) ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h1]
    simp only [trigCycle, ih, pow_succ]
    ext <;> ring

lemma trigCycle_two_mul_add_one (n : ℕ) : trigCycle (2 * n + 1) = ((-1 : ℚ) ^ n, 0) := by
  simp only [trigCycle, trigCycle_two_mul]
  ext <;> ring

lemma constantCoeff_sinSeries : constantCoeff sinSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [sinSeries, trigCycle]

lemma constantCoeff_cosSeries : constantCoeff cosSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [cosSeries, trigCycle]

lemma deriv_sinSeries : PowerSeries.derivative ℚ sinSeries = cosSeries := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative]
  simp only [sinSeries, cosSeries, PowerSeries.coeff_mk, trigCycle, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hn]

lemma deriv_cosSeries : PowerSeries.derivative ℚ cosSeries = -sinSeries := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, map_neg]
  simp only [sinSeries, cosSeries, PowerSeries.coeff_mk, trigCycle, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hn]

lemma eq_zero_of_deriv_eq_zero {f : PowerSeries ℚ}
    (h0 : constantCoeff f = 0) (hd : PowerSeries.derivative ℚ f = 0) : f = 0 := by
  apply PowerSeries.ext
  intro n
  induction n with
  | zero =>
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  | succ k _ =>
    have hk := congrArg (coeff k) hd
    rw [PowerSeries.coeff_derivative, map_zero] at hk
    have hne : (k : ℚ) + 1 ≠ 0 := by positivity
    have hzero : coeff (k + 1) f = 0 := (mul_eq_zero.mp hk).resolve_right hne
    simpa using hzero

lemma eq_zero_of_deriv_pair {f g : PowerSeries ℚ}
    (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (hdf : PowerSeries.derivative ℚ f = -g) (hdg : PowerSeries.derivative ℚ g = f) :
    f = 0 ∧ g = 0 := by
  have hall : ∀ n, coeff n f = 0 ∧ coeff n g = 0 := by
    intro n
    induction n with
    | zero =>
      exact ⟨by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf0,
             by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hg0⟩
    | succ k ih =>
      have hne : (k : ℚ) + 1 ≠ 0 := by positivity
      have h1 := congrArg (coeff k) hdf
      rw [PowerSeries.coeff_derivative, map_neg, ih.2, neg_zero] at h1
      have h2 := congrArg (coeff k) hdg
      rw [PowerSeries.coeff_derivative, ih.1] at h2
      exact ⟨(mul_eq_zero.mp h1).resolve_right hne, (mul_eq_zero.mp h2).resolve_right hne⟩
  exact ⟨PowerSeries.ext fun n => by simp [(hall n).1],
         PowerSeries.ext fun n => by simp [(hall n).2]⟩

/-! Part 3: Series family `T k` and Expansions 2, 3, 4, 5 -/

noncomputable def T (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if m % 2 = 0 then
      (-1 : ℚ) ^ (m / 2) * ((2 * k + 1).factorial : ℚ) / ((2 * k + m + 1).factorial : ℚ)
    else 0

lemma constantCoeff_T (k : ℕ) : constantCoeff (T k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [T, PowerSeries.coeff_mk, Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero, one_mul,
    add_zero]
  have hf : ((2 * k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact div_self hf

lemma coeff_one_T (k : ℕ) : coeff 1 (T k) = 0 := by
  simp [T]

lemma X_mul_T_zero : X * T 0 = sinSeries := by
  apply PowerSeries.ext
  intro m
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    simp [sinSeries, trigCycle]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · subst hj
      have h2 : (j + j) % 2 = 0 := by omega
      have hdiv : (j + j) / 2 = j := by omega
      have heq : j + j + 1 = 2 * j + 1 := by omega
      have hidx : 2 * 0 + (j + j) + 1 = 2 * j + 1 := by omega
      simp only [T, sinSeries, PowerSeries.coeff_mk, h2, ↓reduceIte, hdiv]
      rw [hidx, heq, trigCycle_two_mul_add_one]
      simp
    · subst hj
      have h2 : (2 * j + 1) % 2 ≠ 0 := by omega
      have heq : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
      simp only [T, sinSeries, PowerSeries.coeff_mk, h2, ↓reduceIte]
      rw [heq, trigCycle_two_mul]
      simp

lemma T_rec (k : ℕ) :
    C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (1 - T k) = X ^ 2 * T (k + 1) := by
  apply PowerSeries.ext
  intro m
  match m with
  | 0 =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_T, constantCoeff_X_sq]
  | 1 =>
    rw [PowerSeries.coeff_C_mul, map_sub, coeff_one_T, coeff_one_X_sq_mul]
    simp
  | n + 2 =>
    rw [PowerSeries.coeff_C_mul, map_sub, coeff_add_two_X_sq_mul]
    have h1 : coeff (n + 2) (1 : PowerSeries ℚ) = 0 := by simp
    rw [h1, zero_sub, mul_neg]
    simp only [T, PowerSeries.coeff_mk]
    by_cases hn : n % 2 = 0
    · have hn2 : (n + 2) % 2 = 0 := by omega
      have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
      have hidx : 2 * k + (n + 2) + 1 = 2 * (k + 1) + n + 1 := by omega
      simp only [hn, hn2, ↓reduceIte, hdiv, hidx]
      have hfac : ((2 * (k + 1) + 1).factorial : ℚ) =
          (2 * (k : ℚ) + 3) * ((2 * (k : ℚ) + 2) * ((2 * k + 1).factorial : ℚ)) := by
        have hstep : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        rw [hstep, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac, pow_succ]
      ring
    · have hn2 : (n + 2) % 2 ≠ 0 := by omega
      simp only [hn, hn2, ↓reduceIte, neg_zero, mul_zero]

/-! Expansion 2 -/

noncomputable def g2 (k : ℕ) : PowerSeries ℚ :=
  C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * T k * (T (k + 1))⁻¹

lemma constantCoeff_g2 (k : ℕ) :
    constantCoeff (g2 k) = (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3) := by
  simp [g2, constantCoeff_T]

lemma constantCoeff_g2_ne_zero (k : ℕ) : constantCoeff (g2 k) ≠ 0 := by
  rw [constantCoeff_g2]
  positivity

lemma coeff_one_g2 (k : ℕ) : coeff 1 (g2 k) = 0 := by
  unfold g2
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  have h0 : constantCoeff (T (k + 1)) ≠ 0 := by rw [constantCoeff_T]; norm_num
  rw [coeff_one_mul_of_zero (coeff_one_T k) (coeff_one_inv_of_zero h0 (coeff_one_T (k + 1))),
    mul_zero]

lemma g2_inv (k : ℕ) :
    (g2 k)⁻¹ = C (((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3))⁻¹) * T (k + 1) * (T k)⁻¹ := by
  apply inv_eq_of_mul_eq_one (constantCoeff_g2_ne_zero k)
  have hT0 : constantCoeff (T k) ≠ 0 := by rw [constantCoeff_T]; norm_num
  have hT1 : constantCoeff (T (k + 1)) ≠ 0 := by rw [constantCoeff_T]; norm_num
  have ha : ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) ≠ 0 := by positivity
  unfold g2
  calc
    C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * T k * (T (k + 1))⁻¹ *
        (C (((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3))⁻¹) * T (k + 1) * (T k)⁻¹)
      = (C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) *
          C (((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3))⁻¹)) *
        (T k * (T k)⁻¹) * ((T (k + 1))⁻¹ * T (k + 1)) := by ring
    _ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ ha, map_one,
          PowerSeries.mul_inv_cancel (T k) hT0,
          PowerSeries.inv_mul_cancel (T (k + 1)) hT1, mul_one, mul_one]

lemma g2_rec (k : ℕ) :
    g2 k = C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) - X ^ 2 +
      C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X ^ 2 * (g2 (k + 1))⁻¹ := by
  have hT1 : constantCoeff (T (k + 1)) ≠ 0 := by rw [constantCoeff_T]; norm_num
  have ha1 : ((2 * ((k + 1 : ℕ) : ℚ) + 2) * (2 * ((k + 1 : ℕ) : ℚ) + 3)) ≠ 0 := by positivity
  have hrec0 := T_rec k
  have hrec1 := T_rec (k + 1)
  have hterm :
      X ^ 2 * (g2 (k + 1))⁻¹ = (1 - T (k + 1)) * (T (k + 1))⁻¹ := by
    rw [g2_inv (k + 1)]
    calc
      X ^ 2 * (C (((2 * ((k + 1 : ℕ) : ℚ) + 2) * (2 * ((k + 1 : ℕ) : ℚ) + 3))⁻¹) *
          T (k + 1 + 1) * (T (k + 1))⁻¹)
        = C (((2 * ((k + 1 : ℕ) : ℚ) + 2) * (2 * ((k + 1 : ℕ) : ℚ) + 3))⁻¹) *
          (X ^ 2 * T (k + 1 + 1)) * (T (k + 1))⁻¹ := by ring
      _ = C (((2 * ((k + 1 : ℕ) : ℚ) + 2) * (2 * ((k + 1 : ℕ) : ℚ) + 3))⁻¹) *
          (C ((2 * ((k + 1 : ℕ) : ℚ) + 2) * (2 * ((k + 1 : ℕ) : ℚ) + 3)) * (1 - T (k + 1))) *
          (T (k + 1))⁻¹ := by rw [← hrec1]
      _ = (C (((2 * ((k + 1 : ℕ) : ℚ) + 2) * (2 * ((k + 1 : ℕ) : ℚ) + 3))⁻¹) *
          C ((2 * ((k + 1 : ℕ) : ℚ) + 2) * (2 * ((k + 1 : ℕ) : ℚ) + 3))) *
          (1 - T (k + 1)) * (T (k + 1))⁻¹ := by ring
      _ = (1 - T (k + 1)) * (T (k + 1))⁻¹ := by
          rw [← map_mul, inv_mul_cancel₀ ha1, map_one, one_mul]
  have hTk :
      C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * T k =
        C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) - X ^ 2 * T (k + 1) := by
    have : C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) -
        C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * T k = X ^ 2 * T (k + 1) := by
      simpa [mul_sub, mul_one] using hrec0
    linear_combination -this
  calc
    g2 k = (C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) - X ^ 2 * T (k + 1)) * (T (k + 1))⁻¹ := by
        unfold g2; rw [hTk]
    _ = C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (T (k + 1))⁻¹ -
          X ^ 2 * (T (k + 1) * (T (k + 1))⁻¹) := by ring
    _ = C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (T (k + 1))⁻¹ - X ^ 2 := by
        rw [PowerSeries.mul_inv_cancel (T (k + 1)) hT1, mul_one]
    _ = C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) - X ^ 2 +
          C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) *
            ((1 - T (k + 1)) * (T (k + 1))⁻¹) := by
        have hsub : (1 - T (k + 1)) * (T (k + 1))⁻¹ = (T (k + 1))⁻¹ - 1 := by
          rw [sub_mul, one_mul, PowerSeries.mul_inv_cancel (T (k + 1)) hT1]
        rw [hsub]
        ring
    _ = C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) - X ^ 2 +
          C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X ^ 2 * (g2 (k + 1))⁻¹ := by
        rw [← hterm]; ring

lemma X_sq_mul_g2_zero_inv : X ^ 2 * (g2 0)⁻¹ = (T 0)⁻¹ - 1 := by
  have hT0 : constantCoeff (T 0) ≠ 0 := by rw [constantCoeff_T]; norm_num
  have hrec0 := T_rec 0
  have ha0 : ((2 * ((0 : ℕ) : ℚ) + 2) * (2 * ((0 : ℕ) : ℚ) + 3)) ≠ 0 := by norm_num
  rw [g2_inv 0]
  calc
    X ^ 2 * (C (((2 * ((0 : ℕ) : ℚ) + 2) * (2 * ((0 : ℕ) : ℚ) + 3))⁻¹) * T 1 * (T 0)⁻¹)
      = C (((2 * ((0 : ℕ) : ℚ) + 2) * (2 * ((0 : ℕ) : ℚ) + 3))⁻¹) * (X ^ 2 * T 1) * (T 0)⁻¹ := by
          ring
    _ = C (((2 * ((0 : ℕ) : ℚ) + 2) * (2 * ((0 : ℕ) : ℚ) + 3))⁻¹) *
        (C ((2 * ((0 : ℕ) : ℚ) + 2) * (2 * ((0 : ℕ) : ℚ) + 3)) * (1 - T 0)) * (T 0)⁻¹ := by
          rw [← hrec0]
    _ = (C (((2 * ((0 : ℕ) : ℚ) + 2) * (2 * ((0 : ℕ) : ℚ) + 3))⁻¹) *
        C ((2 * ((0 : ℕ) : ℚ) + 2) * (2 * ((0 : ℕ) : ℚ) + 3))) * (1 - T 0) * (T 0)⁻¹ := by
          ring
    _ = (1 - T 0) * (T 0)⁻¹ := by
        rw [← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul]
    _ = (T 0)⁻¹ - 1 := by
        rw [sub_mul, one_mul, PowerSeries.mul_inv_cancel (T 0) hT0]

lemma g2_outer :
    (1 - sinSeries)⁻¹ = 1 + X * (1 - X + X ^ 2 * (g2 0)⁻¹)⁻¹ := by
  have hT0 : constantCoeff (T 0) ≠ 0 := by rw [constantCoeff_T]; norm_num
  have hsin : constantCoeff (1 - sinSeries) ≠ 0 := by
    simp [constantCoeff_sinSeries]
  have hden : 1 - X + X ^ 2 * (g2 0)⁻¹ = (1 - sinSeries) * (T 0)⁻¹ := by
    rw [X_sq_mul_g2_zero_inv, ← X_mul_T_zero]
    calc
      1 - X + ((T 0)⁻¹ - 1) = (T 0)⁻¹ - X * (T 0 * (T 0)⁻¹) := by
          rw [PowerSeries.mul_inv_cancel (T 0) hT0]; ring
      _ = (1 - X * T 0) * (T 0)⁻¹ := by ring
  have hden_ne : constantCoeff (1 - X + X ^ 2 * (g2 0)⁻¹) ≠ 0 := by
    rw [hden, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_T]
    simp [constantCoeff_sinSeries]
  have hinv : (1 - X + X ^ 2 * (g2 0)⁻¹)⁻¹ = T 0 * (1 - sinSeries)⁻¹ := by
    apply inv_eq_of_mul_eq_one hden_ne
    rw [hden]
    calc
      (1 - sinSeries) * (T 0)⁻¹ * (T 0 * (1 - sinSeries)⁻¹)
        = ((1 - sinSeries) * (1 - sinSeries)⁻¹) * ((T 0)⁻¹ * T 0) := by ring
      _ = 1 := by
          rw [PowerSeries.mul_inv_cancel _ hsin, PowerSeries.inv_mul_cancel _ hT0, mul_one]
  rw [hinv]
  calc
    (1 - sinSeries)⁻¹ = ((1 - sinSeries) + sinSeries) * (1 - sinSeries)⁻¹ := by ring
    _ = (1 - sinSeries) * (1 - sinSeries)⁻¹ + sinSeries * (1 - sinSeries)⁻¹ := by ring
    _ = 1 + X * (T 0 * (1 - sinSeries)⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ hsin, ← X_mul_T_zero]; ring

lemma constantCoeff_G2trunc (n k : ℕ) :
    constantCoeff (G2trunc n k) = (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3) := by
  cases n with
  | zero => simp [G2trunc]
  | succ n =>
    simp [G2trunc, constantCoeff_X_sq]

lemma G2trunc_eqMod (n : ℕ) : ∀ k : ℕ, EqMod (2 * n + 2) (G2trunc n k) (g2 k) := by
  induction n with
  | zero =>
    intro k
    refine eqMod_two_of_coeff ?_ ?_
    · rw [constantCoeff_G2trunc, constantCoeff_g2]
    · rw [G2trunc, coeff_one_g2, PowerSeries.coeff_C]; simp
  | succ n ih =>
    intro k
    have hstep : EqMod (2 * n + 2) (G2trunc n (k + 1)) (g2 (k + 1)) := ih (k + 1)
    have hGne : constantCoeff (G2trunc n (k + 1)) ≠ 0 := by
      rw [constantCoeff_G2trunc]; positivity
    have hinv : EqMod (2 * n + 2) (G2trunc n (k + 1))⁻¹ (g2 (k + 1))⁻¹ :=
      eqMod_inv hGne (constantCoeff_g2_ne_zero (k + 1)) hstep
    have hmul : EqMod (2 * n + 4)
        (C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X ^ 2 * (G2trunc n (k + 1))⁻¹)
        (C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X ^ 2 * (g2 (k + 1))⁻¹) := by
      have e1 : C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X ^ 2 * (G2trunc n (k + 1))⁻¹ =
          C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (X ^ 2 * (G2trunc n (k + 1))⁻¹) := by ring
      have e2 : C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X ^ 2 * (g2 (k + 1))⁻¹ =
          C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (X ^ 2 * (g2 (k + 1))⁻¹) := by ring
      rw [e1, e2]
      exact eqMod_mul (eqMod_refl _ _) (eqMod_X_sq_mul hinv)
    have htot := eqMod_add (eqMod_refl (2 * n + 4)
      (C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) - X ^ 2)) hmul
    rw [← g2_rec k] at htot
    simpa [G2trunc, Nat.mul_add] using htot

lemma expansion2 :
    ∀ m n : ℕ, m ≤ 2 * n + 4 →
      coeff m (1 - sinSeries)⁻¹ =
        coeff m (1 + X * (1 - X + X ^ 2 * (G2trunc n 0)⁻¹)⁻¹) := by
  intro m n hm
  have hGne : constantCoeff (G2trunc n 0) ≠ 0 := by rw [constantCoeff_G2trunc]; positivity
  have hinv := eqMod_inv hGne (constantCoeff_g2_ne_zero 0) (G2trunc_eqMod n 0)
  have hsq := eqMod_X_sq_mul hinv
  have hden := eqMod_add (eqMod_refl (2 * n + 4) (1 - X)) hsq
  have hd1 : constantCoeff (1 - X + X ^ 2 * (G2trunc n 0)⁻¹) ≠ 0 := by
    simp [constantCoeff_X_sq]
  have hd2 : constantCoeff (1 - X + X ^ 2 * (g2 0)⁻¹) ≠ 0 := by
    simp [constantCoeff_X_sq]
  have hden_inv := eqMod_inv hd1 hd2 hden
  have hX := eqMod_X_mul hden_inv
  have htot := eqMod_add (eqMod_refl (2 * n + 5) 1) hX
  rw [← g2_outer] at htot
  exact (htot m (by omega)).symm

/-! Expansion 3 -/

noncomputable def g3 (k : ℕ) : PowerSeries ℚ :=
  g2 k - C (2 * (k : ℚ) * (2 * (k : ℚ) + 1))

lemma constantCoeff_g3 (k : ℕ) : constantCoeff (g3 k) = 8 * (k : ℚ) + 6 := by
  simp only [g3, map_sub, constantCoeff_g2, PowerSeries.constantCoeff_C]
  ring

lemma constantCoeff_g3_ne_zero (k : ℕ) : constantCoeff (g3 k) ≠ 0 := by
  rw [constantCoeff_g3]
  positivity

lemma coeff_one_g3 (k : ℕ) : coeff 1 (g3 k) = 0 := by
  rw [g3, map_sub, coeff_one_g2, PowerSeries.coeff_C]; simp

lemma g3_zero : g3 0 = g2 0 := by
  simp [g3]

lemma g3_rec (k : ℕ) :
    g3 k = C (8 * (k : ℚ) + 6) -
      X ^ 2 * (1 + C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (g3 (k + 1))⁻¹)⁻¹ := by
  have hg3ne := constantCoeff_g3_ne_zero (k + 1)
  have hg2ne := constantCoeff_g2_ne_zero (k + 1)
  have hsum : g3 (k + 1) + C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) = g2 (k + 1) := by
    unfold g3
    have hc : (2 * ((k + 1 : ℕ) : ℚ) * (2 * ((k + 1 : ℕ) : ℚ) + 1)) =
        (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3) := by push_cast; ring
    rw [hc]
    ring
  have hden : 1 + C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (g3 (k + 1))⁻¹ =
      g2 (k + 1) * (g3 (k + 1))⁻¹ := by
    calc
      1 + C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (g3 (k + 1))⁻¹
        = g3 (k + 1) * (g3 (k + 1))⁻¹ +
            C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (g3 (k + 1))⁻¹ := by
            rw [PowerSeries.mul_inv_cancel _ hg3ne]
      _ = (g3 (k + 1) + C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3))) * (g3 (k + 1))⁻¹ := by ring
      _ = g2 (k + 1) * (g3 (k + 1))⁻¹ := by rw [hsum]
  have hden_ne : constantCoeff (1 + C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (g3 (k + 1))⁻¹) ≠ 0 := by
    rw [hden, map_mul, PowerSeries.constantCoeff_inv]
    exact mul_ne_zero hg2ne (inv_ne_zero hg3ne)
  have hinv :
      (1 + C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (g3 (k + 1))⁻¹)⁻¹ =
        1 - C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (g2 (k + 1))⁻¹ := by
    apply inv_eq_of_mul_eq_one hden_ne
    rw [hden]
    have hdiff : g2 (k + 1) - C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) = g3 (k + 1) := by
      linear_combination -hsum
    calc
      g2 (k + 1) * (g3 (k + 1))⁻¹ *
          (1 - C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (g2 (k + 1))⁻¹)
        = (g2 (k + 1) - C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) *
            (g2 (k + 1) * (g2 (k + 1))⁻¹)) * (g3 (k + 1))⁻¹ := by ring
      _ = g3 (k + 1) * (g3 (k + 1))⁻¹ := by
          rw [PowerSeries.mul_inv_cancel _ hg2ne, mul_one, hdiff]
      _ = 1 := PowerSeries.mul_inv_cancel _ hg3ne
  rw [hinv]
  have hc : C (8 * (k : ℚ) + 6) =
      C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) - C (2 * (k : ℚ) * (2 * (k : ℚ) + 1)) := by
    rw [← map_sub]
    congr 1
    ring
  rw [hc]
  unfold g3
  rw [g2_rec k]
  ring

lemma g3_outer :
    (1 - sinSeries)⁻¹ = (1 - X * (1 + X ^ 2 * (g3 0)⁻¹)⁻¹)⁻¹ := by
  have hT0 : constantCoeff (T 0) ≠ 0 := by rw [constantCoeff_T]; norm_num
  have h1 : 1 + X ^ 2 * (g3 0)⁻¹ = (T 0)⁻¹ := by
    rw [g3_zero, X_sq_mul_g2_zero_inv]
    ring
  have hinv : (1 + X ^ 2 * (g3 0)⁻¹)⁻¹ = T 0 := by
    rw [h1]
    apply inv_eq_of_mul_eq_one
    · rw [PowerSeries.constantCoeff_inv]; exact inv_ne_zero hT0
    · exact PowerSeries.inv_mul_cancel (T 0) hT0
  rw [hinv, X_mul_T_zero]

lemma constantCoeff_G3trunc (n k : ℕ) : constantCoeff (G3trunc n k) = 8 * (k : ℚ) + 6 := by
  cases n with
  | zero => simp [G3trunc]
  | succ n => simp [G3trunc, constantCoeff_X_sq]

lemma G3trunc_eqMod (n : ℕ) : ∀ k : ℕ, EqMod (2 * n + 2) (G3trunc n k) (g3 k) := by
  induction n with
  | zero =>
    intro k
    refine eqMod_two_of_coeff ?_ ?_
    · rw [constantCoeff_G3trunc, constantCoeff_g3]
    · rw [G3trunc, coeff_one_g3, PowerSeries.coeff_C]; simp
  | succ n ih =>
    intro k
    have hstep := ih (k + 1)
    have hGne : constantCoeff (G3trunc n (k + 1)) ≠ 0 := by
      rw [constantCoeff_G3trunc]; positivity
    have hinv := eqMod_inv hGne (constantCoeff_g3_ne_zero (k + 1)) hstep
    have hden := eqMod_add (eqMod_refl (2 * n + 2) 1)
      (eqMod_mul (eqMod_refl _ (C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)))) hinv)
    have hd1 : constantCoeff (1 + C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (G3trunc n (k + 1))⁻¹) ≠ 0 := by
      rw [map_add, map_one, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv,
        constantCoeff_G3trunc]
      positivity
    have hd2 : constantCoeff (1 + C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (g3 (k + 1))⁻¹) ≠ 0 := by
      rw [map_add, map_one, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv,
        constantCoeff_g3]
      positivity
    have hden_inv := eqMod_inv hd1 hd2 hden
    have hsq := eqMod_X_sq_mul hden_inv
    have htot := eqMod_sub (eqMod_refl (2 * n + 4) (C (8 * (k : ℚ) + 6))) hsq
    rw [← g3_rec k] at htot
    simpa [G3trunc, Nat.mul_add] using htot

lemma expansion3 :
    ∀ m n : ℕ, m ≤ 2 * n + 4 →
      coeff m (1 - sinSeries)⁻¹ =
        coeff m (1 - X * (1 + X ^ 2 * (G3trunc n 0)⁻¹)⁻¹)⁻¹ := by
  intro m n hm
  have hGne : constantCoeff (G3trunc n 0) ≠ 0 := by rw [constantCoeff_G3trunc]; positivity
  have hinv := eqMod_inv hGne (constantCoeff_g3_ne_zero 0) (G3trunc_eqMod n 0)
  have h1 := eqMod_add (eqMod_refl (2 * n + 4) 1) (eqMod_X_sq_mul hinv)
  have hd1 : constantCoeff (1 + X ^ 2 * (G3trunc n 0)⁻¹) ≠ 0 := by
    simp [constantCoeff_X_sq]
  have hd2 : constantCoeff (1 + X ^ 2 * (g3 0)⁻¹) ≠ 0 := by
    simp [constantCoeff_X_sq]
  have h2 := eqMod_sub (eqMod_refl (2 * n + 5) 1) (eqMod_X_mul (eqMod_inv hd1 hd2 h1))
  have he1 : constantCoeff (1 - X * (1 + X ^ 2 * (G3trunc n 0)⁻¹)⁻¹) ≠ 0 := by simp
  have he2 : constantCoeff (1 - X * (1 + X ^ 2 * (g3 0)⁻¹)⁻¹) ≠ 0 := by simp
  have htot := eqMod_inv he1 he2 h2
  rw [← g3_outer] at htot
  exact (htot m (by omega)).symm

/-! Expansion 4 -/

lemma g4_rec (k : ℕ) :
    T (2 * k) =
      1 - X ^ 2 * (C (2 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3)) -
        C (2 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3)) * X ^ 2 *
          (X ^ 2 - C (4 * ((k : ℚ) + 1) * (4 * (k : ℚ) + 5)) * (T (2 * (k + 1)))⁻¹)⁻¹)⁻¹ := by
  set c1 : ℚ := 2 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3)
  set c2 : ℚ := 4 * ((k : ℚ) + 1) * (4 * (k : ℚ) + 5)
  have hc1 : c1 ≠ 0 := by positivity
  have hc2 : c2 ≠ 0 := by positivity
  have hT1ne : constantCoeff (T (2 * k + 1)) ≠ 0 := by rw [constantCoeff_T]; norm_num
  have hT2ne : constantCoeff (T (2 * (k + 1))) ≠ 0 := by rw [constantCoeff_T]; norm_num
  have hrec1 : C c1 * (1 - T (2 * k)) = X ^ 2 * T (2 * k + 1) := by
    have h := T_rec (2 * k)
    have hcoef : (2 * ((2 * k : ℕ) : ℚ) + 2) * (2 * ((2 * k : ℕ) : ℚ) + 3) = c1 := by
      simp only [c1]; push_cast; ring
    rw [hcoef] at h
    exact h
  have hrec2 : C c2 * (1 - T (2 * k + 1)) = X ^ 2 * T (2 * (k + 1)) := by
    have h := T_rec (2 * k + 1)
    have hcoef : (2 * ((2 * k + 1 : ℕ) : ℚ) + 2) * (2 * ((2 * k + 1 : ℕ) : ℚ) + 3) = c2 := by
      simp only [c2]; push_cast; ring
    have hidx : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hcoef, hidx] at h
    exact h
  have hD1 : X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹ =
      - C c2 * T (2 * k + 1) * (T (2 * (k + 1)))⁻¹ := by
    calc
      X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹
        = (X ^ 2 * T (2 * (k + 1)) - C c2) * (T (2 * (k + 1)))⁻¹ := by
            rw [sub_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hT2ne, mul_one]
      _ = (C c2 * (1 - T (2 * k + 1)) - C c2) * (T (2 * (k + 1)))⁻¹ := by rw [← hrec2]
      _ = - C c2 * T (2 * k + 1) * (T (2 * (k + 1)))⁻¹ := by ring
  have hD1ne : constantCoeff (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹) ≠ 0 := by
    rw [map_sub, constantCoeff_X_sq, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_inv, constantCoeff_T]
    simp [hc2]
  have hD1inv : (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹)⁻¹ =
      - C c2⁻¹ * T (2 * (k + 1)) * (T (2 * k + 1))⁻¹ := by
    apply inv_eq_of_mul_eq_one hD1ne
    rw [hD1]
    calc
      -C c2 * T (2 * k + 1) * (T (2 * (k + 1)))⁻¹ *
          (-C c2⁻¹ * T (2 * (k + 1)) * (T (2 * k + 1))⁻¹)
        = (C c2 * C c2⁻¹) * (T (2 * k + 1) * (T (2 * k + 1))⁻¹) *
            ((T (2 * (k + 1)))⁻¹ * T (2 * (k + 1))) := by ring
      _ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc2, map_one,
            PowerSeries.mul_inv_cancel _ hT1ne,
            PowerSeries.inv_mul_cancel _ hT2ne, mul_one, mul_one]
  have hD2 : C c1 - C c1 * X ^ 2 * (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹)⁻¹ =
      C c1 * (T (2 * k + 1))⁻¹ := by
    rw [hD1inv]
    calc
      C c1 - C c1 * X ^ 2 * (-C c2⁻¹ * T (2 * (k + 1)) * (T (2 * k + 1))⁻¹)
        = C c1 + C c1 * C c2⁻¹ * (X ^ 2 * T (2 * (k + 1))) * (T (2 * k + 1))⁻¹ := by ring
      _ = C c1 + C c1 * C c2⁻¹ * (C c2 * (1 - T (2 * k + 1))) * (T (2 * k + 1))⁻¹ := by
          rw [← hrec2]
      _ = C c1 + C c1 * (C c2⁻¹ * C c2) * (1 - T (2 * k + 1)) * (T (2 * k + 1))⁻¹ := by ring
      _ = C c1 + C c1 * (1 - T (2 * k + 1)) * (T (2 * k + 1))⁻¹ := by
          rw [← map_mul, inv_mul_cancel₀ hc2, map_one, mul_one]
      _ = C c1 * (T (2 * k + 1))⁻¹ +
            C c1 * (1 - T (2 * k + 1) * (T (2 * k + 1))⁻¹) := by ring
      _ = C c1 * (T (2 * k + 1))⁻¹ := by
          rw [PowerSeries.mul_inv_cancel _ hT1ne, sub_self, mul_zero, add_zero]
  have hD2ne : constantCoeff (C c1 - C c1 * X ^ 2 * (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹)⁻¹) ≠ 0 := by
    rw [hD2, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv, constantCoeff_T]
    simp [hc1]
  have hD2inv : (C c1 - C c1 * X ^ 2 * (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹)⁻¹)⁻¹ =
      C c1⁻¹ * T (2 * k + 1) := by
    apply inv_eq_of_mul_eq_one hD2ne
    rw [hD2]
    calc
      C c1 * (T (2 * k + 1))⁻¹ * (C c1⁻¹ * T (2 * k + 1))
        = (C c1 * C c1⁻¹) * ((T (2 * k + 1))⁻¹ * T (2 * k + 1)) := by ring
      _ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc1, map_one,
            PowerSeries.inv_mul_cancel _ hT1ne, mul_one]
  rw [hD2inv]
  calc
    T (2 * k) = 1 - (C c1⁻¹ * C c1) * (1 - T (2 * k)) := by
        rw [← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul]; ring
    _ = 1 - C c1⁻¹ * (C c1 * (1 - T (2 * k))) := by ring
    _ = 1 - C c1⁻¹ * (X ^ 2 * T (2 * k + 1)) := by rw [hrec1]
    _ = 1 - X ^ 2 * (C c1⁻¹ * T (2 * k + 1)) := by ring

lemma constantCoeff_G4trunc (n k : ℕ) : constantCoeff (G4trunc n k) = 1 := by
  cases n with
  | zero => simp [G4trunc]
  | succ n => simp [G4trunc, constantCoeff_X_sq]

lemma G4trunc_eqMod (n : ℕ) : ∀ k : ℕ, EqMod (4 * n + 2) (G4trunc n k) (T (2 * k)) := by
  induction n with
  | zero =>
    intro k
    refine eqMod_two_of_coeff ?_ ?_
    · rw [constantCoeff_G4trunc, constantCoeff_T]
    · simp [G4trunc, coeff_one_T]
  | succ n ih =>
    intro k
    set c1 : ℚ := 2 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3)
    set c2 : ℚ := 4 * ((k : ℚ) + 1) * (4 * (k : ℚ) + 5)
    have hc1 : c1 ≠ 0 := by positivity
    have hc2 : c2 ≠ 0 := by positivity
    have hstep := ih (k + 1)
    have hGne : constantCoeff (G4trunc n (k + 1)) ≠ 0 := by rw [constantCoeff_G4trunc]; norm_num
    have hTne : constantCoeff (T (2 * (k + 1))) ≠ 0 := by rw [constantCoeff_T]; norm_num
    have h1 := eqMod_sub (eqMod_refl (4 * n + 2) (X ^ 2))
      (eqMod_mul (eqMod_refl _ (C c2)) (eqMod_inv hGne hTne hstep))
    have hd1 : constantCoeff (X ^ 2 - C c2 * (G4trunc n (k + 1))⁻¹) ≠ 0 := by
      rw [map_sub, constantCoeff_X_sq, map_mul, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_inv, constantCoeff_G4trunc]
      simp [hc2]
    have hd2 : constantCoeff (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹) ≠ 0 := by
      rw [map_sub, constantCoeff_X_sq, map_mul, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_inv, constantCoeff_T]
      simp [hc2]
    have h2 : EqMod (4 * n + 4)
        (C c1 * X ^ 2 * (X ^ 2 - C c2 * (G4trunc n (k + 1))⁻¹)⁻¹)
        (C c1 * X ^ 2 * (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹)⁻¹) := by
      have e1 : C c1 * X ^ 2 * (X ^ 2 - C c2 * (G4trunc n (k + 1))⁻¹)⁻¹ =
          C c1 * (X ^ 2 * (X ^ 2 - C c2 * (G4trunc n (k + 1))⁻¹)⁻¹) := by ring
      have e2 : C c1 * X ^ 2 * (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹)⁻¹ =
          C c1 * (X ^ 2 * (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹)⁻¹) := by ring
      rw [e1, e2]
      exact eqMod_mul (eqMod_refl _ _) (eqMod_X_sq_mul (eqMod_inv hd1 hd2 h1))
    have h3 := eqMod_sub (eqMod_refl (4 * n + 4) (C c1)) h2
    have he1 : constantCoeff (C c1 - C c1 * X ^ 2 * (X ^ 2 - C c2 * (G4trunc n (k + 1))⁻¹)⁻¹) ≠ 0 := by
      simp [constantCoeff_X_sq, hc1]
    have he2 : constantCoeff (C c1 - C c1 * X ^ 2 * (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹)⁻¹) ≠ 0 := by
      simp [constantCoeff_X_sq, hc1]
    have h4 := eqMod_sub (eqMod_refl (4 * n + 6) 1) (eqMod_X_sq_mul (eqMod_inv he1 he2 h3))
    have hrec : T (2 * k) =
        1 - X ^ 2 * (C c1 - C c1 * X ^ 2 * (X ^ 2 - C c2 * (T (2 * (k + 1)))⁻¹)⁻¹)⁻¹ := g4_rec k
    rw [← hrec] at h4
    have hstep_eq : G4trunc (n + 1) k =
        1 - X ^ 2 * (C c1 - C c1 * X ^ 2 * (X ^ 2 - C c2 * (G4trunc n (k + 1))⁻¹)⁻¹)⁻¹ := rfl
    rw [← hstep_eq] at h4
    simpa [Nat.mul_add] using h4

lemma expansion4 :
    ∀ m n : ℕ, m ≤ 4 * n + 2 →
      coeff m (1 - sinSeries)⁻¹ = coeff m (1 - X * G4trunc n 0)⁻¹ := by
  intro m n hm
  have h1 := eqMod_sub (eqMod_refl (4 * n + 3) 1) (eqMod_X_mul (G4trunc_eqMod n 0))
  have hd1 : constantCoeff (1 - X * G4trunc n 0) ≠ 0 := by simp
  have hd2 : constantCoeff (1 - X * T 0) ≠ 0 := by simp
  have htot := eqMod_inv hd1 hd2 h1
  rw [X_mul_T_zero] at htot
  exact (htot m (by omega)).symm

/-! Expansion 5 -/

noncomputable def g5 (k : ℕ) : PowerSeries ℚ :=
  C ((2 * (k : ℚ) + 1)⁻¹) * (C (2 * (k : ℚ)) + T k)

lemma constantCoeff_g5 (k : ℕ) : constantCoeff (g5 k) = 1 := by
  simp only [g5, map_mul, map_add, PowerSeries.constantCoeff_C, constantCoeff_T]
  have ha : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  exact inv_mul_cancel₀ ha

lemma coeff_one_g5 (k : ℕ) : coeff 1 (g5 k) = 0 := by
  rw [g5, PowerSeries.coeff_C_mul, map_add, coeff_one_T, PowerSeries.coeff_C]; simp

lemma g5_zero : g5 0 = T 0 := by
  simp [g5]

lemma g5_rec (k : ℕ) :
    g5 k =
      1 + X ^ 2 * (C ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3)) -
        C ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) ^ 2) *
          (C (2 * (k : ℚ) + 3) - C (2 * (k : ℚ) + 2) * (g5 (k + 1))⁻¹)⁻¹)⁻¹ := by
  set a : ℚ := 2 * (k : ℚ) + 1
  set b : ℚ := 2 * (k : ℚ) + 3
  set c : ℚ := 2 * (k : ℚ) + 2
  have ha : a ≠ 0 := by positivity
  have hb : b ≠ 0 := by positivity
  have hc : c ≠ 0 := by positivity
  have habc : a * b * c ≠ 0 := by positivity
  have hgne : constantCoeff (g5 (k + 1)) ≠ 0 := by rw [constantCoeff_g5]; norm_num
  have hTne : constantCoeff (T (k + 1)) ≠ 0 := by rw [constantCoeff_T]; norm_num
  have hbg : C b * g5 (k + 1) = C c + T (k + 1) := by
    unfold g5
    have hb' : 2 * ((k + 1 : ℕ) : ℚ) + 1 = b := by simp only [b]; push_cast; ring
    have hc' : 2 * ((k + 1 : ℕ) : ℚ) = c := by simp only [c]; push_cast; ring
    rw [hb', hc', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
  have hD1 : C b - C c * (g5 (k + 1))⁻¹ = T (k + 1) * (g5 (k + 1))⁻¹ := by
    calc
      C b - C c * (g5 (k + 1))⁻¹
        = (C b * g5 (k + 1) - C c) * (g5 (k + 1))⁻¹ := by
            rw [sub_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hgne, mul_one]
      _ = T (k + 1) * (g5 (k + 1))⁻¹ := by rw [hbg]; ring
  have hD1ne : constantCoeff (C b - C c * (g5 (k + 1))⁻¹) ≠ 0 := by
    rw [hD1, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_T, constantCoeff_g5]
    norm_num
  have hD1inv : (C b - C c * (g5 (k + 1))⁻¹)⁻¹ = g5 (k + 1) * (T (k + 1))⁻¹ := by
    apply inv_eq_of_mul_eq_one hD1ne
    rw [hD1]
    calc
      T (k + 1) * (g5 (k + 1))⁻¹ * (g5 (k + 1) * (T (k + 1))⁻¹)
        = (T (k + 1) * (T (k + 1))⁻¹) * ((g5 (k + 1))⁻¹ * g5 (k + 1)) := by ring
      _ = 1 := by
          rw [PowerSeries.mul_inv_cancel _ hTne, PowerSeries.inv_mul_cancel _ hgne, mul_one]
  have hD2 : C (a * b) - C (a * b ^ 2) * (C b - C c * (g5 (k + 1))⁻¹)⁻¹ =
      - C (a * b * c) * (T (k + 1))⁻¹ := by
    rw [hD1inv]
    have hpow : C (a * b ^ 2) = C (a * b) * C b := by rw [← map_mul]; congr 1; ring
    have hprod : C (a * b * c) = C (a * b) * C c := by rw [← map_mul]
    rw [hpow, hprod]
    calc
      C (a * b) - C (a * b) * C b * (g5 (k + 1) * (T (k + 1))⁻¹)
        = C (a * b) - C (a * b) * (C b * g5 (k + 1)) * (T (k + 1))⁻¹ := by ring
      _ = C (a * b) - C (a * b) * (C c + T (k + 1)) * (T (k + 1))⁻¹ := by rw [hbg]
      _ = - C (a * b) * C c * (T (k + 1))⁻¹ +
            C (a * b) * (1 - T (k + 1) * (T (k + 1))⁻¹) := by ring
      _ = - (C (a * b) * C c) * (T (k + 1))⁻¹ := by
          rw [PowerSeries.mul_inv_cancel _ hTne, sub_self, mul_zero, add_zero]; ring
  have hD2ne : constantCoeff (C (a * b) - C (a * b ^ 2) * (C b - C c * (g5 (k + 1))⁻¹)⁻¹) ≠ 0 := by
    rw [hD2, map_mul, map_neg, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv,
      constantCoeff_T]
    simp [habc]
  have hD2inv : (C (a * b) - C (a * b ^ 2) * (C b - C c * (g5 (k + 1))⁻¹)⁻¹)⁻¹ =
      - C ((a * b * c)⁻¹) * T (k + 1) := by
    apply inv_eq_of_mul_eq_one hD2ne
    rw [hD2]
    calc
      -C (a * b * c) * (T (k + 1))⁻¹ * (-C (a * b * c)⁻¹ * T (k + 1))
        = (C (a * b * c) * C (a * b * c)⁻¹) * ((T (k + 1))⁻¹ * T (k + 1)) := by ring
      _ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ habc, map_one,
            PowerSeries.inv_mul_cancel _ hTne, mul_one]
  rw [hD2inv]
  have hrec : C (c * b) * (1 - T k) = X ^ 2 * T (k + 1) := by
    simpa [c, b] using T_rec k
  have hsplit : C ((a * b * c)⁻¹) * C (c * b) = C a⁻¹ := by
    rw [← map_mul]
    congr 1
    field_simp [ha, hb, hc]
  calc
    g5 k = C a⁻¹ * (C (a - 1) + T k) := by
        unfold g5
        have h2k1 : 2 * (k : ℚ) + 1 = a := rfl
        have h2k : 2 * (k : ℚ) = a - 1 := by simp only [a]; ring
        rw [h2k1, h2k]
    _ = C a⁻¹ * C a - C a⁻¹ * (1 - T k) := by
        rw [map_sub, map_one]; ring
    _ = 1 - C a⁻¹ * (1 - T k) := by
        rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    _ = 1 - C ((a * b * c)⁻¹) * (C (c * b) * (1 - T k)) := by
        rw [← mul_assoc, hsplit]
    _ = 1 - C ((a * b * c)⁻¹) * (X ^ 2 * T (k + 1)) := by rw [hrec]
    _ = 1 + X ^ 2 * (-C ((a * b * c)⁻¹) * T (k + 1)) := by ring

lemma constantCoeff_G5trunc (n k : ℕ) : constantCoeff (G5trunc n k) = 1 := by
  cases n with
  | zero => simp [G5trunc]
  | succ n => simp [G5trunc, constantCoeff_X_sq]

lemma G5trunc_eqMod (n : ℕ) : ∀ k : ℕ, EqMod (2 * n + 2) (G5trunc n k) (g5 k) := by
  induction n with
  | zero =>
    intro k
    refine eqMod_two_of_coeff ?_ ?_
    · rw [constantCoeff_G5trunc, constantCoeff_g5]
    · simp [G5trunc, coeff_one_g5]
  | succ n ih =>
    intro k
    set a : ℚ := 2 * (k : ℚ) + 1
    set b : ℚ := 2 * (k : ℚ) + 3
    set c : ℚ := 2 * (k : ℚ) + 2
    have hstep := ih (k + 1)
    have hGne : constantCoeff (G5trunc n (k + 1)) ≠ 0 := by rw [constantCoeff_G5trunc]; norm_num
    have hgne : constantCoeff (g5 (k + 1)) ≠ 0 := by rw [constantCoeff_g5]; norm_num
    have h1 := eqMod_sub (eqMod_refl (2 * n + 2) (C b))
      (eqMod_mul (eqMod_refl _ (C c)) (eqMod_inv hGne hgne hstep))
    have hd1 : constantCoeff (C b - C c * (G5trunc n (k + 1))⁻¹) ≠ 0 := by
      rw [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_inv, constantCoeff_G5trunc]
      simp only [b, c, inv_one, mul_one]
      norm_num
    have hd2 : constantCoeff (C b - C c * (g5 (k + 1))⁻¹) ≠ 0 := by
      rw [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_inv, constantCoeff_g5]
      simp only [b, c, inv_one, mul_one]
      norm_num
    have h2 := eqMod_sub (eqMod_refl (2 * n + 2) (C (a * b)))
      (eqMod_mul (eqMod_refl _ (C (a * b ^ 2))) (eqMod_inv hd1 hd2 h1))
    have hval1 : constantCoeff (C b - C c * (G5trunc n (k + 1))⁻¹) = 1 := by
      rw [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_inv, constantCoeff_G5trunc]
      simp only [b, c, inv_one, mul_one]
      ring
    have hval2 : constantCoeff (C b - C c * (g5 (k + 1))⁻¹) = 1 := by
      rw [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_inv, constantCoeff_g5]
      simp only [b, c, inv_one, mul_one]
      ring
    have he1 : constantCoeff (C (a * b) - C (a * b ^ 2) * (C b - C c * (G5trunc n (k + 1))⁻¹)⁻¹) ≠ 0 := by
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv,
        hval1, inv_one, mul_one, a, b]
      nlinarith
    have he2 : constantCoeff (C (a * b) - C (a * b ^ 2) * (C b - C c * (g5 (k + 1))⁻¹)⁻¹) ≠ 0 := by
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv,
        hval2, inv_one, mul_one, a, b]
      nlinarith
    have htot := eqMod_add (eqMod_refl (2 * n + 4) 1) (eqMod_X_sq_mul (eqMod_inv he1 he2 h2))
    have hrec : g5 k = 1 + X ^ 2 * (C (a * b) - C (a * b ^ 2) * (C b - C c * (g5 (k + 1))⁻¹)⁻¹)⁻¹ :=
      g5_rec k
    rw [← hrec] at htot
    have hstep_eq : G5trunc (n + 1) k =
        1 + X ^ 2 * (C (a * b) - C (a * b ^ 2) * (C b - C c * (G5trunc n (k + 1))⁻¹)⁻¹)⁻¹ := rfl
    rw [← hstep_eq] at htot
    simpa [Nat.mul_add] using htot

lemma expansion5 :
    ∀ m n : ℕ, m ≤ 2 * n + 2 →
      coeff m (1 - sinSeries)⁻¹ = coeff m (1 - X * G5trunc n 0)⁻¹ := by
  intro m n hm
  have h1 := eqMod_sub (eqMod_refl (2 * n + 3) 1) (eqMod_X_mul (G5trunc_eqMod n 0))
  have hd1 : constantCoeff (1 - X * G5trunc n 0) ≠ 0 := by simp
  have hd2 : constantCoeff (1 - X * g5 0) ≠ 0 := by simp
  have htot := eqMod_inv hd1 hd2 h1
  rw [g5_zero, X_mul_T_zero] at htot
  exact (htot m (by omega)).symm

/-! Part 4: Series family `Bhalf m`, double-angle identities, and Expansions 1 and 6 -/

def oddProd (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => oddProd m n * (2 * (m : ℚ) + 2 * (n : ℚ) + 1)

lemma oddProd_pos (m n : ℕ) : 0 < oddProd m n := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih =>
    simp only [oddProd]
    have hpos : (0 : ℚ) < 2 * (m : ℚ) + 2 * (n : ℚ) + 1 := by positivity
    exact mul_pos ih hpos

lemma oddProd_ne_zero (m n : ℕ) : oddProd m n ≠ 0 :=
  ne_of_gt (oddProd_pos m n)

lemma oddProd_succ_left (m n : ℕ) :
    oddProd m (n + 1) = (2 * (m : ℚ) + 1) * oddProd (m + 1) n := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih =>
    rw [oddProd, ih, oddProd]
    push_cast
    ring

lemma oddProd_zero_eq (n : ℕ) :
    (2 : ℚ) ^ n * (n.factorial : ℚ) * oddProd 0 n = ((2 * n).factorial : ℚ) := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih =>
    have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    simp only [oddProd]
    push_cast
    have : (2 : ℚ) ^ n * 2 * (((n : ℚ) + 1) * (n.factorial : ℚ)) *
        (oddProd 0 n * (2 * 0 + 2 * (n : ℚ) + 1)) =
        (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) *
          ((2 : ℚ) ^ n * (n.factorial : ℚ) * oddProd 0 n) := by ring
    rw [this, ih]
    ring

lemma oddProd_one_eq (n : ℕ) :
    (2 : ℚ) ^ n * (n.factorial : ℚ) * oddProd 1 n = ((2 * n + 1).factorial : ℚ) := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih =>
    have hstep : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    simp only [oddProd]
    push_cast
    have : (2 : ℚ) ^ n * 2 * (((n : ℚ) + 1) * (n.factorial : ℚ)) *
        (oddProd 1 n * (2 * 1 + 2 * (n : ℚ) + 1)) =
        (2 * (n : ℚ) + 3) * (2 * (n : ℚ) + 2) *
          ((2 : ℚ) ^ n * (n.factorial : ℚ) * oddProd 1 n) := by ring
    rw [this, ih]
    ring

noncomputable def Bhalf (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if k % 2 = 0 then
      (-1 : ℚ) ^ (k / 2) /
        ((8 : ℚ) ^ (k / 2) * ((k / 2).factorial : ℚ) * oddProd m (k / 2))
    else 0

lemma constantCoeff_Bhalf (m : ℕ) : constantCoeff (Bhalf m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [Bhalf, oddProd]

lemma coeff_one_Bhalf (m : ℕ) : coeff 1 (Bhalf m) = 0 := by
  simp [Bhalf]

lemma Bhalf_rec (m : ℕ) :
    C ((2 * (m : ℚ) + 1) * (2 * (m : ℚ) + 3)) * (Bhalf m - Bhalf (m + 1)) =
      - C (1 / 4 : ℚ) * X ^ 2 * Bhalf (m + 2) := by
  apply PowerSeries.ext
  intro k
  match k with
  | 0 =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_Bhalf, constantCoeff_X_sq]
  | 1 =>
    rw [PowerSeries.coeff_C_mul, map_sub, coeff_one_Bhalf, coeff_one_Bhalf, sub_self, mul_zero]
    have h : -C (1 / 4 : ℚ) * X ^ 2 * Bhalf (m + 2) =
        C (-(1 / 4 : ℚ)) * (X ^ 2 * Bhalf (m + 2)) := by rw [map_neg]; ring
    rw [h, PowerSeries.coeff_C_mul, coeff_one_X_sq_mul, mul_zero]
  | r + 2 =>
    have h : -C (1 / 4 : ℚ) * X ^ 2 * Bhalf (m + 2) =
        C (-(1 / 4 : ℚ)) * (X ^ 2 * Bhalf (m + 2)) := by rw [map_neg]; ring
    rw [PowerSeries.coeff_C_mul, map_sub, h, PowerSeries.coeff_C_mul, coeff_add_two_X_sq_mul]
    simp only [Bhalf, PowerSeries.coeff_mk]
    by_cases hr : r % 2 = 0
    · have hr2 : (r + 2) % 2 = 0 := by omega
      have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
      simp only [hr, hr2, ↓reduceIte, hdiv]
      set n := r / 2
      have ho1 : oddProd m (n + 1) = (2 * (m : ℚ) + 1) * oddProd (m + 1) n :=
        oddProd_succ_left m n
      have ho2 : oddProd (m + 1) (n + 1) = (2 * (m : ℚ) + 3) * oddProd (m + 2) n := by
        have := oddProd_succ_left (m + 1) n
        push_cast at this ⊢
        linarith
      have ho3 : oddProd (m + 1) (n + 1) =
          oddProd (m + 1) n * (2 * (m : ℚ) + 2 * (n : ℚ) + 3) := by
        simp only [oddProd]
        push_cast
        ring
      have hp1 : oddProd (m + 1) n ≠ 0 := oddProd_ne_zero (m + 1) n
      have hp2 : oddProd (m + 2) n ≠ 0 := oddProd_ne_zero (m + 2) n
      have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm1 : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
      have hm3 : 2 * (m : ℚ) + 3 ≠ 0 := by positivity
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have h8 : (8 : ℚ) ^ n ≠ 0 := by positivity
      have hrel : oddProd (m + 1) n * (2 * (m : ℚ) + 2 * (n : ℚ) + 3) =
          (2 * (m : ℚ) + 3) * oddProd (m + 2) n := ho3.symm.trans ho2
      have hsub : oddProd (m + 2) n =
          oddProd (m + 1) n * (2 * (m : ℚ) + 2 * (n : ℚ) + 3) / (2 * (m : ℚ) + 3) := by
        field_simp [hm3]
        linarith [hrel]
      have hm2n3 : 2 * (m : ℚ) + 2 * (n : ℚ) + 3 ≠ 0 := by positivity
      rw [ho1, ho2, hsub, pow_succ, pow_succ, Nat.factorial_succ]
      push_cast
      field_simp [hp1, hfac, hm1, hm3, hn1, h8, hm2n3]
      try ring
    · have hr2 : (r + 2) % 2 ≠ 0 := by omega
      simp only [hr, hr2, ↓reduceIte, sub_self, mul_zero]

noncomputable def cHalf : PowerSeries ℚ := Bhalf 0
noncomputable def sHalf : PowerSeries ℚ := C (1 / 2 : ℚ) * X * Bhalf 1

lemma coeff_cHalf_even (n : ℕ) :
    coeff (2 * n) cHalf = (-1 : ℚ) ^ n / ((4 : ℚ) ^ n * ((2 * n).factorial : ℚ)) := by
  simp only [cHalf, Bhalf, PowerSeries.coeff_mk]
  have h2 : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp only [h2, ↓reduceIte, hdiv]
  rw [← oddProd_zero_eq n]
  have h8 : (8 : ℚ) ^ n = (4 : ℚ) ^ n * (2 : ℚ) ^ n := by rw [← mul_pow]; norm_num
  rw [h8]
  ring

lemma coeff_cHalf_odd (n : ℕ) : coeff (2 * n + 1) cHalf = 0 := by
  simp [cHalf, Bhalf]

lemma coeff_sHalf_even (n : ℕ) : coeff (2 * n) sHalf = 0 := by
  have h : sHalf = C (1 / 2 : ℚ) * (X * Bhalf 1) := by unfold sHalf; ring
  rw [h, PowerSeries.coeff_C_mul]
  cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul, mul_zero]
  | succ k =>
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hstep, PowerSeries.coeff_succ_X_mul]
    simp [Bhalf]

lemma coeff_sHalf_odd (n : ℕ) :
    coeff (2 * n + 1) sHalf =
      (-1 : ℚ) ^ n / (2 * (4 : ℚ) ^ n * ((2 * n + 1).factorial : ℚ)) := by
  have h : sHalf = C (1 / 2 : ℚ) * (X * Bhalf 1) := by unfold sHalf; ring
  rw [h, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  simp only [Bhalf, PowerSeries.coeff_mk]
  have h2 : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp only [h2, ↓reduceIte, hdiv]
  rw [← oddProd_one_eq n]
  have h8 : (8 : ℚ) ^ n = (4 : ℚ) ^ n * (2 : ℚ) ^ n := by rw [← mul_pow]; norm_num
  rw [h8]
  ring

lemma deriv_cHalf : PowerSeries.derivative ℚ cHalf = - C (1 / 2 : ℚ) * sHalf := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_derivative]
  have hneg : -C (1 / 2 : ℚ) * sHalf = C (-(1 / 2 : ℚ)) * sHalf := by rw [map_neg]
  rw [hneg, PowerSeries.coeff_C_mul]
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · subst hj
    have heq1 : j + j + 1 = 2 * j + 1 := by omega
    have heq2 : j + j = 2 * j := by omega
    rw [heq1, heq2, coeff_cHalf_odd, coeff_sHalf_even, zero_mul, mul_zero]
  · subst hj
    have heq1 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [heq1, coeff_cHalf_even, coeff_sHalf_odd]
    have hfac : ((2 * (j + 1)).factorial : ℚ) =
        ((2 * j + 1 : ℕ) + 1 : ℚ) * ((2 * j + 1).factorial : ℚ) := by
      have hstep : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [hstep, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, pow_succ, pow_succ]
    have hne : ((2 * j + 1 : ℕ) + 1 : ℚ) ≠ 0 := by positivity
    have h4 : (4 : ℚ) ^ j ≠ 0 := by positivity
    have hf : ((2 * j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne, h4, hf]
    ring

lemma deriv_sHalf : PowerSeries.derivative ℚ sHalf = C (1 / 2 : ℚ) * cHalf := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · subst hj
    have heq1 : j + j + 1 = 2 * j + 1 := by omega
    have heq2 : j + j = 2 * j := by omega
    rw [heq1, heq2, coeff_sHalf_odd, coeff_cHalf_even]
    have hfac : ((2 * j + 1).factorial : ℚ) =
        ((2 * j : ℕ) + 1 : ℚ) * ((2 * j).factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hne : ((2 * j : ℕ) + 1 : ℚ) ≠ 0 := by positivity
    have h4 : (4 : ℚ) ^ j ≠ 0 := by positivity
    have hf : ((2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne, h4, hf]
  · subst hj
    have heq1 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [heq1, coeff_sHalf_even, coeff_cHalf_odd, zero_mul, mul_zero]

lemma deriv_mul_eq (f g : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (f * g) =
      f * PowerSeries.derivative ℚ g + g * PowerSeries.derivative ℚ f := by
  rw [(PowerSeries.derivative ℚ).leibniz f g]
  simp [smul_eq_mul]

lemma deriv_sq_eq (f : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (f ^ 2) = C (2 : ℚ) * f * PowerSeries.derivative ℚ f := by
  rw [sq, deriv_mul_eq]
  have h2 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
  rw [h2]
  ring

lemma constantCoeff_cHalf : constantCoeff cHalf = 1 := constantCoeff_Bhalf 0

lemma constantCoeff_sHalf : constantCoeff sHalf = 0 := by
  simp [sHalf]

lemma cHalf_sq_add_sHalf_sq : cHalf ^ 2 + sHalf ^ 2 = 1 := by
  have hzero : cHalf ^ 2 + sHalf ^ 2 - 1 = 0 := by
    apply eq_zero_of_deriv_eq_zero
    · simp [constantCoeff_cHalf, constantCoeff_sHalf]
    · rw [map_sub, map_add, deriv_sq_eq, deriv_sq_eq, deriv_cHalf, deriv_sHalf]
      have hd1 : PowerSeries.derivative ℚ (1 : PowerSeries ℚ) = 0 :=
        (PowerSeries.derivative ℚ).map_one_eq_zero
      rw [hd1]
      ring
  exact sub_eq_zero.mp hzero

lemma double_angle :
    cHalf ^ 2 - sHalf ^ 2 = cosSeries ∧ 2 * sHalf * cHalf = sinSeries := by
  have hpair : cHalf ^ 2 - sHalf ^ 2 - cosSeries = 0 ∧
      2 * sHalf * cHalf - sinSeries = 0 := by
    apply eq_zero_of_deriv_pair
    · simp [constantCoeff_cHalf, constantCoeff_sHalf, constantCoeff_cosSeries]
    · simp [constantCoeff_cHalf, constantCoeff_sHalf, constantCoeff_sinSeries]
    · rw [map_sub, map_sub, deriv_sq_eq, deriv_sq_eq, deriv_cHalf, deriv_sHalf, deriv_cosSeries]
      have h2 : (C (2 : ℚ) : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
        rw [← map_mul]; norm_num
      calc
        C 2 * cHalf * (-C (1 / 2) * sHalf) - C 2 * sHalf * (C (1 / 2) * cHalf) - -sinSeries
          = -2 * (C 2 * C (1 / 2)) * sHalf * cHalf + sinSeries := by ring
        _ = -(2 * sHalf * cHalf - sinSeries) := by rw [h2]; ring
    · rw [map_sub, deriv_sinSeries]
      have h2eq : (2 : PowerSeries ℚ) * sHalf * cHalf = C (2 : ℚ) * (sHalf * cHalf) := by
        have h2 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
        rw [h2]; ring
      rw [h2eq, deriv_mul_eq, deriv_mul_eq, deriv_cHalf, deriv_sHalf]
      have hdC : PowerSeries.derivative ℚ (C (2 : ℚ)) = 0 := by
        exact PowerSeries.derivative_C
      have h2 : (C (2 : ℚ) : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
        rw [← map_mul]; norm_num
      rw [hdC]
      calc
        C 2 * (sHalf * (-C (1 / 2) * sHalf) + cHalf * (C (1 / 2) * cHalf)) +
            sHalf * cHalf * 0 - cosSeries
          = (C 2 * C (1 / 2)) * (cHalf ^ 2 - sHalf ^ 2) - cosSeries := by ring
        _ = cHalf ^ 2 - sHalf ^ 2 - cosSeries := by rw [h2, one_mul]
  exact ⟨sub_eq_zero.mp hpair.1, sub_eq_zero.mp hpair.2⟩

lemma secTan_eq_half :
    sinSeries * cosSeries⁻¹ + cosSeries⁻¹ = (cHalf + sHalf) * (cHalf - sHalf)⁻¹ := by
  have hcos : constantCoeff cosSeries ≠ 0 := by rw [constantCoeff_cosSeries]; norm_num
  have hcm : constantCoeff (cHalf - sHalf) ≠ 0 := by
    simp [constantCoeff_cHalf, constantCoeff_sHalf]
  have hprod : (1 + sinSeries) * (cHalf - sHalf) = (cHalf + sHalf) * cosSeries := by
    rw [← cHalf_sq_add_sHalf_sq, ← double_angle.1, ← double_angle.2]
    ring
  calc
    sinSeries * cosSeries⁻¹ + cosSeries⁻¹ = (1 + sinSeries) * cosSeries⁻¹ := by ring
    _ = ((1 + sinSeries) * (cHalf - sHalf) * (cHalf - sHalf)⁻¹) * cosSeries⁻¹ := by
        rw [mul_assoc (1 + sinSeries) (cHalf - sHalf) (cHalf - sHalf)⁻¹,
          PowerSeries.mul_inv_cancel _ hcm, mul_one]
    _ = ((cHalf + sHalf) * cosSeries * (cHalf - sHalf)⁻¹) * cosSeries⁻¹ := by rw [hprod]
    _ = (cHalf + sHalf) * (cHalf - sHalf)⁻¹ * (cosSeries * cosSeries⁻¹) := by ring
    _ = (cHalf + sHalf) * (cHalf - sHalf)⁻¹ := by
        rw [PowerSeries.mul_inv_cancel _ hcos, mul_one]

noncomputable def Rhalf (m : ℕ) : PowerSeries ℚ :=
  C (2 * (m : ℚ) + 1) * Bhalf m * (Bhalf (m + 1))⁻¹

lemma constantCoeff_Rhalf (m : ℕ) : constantCoeff (Rhalf m) = 2 * (m : ℚ) + 1 := by
  simp [Rhalf, constantCoeff_Bhalf]

lemma constantCoeff_Rhalf_ne_zero (m : ℕ) : constantCoeff (Rhalf m) ≠ 0 := by
  rw [constantCoeff_Rhalf]
  positivity

lemma coeff_one_Rhalf (m : ℕ) : coeff 1 (Rhalf m) = 0 := by
  unfold Rhalf
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  have h0 : constantCoeff (Bhalf (m + 1)) ≠ 0 := by rw [constantCoeff_Bhalf]; norm_num
  rw [coeff_one_mul_of_zero (coeff_one_Bhalf m) (coeff_one_inv_of_zero h0 (coeff_one_Bhalf (m + 1))),
    mul_zero]

lemma Rhalf_inv (m : ℕ) :
    (Rhalf m)⁻¹ = C ((2 * (m : ℚ) + 1)⁻¹) * Bhalf (m + 1) * (Bhalf m)⁻¹ := by
  apply inv_eq_of_mul_eq_one (constantCoeff_Rhalf_ne_zero m)
  have hB0 : constantCoeff (Bhalf m) ≠ 0 := by rw [constantCoeff_Bhalf]; norm_num
  have hB1 : constantCoeff (Bhalf (m + 1)) ≠ 0 := by rw [constantCoeff_Bhalf]; norm_num
  have ha : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
  unfold Rhalf
  calc
    C (2 * (m : ℚ) + 1) * Bhalf m * (Bhalf (m + 1))⁻¹ *
        (C ((2 * (m : ℚ) + 1)⁻¹) * Bhalf (m + 1) * (Bhalf m)⁻¹)
      = (C (2 * (m : ℚ) + 1) * C ((2 * (m : ℚ) + 1)⁻¹)) *
        (Bhalf m * (Bhalf m)⁻¹) * ((Bhalf (m + 1))⁻¹ * Bhalf (m + 1)) := by ring
    _ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ ha, map_one,
          PowerSeries.mul_inv_cancel _ hB0,
          PowerSeries.inv_mul_cancel _ hB1, mul_one, mul_one]

lemma Rhalf_rec (m : ℕ) :
    Rhalf m = C (2 * (m : ℚ) + 1) - C (1 / 4 : ℚ) * X ^ 2 * (Rhalf (m + 1))⁻¹ := by
  have hB1 : constantCoeff (Bhalf (m + 1)) ≠ 0 := by rw [constantCoeff_Bhalf]; norm_num
  have hm3 : 2 * (m : ℚ) + 3 ≠ 0 := by positivity
  have hrec := Bhalf_rec m
  have hm3' : 2 * ((m + 1 : ℕ) : ℚ) + 1 = 2 * (m : ℚ) + 3 := by push_cast; ring
  calc
    Rhalf m = C (2 * (m : ℚ) + 1) +
        C (2 * (m : ℚ) + 1) * (Bhalf m - Bhalf (m + 1)) * (Bhalf (m + 1))⁻¹ := by
        unfold Rhalf
        rw [mul_sub, sub_mul, mul_assoc (C (2 * (m : ℚ) + 1)) (Bhalf (m + 1)),
          PowerSeries.mul_inv_cancel _ hB1, mul_one]
        ring
    _ = C (2 * (m : ℚ) + 1) +
        C ((2 * (m : ℚ) + 3)⁻¹) *
          (C ((2 * (m : ℚ) + 1) * (2 * (m : ℚ) + 3)) * (Bhalf m - Bhalf (m + 1))) *
          (Bhalf (m + 1))⁻¹ := by
        have hmul : C ((2 * (m : ℚ) + 3)⁻¹) * C ((2 * (m : ℚ) + 1) * (2 * (m : ℚ) + 3)) =
            C (2 * (m : ℚ) + 1) := by
          rw [← map_mul]; congr 1; field_simp [hm3]
        rw [← mul_assoc (C ((2 * (m : ℚ) + 3)⁻¹)), hmul]
    _ = C (2 * (m : ℚ) + 1) +
        C ((2 * (m : ℚ) + 3)⁻¹) * (-C (1 / 4 : ℚ) * X ^ 2 * Bhalf (m + 2)) *
          (Bhalf (m + 1))⁻¹ := by rw [hrec]
    _ = C (2 * (m : ℚ) + 1) -
        C (1 / 4 : ℚ) * X ^ 2 *
          (C ((2 * ((m + 1 : ℕ) : ℚ) + 1)⁻¹) * Bhalf (m + 1 + 1) * (Bhalf (m + 1))⁻¹) := by
        rw [hm3']; ring
    _ = C (2 * (m : ℚ) + 1) - C (1 / 4 : ℚ) * X ^ 2 * (Rhalf (m + 1))⁻¹ := by
        rw [← Rhalf_inv (m + 1)]

lemma secTan_eq_Rhalf_zero :
    sinSeries * cosSeries⁻¹ + cosSeries⁻¹ =
      1 + X * (Rhalf 0 - C (1 / 2 : ℚ) * X)⁻¹ := by
  have hB1 : constantCoeff (Bhalf 1) ≠ 0 := by rw [constantCoeff_Bhalf]; norm_num
  have hcm : constantCoeff (cHalf - sHalf) ≠ 0 := by
    simp [constantCoeff_cHalf, constantCoeff_sHalf]
  have hden : Rhalf 0 - C (1 / 2 : ℚ) * X = (cHalf - sHalf) * (Bhalf 1)⁻¹ := by
    unfold Rhalf cHalf sHalf
    have h1 : (2 * ((0 : ℕ) : ℚ) + 1) = 1 := by norm_num
    rw [h1, map_one, one_mul]
    calc
      Bhalf 0 * (Bhalf 1)⁻¹ - C (1 / 2 : ℚ) * X
        = Bhalf 0 * (Bhalf 1)⁻¹ - C (1 / 2 : ℚ) * X * (Bhalf 1 * (Bhalf 1)⁻¹) := by
            rw [PowerSeries.mul_inv_cancel _ hB1, mul_one]
      _ = (Bhalf 0 - C (1 / 2 : ℚ) * X * Bhalf 1) * (Bhalf 1)⁻¹ := by ring
  have hden_ne : constantCoeff (Rhalf 0 - C (1 / 2 : ℚ) * X) ≠ 0 := by
    rw [hden, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_Bhalf]
    simp [constantCoeff_cHalf, constantCoeff_sHalf]
  have hinv : (Rhalf 0 - C (1 / 2 : ℚ) * X)⁻¹ = Bhalf 1 * (cHalf - sHalf)⁻¹ := by
    apply inv_eq_of_mul_eq_one hden_ne
    rw [hden]
    calc
      (cHalf - sHalf) * (Bhalf 1)⁻¹ * (Bhalf 1 * (cHalf - sHalf)⁻¹)
        = ((cHalf - sHalf) * (cHalf - sHalf)⁻¹) * ((Bhalf 1)⁻¹ * Bhalf 1) := by ring
      _ = 1 := by
          rw [PowerSeries.mul_inv_cancel _ hcm, PowerSeries.inv_mul_cancel _ hB1, mul_one]
  rw [secTan_eq_half, hinv]
  have h2s : X * Bhalf 1 = 2 * sHalf := by
    unfold sHalf
    have h2 : (2 : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
      have hc2 : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm
      rw [hc2, ← map_mul]; norm_num
    calc
      X * Bhalf 1 = ((2 : PowerSeries ℚ) * C (1 / 2 : ℚ)) * (X * Bhalf 1) := by rw [h2, one_mul]
      _ = 2 * (C (1 / 2 : ℚ) * X * Bhalf 1) := by ring
  calc
    (cHalf + sHalf) * (cHalf - sHalf)⁻¹
      = ((cHalf - sHalf) + 2 * sHalf) * (cHalf - sHalf)⁻¹ := by ring
    _ = (cHalf - sHalf) * (cHalf - sHalf)⁻¹ + (2 * sHalf) * (cHalf - sHalf)⁻¹ := by ring
    _ = 1 + X * (Bhalf 1 * (cHalf - sHalf)⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ hcm, ← h2s]; ring

/-! Expansion 6 -/

noncomputable def u6 (k : ℕ) : PowerSeries ℚ := C (2 : ℚ) * Rhalf k

lemma constantCoeff_u6 (k : ℕ) : constantCoeff (u6 k) = 4 * (k : ℚ) + 2 := by
  simp only [u6, map_mul, PowerSeries.constantCoeff_C, constantCoeff_Rhalf]
  ring

lemma constantCoeff_u6_ne_zero (k : ℕ) : constantCoeff (u6 k) ≠ 0 := by
  rw [constantCoeff_u6]
  positivity

lemma coeff_one_u6 (k : ℕ) : coeff 1 (u6 k) = 0 := by
  rw [u6, PowerSeries.coeff_C_mul, coeff_one_Rhalf, mul_zero]

lemma u6_inv (k : ℕ) : (u6 k)⁻¹ = C (1 / 2 : ℚ) * (Rhalf k)⁻¹ := by
  apply inv_eq_of_mul_eq_one (constantCoeff_u6_ne_zero k)
  unfold u6
  calc
    C (2 : ℚ) * Rhalf k * (C (1 / 2 : ℚ) * (Rhalf k)⁻¹)
      = (C (2 : ℚ) * C (1 / 2 : ℚ)) * (Rhalf k * (Rhalf k)⁻¹) := by ring
    _ = 1 := by
        rw [← map_mul]; norm_num
        exact PowerSeries.mul_inv_cancel _ (constantCoeff_Rhalf_ne_zero k)

lemma u6_rec (k : ℕ) :
    u6 k = C (4 * (k : ℚ) + 2) - X ^ 2 * (u6 (k + 1))⁻¹ := by
  rw [u6, Rhalf_rec k, u6_inv (k + 1)]
  have hc1 : C (2 : ℚ) * C (2 * (k : ℚ) + 1) = C (4 * (k : ℚ) + 2) := by
    rw [← map_mul]; congr 1; ring
  have hc2 : C (2 : ℚ) * C (1 / 4 : ℚ) = C (1 / 2 : ℚ) := by
    rw [← map_mul]; norm_num
  calc
    C (2 : ℚ) * (C (2 * (k : ℚ) + 1) - C (1 / 4 : ℚ) * X ^ 2 * (Rhalf (k + 1))⁻¹)
      = C (2 : ℚ) * C (2 * (k : ℚ) + 1) -
          (C (2 : ℚ) * C (1 / 4 : ℚ)) * X ^ 2 * (Rhalf (k + 1))⁻¹ := by ring
    _ = C (4 * (k : ℚ) + 2) - X ^ 2 * (C (1 / 2 : ℚ) * (Rhalf (k + 1))⁻¹) := by
        rw [hc1, hc2]; ring

lemma u6_outer :
    sinSeries * cosSeries⁻¹ + cosSeries⁻¹ =
      1 + C (2 : ℚ) * X * (u6 0 - X)⁻¹ := by
  have h1 : u6 0 - X = C (2 : ℚ) * (Rhalf 0 - C (1 / 2 : ℚ) * X) := by
    unfold u6
    have hc : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
    calc
      C (2 : ℚ) * Rhalf 0 - X = C (2 : ℚ) * Rhalf 0 - (C (2 : ℚ) * C (1 / 2 : ℚ)) * X := by
          rw [hc, one_mul]
      _ = C (2 : ℚ) * (Rhalf 0 - C (1 / 2 : ℚ) * X) := by ring
  have hd1 : constantCoeff (u6 0 - X) ≠ 0 := by simp [constantCoeff_u6]
  have hd2 : constantCoeff (Rhalf 0 - C (1 / 2 : ℚ) * X) ≠ 0 := by simp [constantCoeff_Rhalf]
  have hinv : (u6 0 - X)⁻¹ = C (1 / 2 : ℚ) * (Rhalf 0 - C (1 / 2 : ℚ) * X)⁻¹ := by
    apply inv_eq_of_mul_eq_one hd1
    rw [h1]
    calc
      C (2 : ℚ) * (Rhalf 0 - C (1 / 2 : ℚ) * X) *
          (C (1 / 2 : ℚ) * (Rhalf 0 - C (1 / 2 : ℚ) * X)⁻¹)
        = (C (2 : ℚ) * C (1 / 2 : ℚ)) *
            ((Rhalf 0 - C (1 / 2 : ℚ) * X) * (Rhalf 0 - C (1 / 2 : ℚ) * X)⁻¹) := by ring
      _ = 1 := by
          rw [← map_mul]; norm_num
          exact PowerSeries.mul_inv_cancel _ hd2
  rw [secTan_eq_Rhalf_zero, hinv]
  have hc : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
  calc
    1 + X * (Rhalf 0 - C (1 / 2 : ℚ) * X)⁻¹
      = 1 + (C (2 : ℚ) * C (1 / 2 : ℚ)) * X * (Rhalf 0 - C (1 / 2 : ℚ) * X)⁻¹ := by
          rw [hc, one_mul]
    _ = 1 + C (2 : ℚ) * X * (C (1 / 2 : ℚ) * (Rhalf 0 - C (1 / 2 : ℚ) * X)⁻¹) := by ring

lemma constantCoeff_U6trunc (n k : ℕ) : constantCoeff (U6trunc n k) = 4 * (k : ℚ) + 2 := by
  cases n with
  | zero => simp [U6trunc]
  | succ n => simp [U6trunc, constantCoeff_X_sq]

lemma U6trunc_eqMod (n : ℕ) : ∀ k : ℕ, EqMod (2 * n + 2) (U6trunc n k) (u6 k) := by
  induction n with
  | zero =>
    intro k
    refine eqMod_two_of_coeff ?_ ?_
    · rw [constantCoeff_U6trunc, constantCoeff_u6]
    · rw [U6trunc, coeff_one_u6, PowerSeries.coeff_C]; simp
  | succ n ih =>
    intro k
    have hstep := ih (k + 1)
    have hUne : constantCoeff (U6trunc n (k + 1)) ≠ 0 := by
      rw [constantCoeff_U6trunc]; positivity
    have hinv := eqMod_inv hUne (constantCoeff_u6_ne_zero (k + 1)) hstep
    have htot := eqMod_sub (eqMod_refl (2 * n + 4) (C (4 * (k : ℚ) + 2))) (eqMod_X_sq_mul hinv)
    rw [← u6_rec k] at htot
    simpa [U6trunc, Nat.mul_add] using htot

lemma expansion6 :
    ∀ m n : ℕ, m ≤ 2 * n + 2 →
      coeff m (sinSeries * cosSeries⁻¹ + cosSeries⁻¹) =
        coeff m (1 + C (2 : ℚ) * X * (U6trunc n 0 - X)⁻¹) := by
  intro m n hm
  have h1 := eqMod_sub (U6trunc_eqMod n 0) (eqMod_refl (2 * n + 2) X)
  have hd1 : constantCoeff (U6trunc n 0 - X) ≠ 0 := by simp [constantCoeff_U6trunc]
  have hd2 : constantCoeff (u6 0 - X) ≠ 0 := by simp [constantCoeff_u6]
  have h2 := eqMod_X_mul (eqMod_inv hd1 hd2 h1)
  have h3 : EqMod (2 * n + 3)
      (C (2 : ℚ) * X * (U6trunc n 0 - X)⁻¹) (C (2 : ℚ) * X * (u6 0 - X)⁻¹) := by
    have e1 : C (2 : ℚ) * X * (U6trunc n 0 - X)⁻¹ = C (2 : ℚ) * (X * (U6trunc n 0 - X)⁻¹) := by ring
    have e2 : C (2 : ℚ) * X * (u6 0 - X)⁻¹ = C (2 : ℚ) * (X * (u6 0 - X)⁻¹) := by ring
    rw [e1, e2]
    exact eqMod_mul (eqMod_refl _ _) h2
  have htot := eqMod_add (eqMod_refl (2 * n + 3) 1) h3
  rw [← u6_outer] at htot
  exact (htot m (by omega)).symm

/-! Expansion 1 -/

noncomputable def u1 (k : ℕ) : PowerSeries ℚ := Rhalf (2 * k) - C (1 / 2 : ℚ) * X

lemma constantCoeff_u1 (k : ℕ) : constantCoeff (u1 k) = 4 * (k : ℚ) + 1 := by
  simp only [u1, map_sub, map_mul, constantCoeff_Rhalf, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, mul_zero, sub_zero]
  push_cast
  ring

lemma constantCoeff_u1_ne_zero (k : ℕ) : constantCoeff (u1 k) ≠ 0 := by
  rw [constantCoeff_u1]
  positivity

lemma frac_two_add {W : PowerSeries ℚ}
    (hW : constantCoeff W ≠ 0) (hWp : constantCoeff (W + C (1 / 2 : ℚ) * X) ≠ 0) :
    X * (2 + X * W⁻¹)⁻¹ =
      C (1 / 2 : ℚ) * X - C (1 / 4 : ℚ) * X ^ 2 * (W + C (1 / 2 : ℚ) * X)⁻¹ := by
  have hden : constantCoeff (2 + X * W⁻¹) ≠ 0 := by
    simp [map_ofNat]
  apply mul_inv_eq_of_eq_mul hden
  have h2eq : (2 : PowerSeries ℚ) + X * W⁻¹ =
      C (2 : ℚ) * (W + C (1 / 2 : ℚ) * X) * W⁻¹ := by
    have hc2 : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm
    have h21 : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
    calc
      2 + X * W⁻¹ = C (2 : ℚ) * (W * W⁻¹) + (C (2 : ℚ) * C (1 / 2 : ℚ)) * X * W⁻¹ := by
          rw [PowerSeries.mul_inv_cancel W hW, mul_one, h21, one_mul, hc2]
      _ = C (2 : ℚ) * (W + C (1 / 2 : ℚ) * X) * W⁻¹ := by ring
  have hleft :
      C (1 / 2 : ℚ) * X - C (1 / 4 : ℚ) * X ^ 2 * (W + C (1 / 2 : ℚ) * X)⁻¹ =
        C (1 / 2 : ℚ) * X * W * (W + C (1 / 2 : ℚ) * X)⁻¹ := by
    have h4 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← map_mul]; norm_num
    calc
      C (1 / 2 : ℚ) * X - C (1 / 4 : ℚ) * X ^ 2 * (W + C (1 / 2 : ℚ) * X)⁻¹
        = (C (1 / 2 : ℚ) * X * (W + C (1 / 2 : ℚ) * X) - C (1 / 4 : ℚ) * X ^ 2) *
            (W + C (1 / 2 : ℚ) * X)⁻¹ := by
            rw [sub_mul, mul_assoc (C (1 / 2 : ℚ) * X), PowerSeries.mul_inv_cancel _ hWp, mul_one]
      _ = (C (1 / 2 : ℚ) * X * W + (C (1 / 2 : ℚ) * C (1 / 2 : ℚ) - C (1 / 4 : ℚ)) * X ^ 2) *
            (W + C (1 / 2 : ℚ) * X)⁻¹ := by ring
      _ = C (1 / 2 : ℚ) * X * W * (W + C (1 / 2 : ℚ) * X)⁻¹ := by rw [h4]; ring
  rw [hleft, h2eq]
  have h21 : C (1 / 2 : ℚ) * C (2 : ℚ) = 1 := by rw [← map_mul]; norm_num
  calc
    X = (C (1 / 2 : ℚ) * C (2 : ℚ)) * X * (W * W⁻¹) *
          ((W + C (1 / 2 : ℚ) * X)⁻¹ * (W + C (1 / 2 : ℚ) * X)) := by
        rw [h21, one_mul, PowerSeries.mul_inv_cancel W hW, mul_one,
          PowerSeries.inv_mul_cancel _ hWp, mul_one]
    _ = C (1 / 2 : ℚ) * X * W * (W + C (1 / 2 : ℚ) * X)⁻¹ *
          (C (2 : ℚ) * (W + C (1 / 2 : ℚ) * X) * W⁻¹) := by ring

lemma frac_two_sub {Z : PowerSeries ℚ}
    (hZ : constantCoeff Z ≠ 0) (hZm : constantCoeff (Z - C (1 / 2 : ℚ) * X) ≠ 0) :
    X * (2 - X * Z⁻¹)⁻¹ =
      C (1 / 2 : ℚ) * X + C (1 / 4 : ℚ) * X ^ 2 * (Z - C (1 / 2 : ℚ) * X)⁻¹ := by
  have hden : constantCoeff (2 - X * Z⁻¹) ≠ 0 := by
    simp [map_ofNat]
  apply mul_inv_eq_of_eq_mul hden
  have h2eq : (2 : PowerSeries ℚ) - X * Z⁻¹ =
      C (2 : ℚ) * (Z - C (1 / 2 : ℚ) * X) * Z⁻¹ := by
    have hc2 : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm
    have h21 : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
    calc
      2 - X * Z⁻¹ = C (2 : ℚ) * (Z * Z⁻¹) - (C (2 : ℚ) * C (1 / 2 : ℚ)) * X * Z⁻¹ := by
          rw [PowerSeries.mul_inv_cancel Z hZ, mul_one, h21, one_mul, hc2]
      _ = C (2 : ℚ) * (Z - C (1 / 2 : ℚ) * X) * Z⁻¹ := by ring
  have hleft :
      C (1 / 2 : ℚ) * X + C (1 / 4 : ℚ) * X ^ 2 * (Z - C (1 / 2 : ℚ) * X)⁻¹ =
        C (1 / 2 : ℚ) * X * Z * (Z - C (1 / 2 : ℚ) * X)⁻¹ := by
    have h4 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← map_mul]; norm_num
    calc
      C (1 / 2 : ℚ) * X + C (1 / 4 : ℚ) * X ^ 2 * (Z - C (1 / 2 : ℚ) * X)⁻¹
        = (C (1 / 2 : ℚ) * X * (Z - C (1 / 2 : ℚ) * X) + C (1 / 4 : ℚ) * X ^ 2) *
            (Z - C (1 / 2 : ℚ) * X)⁻¹ := by
            rw [add_mul, mul_assoc (C (1 / 2 : ℚ) * X), PowerSeries.mul_inv_cancel _ hZm, mul_one]
      _ = (C (1 / 2 : ℚ) * X * Z + (C (1 / 4 : ℚ) - C (1 / 2 : ℚ) * C (1 / 2 : ℚ)) * X ^ 2) *
            (Z - C (1 / 2 : ℚ) * X)⁻¹ := by ring
      _ = C (1 / 2 : ℚ) * X * Z * (Z - C (1 / 2 : ℚ) * X)⁻¹ := by rw [h4]; ring
  rw [hleft, h2eq]
  have h21 : C (1 / 2 : ℚ) * C (2 : ℚ) = 1 := by rw [← map_mul]; norm_num
  calc
    X = (C (1 / 2 : ℚ) * C (2 : ℚ)) * X * (Z * Z⁻¹) *
          ((Z - C (1 / 2 : ℚ) * X)⁻¹ * (Z - C (1 / 2 : ℚ) * X)) := by
        rw [h21, one_mul, PowerSeries.mul_inv_cancel Z hZ, mul_one,
          PowerSeries.inv_mul_cancel _ hZm, mul_one]
    _ = C (1 / 2 : ℚ) * X * Z * (Z - C (1 / 2 : ℚ) * X)⁻¹ *
          (C (2 : ℚ) * (Z - C (1 / 2 : ℚ) * X) * Z⁻¹) := by ring

lemma u1_rec (k : ℕ) :
    u1 k = C (4 * (k : ℚ) + 1) - X * (2 - X * (C (4 * (k : ℚ) + 3) +
      X * (2 + X * (u1 (k + 1))⁻¹)⁻¹)⁻¹)⁻¹ := by
  have hW : u1 (k + 1) + C (1 / 2 : ℚ) * X = Rhalf (2 * (k + 1)) := by
    unfold u1; ring
  have hWp : constantCoeff (u1 (k + 1) + C (1 / 2 : ℚ) * X) ≠ 0 := by
    rw [hW]; exact constantCoeff_Rhalf_ne_zero _
  rw [frac_two_add (constantCoeff_u1_ne_zero (k + 1)) hWp, hW]
  have hmid : C (4 * (k : ℚ) + 3) +
      (C (1 / 2 : ℚ) * X - C (1 / 4 : ℚ) * X ^ 2 * (Rhalf (2 * (k + 1)))⁻¹) =
      Rhalf (2 * k + 1) + C (1 / 2 : ℚ) * X := by
    have hrec := Rhalf_rec (2 * k + 1)
    have hidx : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have hcoef : 2 * ((2 * k + 1 : ℕ) : ℚ) + 1 = 4 * (k : ℚ) + 3 := by push_cast; ring
    rw [hidx, hcoef] at hrec
    rw [hrec]
    ring
  rw [hmid]
  have hZ : constantCoeff (Rhalf (2 * k + 1) + C (1 / 2 : ℚ) * X) ≠ 0 := by
    rw [map_add, map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero]
    exact constantCoeff_Rhalf_ne_zero _
  have hZm_eq : Rhalf (2 * k + 1) + C (1 / 2 : ℚ) * X - C (1 / 2 : ℚ) * X =
      Rhalf (2 * k + 1) := by ring
  have hZm : constantCoeff (Rhalf (2 * k + 1) + C (1 / 2 : ℚ) * X - C (1 / 2 : ℚ) * X) ≠ 0 := by
    rw [hZm_eq]; exact constantCoeff_Rhalf_ne_zero _
  rw [frac_two_sub hZ hZm, hZm_eq]
  have hrec0 := Rhalf_rec (2 * k)
  have hcoef0 : 2 * ((2 * k : ℕ) : ℚ) + 1 = 4 * (k : ℚ) + 1 := by push_cast; ring
  rw [hcoef0] at hrec0
  unfold u1
  rw [hrec0]
  ring

lemma constantCoeff_U1trunc (n k : ℕ) : constantCoeff (U1trunc n k) = 4 * (k : ℚ) + 1 := by
  cases n with
  | zero => simp [U1trunc]
  | succ n => simp [U1trunc]

lemma U1trunc_eqMod (n : ℕ) : ∀ k : ℕ, EqMod (4 * n + 1) (U1trunc n k) (u1 k) := by
  induction n with
  | zero =>
    intro k
    refine eqMod_one_of_const ?_
    rw [constantCoeff_U1trunc, constantCoeff_u1]
  | succ n ih =>
    intro k
    have hstep := ih (k + 1)
    have hUne : constantCoeff (U1trunc n (k + 1)) ≠ 0 := by
      rw [constantCoeff_U1trunc]; positivity
    have h1 := eqMod_add (eqMod_refl (4 * n + 2) 2)
      (eqMod_X_mul (eqMod_inv hUne (constantCoeff_u1_ne_zero (k + 1)) hstep))
    have hd1a : constantCoeff (2 + X * (U1trunc n (k + 1))⁻¹) ≠ 0 := by simp [map_ofNat]
    have hd1b : constantCoeff (2 + X * (u1 (k + 1))⁻¹) ≠ 0 := by simp [map_ofNat]
    have h2 := eqMod_add (eqMod_refl (4 * n + 3) (C (4 * (k : ℚ) + 3)))
      (eqMod_X_mul (eqMod_inv hd1a hd1b h1))
    have hd2a : constantCoeff (C (4 * (k : ℚ) + 3) + X * (2 + X * (U1trunc n (k + 1))⁻¹)⁻¹) ≠ 0 := by
      simp; positivity
    have hd2b : constantCoeff (C (4 * (k : ℚ) + 3) + X * (2 + X * (u1 (k + 1))⁻¹)⁻¹) ≠ 0 := by
      simp; positivity
    have h3 := eqMod_sub (eqMod_refl (4 * n + 4) 2)
      (eqMod_X_mul (eqMod_inv hd2a hd2b h2))
    have hd3a : constantCoeff (2 - X * (C (4 * (k : ℚ) + 3) +
        X * (2 + X * (U1trunc n (k + 1))⁻¹)⁻¹)⁻¹) ≠ 0 := by simp [map_ofNat]
    have hd3b : constantCoeff (2 - X * (C (4 * (k : ℚ) + 3) +
        X * (2 + X * (u1 (k + 1))⁻¹)⁻¹)⁻¹) ≠ 0 := by simp [map_ofNat]
    have h4 := eqMod_sub (eqMod_refl (4 * n + 5) (C (4 * (k : ℚ) + 1)))
      (eqMod_X_mul (eqMod_inv hd3a hd3b h3))
    rw [← u1_rec k] at h4
    simpa [U1trunc, Nat.mul_add] using h4

lemma expansion1 :
    ∀ m n : ℕ, m ≤ 4 * n + 1 →
      coeff m (sinSeries * cosSeries⁻¹ + cosSeries⁻¹) =
        coeff m (1 + X * (U1trunc n 0)⁻¹) := by
  intro m n hm
  have hUne : constantCoeff (U1trunc n 0) ≠ 0 := by rw [constantCoeff_U1trunc]; positivity
  have htot := eqMod_add (eqMod_refl (4 * n + 2) 1)
    (eqMod_X_mul (eqMod_inv hUne (constantCoeff_u1_ne_zero 0) (U1trunc_eqMod n 0)))
  have houter : sinSeries * cosSeries⁻¹ + cosSeries⁻¹ = 1 + X * (u1 0)⁻¹ := by
    simpa [u1] using secTan_eq_Rhalf_zero
  rw [← houter] at htot
  exact (htot m (by omega)).symm

end OMA.P_oeis_a000111_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a000111_c3.main :=
  ⟨OMA.P_oeis_a000111_c3.expansion1,
   OMA.P_oeis_a000111_c3.expansion2,
   OMA.P_oeis_a000111_c3.expansion3,
   OMA.P_oeis_a000111_c3.expansion4,
   OMA.P_oeis_a000111_c3.expansion5,
   OMA.P_oeis_a000111_c3.expansion6⟩
