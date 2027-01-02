import OMAStatements.S_mo_14898_c3

/-!
Proof of `OMA.S_mo_14898_c3.main`.

The polynomial coefficient identities (`coeff0` through `coeff8`, `combine`)
and the logarithmic-derivative machinery (`rad`, `dy`, `dw`, `logstep`,
`fractions`, `step`, `bounds`, `intF`) are adapted from `mo-14898-c2`, relaxing
the positivity hypotheses `0 < 1 - a`, `0 < 1 - b` to `a ≠ 1`, `b ≠ 1` so that
they apply across all sign chambers.

We extend `mo-14898-c2` in three steps:
1. We establish the reciprocal-characteristic Cauchy principal value identity
   `PV n m = P 0 m - P (m / n) m` for `m < 1 < n` via its elementary
   logarithmic primitive `G`.
2. We derive the reciprocal-modulus chamber `(-, -, -)` (`1 < M`) directly from
   `combine` by rescaling `y ↦ y / M`.
3. We reduce the remaining six sign chambers to `(+, +, +)` and `(-, -, -)` via
   the Klein four-group symmetries `(1/a, c/a, b/a)`, `(c/b, 1/b, a/b)`, and
   `(b/c, a/c, 1/c)`.
-/

namespace OMA.P_mo_14898_c3
open Real OMA.S_mo_14898_c3
noncomputable section

private def D (a b c : ℝ) := q a b c ^ 2 * (1 - a - b + c) ^ 2 / (16 * a * b * c)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff0 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (j : a ≠ c) (k : b ≠ c) :
    2 * (L a b c) - (D a b c) = -((N a b c) + (R a b c) + (N b a c) + (R b a c)) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2 : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [L, E, p, D, q, R, N]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff1 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (j : a ≠ c) (k : b ≠ c) :
    L a b c ^ 2 + 2 * p a b c + D a b c * (1 + M a b c) =
      (N a b c * R a b c + N a b c * N b a c + N a b c * R b a c +
        R a b c * N b a c + R a b c * R b a c + N b a c * R b a c) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2 : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [L, E, p, D, q, M, R, N]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff2 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (j : a ≠ c) (k : b ≠ c) :
    2 * L a b c * p a b c - D a b c * M a b c =
      -(N a b c * R a b c * N b a c + N a b c * R a b c * R b a c +
        N a b c * N b a c * R b a c + R a b c * N b a c * R b a c) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2 : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [L, E, p, D, q, M, R, N]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff3 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (j : a ≠ c) (k : b ≠ c) :
    (p a b c) ^ 2 = ((N a b c) * (R a b c) * (N b a c) * (R b a c)) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2 : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [p, R, N]
  field_simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff4 (a b c : ℝ) (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (j : a ≠ c) (k : b ≠ c) :
    (q a b c) = ((C a b c) * 1 + (A a b c) * 1 + (B a b c) * 1 +
      (-(A b a c)) * 1 + (-(B b a c)) * 1) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2 : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [q, C, A, B]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff5 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (j : a ≠ c) (k : b ≠ c) :
    q a b c * (-L a b c - 2 * (1 + M a b c)) =
      -(C a b c * (N a b c + R a b c + N b a c + R b a c) +
        A a b c * (R a b c + N b a c + R b a c) +
        B a b c * (N a b c + N b a c + R b a c) +
        (-A b a c) * (N a b c + R a b c + R b a c) +
        (-B b a c) * (N a b c + R a b c + N b a c)) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2 : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [L, E, p, q, M, R, N, C, A, B]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff6 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (j : a ≠ c) (k : b ≠ c) :
    q a b c * (3 * M a b c - 3 * p a b c) =
      (C a b c * (N a b c * R a b c + N a b c * N b a c + N a b c * R b a c +
        R a b c * N b a c + R a b c * R b a c + N b a c * R b a c) +
        A a b c * (R a b c * N b a c + R a b c * R b a c + N b a c * R b a c) +
        B a b c * (N a b c * N b a c + N a b c * R b a c + N b a c * R b a c) +
        (-A b a c) * (N a b c * R a b c + N a b c * R b a c + R a b c * R b a c) +
        (-B b a c) * (N a b c * R a b c + N a b c * N b a c + R a b c * N b a c)) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2 : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [p, q, M, R, N, C, A, B]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff7 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (j : a ≠ c) (k : b ≠ c) :
    q a b c * (M a b c * L a b c + 2 * (1 + M a b c) * p a b c) =
      -(C a b c * (N a b c * R a b c * N b a c + N a b c * R a b c * R b a c +
        N a b c * N b a c * R b a c + R a b c * N b a c * R b a c) +
        A a b c * (R a b c * N b a c * R b a c) +
        B a b c * (N a b c * N b a c * R b a c) +
        (-A b a c) * (N a b c * R a b c * R b a c) +
        (-B b a c) * (N a b c * R a b c * N b a c)) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2 : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [L, E, p, q, M, R, N, C, A, B]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff8 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (j : a ≠ c) (k : b ≠ c) :
    -q a b c * M a b c * p a b c =
      (C a b c * (N a b c * R a b c * N b a c * R b a c) + A a b c * 0 + B a b c * 0 +
        (-A b a c) * 0 + (-B b a c) * 0) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2 : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [p, q, M, R, N, C, A, B]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem combine (x n r l s u v w z m f g d t o : ℝ)
    (h0 : 2 * f - d = -(n + r + l + s))
    (h1 : f ^ 2 + 2 * g + d * (1 + m) = (n * r + n * l + n * s + r * l + r * s + l * s))
    (h2 : 2 * f * g - d * m = -(n * r * l + n * r * s + n * l * s + r * l * s))
    (h3 : g ^ 2 = (n * r * l * s))
    (h4 : t = (o * 1 + u * 1 + v * 1 + (-w) * 1 + (-z) * 1))
    (h5 : t * (-f - 2 * (1 + m)) = -(o * (n + r + l + s) + u * (r + l + s) +
      v * (n + l + s) + (-w) * (n + r + s) + (-z) * (n + r + l)))
    (h6 : t * (3 * m - 3 * g) = (o * (n * r + n * l + n * s + r * l + r * s + l * s) +
      u * (r * l + r * s + l * s) + v * (n * l + n * s + l * s) +
      (-w) * (n * r + n * s + r * s) + (-z) * (n * r + n * l + r * l)))
    (h7 : t * (m * f + 2 * (1 + m) * g) = -(o * (n * r * l + n * r * s + n * l * s + r * l * s) +
      u * (r * l * s) + v * (n * l * s) + (-w) * (n * r * s) + (-z) * (n * r * l)))
    (h8 : -t * m * g = (o * (n * r * l * s) + u * 0 + v * 0 + (-w) * 0 + (-z) * 0)) :
    (1 + f * x + g * x ^ 2) ^ 2 - d * (x * (1 - x) * (1 - m * x)) =
      (1 - n * x) * (1 - r * x) * (1 - l * x) * (1 - s * x) ∧
    t * ((1 + f * x + g * x ^ 2) * (1 - 2 * (1 + m) * x + 3 * m * x ^ 2) -
      2 * (x * (1 - x) * (1 - m * x)) * (f + 2 * g * x)) =
      o * ((1 - n * x) * (1 - r * x) * (1 - l * x) * (1 - s * x)) +
      u * ((1 - r * x) * (1 - l * x) * (1 - s * x)) +
      v * ((1 - n * x) * (1 - l * x) * (1 - s * x)) +
      (-w) * ((1 - n * x) * (1 - r * x) * (1 - s * x)) +
      (-z) * ((1 - n * x) * (1 - r * x) * (1 - l * x)) := by
  constructor
  · linear_combination x * h0 + x ^ 2 * h1 + x ^ 3 * h2 + x ^ 4 * h3
  · linear_combination h4 + x * h5 + x ^ 2 * h6 + x ^ 3 * h7 + x ^ 4 * h8

private theorem rad (n x : ℝ) (hn : n < 1) : 0 < 1 - n * sin x ^ 2 := by
  have := sin_sq_add_cos_sq x
  nlinarith [sq_nonneg (cos x), mul_nonneg (sub_nonneg.mpr hn.le) (sq_nonneg (sin x)),
    mul_nonneg (sub_nonneg.mpr hn.le) (sq_nonneg (cos x))]

private theorem dy (m x : ℝ) (hm : m < 1) :
    HasDerivAt (Y m) ((1 - 2 * (1 + m) * sin x ^ 2 + 3 * m * (sin x ^ 2) ^ 2) /
      √(1 - m * sin x ^ 2)) x := by
  have h := rad m x hm
  have hs := Real.sqrt_pos.mpr h
  have hd := ((hasDerivAt_sin x).mul (hasDerivAt_cos x)).mul
    ((((hasDerivAt_sin x).pow 2).const_mul m).const_sub 1 |>.sqrt h.ne')
  convert hd using 1 <;> try rfl
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by decide, pow_one]
  field_simp
  linear_combination -(cos x ^ 2 - sin x ^ 2) * Real.sq_sqrt h.le -
    (1 - 2 * m * sin x ^ 2) * sin_sq_add_cos_sq x

private theorem dw (f g x : ℝ) :
    HasDerivAt (W f g) (2 * sin x * cos x * (f + 2 * g * sin x ^ 2)) x := by
  have hd := (hasDerivAt_sin x).pow 2
  convert ((hd.const_mul f).const_add 1).add ((hd.pow 2).const_mul g) using 1 <;> try rfl
  simp only [Pi.pow_apply]
  ring

private theorem logstep (X Z X' Z' h t : ℝ) (hh : 0 < h)
    (hp : (X + h * t * Z) * (X - h * t * Z) ≠ 0) :
    ((X' + h * t * Z') / (X + h * t * Z) - (X' - h * t * Z') / (X - h * t * Z)) / (2 * h) =
    t * (X * Z' - Z * X') / ((X + h * t * Z) * (X - h * t * Z)) := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hp
  field_simp
  ring

private theorem fractions (a b c d e o u v w z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    o * (1 / e) + u * (1 / (a * e)) - w * (1 / (c * e)) + v * (1 / (b * e)) - z * (1 / (d * e)) =
    ((o * (a * b * c * d) + u * (b * c * d) + v * (a * c * d) +
      (-w) * (a * b * d) + (-z) * (a * b * c)) / e) / (a * b * c * d) := by
  field_simp
  ring

private theorem step (x n r l s u v w z m f g t o h : ℝ)
    (hm : m < 1) (hn : n < 1) (hr : r < 1) (hl : l < 1) (hs : s < 1) (hh : 0 < h)
    (hd : ∀ y : ℝ, (1 + f * y + g * y ^ 2) ^ 2 - (h * t) ^ 2 * (y * (1 - y) * (1 - m * y)) =
      (1 - n * y) * (1 - r * y) * (1 - l * y) * (1 - s * y) ∧
      t * ((1 + f * y + g * y ^ 2) * (1 - 2 * (1 + m) * y + 3 * m * y ^ 2) -
        2 * (y * (1 - y) * (1 - m * y)) * (f + 2 * g * y)) =
      o * ((1 - n * y) * (1 - r * y) * (1 - l * y) * (1 - s * y)) +
      u * ((1 - r * y) * (1 - l * y) * (1 - s * y)) +
      v * ((1 - n * y) * (1 - l * y) * (1 - s * y)) +
      (-w) * ((1 - n * y) * (1 - r * y) * (1 - s * y)) +
      (-z) * ((1 - n * y) * (1 - r * y) * (1 - l * y))) :
    HasDerivAt (primitive m f g t h)
      (o * F 0 m x + u * F n m x - w * F l m x + v * F r m x - z * F s m x) x := by
  obtain ⟨hD, hN⟩ := hd (sin x ^ 2)
  have hx := rad m x hm
  have hroot := Real.sqrt_pos.mpr hx
  have h₁ := rad n x hn
  have h₂ := rad r x hr
  have h₃ := rad l x hl
  have h₄ := rad s x hs
  have he : (W f g x + h * t * Y m x) * (W f g x - h * t * Y m x) =
      (1 - n * sin x ^ 2) * (1 - r * sin x ^ 2) * (1 - l * sin x ^ 2) * (1 - s * sin x ^ 2) := by
    rw [← hD, ← sq_sub_sq, mul_pow]
    unfold W Y
    simp only [mul_pow, Real.sq_sqrt hx.le,
      show cos x ^ 2 = 1 - sin x ^ 2 by linarith [sin_sq_add_cos_sq x]]
  have hp := he.symm ▸ mul_pos (mul_pos (mul_pos h₁ h₂) h₃) h₄
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp (ne_of_gt hp)
  have dW := dw f g x
  have dY := (dy m x hm).const_mul (h * t)
  convert ((((dW.add dY).log ha).sub ((dW.sub dY).log hb)).div_const (2 * h)) using 1 <;> try rfl
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [logstep _ _ _ _ _ _ hh hp.ne', he]
  have num : t * (W f g x * ((1 - 2 * (1 + m) * sin x ^ 2 + 3 * m * (sin x ^ 2) ^ 2) /
      √(1 - m * sin x ^ 2)) - Y m x * (2 * sin x * cos x * (f + 2 * g * sin x ^ 2))) =
      (o * ((1 - n * sin x ^ 2) * (1 - r * sin x ^ 2) * (1 - l * sin x ^ 2) * (1 - s * sin x ^ 2)) +
      u * ((1 - r * sin x ^ 2) * (1 - l * sin x ^ 2) * (1 - s * sin x ^ 2)) +
      v * ((1 - n * sin x ^ 2) * (1 - l * sin x ^ 2) * (1 - s * sin x ^ 2)) +
      (-w) * ((1 - n * sin x ^ 2) * (1 - r * sin x ^ 2) * (1 - s * sin x ^ 2)) +
      (-z) * ((1 - n * sin x ^ 2) * (1 - r * sin x ^ 2) * (1 - l * sin x ^ 2))) /
      √(1 - m * sin x ^ 2) := by
    rw [← hN]
    unfold W Y
    rw [eq_div_iff hroot.ne', mul_assoc t, sub_mul, mul_assoc (1 + f * sin x ^ 2 + g * (sin x ^ 2) ^ 2),
      div_mul_cancel₀ _ hroot.ne']
    linear_combination -2 * t * sin x ^ 2 * cos x ^ 2 * (f + 2 * g * sin x ^ 2) * Real.sq_sqrt hx.le -
      2 * t * sin x ^ 2 * (1 - m * sin x ^ 2) * (f + 2 * g * sin x ^ 2) * sin_sq_add_cos_sq x
  rw [num]
  simp only [F, zero_mul, sub_zero, one_mul]
  exact fractions _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ hroot

private theorem contF (n m : ℝ) (hn : n < 1) (hm : m < 1) : Continuous (F n m) := by
  unfold F
  apply Continuous.div continuous_const (by fun_prop)
  intro x
  exact mul_ne_zero (rad n x hn).ne' (Real.sqrt_pos.mpr (rad m x hm)).ne'

private theorem intF (y n m : ℝ) (hn : n < 1) (hm : m < 1) :
    IntervalIntegrable (F n m) MeasureTheory.volume 0 y :=
  (contF n m hn hm).intervalIntegrable 0 y

/-! ### Part 1: Reciprocal-characteristic Cauchy principal value identity -/

private def pvA (n m : ℝ) := √((n - 1) * (n - m) / n)
private def pvU (n m x : ℝ) := cos x * √(1 - m * sin x ^ 2) + pvA n m * sin x
private def pvV (n m x : ℝ) := cos x * √(1 - m * sin x ^ 2) - pvA n m * sin x
private def pvG (n m x : ℝ) := (log (pvU n m x) - log (pvV n m x)) / (2 * pvA n m)

private theorem pvUV_eq (n m x : ℝ) (hm : m < 1) (hn : 1 < n) :
    pvU n m x * pvV n m x = (1 - n * sin x ^ 2) * (1 - (m / n) * sin x ^ 2) := by
  have hx := rad m x hm
  have hpos : 0 ≤ (n - 1) * (n - m) / n := by
    have : 0 < n - 1 := by linarith
    have : 0 < n - m := by linarith
    have : 0 < n := by linarith
    positivity
  have hn0 : n ≠ 0 := by linarith
  unfold pvU pvV pvA
  rw [← sq_sub_sq, mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hpos,
    show cos x ^ 2 = 1 - sin x ^ 2 by linarith [sin_sq_add_cos_sq x]]
  field_simp
  ring

private theorem hasDerivAt_cos_sqrt (m x : ℝ) (hm : m < 1) :
    HasDerivAt (fun t => cos t * √(1 - m * sin t ^ 2))
      ((-sin x * (1 - m * sin x ^ 2) - m * sin x * cos x ^ 2) / √(1 - m * sin x ^ 2)) x := by
  have hx := rad m x hm
  have hroot := Real.sqrt_pos.mpr hx
  have hd := (hasDerivAt_cos x).mul
    ((((hasDerivAt_sin x).pow 2).const_mul m).const_sub 1 |>.sqrt hx.ne')
  convert hd using 1 <;> try rfl
  set r := √(1 - m * sin x ^ 2)
  have hrne : r ≠ 0 := hroot.ne'
  have hsq : r ^ 2 = 1 - m * sin x ^ 2 := Real.sq_sqrt hx.le
  simp only [Pi.pow_apply, Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by decide, pow_one]
  change (-sin x * (1 - m * sin x ^ 2) - m * sin x * cos x ^ 2) / r =
    -sin x * r + cos x * (-(m * (2 * sin x * cos x)) / (2 * r))
  rw [div_eq_iff hrne, add_mul, mul_assoc (cos x),
    show -(m * (2 * sin x * cos x)) / (2 * r) * r = -(m * sin x * cos x) by field_simp [hrne]]
  linear_combination sin x * hsq

private theorem hasDerivAt_pvG (n m x : ℝ) (hm : m < 1) (hn : 1 < n)
    (hx0 : 1 - n * sin x ^ 2 ≠ 0) :
    HasDerivAt (pvG n m) (F n m x + F (m / n) m x - F 0 m x) x := by
  have hx := rad m x hm
  have hroot := Real.sqrt_pos.mpr hx
  have hmn : m / n < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h2 := rad (m / n) x hmn
  have ha_pos : 0 < pvA n m := by
    unfold pvA
    have : 0 < n - 1 := by linarith
    have : 0 < n - m := by linarith
    have : 0 < n := by linarith
    positivity
  have huv := pvUV_eq n m x hm hn
  have huv_ne : pvU n m x * pvV n m x ≠ 0 := huv.symm ▸ mul_ne_zero hx0 h2.ne'
  obtain ⟨hu_ne, hv_ne⟩ := mul_ne_zero_iff.mp huv_ne
  have dC := hasDerivAt_cos_sqrt m x hm
  have dS := (hasDerivAt_sin x).const_mul (pvA n m)
  have dU : HasDerivAt (pvU n m)
      ((-sin x * (1 - m * sin x ^ 2) - m * sin x * cos x ^ 2) / √(1 - m * sin x ^ 2) +
        pvA n m * cos x) x := dC.add dS
  have dV : HasDerivAt (pvV n m)
      ((-sin x * (1 - m * sin x ^ 2) - m * sin x * cos x ^ 2) / √(1 - m * sin x ^ 2) -
        pvA n m * cos x) x := dC.sub dS
  refine (((dU.log hu_ne).sub (dV.log hv_ne)).div_const (2 * pvA n m)).congr_deriv ?_
  have hstep := logstep (cos x * √(1 - m * sin x ^ 2)) (sin x)
    ((-sin x * (1 - m * sin x ^ 2) - m * sin x * cos x ^ 2) / √(1 - m * sin x ^ 2))
    (cos x) (pvA n m) 1 ha_pos (by simpa [pvU, pvV] using huv_ne)
  simp only [mul_one, one_mul] at hstep
  have hstep' : (((-sin x * (1 - m * sin x ^ 2) - m * sin x * cos x ^ 2) / √(1 - m * sin x ^ 2) +
    pvA n m * cos x) / pvU n m x -
    ((-sin x * (1 - m * sin x ^ 2) - m * sin x * cos x ^ 2) / √(1 - m * sin x ^ 2) -
    pvA n m * cos x) / pvV n m x) / (2 * pvA n m) =
    (cos x * √(1 - m * sin x ^ 2) * cos x -
      sin x * ((-sin x * (1 - m * sin x ^ 2) - m * sin x * cos x ^ 2) / √(1 - m * sin x ^ 2))) /
    (pvU n m x * pvV n m x) := hstep
  rw [hstep', huv]
  unfold F
  set r := √(1 - m * sin x ^ 2)
  set d1 := 1 - n * sin x ^ 2
  set d2 := 1 - m / n * sin x ^ 2
  have hrne : r ≠ 0 := hroot.ne'
  have hsq : r ^ 2 = 1 - m * sin x ^ 2 := Real.sq_sqrt hx.le
  have hd1 : d1 ≠ 0 := hx0
  have hd2 : d2 ≠ 0 := h2.ne'
  have hnum : cos x * r * cos x -
      sin x * ((-sin x * (1 - m * sin x ^ 2) - m * sin x * cos x ^ 2) / r) =
      (1 - m * (sin x ^ 2) ^ 2) / r := by
    rw [eq_div_iff hrne, sub_mul, mul_assoc (sin x), div_mul_cancel₀ _ hrne]
    linear_combination cos x ^ 2 * hsq + (1 - m * sin x ^ 2) * sin_sq_add_cos_sq x +
      m * sin x ^ 2 * sin_sq_add_cos_sq x
  have hd12 : d1 + d2 - d1 * d2 = 1 - m * (sin x ^ 2) ^ 2 := by
    simp only [d1, d2]
    have hn0 : n ≠ 0 := by linarith
    field_simp [hn0]
    ring
  rw [hnum, ← hd12]
  field_simp [hrne, hd1, hd2]
  ring

private theorem pv_identity (n m : ℝ) (hm : m < 1) (hn : 1 < n) :
    Filter.Tendsto
      (fun ε =>
        (∫ x in (0 : ℝ)..(arcsin (1 / √n) - ε), F n m x) +
        (∫ x in (arcsin (1 / √n) + ε)..(π / 2), F n m x))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (P 0 m - P (m / n) m)) := by
  have hn0 : 0 < n := by linarith
  have hsqn_gt1 : 1 < √n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hn
  have hinv_pos : 0 < 1 / √n := by positivity
  have hinv_lt1 : 1 / √n < 1 := (div_lt_one (by linarith)).mpr hsqn_gt1
  set x0 := arcsin (1 / √n)
  have hx0_pos : 0 < x0 := Real.arcsin_pos.mpr hinv_pos
  have hx0_lt : x0 < π / 2 := Real.arcsin_lt_pi_div_two.mpr hinv_lt1
  have hsin_x0 : sin x0 = 1 / √n := Real.sin_arcsin (by linarith) hinv_lt1.le
  have hsin_sq_x0 : sin x0 ^ 2 = 1 / n := by
    rw [hsin_x0, div_pow, one_pow, Real.sq_sqrt hn0.le]
  have hcos_x0_pos : 0 < cos x0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx0_lt⟩
  have hcos_x0_sq : cos x0 ^ 2 = (n - 1) / n := by
    have := sin_sq_add_cos_sq x0
    rw [hsin_sq_x0] at this
    field_simp at this ⊢
    linarith
  have hmn : m / n < 1 := (div_lt_one hn0).mpr (by linarith)
  have ha_pos : 0 < pvA n m := by
    unfold pvA
    have : 0 < n - 1 := by linarith
    have : 0 < n - m := by linarith
    positivity
  have hrad_x0 : 1 - m * sin x0 ^ 2 = (n - m) / n := by
    rw [hsin_sq_x0]
    field_simp
  have hcos_rad_x0 : cos x0 * √(1 - m * sin x0 ^ 2) = pvA n m * sin x0 := by
    have hL : 0 ≤ cos x0 * √(1 - m * sin x0 ^ 2) := by positivity
    have hR : 0 ≤ pvA n m * sin x0 := by
      rw [hsin_x0]
      positivity
    have hsq : (cos x0 * √(1 - m * sin x0 ^ 2)) ^ 2 = (pvA n m * sin x0) ^ 2 := by
      rw [mul_pow, mul_pow, hcos_x0_sq, hrad_x0, hsin_sq_x0,
        Real.sq_sqrt (div_nonneg (by linarith) hn0.le)]
      unfold pvA
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith)) hn0.le)]
      ring
    nlinarith
  have hv_x0 : pvV n m x0 = 0 := by
    unfold pvV
    linarith
  have hu_x0_pos : 0 < pvU n m x0 := by
    unfold pvU
    rw [hcos_rad_x0, hsin_x0]
    positivity
  -- Show pvV has nonzero derivative at x0 via product rule on pvU * pvV
  have dU_x0 : HasDerivAt (pvU n m)
      ((-sin x0 * (1 - m * sin x0 ^ 2) - m * sin x0 * cos x0 ^ 2) / √(1 - m * sin x0 ^ 2) +
        pvA n m * cos x0) x0 :=
    (hasDerivAt_cos_sqrt m x0 hm).add ((hasDerivAt_sin x0).const_mul (pvA n m))
  have dV_x0 : HasDerivAt (pvV n m)
      ((-sin x0 * (1 - m * sin x0 ^ 2) - m * sin x0 * cos x0 ^ 2) / √(1 - m * sin x0 ^ 2) -
        pvA n m * cos x0) x0 :=
    (hasDerivAt_cos_sqrt m x0 hm).sub ((hasDerivAt_sin x0).const_mul (pvA n m))
  set dv := (-sin x0 * (1 - m * sin x0 ^ 2) - m * sin x0 * cos x0 ^ 2) / √(1 - m * sin x0 ^ 2) -
    pvA n m * cos x0
  have hdv_ne : dv ≠ 0 := by
    have hprod_d1 := dU_x0.mul dV_x0
    have hprod_eq : pvU n m * pvV n m =
        (fun x => (1 - n * sin x ^ 2) * (1 - (m / n) * sin x ^ 2)) :=
      funext fun x => pvUV_eq n m x hm hn
    have hprod_d2 : HasDerivAt (fun x => (1 - n * sin x ^ 2) * (1 - (m / n) * sin x ^ 2))
        ((-n * (2 * sin x0 * cos x0)) * (1 - (m / n) * sin x0 ^ 2) +
          (1 - n * sin x0 ^ 2) * (-(m / n) * (2 * sin x0 * cos x0))) x0 := by
      have ds2 : HasDerivAt (fun x => sin x ^ 2) (2 * sin x0 * cos x0) x0 :=
        ((hasDerivAt_sin x0).pow 2).congr_deriv (by simp [pow_one])
      have d1 := (ds2.const_mul n).const_sub 1
      have d2 := (ds2.const_mul (m / n)).const_sub 1
      exact (d1.mul d2).congr_deriv (by ring)
    rw [hprod_eq] at hprod_d1
    have huniq := hprod_d1.unique hprod_d2
    rw [hv_x0, mul_zero, zero_add] at huniq
    have hzero : 1 - n * sin x0 ^ 2 = 0 := by
      rw [hsin_sq_x0]
      field_simp
      ring
    rw [hzero, zero_mul, add_zero] at huniq
    have hrhs_ne : (-n * (2 * sin x0 * cos x0)) * (1 - m / n * sin x0 ^ 2) ≠ 0 := by
      have h1 : 0 < sin x0 := by rw [hsin_x0]; positivity
      have h2 : 0 < 1 - m / n * sin x0 ^ 2 := rad (m / n) x0 hmn
      exact mul_ne_zero (by nlinarith) h2.ne'
    intro hdv0
    rw [hdv0, mul_zero] at huniq
    exact hrhs_ne huniq.symm
  -- Helper: on [0, x0 - eps] and [x0 + eps, pi/2], 1 - n sin^2 x ≠ 0
  have hne_left : ∀ ε, 0 < ε → ε < x0 → ∀ x ∈ Set.uIcc 0 (x0 - ε), 1 - n * sin x ^ 2 ≠ 0 := by
    intro ε hε hεx x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hlt : sin x < sin x0 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos, hx.1]) (by linarith) (by linarith [hx.2])
    have hnn : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
    have hsq : sin x ^ 2 < sin x0 ^ 2 := by nlinarith
    rw [hsin_sq_x0] at hsq
    have : n * sin x ^ 2 < 1 := by
      have := mul_lt_mul_of_pos_left hsq hn0
      rwa [mul_one_div_cancel hn0.ne'] at this
    linarith
  have hne_right : ∀ ε, 0 < ε → ε < π / 2 - x0 →
      ∀ x ∈ Set.uIcc (x0 + ε) (π / 2), 1 - n * sin x ^ 2 ≠ 0 := by
    intro ε hε hεx x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hlt : sin x0 < sin x := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hx.2 (by linarith [hx.1])
    have hnn : 0 ≤ sin x0 := by rw [hsin_x0]; positivity
    have hsq : sin x0 ^ 2 < sin x ^ 2 := by nlinarith
    rw [hsin_sq_x0] at hsq
    have : 1 < n * sin x ^ 2 := by
      have := mul_lt_mul_of_pos_left hsq hn0
      rwa [mul_one_div_cancel hn0.ne'] at this
    linarith
  -- Endpoints of pvG
  have hG0 : pvG n m 0 = 0 := by simp [pvG, pvU, pvV]
  have hGpi2 : pvG n m (π / 2) = 0 := by
    simp [pvG, pvU, pvV, Real.log_neg_eq_log]
  -- Exact rewrite for small positive eps
  set δ := min x0 (π / 2 - x0)
  have hδ : 0 < δ := lt_min hx0_pos (by linarith)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∫ x in (0 : ℝ)..(x0 - ε), F n m x) + (∫ x in (x0 + ε)..(π / 2), F n m x) =
      (pvG n m (x0 - ε) - pvG n m (x0 + ε)) +
        ((∫ x in (0 : ℝ)..(x0 - ε), (F 0 m x - F (m / n) m x)) +
         (∫ x in (x0 + ε)..(π / 2), (F 0 m x - F (m / n) m x))) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < x0 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < π / 2 - x0 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hcF_left : ContinuousOn (F n m) (Set.uIcc 0 (x0 - ε)) := by
      unfold F
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      exact mul_ne_zero (hne_left ε hε0 hε1 x hx) (Real.sqrt_pos.mpr (rad m x hm)).ne'
    have hcF_right : ContinuousOn (F n m) (Set.uIcc (x0 + ε) (π / 2)) := by
      unfold F
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      exact mul_ne_zero (hne_right ε hε0 hε2 x hx) (Real.sqrt_pos.mpr (rad m x hm)).ne'
    have hiL_n : IntervalIntegrable (F n m) MeasureTheory.volume 0 (x0 - ε) :=
      hcF_left.intervalIntegrable
    have hiR_n : IntervalIntegrable (F n m) MeasureTheory.volume (x0 + ε) (π / 2) :=
      hcF_right.intervalIntegrable
    have hiL_0 : IntervalIntegrable (F 0 m) MeasureTheory.volume 0 (x0 - ε) :=
      (contF 0 m zero_lt_one hm).intervalIntegrable _ _
    have hiR_0 : IntervalIntegrable (F 0 m) MeasureTheory.volume (x0 + ε) (π / 2) :=
      (contF 0 m zero_lt_one hm).intervalIntegrable _ _
    have hiL_mn : IntervalIntegrable (F (m / n) m) MeasureTheory.volume 0 (x0 - ε) :=
      (contF (m / n) m hmn hm).intervalIntegrable _ _
    have hiR_mn : IntervalIntegrable (F (m / n) m) MeasureTheory.volume (x0 + ε) (π / 2) :=
      (contF (m / n) m hmn hm).intervalIntegrable _ _
    have hftcL := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hasDerivAt_pvG n m x hm hn (hne_left ε hε0 hε1 x hx))
      ((hiL_n.add hiL_mn).sub hiL_0)
    have hftcR := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hasDerivAt_pvG n m x hm hn (hne_right ε hε0 hε2 x hx))
      ((hiR_n.add hiR_mn).sub hiR_0)
    rw [hG0, sub_zero] at hftcL
    rw [hGpi2, zero_sub] at hftcR
    rw [intervalIntegral.integral_sub (hiL_n.add hiL_mn) hiL_0,
      intervalIntegral.integral_add hiL_n hiL_mn] at hftcL
    rw [intervalIntegral.integral_sub (hiR_n.add hiR_mn) hiR_0,
      intervalIntegral.integral_add hiR_n hiR_mn] at hftcR
    rw [intervalIntegral.integral_sub hiL_0 hiL_mn,
      intervalIntegral.integral_sub hiR_0 hiR_mn]
    linarith
  rw [Filter.tendsto_congr' hev]
  -- Limit of the smooth integral part
  have hcont_g : Continuous (fun x => F 0 m x - F (m / n) m x) :=
    (contF 0 m zero_lt_one hm).sub (contF (m / n) m hmn hm)
  have hprim1 : Continuous (fun y => ∫ x in (0 : ℝ)..y, (F 0 m x - F (m / n) m x)) :=
    intervalIntegral.continuous_primitive (fun a b => hcont_g.intervalIntegrable a b) 0
  have hprim2 : Continuous (fun y => ∫ x in y..(π / 2), (F 0 m x - F (m / n) m x)) := by
    have h1 := intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
      (fun a b => hcont_g.intervalIntegrable a b) (π / 2)
    have h2 : (fun y => ∫ x in y..(π / 2), (F 0 m x - F (m / n) m x)) =
        (fun y => -(∫ x in (π / 2)..y, (F 0 m x - F (m / n) m x))) := by
      ext y
      exact intervalIntegral.integral_symm (π / 2) y
    rw [h2]
    exact h1.neg
  have ht_sub : Filter.Tendsto (fun ε : ℝ => x0 - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds x0) := by
    have hc : Continuous (fun ε : ℝ => x0 - ε) := continuous_const.sub continuous_id
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ht_add : Filter.Tendsto (fun ε : ℝ => x0 + ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds x0) := by
    have hc : Continuous (fun ε : ℝ => x0 + ε) := continuous_const.add continuous_id
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ht_int : Filter.Tendsto
      (fun ε => (∫ x in (0 : ℝ)..(x0 - ε), (F 0 m x - F (m / n) m x)) +
        (∫ x in (x0 + ε)..(π / 2), (F 0 m x - F (m / n) m x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P 0 m - P (m / n) m)) := by
    have hsum := (hprim1.continuousAt.tendsto.comp ht_sub).add (hprim2.continuousAt.tendsto.comp ht_add)
    have hsplit : (∫ x in (0 : ℝ)..x0, (F 0 m x - F (m / n) m x)) +
        (∫ x in x0..(π / 2), (F 0 m x - F (m / n) m x)) = P 0 m - P (m / n) m := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hcont_g.intervalIntegrable _ _) (hcont_g.intervalIntegrable _ _)]
      rw [intervalIntegral.integral_sub ((contF 0 m zero_lt_one hm).intervalIntegrable _ _)
        ((contF (m / n) m hmn hm).intervalIntegrable _ _)]
      rfl
    rwa [hsplit] at hsum
  -- Limit of pvG (x0 - ε) - pvG (x0 + ε) -> 0
  have ht_u : Filter.Tendsto (fun ε => log (pvU n m (x0 - ε)) - log (pvU n m (x0 + ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcu : ContinuousAt (fun x => log (pvU n m x)) x0 :=
      (Real.continuousAt_log hu_x0_pos.ne').comp dU_x0.continuousAt
    have h := (hcu.tendsto.comp ht_sub).sub (hcu.tendsto.comp ht_add)
    rwa [sub_self] at h
  have ht_v_ratio : Filter.Tendsto (fun ε => pvV n m (x0 - ε) / pvV n m (x0 + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have hslopeR : Filter.Tendsto (fun ε : ℝ => ε⁻¹ * (pvV n m (x0 + ε) - pvV n m x0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds dv) := by
      have h := dV_x0.tendsto_slope_zero
      simp only [smul_eq_mul] at h
      exact h.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ne_of_gt ht)
    have hslopeL : Filter.Tendsto (fun ε : ℝ => (-ε)⁻¹ * (pvV n m (x0 + (-ε)) - pvV n m x0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds dv) := by
      have h := dV_x0.tendsto_slope_zero
      simp only [smul_eq_mul] at h
      have hneg : Filter.Tendsto (fun ε : ℝ => -ε) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 ({0}ᶜ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact neg_ne_zero.mpr hε.ne'
      exact h.comp hneg
    have hq := (hslopeL.div hslopeR hdv_ne).neg
    rw [div_self hdv_ne] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Pi.div_apply, hv_x0, sub_zero, show x0 + -ε = x0 - ε by ring]
    field_simp [hε.ne']
  have ht_v_log : Filter.Tendsto (fun ε => log (pvV n m (x0 - ε)) - log (pvV n m (x0 + ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlog := (Real.continuousAt_log (by norm_num : (-1 : ℝ) ≠ 0)).tendsto.comp ht_v_ratio
    rw [Real.log_neg_eq_log, Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < x0 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < π / 2 - x0 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hvL : pvV n m (x0 - ε) ≠ 0 := by
      have hne := hne_left ε hε0 hε1 (x0 - ε) (Set.right_mem_uIcc)
      have huv := pvUV_eq n m (x0 - ε) hm hn
      exact (mul_ne_zero_iff.mp (huv.symm ▸ mul_ne_zero hne (rad (m / n) _ hmn).ne')).2
    have hvR : pvV n m (x0 + ε) ≠ 0 := by
      have hne := hne_right ε hε0 hε2 (x0 + ε) (Set.left_mem_uIcc)
      have huv := pvUV_eq n m (x0 + ε) hm hn
      exact (mul_ne_zero_iff.mp (huv.symm ▸ mul_ne_zero hne (rad (m / n) _ hmn).ne')).2
    exact Real.log_div hvL hvR
  have ht_G : Filter.Tendsto (fun ε => pvG n m (x0 - ε) - pvG n m (x0 + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := ((ht_u.sub ht_v_log).div_const (2 * pvA n m))
    simp only [sub_zero, zero_div] at h
    refine h.congr fun ε => ?_
    unfold pvG
    ring
  simpa using ht_G.add ht_int

private theorem pv_eq_Iadj (n m : ℝ) (hm : m < 1) (hn : n ≠ 1) :
    PV n m = Iadj n m (π / 2) := by
  unfold PV Iadj P
  split_ifs with h
  · rfl
  · have hn1 : 1 < n := lt_of_le_of_ne (not_lt.mp h) hn.symm
    exact (pv_identity n m hm hn1).limUnder_eq

/-! ### Part 2: Base chambers `(+, +, +)` and `(-, -, -)` -/

private theorem one_sub_M (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 - M a b c = (1 + a - b - c) * (1 - a + b - c) * (1 - a - b + c) * (1 + a + b + c) /
      (16 * a * b * c) := by
  unfold M
  field_simp
  ring

private theorem one_sub_N (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    1 - N a b c = (1 - a + b - c) * (1 - a - b + c) / (4 * b * c) := by
  unfold N
  field_simp
  ring

private theorem one_sub_R (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) (ha1 : a ≠ 1) :
    1 - R a b c = (b + c) ^ 2 * (1 - a + b - c) * (1 - a - b + c) /
      (4 * b * c * (1 - a) ^ 2) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  unfold R N
  field_simp
  ring

private theorem bounds_ppp (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (u : a + c < 1 + b) (v : a + b < 1 + c) : N a b c < 1 ∧ R a b c < 1 := by
  have e : (b - c) ^ 2 < (1 - a) ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 + b - a - c by linarith) (show 0 < 1 + c - a - b by linarith)]
  have hn : N a b c < 1 := by
    unfold N
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨hn, ?_⟩
  unfold R
  rw [div_lt_iff₀ (lt_of_le_of_lt (sq_nonneg _) e)]
  linarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg (b - c))]

private theorem chamber_ppp (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : b + c < 1 + a) (hv : a + c < 1 + b) (hw : a + b < 1 + c)
    (hj : a ≠ c) (hk : b ≠ c) :
    ∀ y : ℝ, C a b c * I 0 (M a b c) y + A a b c * I (N a b c) (M a b c) y
      - A b a c * I (N b a c) (M a b c) y + B a b c * I (R a b c) (M a b c) y
      - B b a c * I (R b a c) (M a b c) y = T a b c y := by
  have ha1 : a ≠ 1 := by linarith
  have hb1 : b ≠ 1 := by linarith
  have hm : M a b c < 1 := by
    have h1 := one_sub_M a b c ha hb hc
    have hpos : 0 < (1 + a - b - c) * (1 - a + b - c) * (1 - a - b + c) * (1 + a + b + c) /
        (16 * a * b * c) := by
      have : 0 < 1 + a - b - c := by linarith
      have : 0 < 1 - a + b - c := by linarith
      have : 0 < 1 - a - b + c := by linarith
      have : 0 < 1 + a + b + c := by positivity
      positivity
    linarith
  obtain ⟨hn, hr⟩ := bounds_ppp a b c hb hc hv hw
  obtain ⟨hl, hs⟩ := bounds_ppp b a c ha hc hu (by linarith)
  let H := √((1 - a - b + c) ^ 2 / (16 * a * b * c))
  have hw' : 0 < 1 - a - b + c := by linarith
  have hh : 0 < H := by unfold H; positivity
  have he : (H * q a b c) ^ 2 = D a b c := by
    unfold H D
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hd := fun x => step x (N a b c) (R a b c) (N b a c) (R b a c)
    (A a b c) (B a b c) (A b a c) (B b a c) (M a b c) (L a b c) (p a b c)
    (q a b c) (C a b c) H hm hn hr hl hs hh (by
      intro y
      rw [he]
      exact combine y _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (coeff0 a b c ha hb hc ha1 hb1 hj hk)
        (coeff1 a b c ha hb hc ha1 hb1 hj hk)
        (coeff2 a b c ha hb hc ha1 hb1 hj hk)
        (coeff3 a b c ha hb hc ha1 hb1 hj hk)
        (coeff4 a b c ha hb hc ha1 hb1 hj hk)
        (coeff5 a b c ha hb hc ha1 hb1 hj hk)
        (coeff6 a b c ha hb hc ha1 hb1 hj hk)
        (coeff7 a b c ha hb hc ha1 hb1 hj hk)
        (coeff8 a b c ha hb hc ha1 hb1 hj hk))
  intro y
  have i₀ := (intF y 0 _ zero_lt_one hm).const_mul (C a b c)
  have i₁ := (intF y _ _ hn hm).const_mul (A a b c)
  have i₂ := (intF y _ _ hl hm).const_mul (A b a c)
  have i₃ := (intF y _ _ hr hm).const_mul (B a b c)
  have i₄ := (intF y _ _ hs hm).const_mul (B b a c)
  have res := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((((i₀.add i₁).sub i₂).add i₃).sub i₄)
  rw [intervalIntegral.integral_sub (((i₀.add i₁).sub i₂).add i₃) i₄,
    intervalIntegral.integral_add ((i₀.add i₁).sub i₂) i₃,
    intervalIntegral.integral_sub (i₀.add i₁) i₂, intervalIntegral.integral_add i₀ i₁] at res
  simp only [intervalIntegral.integral_const_mul] at res
  have zero : primitive (M a b c) (L a b c) (p a b c) (q a b c) H 0 = 0 := by
    simp [primitive, Y]
  rw [zero, sub_zero] at res
  exact res

private theorem amoeba_of_one_lt_M (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hM : 1 < M a b c) :
    0 < -1 + a + b + c ∧ 0 < 1 - a + b + c ∧ 0 < 1 + a - b + c ∧ 0 < 1 + a + b - c := by
  have hprod : 0 < (1 + a + b - c) * (1 + a - b + c) * (1 - a + b + c) * (-1 + a + b + c) := by
    unfold M at hM
    have : 0 < 16 * a * b * c := by positivity
    rw [lt_div_iff₀ this] at hM
    linarith
  have h01 : 0 < (-1 + a + b + c) + (1 - a + b + c) := by linarith
  have h02 : 0 < (-1 + a + b + c) + (1 + a - b + c) := by linarith
  have h03 : 0 < (-1 + a + b + c) + (1 + a + b - c) := by linarith
  have h12 : 0 < (1 - a + b + c) + (1 + a - b + c) := by linarith
  have h13 : 0 < (1 - a + b + c) + (1 + a + b - c) := by linarith
  have h23 : 0 < (1 + a - b + c) + (1 + a + b - c) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h; push Not at h
    have h1 : 0 < 1 - a + b + c := by linarith
    have h2 : 0 < 1 + a - b + c := by linarith
    have h3 : 0 < 1 + a + b - c := by linarith
    nlinarith [mul_pos (mul_pos h3 h2) h1]
  · by_contra h; push Not at h
    have h0 : 0 < -1 + a + b + c := by linarith
    have h2 : 0 < 1 + a - b + c := by linarith
    have h3 : 0 < 1 + a + b - c := by linarith
    nlinarith [mul_pos (mul_pos h3 h2) h0]
  · by_contra h; push Not at h
    have h0 : 0 < -1 + a + b + c := by linarith
    have h1 : 0 < 1 - a + b + c := by linarith
    have h3 : 0 < 1 + a + b - c := by linarith
    nlinarith [mul_pos (mul_pos h3 h1) h0]
  · by_contra h; push Not at h
    have h0 : 0 < -1 + a + b + c := by linarith
    have h1 : 0 < 1 - a + b + c := by linarith
    have h2 : 0 < 1 + a - b + c := by linarith
    nlinarith [mul_pos (mul_pos h2 h1) h0]

private theorem one_sub_N_div_M (a b c : ℝ) (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht0 : 0 < -1 + a + b + c) (ht1 : 0 < 1 - a + b + c)
    (ht2 : 0 < 1 + a - b + c) (ht3 : 0 < 1 + a + b - c) :
    1 - N a b c / M a b c =
      (1 - a + b - c) * (1 - a - b + c) / ((1 + a - b + c) * (1 + a + b - c)) := by
  unfold N M
  have : 1 + a + b - c ≠ 0 := ht3.ne'
  have : 1 + a - b + c ≠ 0 := ht2.ne'
  have : 1 - a + b + c ≠ 0 := ht1.ne'
  have : -1 + a + b + c ≠ 0 := ht0.ne'
  field_simp
  ring

private theorem one_sub_R_div_M (a b c : ℝ) (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha1 : a ≠ 1)
    (ht0 : 0 < -1 + a + b + c) (ht1 : 0 < 1 - a + b + c)
    (ht2 : 0 < 1 + a - b + c) (ht3 : 0 < 1 + a + b - c) :
    1 - R a b c / M a b c =
      (1 + a) ^ 2 * (1 - a + b - c) * (1 - a - b + c) /
        ((1 - a) ^ 2 * (1 + a - b + c) * (1 + a + b - c)) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  unfold R N M
  have : 1 + a + b - c ≠ 0 := ht3.ne'
  have : 1 + a - b + c ≠ 0 := ht2.ne'
  have : 1 - a + b + c ≠ 0 := ht1.ne'
  have : -1 + a + b + c ≠ 0 := ht0.ne'
  field_simp
  ring

private theorem chamber_mmm (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 1 + a < b + c) (hv : 1 + b < a + c) (hw : 1 + c < a + b)
    (hj : a ≠ c) (hk : b ≠ c) :
    ∀ y : ℝ, C a b c * I 0 (1 / M a b c) y + A a b c * I (N a b c / M a b c) (1 / M a b c) y
      - A b a c * I (N b a c / M a b c) (1 / M a b c) y
      + B a b c * I (R a b c / M a b c) (1 / M a b c) y
      - B b a c * I (R b a c / M a b c) (1 / M a b c) y = Tinv a b c y := by
  have ha1 : a ≠ 1 := by linarith
  have hb1 : b ≠ 1 := by linarith
  have hM : 1 < M a b c := by
    have h1 := one_sub_M a b c ha hb hc
    have hneg : (1 + a - b - c) * (1 - a + b - c) * (1 - a - b + c) * (1 + a + b + c) /
        (16 * a * b * c) < 0 := by
      have s1 : 1 + a - b - c < 0 := by linarith
      have s2 : 1 - a + b - c < 0 := by linarith
      have s3 : 1 - a - b + c < 0 := by linarith
      have s0 : 0 < 1 + a + b + c := by positivity
      have hnum : (1 + a - b - c) * (1 - a + b - c) * (1 - a - b + c) * (1 + a + b + c) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg s1 s2) s3) s0
      exact div_neg_of_neg_of_pos hnum (by positivity)
    linarith
  have hM0 : 0 < M a b c := by linarith
  have hm : 1 / M a b c < 1 := (div_lt_one hM0).mpr hM
  obtain ⟨ht0, ht1, ht2, ht3⟩ := amoeba_of_one_lt_M a b c ha hb hc hM
  have hn : N a b c / M a b c < 1 := by
    have h := one_sub_N_div_M a b c ha hb hc ht0 ht1 ht2 ht3
    have hpos : 0 < (1 - a + b - c) * (1 - a - b + c) / ((1 + a - b + c) * (1 + a + b - c)) :=
      div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (mul_pos ht2 ht3)
    linarith
  have hr : R a b c / M a b c < 1 := by
    have h := one_sub_R_div_M a b c ha hb hc ha1 ht0 ht1 ht2 ht3
    have h1a : 0 < (1 - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha1.symm)
    have hpos : 0 < (1 + a) ^ 2 * (1 - a + b - c) * (1 - a - b + c) /
        ((1 - a) ^ 2 * (1 + a - b + c) * (1 + a + b - c)) := by
      have hp1 : 0 < (1 - a + b - c) * (1 - a - b + c) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hp2 : 0 < (1 + a) ^ 2 := by positivity
      have hnum : 0 < (1 + a) ^ 2 * (1 - a + b - c) * (1 - a - b + c) := by
        rw [mul_assoc]; exact mul_pos hp2 hp1
      have hden : 0 < (1 - a) ^ 2 * (1 + a - b + c) * (1 + a + b - c) :=
        mul_pos (mul_pos h1a ht2) ht3
      exact div_pos hnum hden
    linarith
  have hM_swap : M b a c = M a b c := by unfold M; ring
  have hl : N b a c / M a b c < 1 := by
    rw [← hM_swap]
    have h := one_sub_N_div_M b a c hb ha hc (by linarith) (by linarith) (by linarith) (by linarith)
    have hpos : 0 < (1 - b + a - c) * (1 - b - a + c) / ((1 + b - a + c) * (1 + b + a - c)) :=
      div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    linarith
  have hs : R b a c / M a b c < 1 := by
    rw [← hM_swap]
    have h := one_sub_R_div_M b a c hb ha hc hb1
      (by linarith) (by linarith) (by linarith) (by linarith)
    have h1b : 0 < (1 - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hb1.symm)
    have hpos : 0 < (1 + b) ^ 2 * (1 - b + a - c) * (1 - b - a + c) /
        ((1 - b) ^ 2 * (1 + b - a + c) * (1 + b + a - c)) := by
      have hp1 : 0 < (1 - b + a - c) * (1 - b - a + c) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hp2 : 0 < (1 + b) ^ 2 := by positivity
      have hnum : 0 < (1 + b) ^ 2 * (1 - b + a - c) * (1 - b - a + c) := by
        rw [mul_assoc]; exact mul_pos hp2 hp1
      have hden : 0 < (1 - b) ^ 2 * (1 + b - a + c) * (1 + b + a - c) :=
        mul_pos (mul_pos h1b (by linarith)) (by linarith)
      exact div_pos hnum hden
    linarith
  let H := √((1 - a - b + c) ^ 2 / (16 * a * b * c * M a b c))
  have hw_ne : 1 - a - b + c ≠ 0 := by linarith
  have hh : 0 < H := by
    unfold H
    exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_ne_zero hw_ne) (by positivity))
  have he : (H * q a b c) ^ 2 = D a b c / M a b c := by
    unfold H D
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hd := fun x => step x (N a b c / M a b c) (R a b c / M a b c)
    (N b a c / M a b c) (R b a c / M a b c)
    (A a b c) (B a b c) (A b a c) (B b a c)
    (1 / M a b c) (L a b c / M a b c) (p a b c / (M a b c) ^ 2)
    (q a b c) (C a b c) H hm hn hr hl hs hh (by
      intro y
      rw [he]
      have hc := combine (y / M a b c) (N a b c) (R a b c) (N b a c) (R b a c)
        (A a b c) (B a b c) (A b a c) (B b a c) (M a b c) (L a b c) (p a b c)
        (D a b c) (q a b c) (C a b c)
        (coeff0 a b c ha hb hc ha1 hb1 hj hk)
        (coeff1 a b c ha hb hc ha1 hb1 hj hk)
        (coeff2 a b c ha hb hc ha1 hb1 hj hk)
        (coeff3 a b c ha hb hc ha1 hb1 hj hk)
        (coeff4 a b c ha hb hc ha1 hb1 hj hk)
        (coeff5 a b c ha hb hc ha1 hb1 hj hk)
        (coeff6 a b c ha hb hc ha1 hb1 hj hk)
        (coeff7 a b c ha hb hc ha1 hb1 hj hk)
        (coeff8 a b c ha hb hc ha1 hb1 hj hk)
      have hMnz : M a b c ≠ 0 := hM0.ne'
      constructor
      · convert hc.1 using 1 <;> (field_simp; try ring)
      · convert hc.2 using 1 <;> (field_simp; try ring))
  intro y
  have i₀ := (intF y 0 _ zero_lt_one hm).const_mul (C a b c)
  have i₁ := (intF y _ _ hn hm).const_mul (A a b c)
  have i₂ := (intF y _ _ hl hm).const_mul (A b a c)
  have i₃ := (intF y _ _ hr hm).const_mul (B a b c)
  have i₄ := (intF y _ _ hs hm).const_mul (B b a c)
  have res := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((((i₀.add i₁).sub i₂).add i₃).sub i₄)
  rw [intervalIntegral.integral_sub (((i₀.add i₁).sub i₂).add i₃) i₄,
    intervalIntegral.integral_add ((i₀.add i₁).sub i₂) i₃,
    intervalIntegral.integral_sub (i₀.add i₁) i₂, intervalIntegral.integral_add i₀ i₁] at res
  simp only [intervalIntegral.integral_const_mul] at res
  have zero : primitive (1 / M a b c) (L a b c / M a b c) (p a b c / (M a b c) ^ 2)
      (q a b c) H 0 = 0 := by
    simp [primitive, Y]
  rw [zero, sub_zero] at res
  exact res

/-! ### Part 3: Klein four-group chamber symmetries -/

private theorem sa_identities (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hac : a ≠ c) (hbc : b ≠ c) :
    M (1 / a) (c / a) (b / a) = M a b c ∧
    N (1 / a) (c / a) (b / a) = N a b c ∧
    R (1 / a) (c / a) (b / a) = R a b c ∧
    (N b a c ≠ 0 → N (c / a) (1 / a) (b / a) = M a b c / N b a c) ∧
    (R b a c ≠ 0 → R (c / a) (1 / a) (b / a) = M a b c / R b a c) ∧
    C (1 / a) (c / a) (b / a) = -(C a b c - A b a c - B b a c) / a ∧
    A (1 / a) (c / a) (b / a) = -A a b c / a ∧
    A (c / a) (1 / a) (b / a) = A b a c / a ∧
    B (1 / a) (c / a) (b / a) = -B a b c / a ∧
    B (c / a) (1 / a) (b / a) = B b a c / a := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have h1a' : 1 - 1 / a ≠ 0 := by
    intro h; apply ha1; field_simp at h; linarith
  have hca' : 1 - c / a ≠ 0 := by
    intro h; apply hac; field_simp at h; linarith
  have hba' : 1 / a - b / a ≠ 0 := by
    intro h; apply hb1; field_simp at h; linarith
  have hcb' : c / a - b / a ≠ 0 := by
    intro h; apply hbc; field_simp at h; linarith
  have hbc' : b / a - c / a ≠ 0 := by
    intro h; apply hbc; field_simp at h; linarith
  have hac0 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hbc0 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hcb0 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold M; field_simp; ring
  · unfold N; field_simp; ring
  · unfold R N; field_simp; ring
  · intro hN; rw [eq_div_iff hN]; unfold M N; field_simp; ring
  · intro hR; rw [eq_div_iff hR]; unfold M R N; field_simp; ring
  · unfold C A B; field_simp; ring
  · unfold A; field_simp; ring
  · unfold A; field_simp; ring
  · unfold B; field_simp; ring
  · unfold B; field_simp; ring

private theorem sb_identities (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hac : a ≠ c) (hbc : b ≠ c) :
    M (c / b) (1 / b) (a / b) = M a b c ∧
    N (1 / b) (c / b) (a / b) = N b a c ∧
    R (1 / b) (c / b) (a / b) = R b a c ∧
    (N a b c ≠ 0 → N (c / b) (1 / b) (a / b) = M a b c / N a b c) ∧
    (R a b c ≠ 0 → R (c / b) (1 / b) (a / b) = M a b c / R a b c) ∧
    C (c / b) (1 / b) (a / b) = -(C a b c + A a b c + B a b c) / b ∧
    A (c / b) (1 / b) (a / b) = A a b c / b ∧
    A (1 / b) (c / b) (a / b) = -A b a c / b ∧
    B (c / b) (1 / b) (a / b) = B a b c / b ∧
    B (1 / b) (c / b) (a / b) = -B b a c / b := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have h1b' : 1 - 1 / b ≠ 0 := by
    intro h; apply hb1; field_simp at h; linarith
  have hcb' : 1 - c / b ≠ 0 := by
    intro h; apply hbc; field_simp at h; linarith
  have hab' : 1 / b - a / b ≠ 0 := by
    intro h; apply ha1; field_simp at h; linarith
  have hca' : c / b - a / b ≠ 0 := by
    intro h; apply hac; field_simp at h; linarith
  have hac' : a / b - c / b ≠ 0 := by
    intro h; apply hac; field_simp at h; linarith
  have hba' : a / b - 1 / b ≠ 0 := by
    intro h; apply ha1; field_simp at h; linarith
  have hac0 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hbc0 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hcb0 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold M; field_simp; ring
  · unfold N; field_simp; ring
  · unfold R N; field_simp; ring
  · intro hN; rw [eq_div_iff hN]; unfold M N; field_simp; ring
  · intro hR; rw [eq_div_iff hR]; unfold M R N; field_simp; ring
  · unfold C A B; field_simp; ring
  · unfold A; field_simp; ring
  · unfold A; field_simp; ring
  · unfold B; field_simp; ring
  · unfold B; field_simp; ring

private theorem sc_identities (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hac : a ≠ c) (hbc : b ≠ c) :
    M (b / c) (a / c) (1 / c) = M a b c ∧
    (N a b c ≠ 0 → N (b / c) (a / c) (1 / c) = M a b c / N a b c) ∧
    (R a b c ≠ 0 → R (b / c) (a / c) (1 / c) = M a b c / R a b c) ∧
    (N b a c ≠ 0 → N (a / c) (b / c) (1 / c) = M a b c / N b a c) ∧
    (R b a c ≠ 0 → R (a / c) (b / c) (1 / c) = M a b c / R b a c) ∧
    C (b / c) (a / c) (1 / c) = (C a b c + A a b c + B a b c - A b a c - B b a c) / c ∧
    A (b / c) (a / c) (1 / c) = -A a b c / c ∧
    A (a / c) (b / c) (1 / c) = -A b a c / c ∧
    B (b / c) (a / c) (1 / c) = -B a b c / c ∧
    B (a / c) (b / c) (1 / c) = -B b a c / c := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hbc' : 1 - b / c ≠ 0 := by
    intro h; apply hbc; field_simp at h; linarith
  have hac' : 1 - a / c ≠ 0 := by
    intro h; apply hac; field_simp at h; linarith
  have hb1' : b / c - 1 / c ≠ 0 := by
    intro h; apply hb1; field_simp at h; linarith
  have ha1' : a / c - 1 / c ≠ 0 := by
    intro h; apply ha1; field_simp at h; linarith
  have h1a' : 1 / c - a / c ≠ 0 := by
    intro h; apply ha1; field_simp at h; linarith
  have hac0 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hbc0 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hcb0 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold M; field_simp; ring
  · intro hN; rw [eq_div_iff hN]; unfold M N; field_simp; ring
  · intro hR; rw [eq_div_iff hR]; unfold M R N; field_simp; ring
  · intro hN; rw [eq_div_iff hN]; unfold M N; field_simp; ring
  · intro hR; rw [eq_div_iff hR]; unfold M R N; field_simp; ring
  · unfold C A B; field_simp; ring
  · unfold A; field_simp; ring
  · unfold A; field_simp; ring
  · unfold B; field_simp; ring
  · unfold B; field_simp; ring

private theorem T_pi_div_two (a b c : ℝ) : T a b c (π / 2) = 0 := by
  simp [T, primitive, Y]

private theorem Tinv_pi_div_two (a b c : ℝ) : Tinv a b c (π / 2) = 0 := by
  simp [Tinv, primitive, Y]

private theorem Tch_pi_div_two (a b c : ℝ) : Tch a b c (π / 2) = 0 := by
  unfold Tch
  dsimp only
  split_ifs <;> simp [T_pi_div_two, Tinv_pi_div_two]

/-! ### Part 4: Main eight-chamber theorem -/

set_option maxHeartbeats 8000000 in
private theorem chambers_lt_one (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hac : a ≠ c) (hbc : b ≠ c) (hMlt : M a b c < 1) :
    M a b c < 1 ∧ N a b c ≠ 1 ∧ N b a c ≠ 1 ∧ R a b c ≠ 1 ∧ R b a c ≠ 1 ∧
    ∀ y : ℝ,
      C a b c * I 0 (M a b c) y + A a b c * Iadj (N a b c) (M a b c) y
        - A b a c * Iadj (N b a c) (M a b c) y + B a b c * Iadj (R a b c) (M a b c) y
        - B b a c * Iadj (R b a c) (M a b c) y = Tch a b c y := by
  set s1 := 1 + a - b - c
  set s2 := 1 - a + b - c
  set s3 := 1 - a - b + c
  have h1M := one_sub_M a b c ha hb hc
  have hs0 : 0 < 1 + a + b + c := by positivity
  have hs_prod : 0 < s1 * s2 * s3 := by
    have hpos : 0 < 1 - M a b c := sub_pos.mpr hMlt
    rw [h1M] at hpos
    have hnum : 0 < s1 * s2 * s3 * (1 + a + b + c) :=
      (div_pos_iff_of_pos_right (by positivity)).mp hpos
    exact pos_of_mul_pos_left hnum hs0.le
  have hs1_ne : s1 ≠ 0 := by intro h; rw [h, zero_mul, zero_mul] at hs_prod; exact lt_irrefl 0 hs_prod
  have hs2_ne : s2 ≠ 0 := by intro h; rw [h, mul_zero, zero_mul] at hs_prod; exact lt_irrefl 0 hs_prod
  have hs3_ne : s3 ≠ 0 := by intro h; rw [h, mul_zero] at hs_prod; exact lt_irrefl 0 hs_prod
  have h1N1 := one_sub_N a b c hb hc
  have h1R1 := one_sub_R a b c hb hc ha1
  have h1N2 := one_sub_N b a c ha hc
  have h1R2 := one_sub_R b a c ha hc hb1
  have h1a2 : 0 < (1 - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha1.symm)
  have h1b2 : 0 < (1 - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hb1.symm)
  have hn1_ne : N a b c ≠ 1 := by
    intro h; have : 1 - N a b c = 0 := by linarith
    rw [h1N1, div_eq_zero_iff] at this
    rcases this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h2 | h3
      · exact hs2_ne h2
      · exact hs3_ne h3
    · linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hb) hc]
  have hr1_ne : R a b c ≠ 1 := by
    intro h; have : 1 - R a b c = 0 := by linarith
    rw [h1R1, div_eq_zero_iff] at this
    rcases this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0' | h3
      · rcases mul_eq_zero.mp h0' with hbc2 | h2
        · have : 0 < (b + c) ^ 2 := by positivity
          linarith
        · exact hs2_ne h2
      · exact hs3_ne h3
    · have : 0 < 4 * b * c * (1 - a) ^ 2 := by positivity
      linarith
  have hn2_ne : N b a c ≠ 1 := by
    intro h; have : 1 - N b a c = 0 := by linarith
    rw [h1N2, div_eq_zero_iff] at this
    rcases this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h3
      · exact hs1_ne (by linarith)
      · exact hs3_ne (by linarith)
    · linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ha) hc]
  have hr2_ne : R b a c ≠ 1 := by
    intro h; have : 1 - R b a c = 0 := by linarith
    rw [h1R2, div_eq_zero_iff] at this
    rcases this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0' | h3
      · rcases mul_eq_zero.mp h0' with hac2 | h1
        · have : 0 < (a + c) ^ 2 := by positivity
          linarith
        · exact hs1_ne (by linarith)
      · exact hs3_ne (by linarith)
    · have : 0 < 4 * a * c * (1 - b) ^ 2 := by positivity
      linarith
  refine ⟨hMlt, hn1_ne, hn2_ne, hr1_ne, hr2_ne, fun y => ?_⟩
  rcases lt_or_gt_of_ne hs1_ne with hs1_neg | hs1_pos <;>
    rcases lt_or_gt_of_ne hs2_ne with hs2_neg | hs2_pos
  · -- s1 < 0, s2 < 0 => s3 > 0: chamber (-, -, +)
    have hs3_pos : 0 < s3 := by nlinarith [mul_pos_of_neg_of_neg hs1_neg hs2_neg]
    have hn1_gt : 1 < N a b c := by
      have : 1 - N a b c < 0 := by
        rw [h1N1]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hs2_neg hs3_pos) (by positivity)
      linarith
    have hr1_gt : 1 < R a b c := by
      have : 1 - R a b c < 0 := by
        rw [h1R1]
        have hnum : (b + c) ^ 2 * s2 * s3 < 0 := by
          rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hs2_neg hs3_pos)
        exact div_neg_of_neg_of_pos hnum (by positivity)
      linarith
    have hn2_gt : 1 < N b a c := by
      have : 1 - N b a c < 0 := by
        rw [h1N2]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by positivity)
      linarith
    have hr2_gt : 1 < R b a c := by
      have : 1 - R b a c < 0 := by
        rw [h1R2]
        have hnum : (a + c) ^ 2 * (1 - b + a - c) * (1 - b - a + c) < 0 := by
          rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
        exact div_neg_of_neg_of_pos hnum (by positivity)
      linarith
    have hsc := sc_identities a b c ha hb hc ha1 hb1 hac hbc
    obtain ⟨hM', hN1', hR1', hN2', hR2', hC', hA1', hA2', hB1', hB2'⟩ := hsc
    have hbase := chamber_ppp (b / c) (a / c) (1 / c) (by positivity) (by positivity) (by positivity)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by intro h; apply hb1; field_simp [hc.ne'] at h; linarith)
      (by intro h; apply ha1; field_simp [hc.ne'] at h; linarith) y
    rw [hM', hN1' (by linarith), hR1' (by linarith), hN2' (by linarith), hR2' (by linarith),
      hC', hA1', hA2', hB1', hB2'] at hbase
    have hTch : Tch a b c y = c * T (b / c) (a / c) (1 / c) y := by
      unfold Tch; dsimp only
      have h12 : 0 < s1 * s2 := mul_pos_of_neg_of_neg hs1_neg hs2_neg
      have h13 : s1 * s3 < 0 := mul_neg_of_neg_of_pos hs1_neg hs3_pos
      have h23 : s2 * s3 < 0 := mul_neg_of_neg_of_pos hs2_neg hs3_pos
      simp [hMlt, s1, s2, s3, not_lt.mpr h13.le, not_lt.mpr h12.le]
    rw [hTch, ← hbase]
    unfold Iadj
    simp only [not_lt.mpr hn1_gt.le, not_lt.mpr hn2_gt.le, not_lt.mpr hr1_gt.le,
      not_lt.mpr hr2_gt.le, ↓reduceIte]
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    ring
  · -- s1 < 0, s2 > 0 => s3 < 0: chamber (-, +, -)
    have hs3_neg : s3 < 0 := by nlinarith [mul_neg_of_neg_of_pos hs1_neg hs2_pos]
    have hn1_gt : 1 < N a b c := by
      have : 1 - N a b c < 0 := by
        rw [h1N1]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs2_pos hs3_neg) (by positivity)
      linarith
    have hr1_gt : 1 < R a b c := by
      have : 1 - R a b c < 0 := by
        rw [h1R1]
        have hnum : (b + c) ^ 2 * s2 * s3 < 0 := by
          rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hs2_pos hs3_neg)
        exact div_neg_of_neg_of_pos hnum (by positivity)
      linarith
    have hn2_lt : N b a c < 1 := by
      have : 0 < 1 - N b a c := by
        rw [h1N2]; exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by positivity)
      linarith
    have hr2_lt : R b a c < 1 := by
      have : 0 < 1 - R b a c := by
        rw [h1R2]
        have hnum : 0 < (a + c) ^ 2 * (1 - b + a - c) * (1 - b - a + c) := by
          rw [mul_assoc]; exact mul_pos (by positivity) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        exact div_pos hnum (by positivity)
      linarith
    have hsb := sb_identities a b c ha hb hc ha1 hb1 hac hbc
    obtain ⟨hM', hN2', hR2', hN1', hR1', hC', hA1', hA2', hB1', hB2'⟩ := hsb
    have hbase := chamber_ppp (c / b) (1 / b) (a / b) (by positivity) (by positivity) (by positivity)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by intro h; apply hac; field_simp [hb.ne'] at h; linarith)
      (by intro h; apply ha1; field_simp [hb.ne'] at h; linarith) y
    rw [hM', hN1' (by linarith), hR1' (by linarith), hN2', hR2',
      hC', hA1', hA2', hB1', hB2'] at hbase
    have hTch : Tch a b c y = -b * T (c / b) (1 / b) (a / b) y := by
      unfold Tch; dsimp only
      have h12 : s1 * s2 < 0 := mul_neg_of_neg_of_pos hs1_neg hs2_pos
      have h13 : 0 < s1 * s3 := mul_pos_of_neg_of_neg hs1_neg hs3_neg
      have h23 : s2 * s3 < 0 := mul_neg_of_pos_of_neg hs2_pos hs3_neg
      simp [hMlt, s1, s2, s3, h12, h23, not_lt.mpr h12.le, not_lt.mpr h13.le]
    rw [hTch, ← hbase]
    unfold Iadj
    simp only [not_lt.mpr hn1_gt.le, hn2_lt, not_lt.mpr hr1_gt.le, hr2_lt, ↓reduceIte]
    have hb0 : b ≠ 0 := hb.ne'
    field_simp
    ring
  · -- s1 > 0, s2 < 0 => s3 < 0: chamber (+, -, -)
    have hs3_neg : s3 < 0 := by nlinarith [mul_neg_of_pos_of_neg hs1_pos hs2_neg]
    have hn1_lt : N a b c < 1 := by
      have : 0 < 1 - N a b c := by
        rw [h1N1]; exact div_pos (mul_pos_of_neg_of_neg hs2_neg hs3_neg) (by positivity)
      linarith
    have hr1_lt : R a b c < 1 := by
      have : 0 < 1 - R a b c := by
        rw [h1R1]
        have hnum : 0 < (b + c) ^ 2 * s2 * s3 := by
          rw [mul_assoc]; exact mul_pos (by positivity) (mul_pos_of_neg_of_neg hs2_neg hs3_neg)
        exact div_pos hnum (by positivity)
      linarith
    have hn2_gt : 1 < N b a c := by
      have : 1 - N b a c < 0 := by
        rw [h1N2]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by positivity)
      linarith
    have hr2_gt : 1 < R b a c := by
      have : 1 - R b a c < 0 := by
        rw [h1R2]
        have hnum : (a + c) ^ 2 * (1 - b + a - c) * (1 - b - a + c) < 0 := by
          rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        exact div_neg_of_neg_of_pos hnum (by positivity)
      linarith
    have hsa := sa_identities a b c ha hb hc ha1 hb1 hac hbc
    obtain ⟨hM', hN1', hR1', hN2', hR2', hC', hA1', hA2', hB1', hB2'⟩ := hsa
    have hbase := chamber_ppp (1 / a) (c / a) (b / a) (by positivity) (by positivity) (by positivity)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by intro h; apply hb1; field_simp [ha.ne'] at h; linarith)
      (by intro h; apply hbc; field_simp [ha.ne'] at h; linarith) y
    rw [hM', hN1', hR1', hN2' (by linarith), hR2' (by linarith),
      hC', hA1', hA2', hB1', hB2'] at hbase
    have hTch : Tch a b c y = -a * T (1 / a) (c / a) (b / a) y := by
      unfold Tch; dsimp only
      have h12 : s1 * s2 < 0 := mul_neg_of_pos_of_neg hs1_pos hs2_neg
      have h13 : s1 * s3 < 0 := mul_neg_of_pos_of_neg hs1_pos hs3_neg
      simp [hMlt, s1, s2, s3, h12, h13, not_lt.mpr h12.le]
    rw [hTch, ← hbase]
    unfold Iadj
    simp only [hn1_lt, not_lt.mpr hn2_gt.le, hr1_lt, not_lt.mpr hr2_gt.le, ↓reduceIte]
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
    ring
  · -- s1 > 0, s2 > 0 => s3 > 0: chamber (+, +, +)
    have hs3_pos : 0 < s3 := by nlinarith [mul_pos hs1_pos hs2_pos]
    obtain ⟨hn1_lt, hr1_lt⟩ := bounds_ppp a b c hb hc (by linarith) (by linarith)
    obtain ⟨hn2_lt, hr2_lt⟩ := bounds_ppp b a c ha hc (by linarith) (by linarith)
    have hTch : Tch a b c y = T a b c y := by
      unfold Tch; dsimp only
      have h12 : 0 < s1 * s2 := mul_pos hs1_pos hs2_pos
      have h13 : 0 < s1 * s3 := mul_pos hs1_pos hs3_pos
      simp [hMlt, s1, s2, s3, h12, h13]
    rw [hTch]
    unfold Iadj
    simp only [hn1_lt, hn2_lt, hr1_lt, hr2_lt, ↓reduceIte]
    exact chamber_ppp a b c ha hb hc (by linarith) (by linarith) (by linarith) hac hbc y

set_option maxHeartbeats 8000000 in
private theorem chambers_gt_one (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hac : a ≠ c) (hbc : b ≠ c) (hMgt : 1 < M a b c) :
    1 / M a b c < 1 ∧ N a b c / M a b c ≠ 1 ∧ N b a c / M a b c ≠ 1 ∧
    R a b c / M a b c ≠ 1 ∧ R b a c / M a b c ≠ 1 ∧
    ∀ y : ℝ,
      C a b c * I 0 (1 / M a b c) y + A a b c * Iadj (N a b c / M a b c) (1 / M a b c) y
        - A b a c * Iadj (N b a c / M a b c) (1 / M a b c) y
        + B a b c * Iadj (R a b c / M a b c) (1 / M a b c) y
        - B b a c * Iadj (R b a c / M a b c) (1 / M a b c) y = Tch a b c y := by
  set s1 := 1 + a - b - c
  set s2 := 1 - a + b - c
  set s3 := 1 - a - b + c
  have h1M := one_sub_M a b c ha hb hc
  have hs0 : 0 < 1 + a + b + c := by positivity
  have hM0 : 0 < M a b c := by linarith
  have hMnlt : ¬ M a b c < 1 := not_lt.mpr hMgt.le
  have hm_lt : 1 / M a b c < 1 := (div_lt_one hM0).mpr hMgt
  have hs_prod : s1 * s2 * s3 < 0 := by
    have hneg : 1 - M a b c < 0 := sub_neg.mpr hMgt
    rw [h1M] at hneg
    have hden : (0 : ℝ) < 16 * a * b * c := by positivity
    have hnum : s1 * s2 * s3 * (1 + a + b + c) < 0 :=
      ((div_neg_iff.mp hneg).resolve_left (by intro h; linarith [h.2])).1
    by_contra h; push Not at h
    linarith [mul_nonneg h hs0.le]
  have hs1_ne : s1 ≠ 0 := by intro h; rw [h, zero_mul, zero_mul] at hs_prod; exact lt_irrefl 0 hs_prod
  have hs2_ne : s2 ≠ 0 := by intro h; rw [h, mul_zero, zero_mul] at hs_prod; exact lt_irrefl 0 hs_prod
  have hs3_ne : s3 ≠ 0 := by intro h; rw [h, mul_zero] at hs_prod; exact lt_irrefl 0 hs_prod
  obtain ⟨ht0, ht1, ht2, ht3⟩ := amoeba_of_one_lt_M a b c ha hb hc hMgt
  have hM_swap : M b a c = M a b c := by unfold M; ring
  have h1a2 : 0 < (1 - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha1.symm)
  have h1b2 : 0 < (1 - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hb1.symm)
  have h1NM1 := one_sub_N_div_M a b c ha hb hc ht0 ht1 ht2 ht3
  have h1RM1 := one_sub_R_div_M a b c ha hb hc ha1 ht0 ht1 ht2 ht3
  have h1NM2 := one_sub_N_div_M b a c hb ha hc (by linarith) (by linarith) (by linarith) (by linarith)
  have h1RM2 := one_sub_R_div_M b a c hb ha hc hb1 (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hM_swap] at h1NM2 h1RM2
  have hn1_ne : N a b c / M a b c ≠ 1 := by
    intro h; have : 1 - N a b c / M a b c = 0 := by linarith
    rw [h1NM1, div_eq_zero_iff] at this
    rcases this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h2 | h3
      · exact hs2_ne h2
      · exact hs3_ne h3
    · linarith [mul_pos ht2 ht3]
  have hr1_ne : R a b c / M a b c ≠ 1 := by
    intro h; have : 1 - R a b c / M a b c = 0 := by linarith
    rw [h1RM1, div_eq_zero_iff] at this
    rcases this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0' | h3
      · rcases mul_eq_zero.mp h0' with ha2 | h2
        · have : 0 < (1 + a) ^ 2 := by positivity
          linarith
        · exact hs2_ne h2
      · exact hs3_ne h3
    · linarith [mul_pos (mul_pos h1a2 ht2) ht3]
  have hn2_ne : N b a c / M a b c ≠ 1 := by
    intro h; have : 1 - N b a c / M a b c = 0 := by linarith
    rw [h1NM2, div_eq_zero_iff] at this
    rcases this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h3
      · exact hs1_ne (by linarith)
      · exact hs3_ne (by linarith)
    · linarith [mul_pos (show 0 < 1 + b - a + c by linarith) (show 0 < 1 + b + a - c by linarith)]
  have hr2_ne : R b a c / M a b c ≠ 1 := by
    intro h; have : 1 - R b a c / M a b c = 0 := by linarith
    rw [h1RM2, div_eq_zero_iff] at this
    rcases this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0' | h3
      · rcases mul_eq_zero.mp h0' with hb2 | h1
        · have : 0 < (1 + b) ^ 2 := by positivity
          linarith
        · exact hs1_ne (by linarith)
      · exact hs3_ne (by linarith)
    · linarith [mul_pos (mul_pos h1b2 (show 0 < 1 + b - a + c by linarith))
        (show 0 < 1 + b + a - c by linarith)]
  have hN1_pos : 0 < N a b c := by unfold N; positivity
  have hN2_pos : 0 < N b a c := by
    unfold N
    have : 0 < 1 - b + a + c := by linarith
    have : 0 < -1 + b + a + c := by linarith
    positivity
  have hR1_pos : 0 < R a b c := by
    unfold R; exact div_pos (mul_pos hN1_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hbc))) h1a2
  have hR2_pos : 0 < R b a c := by
    unfold R; exact div_pos (mul_pos hN2_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hac))) h1b2
  refine ⟨hm_lt, hn1_ne, hn2_ne, hr1_ne, hr2_ne, fun y => ?_⟩
  rcases lt_or_gt_of_ne hs1_ne with hs1_neg | hs1_pos <;>
    rcases lt_or_gt_of_ne hs2_ne with hs2_neg | hs2_pos
  · -- s1 < 0, s2 < 0 => s3 < 0: chamber (-, -, -)
    have hs3_neg : s3 < 0 := by nlinarith [mul_pos_of_neg_of_neg hs1_neg hs2_neg]
    have hn1_lt : N a b c / M a b c < 1 := by
      have : 0 < 1 - N a b c / M a b c := by
        rw [h1NM1]; exact div_pos (mul_pos_of_neg_of_neg hs2_neg hs3_neg) (mul_pos ht2 ht3)
      linarith
    have hr1_lt : R a b c / M a b c < 1 := by
      have : 0 < 1 - R a b c / M a b c := by
        rw [h1RM1]
        have hnum : 0 < (1 + a) ^ 2 * s2 * s3 := by
          rw [mul_assoc]; exact mul_pos (by positivity) (mul_pos_of_neg_of_neg hs2_neg hs3_neg)
        exact div_pos hnum (mul_pos (mul_pos h1a2 ht2) ht3)
      linarith
    have hn2_lt : N b a c / M a b c < 1 := by
      have : 0 < 1 - N b a c / M a b c := by
        rw [h1NM2]; exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
          (mul_pos (by linarith) (by linarith))
      linarith
    have hr2_lt : R b a c / M a b c < 1 := by
      have : 0 < 1 - R b a c / M a b c := by
        rw [h1RM2]
        have hnum : 0 < (1 + b) ^ 2 * (1 - b + a - c) * (1 - b - a + c) := by
          rw [mul_assoc]; exact mul_pos (by positivity) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        exact div_pos hnum (mul_pos (mul_pos h1b2 (by linarith)) (by linarith))
      linarith
    have hTch : Tch a b c y = Tinv a b c y := by
      unfold Tch; dsimp only
      have h12 : 0 < s1 * s2 := mul_pos_of_neg_of_neg hs1_neg hs2_neg
      have h13 : 0 < s1 * s3 := mul_pos_of_neg_of_neg hs1_neg hs3_neg
      simp [hMnlt, s1, s2, s3, h12, h13]
    rw [hTch]
    unfold Iadj
    simp only [hn1_lt, hn2_lt, hr1_lt, hr2_lt, ↓reduceIte]
    exact chamber_mmm a b c ha hb hc (by linarith) (by linarith) (by linarith) hac hbc y
  · -- s1 < 0, s2 > 0 => s3 > 0: chamber (-, +, +)
    have hs3_pos : 0 < s3 := by nlinarith [mul_neg_of_neg_of_pos hs1_neg hs2_pos]
    have hn1_lt : N a b c / M a b c < 1 := by
      have : 0 < 1 - N a b c / M a b c := by
        rw [h1NM1]; exact div_pos (mul_pos hs2_pos hs3_pos) (mul_pos ht2 ht3)
      linarith
    have hr1_lt : R a b c / M a b c < 1 := by
      have : 0 < 1 - R a b c / M a b c := by
        rw [h1RM1]
        have hnum : 0 < (1 + a) ^ 2 * s2 * s3 := by
          rw [mul_assoc]; exact mul_pos (by positivity) (mul_pos hs2_pos hs3_pos)
        exact div_pos hnum (mul_pos (mul_pos h1a2 ht2) ht3)
      linarith
    have hn2_gt : 1 < N b a c / M a b c := by
      have : 1 - N b a c / M a b c < 0 := by
        rw [h1NM2]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
          (mul_pos (by linarith) (by linarith))
      linarith
    have hr2_gt : 1 < R b a c / M a b c := by
      have : 1 - R b a c / M a b c < 0 := by
        rw [h1RM2]
        have hnum : (1 + b) ^ 2 * (1 - b + a - c) * (1 - b - a + c) < 0 := by
          rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
        exact div_neg_of_neg_of_pos hnum (mul_pos (mul_pos h1b2 (by linarith)) (by linarith))
      linarith
    have hsa := sa_identities a b c ha hb hc ha1 hb1 hac hbc
    obtain ⟨hM', hN1', hR1', hN2', hR2', hC', hA1', hA2', hB1', hB2'⟩ := hsa
    have hbase := chamber_mmm (1 / a) (c / a) (b / a) (by positivity) (by positivity) (by positivity)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by intro h; apply hb1; field_simp [ha.ne'] at h; linarith)
      (by intro h; apply hbc; field_simp [ha.ne'] at h; linarith) y
    rw [hM', hN1', hR1', hN2' hN2_pos.ne', hR2' hR2_pos.ne',
      hC', hA1', hA2', hB1', hB2'] at hbase
    have hdivN2 : M a b c / N b a c / M a b c = 1 / M a b c / (N b a c / M a b c) := by
      field_simp [hM0.ne', hN2_pos.ne']
    have hdivR2 : M a b c / R b a c / M a b c = 1 / M a b c / (R b a c / M a b c) := by
      field_simp [hM0.ne', hR2_pos.ne']
    rw [hdivN2, hdivR2] at hbase
    have hTch : Tch a b c y = -a * Tinv (1 / a) (c / a) (b / a) y := by
      unfold Tch; dsimp only
      have h12 : s1 * s2 < 0 := mul_neg_of_neg_of_pos hs1_neg hs2_pos
      have h13 : s1 * s3 < 0 := mul_neg_of_neg_of_pos hs1_neg hs3_pos
      simp [hMnlt, s1, s2, s3, h12, h13, not_lt.mpr h12.le]
    rw [hTch, ← hbase]
    unfold Iadj
    simp only [hn1_lt, not_lt.mpr hn2_gt.le, hr1_lt, not_lt.mpr hr2_gt.le, ↓reduceIte]
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
    ring
  · -- s1 > 0, s2 < 0 => s3 > 0: chamber (+, -, +)
    have hs3_pos : 0 < s3 := by nlinarith [mul_neg_of_pos_of_neg hs1_pos hs2_neg]
    have hn1_gt : 1 < N a b c / M a b c := by
      have : 1 - N a b c / M a b c < 0 := by
        rw [h1NM1]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hs2_neg hs3_pos) (mul_pos ht2 ht3)
      linarith
    have hr1_gt : 1 < R a b c / M a b c := by
      have : 1 - R a b c / M a b c < 0 := by
        rw [h1RM1]
        have hnum : (1 + a) ^ 2 * s2 * s3 < 0 := by
          rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hs2_neg hs3_pos)
        exact div_neg_of_neg_of_pos hnum (mul_pos (mul_pos h1a2 ht2) ht3)
      linarith
    have hn2_lt : N b a c / M a b c < 1 := by
      have : 0 < 1 - N b a c / M a b c := by
        rw [h1NM2]; exact div_pos (mul_pos (by linarith) (by linarith))
          (mul_pos (by linarith) (by linarith))
      linarith
    have hr2_lt : R b a c / M a b c < 1 := by
      have : 0 < 1 - R b a c / M a b c := by
        rw [h1RM2]
        have hnum : 0 < (1 + b) ^ 2 * (1 - b + a - c) * (1 - b - a + c) := by
          rw [mul_assoc]; exact mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
        exact div_pos hnum (mul_pos (mul_pos h1b2 (by linarith)) (by linarith))
      linarith
    have hsb := sb_identities a b c ha hb hc ha1 hb1 hac hbc
    obtain ⟨hM', hN2', hR2', hN1', hR1', hC', hA1', hA2', hB1', hB2'⟩ := hsb
    have hbase := chamber_mmm (c / b) (1 / b) (a / b) (by positivity) (by positivity) (by positivity)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by intro h; apply hac; field_simp [hb.ne'] at h; linarith)
      (by intro h; apply ha1; field_simp [hb.ne'] at h; linarith) y
    rw [hM', hN1' hN1_pos.ne', hR1' hR1_pos.ne', hN2', hR2',
      hC', hA1', hA2', hB1', hB2'] at hbase
    have hdivN1 : M a b c / N a b c / M a b c = 1 / M a b c / (N a b c / M a b c) := by
      field_simp [hM0.ne', hN1_pos.ne']
    have hdivR1 : M a b c / R a b c / M a b c = 1 / M a b c / (R a b c / M a b c) := by
      field_simp [hM0.ne', hR1_pos.ne']
    rw [hdivN1, hdivR1] at hbase
    have hTch : Tch a b c y = -b * Tinv (c / b) (1 / b) (a / b) y := by
      unfold Tch; dsimp only
      have h12 : s1 * s2 < 0 := mul_neg_of_pos_of_neg hs1_pos hs2_neg
      have h13 : 0 < s1 * s3 := mul_pos hs1_pos hs3_pos
      have h23 : s2 * s3 < 0 := mul_neg_of_neg_of_pos hs2_neg hs3_pos
      simp [hMnlt, s1, s2, s3, h12, h23, not_lt.mpr h12.le, not_lt.mpr h13.le]
    rw [hTch, ← hbase]
    unfold Iadj
    simp only [not_lt.mpr hn1_gt.le, hn2_lt, not_lt.mpr hr1_gt.le, hr2_lt, ↓reduceIte]
    have hb0 : b ≠ 0 := hb.ne'
    field_simp
    ring
  · -- s1 > 0, s2 > 0 => s3 < 0: chamber (+, +, -)
    have hs3_neg : s3 < 0 := by nlinarith [mul_pos hs1_pos hs2_pos]
    have hn1_gt : 1 < N a b c / M a b c := by
      have : 1 - N a b c / M a b c < 0 := by
        rw [h1NM1]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs2_pos hs3_neg) (mul_pos ht2 ht3)
      linarith
    have hr1_gt : 1 < R a b c / M a b c := by
      have : 1 - R a b c / M a b c < 0 := by
        rw [h1RM1]
        have hnum : (1 + a) ^ 2 * s2 * s3 < 0 := by
          rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hs2_pos hs3_neg)
        exact div_neg_of_neg_of_pos hnum (mul_pos (mul_pos h1a2 ht2) ht3)
      linarith
    have hn2_gt : 1 < N b a c / M a b c := by
      have : 1 - N b a c / M a b c < 0 := by
        rw [h1NM2]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
          (mul_pos (by linarith) (by linarith))
      linarith
    have hr2_gt : 1 < R b a c / M a b c := by
      have : 1 - R b a c / M a b c < 0 := by
        rw [h1RM2]
        have hnum : (1 + b) ^ 2 * (1 - b + a - c) * (1 - b - a + c) < 0 := by
          rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        exact div_neg_of_neg_of_pos hnum (mul_pos (mul_pos h1b2 (by linarith)) (by linarith))
      linarith
    have hsc := sc_identities a b c ha hb hc ha1 hb1 hac hbc
    obtain ⟨hM', hN1', hR1', hN2', hR2', hC', hA1', hA2', hB1', hB2'⟩ := hsc
    have hbase := chamber_mmm (b / c) (a / c) (1 / c) (by positivity) (by positivity) (by positivity)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by field_simp; linarith)
      (by intro h; apply hb1; field_simp [hc.ne'] at h; linarith)
      (by intro h; apply ha1; field_simp [hc.ne'] at h; linarith) y
    rw [hM', hN1' hN1_pos.ne', hR1' hR1_pos.ne', hN2' hN2_pos.ne', hR2' hR2_pos.ne',
      hC', hA1', hA2', hB1', hB2'] at hbase
    have hdivN1 : M a b c / N a b c / M a b c = 1 / M a b c / (N a b c / M a b c) := by
      field_simp [hM0.ne', hN1_pos.ne']
    have hdivR1 : M a b c / R a b c / M a b c = 1 / M a b c / (R a b c / M a b c) := by
      field_simp [hM0.ne', hR1_pos.ne']
    have hdivN2 : M a b c / N b a c / M a b c = 1 / M a b c / (N b a c / M a b c) := by
      field_simp [hM0.ne', hN2_pos.ne']
    have hdivR2 : M a b c / R b a c / M a b c = 1 / M a b c / (R b a c / M a b c) := by
      field_simp [hM0.ne', hR2_pos.ne']
    rw [hdivN1, hdivR1, hdivN2, hdivR2] at hbase
    have hTch : Tch a b c y = c * Tinv (b / c) (a / c) (1 / c) y := by
      unfold Tch; dsimp only
      have h12 : 0 < s1 * s2 := mul_pos hs1_pos hs2_pos
      have h13 : s1 * s3 < 0 := mul_neg_of_pos_of_neg hs1_pos hs3_neg
      simp [hMnlt, s1, s2, s3, not_lt.mpr h13.le, not_lt.mpr h12.le]
    rw [hTch, ← hbase]
    unfold Iadj
    simp only [not_lt.mpr hn1_gt.le, not_lt.mpr hn2_gt.le, not_lt.mpr hr1_gt.le,
      not_lt.mpr hr2_gt.le, ↓reduceIte]
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    ring

private theorem all_chambers (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hac : a ≠ c) (hbc : b ≠ c) (hM : M a b c ≠ 1) :
    let m := if M a b c < 1 then M a b c else 1 / M a b c
    let sc := if M a b c < 1 then 1 else 1 / M a b c
    C a b c * P 0 m + A a b c * PV (sc * N a b c) m
      - A b a c * PV (sc * N b a c) m + B a b c * PV (sc * R a b c) m
      - B b a c * PV (sc * R b a c) m = 0 ∧
    ∀ y : ℝ,
      C a b c * I 0 m y + A a b c * Iadj (sc * N a b c) m y
        - A b a c * Iadj (sc * N b a c) m y + B a b c * Iadj (sc * R a b c) m y
        - B b a c * Iadj (sc * R b a c) m y = Tch a b c y := by
  dsimp only
  rcases lt_or_gt_of_ne hM with hMlt | hMgt
  · simp only [hMlt, ↓reduceIte, one_mul]
    obtain ⟨hm, hn1, hn2, hr1, hr2, hy⟩ :=
      chambers_lt_one a b c ha hb hc ha1 hb1 hac hbc hMlt
    refine ⟨?_, hy⟩
    rw [pv_eq_Iadj _ _ hm hn1, pv_eq_Iadj _ _ hm hn2,
      pv_eq_Iadj _ _ hm hr1, pv_eq_Iadj _ _ hm hr2]
    have hpi := hy (π / 2)
    rw [Tch_pi_div_two] at hpi
    exact hpi
  · have hMnlt : ¬ M a b c < 1 := not_lt.mpr hMgt.le
    simp only [hMnlt, ↓reduceIte]
    have hmul_eq : ∀ x : ℝ, 1 / M a b c * x = x / M a b c := fun x => by ring
    simp only [hmul_eq]
    obtain ⟨hm, hn1, hn2, hr1, hr2, hy⟩ :=
      chambers_gt_one a b c ha hb hc ha1 hb1 hac hbc hMgt
    refine ⟨?_, hy⟩
    rw [pv_eq_Iadj _ _ hm hn1, pv_eq_Iadj _ _ hm hn2,
      pv_eq_Iadj _ _ hm hr1, pv_eq_Iadj _ _ hm hr2]
    have hpi := hy (π / 2)
    rw [Tch_pi_div_two] at hpi
    exact hpi

end
end OMA.P_mo_14898_c3

theorem OMA.solution : type_of% @OMA.S_mo_14898_c3.main :=
  ⟨OMA.P_mo_14898_c3.pv_identity, OMA.P_mo_14898_c3.all_chambers⟩
