import OMAStatements.S_oeis_a098301_c2

open OMA.S_oeis_a098301_c2

private def pell : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (2 * (pell n).1 + 3 * (pell n).2, (pell n).1 + 2 * (pell n).2)

private abbrev X (n : ℕ) := (pell n).1
private abbrev Y (n : ℕ) := (pell n).2

private theorem step (n : ℕ) :
    X (n + 1) = 2 * X n + 3 * Y n ∧ Y (n + 1) = X n + 2 * Y n :=
  ⟨rfl, rfl⟩

private theorem step2 (n : ℕ) :
    X (n + 2) = 7 * X n + 12 * Y n ∧ Y (n + 2) = 4 * X n + 7 * Y n := by
  obtain ⟨h, g⟩ := step n
  obtain ⟨h', g'⟩ : X (n + 2) = 2 * X (n + 1) + 3 * Y (n + 1) ∧
      Y (n + 2) = X (n + 1) + 2 * Y (n + 1) := step (n + 1)
  constructor <;> omega

private theorem pos (n : ℕ) : 1 ≤ X n ∧ 0 ≤ Y n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hx, hy⟩ := ih
    obtain ⟨h, g⟩ := step n
    constructor <;> omega

private theorem norm (n : ℕ) : X n ^ 2 - 3 * Y n ^ 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h, g⟩ := step n
    change X (n + 1) ^ 2 - 3 * Y (n + 1) ^ 2 = 1
    rw [h, g]
    linear_combination ih

private theorem complete (x y : ℤ) (hx : 1 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 - 3 * y ^ 2 = 1) : ∃ n, X n = x ∧ Y n = y := by
  by_cases hy0 : y = 0
  · have hx0 : x = 1 := by nlinarith
    exact ⟨0, hx0.symm, hy0.symm⟩
  · have hxy : y < x := by
      by_contra! hn
      have hh := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ y + x by omega)
      nlinarith [sq_nonneg y]
    have hxy' : x ≤ 2 * y := by
      by_contra! hn
      have hh := mul_pos (show 0 < x - 2 * y by omega)
        (show 0 < x + 2 * y by omega)
      have hg := mul_nonneg (show 0 ≤ y - 1 by omega) (show 0 ≤ y + 1 by omega)
      nlinarith
    have hp : 1 ≤ 2 * x - 3 * y := by
      by_contra! hn
      have hh := mul_nonneg (show 0 ≤ 3 * y - 2 * x by omega)
        (show 0 ≤ 3 * y + 2 * x by omega)
      nlinarith [sq_nonneg y]
    have hq : 0 ≤ 2 * y - x := by omega
    have hn : (2 * x - 3 * y) ^ 2 - 3 * (2 * y - x) ^ 2 = 1 := by
      linear_combination h
    have hd : (2 * y - x).toNat < y.toNat := by omega
    obtain ⟨n, hn1, hn2⟩ := complete (2 * x - 3 * y) (2 * y - x) hp hq hn
    obtain ⟨h1, h2⟩ := step n
    exact ⟨n + 1, by omega, by omega⟩
termination_by y.toNat

private theorem xmono : StrictMono X := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨hx, hy⟩ := pos n
  obtain ⟨h, _⟩ := step n
  omega

private theorem xmod (n : ℕ) : X n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h, _⟩ := step n
    change X (n + 1) % 3 = _
    split at ih <;> split <;> omega

private theorem parity (n : ℕ) :
    X (2 * n) % 2 = 1 ∧ Y (2 * n) % 4 = 0 ∧ Y (2 * n + 1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h, g⟩ := step2 (2 * n)
    have ho : Y (2 * n + 3) = 4 * X (2 * n + 1) + 7 * Y (2 * n + 1) :=
      (step2 (2 * n + 1)).2
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
      show 2 * (n + 1) = 2 * n + 2 by omega]
    obtain ⟨hx, hy, hz⟩ := ih
    omega

private theorem add (n m : ℕ) :
    X (n + m) = X n * X m + 3 * Y n * Y m ∧
    Y (n + m) = X n * Y m + Y n * X m := by
  induction m with
  | zero =>
    change X n = X n * 1 + 3 * Y n * 0 ∧ Y n = X n * 0 + Y n * 1
    constructor <;> ring
  | succ m ih =>
    obtain ⟨h, g⟩ := step m
    obtain ⟨h', g'⟩ := step (n + m)
    change X (n + m + 1) = _ ∧ Y (n + m + 1) = _
    rw [h', g', ih.1, ih.2, h, g]
    constructor <;> ring

private theorem twice (n : ℕ) : X (2 * n) = 2 * X n ^ 2 - 1 := by
  have ha := (add n n).1
  rw [show n + n = 2 * n by omega] at ha
  nlinarith [norm n]

private theorem cheb (n : ℕ) :
    (Polynomial.Chebyshev.T ℤ (n : ℤ)).eval 7 = X (2 * n) := by
  induction n using Nat.twoStepInduction with
  | zero => change _ = (1 : ℤ); norm_num
  | one => change _ = (7 : ℤ); norm_num
  | more n ih0 ih1 =>
    push_cast at *
    rw [Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, ih0, ih1]
    obtain ⟨h0, g0⟩ := step2 (2 * n)
    obtain ⟨h1, g1⟩ : X (2 * n + 4) = 7 * X (2 * n + 2) + 12 * Y (2 * n + 2) ∧
        Y (2 * n + 4) = 4 * X (2 * n + 2) + 7 * Y (2 * n + 2) := step2 (2 * n + 2)
    rw [show 2 * (n + 2) = 2 * n + 4 by omega]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    omega

private theorem nth_of_enum {p : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f)
    (hr : ∀ k, p k ↔ ∃ i, f i = k) (n : ℕ) : Nat.nth p n = f n := by
  have h : Set.ofPred p = Set.range f := Set.ext hr
  have hi : (Set.ofPred p).Infinite := h ▸ Set.infinite_range_of_injective hf.injective
  exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f
    (fun k hk => by
      obtain ⟨i, rfl⟩ := (hr k).1 hk
      exact ⟨i, fun hh => (hi hh).elim, rfl⟩)
    (fun k _ => (hr _).2 ⟨k, rfl⟩)
    (hf.strictMonoOn _) (fun hh => (hi hh).elim)).symm

private def stdIndex (i : ℕ) : ℕ := ((X (2 * i) - 1) / 2).toNat
private def stdValue (i : ℕ) : ℕ := (Y (2 * i) / 4).toNat

private theorem stdScale (i : ℕ) :
    X (2 * i) = 2 * (stdIndex i : ℤ) + 1 ∧ Y (2 * i) = 4 * (stdValue i : ℤ) := by
  obtain ⟨hx, hy⟩ := pos (2 * i)
  obtain ⟨px, py, _⟩ := parity i
  unfold stdIndex stdValue
  omega

private theorem stdProd (i : ℕ) : stdIndex i * (stdIndex i + 1) = 12 * (stdValue i * stdValue i) := by
  have h := norm (2 * i)
  rw [(stdScale i).1, (stdScale i).2] at h
  have he : (stdIndex i : ℤ) * (stdIndex i + 1) = 12 * ((stdValue i : ℤ) * stdValue i) := by
    nlinarith
  exact_mod_cast he

private theorem stdNth (i : ℕ) : Nat.nth IsA007654 i = stdIndex i := by
  refine nth_of_enum (fun j k hjk => ?_) (fun k => ?_) i
  · have hm := xmono (show 2 * j < 2 * k by omega)
    have h := (stdScale j).1
    have g := (stdScale k).1
    omega
  · constructor
    · rintro ⟨hd, s, hs⟩
      have hp : k * (k + 1) = 12 * (s * s) := by omega
      have hpz : (k : ℤ) * (k + 1) = 12 * ((s : ℤ) * s) := by exact_mod_cast hp
      obtain ⟨j, h, g⟩ := complete (2 * (k : ℤ) + 1) (4 * (s : ℤ)) (by omega)
        (by omega) (by nlinarith)
      have je : j % 2 = 0 := by
        by_contra! hj
        obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
        have ho := (parity m).2.2
        omega
      obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      exact ⟨m, by have he := (stdScale m).1; omega⟩
    · rintro ⟨j, rfl⟩
      rw [IsA007654, stdProd]
      constructor
      · exact ⟨_, rfl⟩
      · exact ⟨stdValue j, by omega⟩

private def octIndex (i : ℕ) : ℕ := ((X (2 * i + 1) + 1) / 3).toNat

private theorem octScale (i : ℕ) : X (2 * i + 1) = 3 * (octIndex i : ℤ) - 1 := by
  have hx := (pos (2 * i + 1)).1
  have hm := xmod (2 * i + 1)
  have he : (2 * i + 1) % 2 ≠ 0 := by omega
  rw [if_neg he] at hm
  unfold octIndex
  omega

private theorem octNth (i : ℕ) : Nat.nth IsA046184 i = octIndex i := by
  refine nth_of_enum (fun j k hjk => ?_) (fun k => ?_) i
  · have hm := xmono (show 2 * j + 1 < 2 * k + 1 by omega)
    have h := octScale j
    have g := octScale k
    omega
  · constructor
    · rintro ⟨hk, s, hs⟩
      have hsub : 2 ≤ 3 * k := by omega
      have hz : (k : ℤ) * (3 * k - 2) = (s : ℤ) * s := by
        exact_mod_cast hs
      obtain ⟨j, h, g⟩ := complete (3 * (k : ℤ) - 1) s (by omega) (by omega)
        (by nlinarith)
      have hm := xmod j
      have hj : j % 2 ≠ 0 := by
        intro he
        rw [if_pos he] at hm
        omega
      obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
      exact ⟨m, by have he := octScale m; omega⟩
    · rintro ⟨j, rfl⟩
      have hx := (pos (2 * j + 1)).1
      have hy := (pos (2 * j + 1)).2
      have h := octScale j
      have hk : 1 ≤ octIndex j := by omega
      refine ⟨hk, (Y (2 * j + 1)).toNat, ?_⟩
      have hsub : 2 ≤ 3 * octIndex j := by omega
      have hz : (octIndex j : ℤ) * (3 * octIndex j - 2) =
          ((Y (2 * j + 1)).toNat : ℤ) * (Y (2 * j + 1)).toNat := by
        rw [Int.toNat_of_nonneg hy]
        have hn := norm (2 * j + 1)
        rw [h] at hn
        nlinarith
      exact_mod_cast hz

private def squareIndex : ℕ → ℕ
  | 0 => 0
  | j + 1 => (X j).toNat * (X j).toNat

private theorem squareCast (j : ℕ) : (squareIndex (j + 1) : ℤ) = X j ^ 2 := by
  simp [squareIndex, Int.toNat_of_nonneg (show 0 ≤ X j by have := (pos j).1; omega), pow_two]

private theorem squareNth (i : ℕ) : Nat.nth IsA055793 i = squareIndex i := by
  refine nth_of_enum (strictMono_nat_of_lt_succ (fun j => ?_)) (fun k => ?_) i
  · cases j with
    | zero => decide
    | succ j =>
      have h : X j < X (j + 1) := xmono (Nat.lt_succ_self j)
      have hp := (pos j).1
      have hh := mul_pos (show 0 < X (j + 1) - X j by omega)
        (show 0 < X (j + 1) + X j by omega)
      have hh' : (squareIndex (j + 1) : ℤ) < (squareIndex (j + 1 + 1) : ℤ) := by
        rw [squareCast, squareCast]
        nlinarith
      exact_mod_cast hh'
  · constructor
    · rintro ⟨⟨x, rfl⟩, y, hy⟩
      by_cases hx : x = 0
      · exact ⟨0, by simp [hx, squareIndex]⟩
      have hrem : (x * x) % 3 = 1 := by
        have ha : x % 3 < 3 := Nat.mod_lt _ (by decide)
        have hb : (x * x) % 3 < 3 := Nat.mod_lt _ (by decide)
        have hc : (x * x) % 3 ≠ 2 := by
          rw [Nat.mul_mod x x 3]
          interval_cases (x % 3) <;> decide
        have hd : (x * x) % 3 ≠ 0 := by
          intro hh
          have he : x * x = 3 * (y * y) := by omega
          have hy0 : y ≠ 0 := by
            intro hy0
            rw [hy0] at he
            simp [hx] at he
          have hz : (x : ℚ) * x = 3 * ((y : ℚ) * y) := by exact_mod_cast he
          have hs : IsSquare ((3 : ℕ) : ℚ) := by
            refine ⟨(x : ℚ) / y, ?_⟩
            have hn : (y : ℚ) ≠ 0 := by exact_mod_cast hy0
            field_simp [hn]
            norm_num [pow_two]
            linear_combination -hz
          exact (show Nat.Prime 3 by decide).not_isSquare (Rat.isSquare_natCast_iff.mp hs)
        omega
      have hp : x * x = 3 * (y * y) + 1 := by omega
      have hz : (x : ℤ) * x = 3 * ((y : ℤ) * y) + 1 := by exact_mod_cast hp
      obtain ⟨j, h, g⟩ := complete x y (by omega) (by omega) (by nlinarith)
      refine ⟨j + 1, ?_⟩
      have hc := squareCast j
      rw [h, pow_two] at hc
      exact_mod_cast hc
    · rintro ⟨j, rfl⟩
      cases j with
      | zero => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
      | succ j =>
        have hy := (pos j).2
        have h := norm j
        have hh : squareIndex (j + 1) = 3 * ((Y j).toNat * (Y j).toNat) + 1 := by
          have hz : (squareIndex (j + 1) : ℤ) =
              3 * (((Y j).toNat : ℤ) * (Y j).toNat) + 1 := by
            rw [squareCast, Int.toNat_of_nonneg hy]
            nlinarith
          exact_mod_cast hz
        exact ⟨⟨(X j).toNat, rfl⟩, ⟨(Y j).toNat, by omega⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a098301_c2.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  unfold A007655 A007654 A046184 A055793 a
  rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega,
    show j + 1 + 2 - 1 = j + 1 + 1 by omega, stdNth, octNth, squareNth, stdProd]
  have hd : (12 * (stdValue (j + 1) * stdValue (j + 1))) / 12 =
      stdValue (j + 1) * stdValue (j + 1) := by omega
  rw [hd, Nat.sqrt_eq, squareCast, cheb]
  have h := (stdScale (j + 1)).2
  have g := octScale j
  have d := twice (j + 1)
  have hp := (stdScale (j + 1)).1
  have hm := xmod (2 * (j + 1))
  rw [if_pos (by omega : (2 * (j + 1)) % 2 = 0)] at hm
  have e := step (2 * j + 1)
  have hi : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
  rw [hi] at e
  obtain ⟨e1, e2⟩ := e
  omega
