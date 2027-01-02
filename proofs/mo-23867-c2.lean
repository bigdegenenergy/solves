import OMAStatements.S_mo_23867_c2

open OMA.S_mo_23867_c2
open Finset Filter Real

namespace OMA.P_mo_23867_c2

theorem log_prime_prod {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    log ((∏ p ∈ s, p : ℕ) : ℝ) = ∑ p ∈ s, log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  exact fun p hp ↦ by exact_mod_cast (hs p hp).ne_zero

theorem sum_between {s : Finset ℕ} (f : ℕ → ℝ) (b B : ℝ) (hbpos : 0 < b)
    (hb : b ≤ ∑ p ∈ s, f p) (hB : ∀ p ∈ s, f p ≤ B) :
    ∃ t ⊆ s, b ≤ ∑ p ∈ t, f p ∧ ∑ p ∈ t, f p ≤ b + B := by
  induction s using Finset.induction_on with
  | empty =>
    simp at hb
    linarith
  | @insert p s hp ih =>
    by_cases h : b ≤ ∑ q ∈ s, f q
    · obtain ⟨t, ht, h₁, h₂⟩ := ih h (fun q hq ↦ hB q (mem_insert_of_mem hq))
      exact ⟨t, ht.trans (subset_insert p s), h₁, h₂⟩
    · refine ⟨insert p s, Subset.rfl, hb, ?_⟩
      rw [sum_insert hp]
      linarith [hB p (mem_insert_self p s)]

theorem log_four : log (4 : ℝ) = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num

theorem theta_lower : ∀ᶠ x : ℝ in atTop, x * log 2 / 2 ≤ Chebyshev.theta x := by
  have h₂ : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).def
    (show 0 < log (2 : ℝ) / 16 by positivity)
  filter_upwards [eventually_ge_atTop (16 : ℝ), hsmall] with x hx h
  have hx₁ : 1 ≤ x := by linarith
  have hs : 0 ≤ √x := sqrt_nonneg _
  have hlog : log x ≤ log 2 / 16 * √x := by
    simp only [← sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg hs] at h
    exact (le_abs_self _).trans h
  have hsx : √x ≤ x := sqrt_le_self_iff.mpr (Or.inr hx₁)
  have h₁ := hlog.trans (mul_le_mul_of_nonneg_left hsx (by positivity : 0 ≤ log (2 : ℝ) / 16))
  have he := mul_le_mul_of_nonneg_left hlog hs
  rw [mul_comm (log 2 / 16) (√x), ← mul_assoc, ← pow_two, sq_sqrt (by linarith)] at he
  have hlog' : log (x + 2) ≤ 2 * log 2 + log x := by
    rw [← log_four, ← log_mul (by norm_num) (by linarith : x ≠ 0)]
    exact log_le_log (by linarith) (by linarith)
  linarith [Chebyshev.theta_ge' hx₁, mul_le_mul_of_nonneg_right hx h₂.le]

theorem witnesses (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N : ℕ, M < N ∧ Squarefree N ∧
      (∀ p ∈ N.primeFactors, c * log N ≤ p) ∧
      log N / log (log N) * (1 - C / log (log N)) ≤ N.primeFactors.card := by
  classical
  have h₂ : 0 < log (2 : ℝ) := log_pos (by norm_num)
  let a := min (log (2 : ℝ) / 4) (1 / (16 * c))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have ha₁ : a ≤ log 2 / 4 := min_le_left _ _
  have ha₂ : a * (16 * c) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let C := |log (1 / a)| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun M ↦ ?_⟩
  obtain ⟨x, hθ, hxM, hxa, hsmall⟩ := (theta_lower.and
    ((eventually_gt_atTop (8 * (M : ℝ))).and ((eventually_gt_atTop (1 / a)).and
    (Real.isLittleO_log_id_atTop.def ha)))).exists
  have hx : 0 < x := hxM.trans_le' (by positivity)
  have hax : 1 < a * x := by
    have := (div_lt_iff₀ ha).mp hxa
    rwa [mul_comm] at this
  have hxlog : log x ≤ a * x := by
    simpa [Real.norm_eq_abs, abs_of_pos hx] using (le_abs_self (log x)).trans hsmall
  let s := Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊x / 8⌋₊
  have hmem (p : ℕ) (hp : p ∈ s) : p.Prime ∧ x / 8 < (p : ℝ) ∧ (p : ℝ) ≤ x := by
    obtain ⟨hp, hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hpx, hpp⟩ := Nat.mem_primesLE.mp hp
    refine ⟨hpp, (Nat.floor_lt (by positivity)).mp ?_, (Nat.le_floor_iff hx.le).mp hpx⟩
    exact lt_of_not_ge fun h ↦ hnot (Nat.mem_primesLE.mpr ⟨h, hpp⟩)
  have hsum : a * x ≤ ∑ p ∈ s, log (p : ℝ) := by
    dsimp [s]
    rw [sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono (by linarith)))]
    rw [← Chebyshev.theta_eq_sum_primesLE, ← Chebyshev.theta_eq_sum_primesLE]
    have hu := Chebyshev.theta_le_log4_mul_x (x := x / 8) (by positivity)
    rw [log_four] at hu
    linarith [mul_le_mul_of_nonneg_right ha₁ hx.le]
  obtain ⟨t, ht, hlow, hhigh⟩ := sum_between (fun p ↦ log (p : ℝ)) (a * x) (log x) (by positivity) hsum
    (fun p hp ↦ log_le_log (by exact_mod_cast (hmem p hp).1.pos) (hmem p hp).2.2)
  have hprime : ∀ p ∈ t, Nat.Prime p := fun p hp ↦ (hmem p (ht hp)).1
  let N := ∏ p ∈ t, p
  have hN : 0 < N := Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  have hf : N.primeFactors = t := Nat.primeFactors_prod hprime
  have hlog : log (N : ℝ) = ∑ p ∈ t, log (p : ℝ) := log_prime_prod hprime
  have hlogN : 1 < log (N : ℝ) := hax.trans_le (hlog ▸ hlow)
  have hlarge : M < N := by
    have hne : t.Nonempty := by
      by_contra! h
      rw [h] at hlow
      simp at hlow
      linarith
    obtain ⟨p, hp⟩ := hne
    have hMp : (M : ℝ) < p := by linarith [(hmem p (ht hp)).2.1]
    exact (show M < p by exact_mod_cast hMp).trans_le
      (Nat.le_of_dvd hN (dvd_prod_of_mem (fun q : ℕ ↦ q) hp))
  refine ⟨N, hlarge, ?_, ?_, ?_⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_)
      (fun p hp ↦ (hprime p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq)
  · rw [hf]
    intro p hp
    have hu : log (N : ℝ) ≤ 2 * (a * x) := by linarith
    have hb := mul_le_mul_of_nonneg_left hu hc.le
    have haxc := mul_le_mul_of_nonneg_right ha₂ hx.le
    linarith [(hmem p (ht hp)).2.1]
  · rw [hf]
    let l := log (log (N : ℝ))
    have hl : 0 < l := log_pos hlogN
    have hxl : log x ≤ l + C := by
      have he : x = (1 / a) * (a * x) := by field_simp
      have hh : log x = log (1 / a) + log (a * x) := by
        conv_lhs => rw [he]
        exact log_mul (by positivity) (by positivity)
      have hm := log_le_log (show 0 < a * x by positivity) (hlog ▸ hlow)
      dsimp [l, C]
      linarith [le_abs_self (log (1 / a))]
    have hs' : log (N : ℝ) ≤ (t.card : ℝ) * (l + C) := by
      rw [hlog, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun p hp ↦
        (log_le_log (by exact_mod_cast (hprime p hp).pos) (hmem p (ht hp)).2.2).trans hxl
    change log (N : ℝ) / l * (1 - C / l) ≤ (t.card : ℝ)
    calc
      _ ≤ log (N : ℝ) / l * (l / (l + C)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (le_div_iff₀ (by positivity : 0 < l + C)).mpr
        apply (le_of_mul_le_mul_right ?_ hl)
        field_simp
        nlinarith [sq_nonneg C]
      _ = log (N : ℝ) / (l + C) := by field_simp
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hs'

end OMA.P_mo_23867_c2

open OMA.P_mo_23867_c2

theorem OMA.solution : type_of% @OMA.S_mo_23867_c2.main := by
  constructor
  · intro N k hN hk
    calc
      k ^ N.primeFactors.card = ∏ _ ∈ N.primeFactors, k := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod' hk
      _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  · intro c hc
    refine ⟨?_, witnesses c hc⟩
    intro N hN hrough
    have hpos : 0 < N := by
      by_contra! h
      interval_cases N
      norm_num at hN
    have hprime : ∀ p ∈ N.primeFactors, Nat.Prime p := fun _ ↦ Nat.prime_of_mem_primeFactors
    have hprod : 0 < ∏ p ∈ N.primeFactors, p := Finset.prod_pos fun p hp ↦ (hprime p hp).pos
    apply (le_div_iff₀ (log_pos hN)).mpr
    calc
      _ = ∑ _ ∈ N.primeFactors, log (c * log N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ N.primeFactors, log (p : ℝ) :=
        sum_le_sum fun p hp ↦ log_le_log (by linarith) (hrough p hp)
      _ ≤ log (N : ℝ) := by
        rw [← log_prime_prod hprime]
        exact log_le_log (by exact_mod_cast hprod) (by
          exact_mod_cast Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd N))
