import OMAStatements.S_mo_209974_c3

/-!
The formal monomial iteration and single-row geometric sum use the
construction of mo-209974-c2. Keeping τ and t variable gives the full
convergence disk and allows a prescribed positive pole with large parameters.
-/

namespace OMA.P_mo_209974_c3

open OMA.S_mo_209974_c3
open Filter Topology

private theorem zero_iter (u : Term) (h : u.c = 0) (n : ℕ) :
    (alpha^[n] u).c = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; simp [alpha, ih]

private theorem iterA (τ : ℂ) (k n : ℕ) :
    alpha^[n] (termA row τ 0 k) =
      ⟨(1 / τ ^ (k + 1)) * k.choose n, (k : ℤ) - n, n⟩ := by
  induction n with
  | zero => simp [termA, row]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [alpha, Int.cast_sub, Int.cast_natCast, Nat.cast_succ]
    congr 1
    · apply (div_eq_iff (by exact_mod_cast Nat.succ_ne_zero n :
          (n : ℂ) + 1 ≠ 0)).2
      by_cases h : n ≤ k
      · have e := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq k n)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at e
        rw [mul_assoc, ← e, mul_assoc]
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < n),
            Nat.choose_eq_zero_of_lt (by omega : k < n + 1)]
        simp
    · omega

private theorem evaluateB (τ t s : ℂ) (m k n : ℕ) :
    evaluate (alpha^[n] (termB 0 τ m k)) t s = 0 := by
  have h := zero_iter (termB 0 τ m k) (by simp [termB]) n
  simp [evaluate, h]

private theorem evaluateA (τ t s : ℂ) (ht : t ≠ 0) (m k n : ℕ) :
    evaluate (alpha^[n] (termA row τ m k)) t s =
      if m = 0 then ((1 / τ ^ (k + 1)) * t ^ k) * k.choose n * (s / t) ^ n
      else 0 := by
  by_cases hm : m = 0
  · subst m
    simp only [if_true, iterA, evaluate, zpow_sub₀ ht, zpow_natCast, div_pow]
    ring
  · have h := zero_iter (termA row τ m k) (by simp [termA, row, hm]) n
    simp [hm, evaluate, h]

private theorem inner (τ t s : ℂ) (ht : t ≠ 0) (m k : ℕ) :
    HasSum (fun n => (1 : ℂ) * evaluate (alpha^[n] (termA row τ m k)) t s)
      (if m = 0 then τ⁻¹ * ((t + s) / τ) ^ k else 0) := by
  by_cases hm : m = 0
  · simp only [evaluateA τ t s ht, if_pos hm, one_mul]
    have hpoly : HasSum (fun n : ℕ => (k.choose n : ℂ) * (s / t) ^ n)
        ((s / t + 1) ^ k) := by
      rw [add_pow]
      apply (hasSum_sum_of_ne_finset_zero (s := Finset.range (k + 1)) ?_).trans_eq
      · apply congrArg nhds
        apply Finset.sum_congr rfl
        intro n _
        rw [one_pow]
        ring
      · intro n hn
        simp only [Finset.mem_range] at hn
        simp [Nat.choose_eq_zero_of_lt (by omega : k < n)]
    have h := hpoly.mul_left ((1 / τ ^ (k + 1)) * t ^ k)
    have he : (1 / τ ^ (k + 1) * t ^ k) * (s / t + 1) ^ k =
        τ⁻¹ * ((t + s) / τ) ^ k := by
      rw [show s / t + 1 = (t + s) / t by field_simp; ring,
        div_pow, div_pow, pow_succ]
      have htk : t ^ k ≠ 0 := pow_ne_zero _ ht
      calc
        (1 / (τ ^ k * τ) * t ^ k) * ((t + s) ^ k / t ^ k) =
            (τ⁻¹ * ((t + s) ^ k / τ ^ k)) * (t ^ k * (t ^ k)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ htk, mul_one]
    rw [he] at h
    exact h.congr_fun fun n => by ring
  · simp [evaluateA τ t s ht, hm]

private theorem double_row {c x v : ℂ} (hc : c ≠ 0) :
    DoubleSum (fun m k => if m = 0 then c * x ^ k else 0) v ↔
      ‖x‖ < 1 ∧ v = c * (1 - x)⁻¹ := by
  have row_sum {w : ℂ} (h : HasSum (fun k : ℕ => c * x ^ k) w) (m : ℕ) :
      HasSum (fun k => if m = 0 then c * x ^ k else 0)
        (if m = 0 then w else 0) := by
    by_cases hm : m = 0
    · simpa [hm] using h
    · simp [hm]
  constructor
  · rintro ⟨r, hr, hv⟩
    have h : HasSum (fun k : ℕ => c * x ^ k) (r 0) := by simpa using hr 0
    have hgeom : Summable (fun k : ℕ => x ^ k) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using
        (h.mul_left c⁻¹).summable
    have hx := summable_geometric_iff_norm_lt_one.mp hgeom
    refine ⟨hx, hv.unique ?_⟩
    exact (hasSum_ite_eq (0 : ℕ) (c * (1 - x)⁻¹)).congr_fun fun m =>
      (hr m).unique (row_sum ((hasSum_geometric_of_norm_lt_one hx).mul_left c) m)
  · rintro ⟨hx, rfl⟩
    exact ⟨_, row_sum ((hasSum_geometric_of_norm_lt_one hx).mul_left c),
      hasSum_ite_eq (0 : ℕ) (c * (1 - x)⁻¹)⟩

private theorem sum_formula {τ z : ℂ} (hτ : τ ≠ 0) (hz : ‖z / τ‖ < 1) :
    τ⁻¹ * (1 - z / τ)⁻¹ = (τ - z)⁻¹ := by
  have hsub : τ - z ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [← he, div_self hτ, norm_one] at hz
    exact (lt_irrefl (1 : ℝ)) hz
  have he : 1 - z / τ = (τ - z) / τ := by field_simp
  rw [he, inv_div]
  field_simp

private theorem input (τ t s : ℂ) (hτ : τ ≠ 0) (ht : t ≠ 0)
    (h : ‖t / τ‖ < 1) : InputSum row 0 τ t s (τ - t)⁻¹ := by
  have he (m k : ℕ) : evaluate (termA row τ m k) t s +
      evaluate (termB 0 τ m k) t s =
      if m = 0 then τ⁻¹ * (t / τ) ^ k else 0 := by
    have hA := evaluateA τ t s ht m k 0
    have hB := evaluateB τ t s m k 0
    simp only [Function.iterate_zero, id_eq, Nat.choose_zero_right, Nat.cast_one,
      mul_one, pow_zero] at hA hB
    rw [hB, add_zero, hA]
    split
    · rw [pow_succ, div_pow]
      ring
    · rfl
  unfold InputSum
  simp only [he]
  exact (double_row (inv_ne_zero hτ)).mpr ⟨h, (sum_formula hτ h).symm⟩

private theorem gamma (τ t s v : ℂ) (hτ : τ ≠ 0) (ht : t ≠ 0) :
    GammaSum (fun _ => 1) row 0 τ t s v ↔
      ‖(t + s) / τ‖ < 1 ∧ v = continuation τ t s := by
  have zeroB (b : ℂ) : ActionSum (fun _ => 1) (termB 0 τ) t s b ↔ b = 0 := by
    have hz (m k : ℕ) : HasSum
        (fun n => (1 : ℂ) * evaluate (alpha^[n] (termB 0 τ m k)) t s) 0 := by
      simp [evaluateB]
    constructor
    · rintro ⟨r, hr, w, hw, hb⟩
      have h : ∀ m k, r m k = 0 := fun m k => (hr m k).unique (hz m k)
      have h' : ∀ m, w m = 0 := fun m =>
        (hw m).unique (hasSum_zero.congr_fun fun k => h m k)
      exact hb.unique (hasSum_zero.congr_fun fun m => h' m)
    · rintro rfl
      exact ⟨0, hz, 0, fun _ => hasSum_zero, hasSum_zero⟩
  have formula (h : ‖(t + s) / τ‖ < 1) :
      τ⁻¹ * (1 - (t + s) / τ)⁻¹ = continuation τ t s := by
    rw [sum_formula hτ h, continuation, show τ - (t + s) = τ - t - s by ring]
  constructor
  · rintro ⟨A, B, ⟨r, hr, hA⟩, hB, rfl⟩
    have he : r = fun m k => if m = 0 then τ⁻¹ * ((t + s) / τ) ^ k else 0 := by
      funext m k
      exact (hr m k).unique (inner τ t s ht m k)
    rw [he, double_row (inv_ne_zero hτ)] at hA
    rw [(zeroB B).mp hB, add_zero, hA.2, formula hA.1]
    exact ⟨hA.1, rfl⟩
  · rintro ⟨h, rfl⟩
    refine ⟨_, 0, ⟨_, inner τ t s ht, ?_⟩, (zeroB 0).mpr rfl, add_zero _⟩
    exact (double_row (inv_ne_zero hτ)).mpr ⟨h, (formula h).symm⟩

private theorem simple_pole (τ t : ℂ) :
    Tendsto (fun s => (s - (τ - t)) * continuation τ t s)
      (𝓝[≠] (τ - t)) (𝓝 (-1)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({τ - t}ᶜ : Set ℂ))] with s hs
  have hn : τ - t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  rw [continuation, show s - (τ - t) = -(τ - t - s) by ring, neg_mul,
    mul_inv_cancel₀ hn]

private theorem large (M p : ℝ) (hp : 0 < p) :
    ∃ τ t : ℝ, M < τ ∧ M < t ∧ 0 < τ ∧ 0 < t ∧
      τ - t = p ∧ ‖(t : ℂ) / (τ : ℂ)‖ < 1 ∧ ‖(p : ℂ) / (t : ℂ)‖ < 1 := by
  let t := max M p + 1
  have hMt : M < t := lt_of_le_of_lt (le_max_left M p) (by dsimp [t]; linarith)
  have hpt : p < t := lt_of_le_of_lt (le_max_right M p) (by dsimp [t]; linarith)
  have ht := hp.trans hpt
  have hτ : 0 < t + p := add_pos ht hp
  refine ⟨t + p, t, by linarith, hMt, hτ, ht, by ring, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg hτ.le]
    exact (div_lt_one hτ).mpr (by linarith)
  · rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg ht.le]
    exact (div_lt_one ht).mpr hpt

end OMA.P_mo_209974_c3

open OMA.S_mo_209974_c3 OMA.P_mo_209974_c3

theorem OMA.solution : type_of% @OMA.S_mo_209974_c3.main := by
  refine ⟨?_, ?_, ?_, large⟩
  · intro z hz
    simpa [Γ] using hasSum_geometric_of_norm_lt_one hz
  · intro z hz
    exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr hz.symm)
  · intro τ t hτ ht h
    refine ⟨fun _ _ => analyticAt_const, fun s => input τ t s hτ ht h,
      fun s v => gamma τ t s v hτ ht, ?_, simple_pole τ t⟩
    intro s hs
    exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr hs.symm)
