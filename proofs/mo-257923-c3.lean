import OMAStatements.S_mo_257923_c3

namespace OMA.P_mo_257923_c3

open OMA.S_mo_257923_c3 Filter LSeries

private def tailCoeff (a : ℕ → ℂ) (n k : ℕ) : ℂ :=
  if n < k then a k else 0

private theorem term_tail (a : ℕ → ℂ) (n k : ℕ) (s : ℂ) :
    term (tailCoeff a n) s k = if n < k then term a s k else 0 := by
  by_cases h : n < k <;> by_cases h₀ : k = 0 <;> simp [term, tailCoeff, h, h₀]

private theorem tail_summable {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s) (n : ℕ) :
    LSeriesSummable (tailCoeff a n) s := by
  refine (ha.indicator {k | n < k}).congr fun k => ?_
  simp [term_tail, Set.indicator]

private theorem tail_step {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s) (n : ℕ) :
    LSeries (tailCoeff a n) s =
      a (n + 1) / ((n : ℂ) + 1) ^ s + LSeries (tailCoeff a (n + 1)) s := by
  unfold LSeries
  rw [(tail_summable ha n).tsum_eq_add_tsum_ite (n + 1)]
  congr 1
  · simp [tailCoeff, Nat.cast_add]
  · apply tsum_congr
    intro k
    rw [term_tail, term_tail]
    by_cases h : k = n + 1
    · subst k
      simp
    · have hh : n < k ↔ n + 1 < k := by omega
      simp [h, hh]

private theorem recover_eq (a : ℕ → ℂ) (G : ℝ → ℂ)
    (hG : G =ᶠ[atTop] fun x => LSeries a (x : ℂ))
    (σ : ℝ) (ha : LSeriesSummable a (σ : ℂ)) :
    recover (a 0) G = a := by
  have hlimit (n : ℕ) :
      Tendsto (fun x : ℝ => ((n : ℂ) + 1) ^ (x : ℂ) * LSeries (tailCoeff a n) x)
        atTop (nhds (a (n + 1))) := by
    have hab : abscissaOfAbsConv (tailCoeff a n) < ⊤ :=
      (tail_summable ha n).abscissaOfAbsConv_le.trans_lt (by simp)
    simpa [tailCoeff] using
      (LSeries.tendsto_cpow_mul_atTop
        (f := tailCoeff a n) (n := n) (fun k hk => by simp [tailCoeff, not_lt.mpr hk]) hab)
  have hall (n : ℕ) :
      remainder G n =ᶠ[atTop] (fun x : ℝ => LSeries (tailCoeff a n) (x : ℂ)) ∧
        recover (a 0) G (n + 1) = a (n + 1) := by
    have build (n : ℕ)
        (hr : remainder G n =ᶠ[atTop] fun x : ℝ => LSeries (tailCoeff a n) (x : ℂ)) :
        recover (a 0) G (n + 1) = a (n + 1) := by
      have he : (fun x : ℝ => ((n : ℂ) + 1) ^ (x : ℂ) * LSeries (tailCoeff a n) x)
          =ᶠ[atTop] (fun x : ℝ => ((n : ℂ) + 1) ^ (x : ℂ) * remainder G n x) := by
        filter_upwards [hr] with x hx
        rw [hx]
      exact ((hlimit n).congr' he).limUnder_eq
    induction n with
    | zero =>
        have hr : remainder G 0 =ᶠ[atTop] fun x : ℝ => LSeries (tailCoeff a 0) (x : ℂ) := by
          filter_upwards [hG] with x hx
          exact hx.trans (LSeries_congr (fun hk => by simp [tailCoeff, Nat.pos_of_ne_zero hk]) _).symm
        exact ⟨hr, build 0 hr⟩
    | succ n ih =>
        have hr : remainder G (n + 1) =ᶠ[atTop]
            fun x : ℝ => LSeries (tailCoeff a (n + 1)) (x : ℂ) := by
          filter_upwards [ih.1, eventually_ge_atTop σ] with x hx hσ
          have hs : LSeriesSummable a (x : ℂ) := ha.of_re_le_re (by simpa)
          change remainder G n x - recover (a 0) G (n + 1) / ((n : ℂ) + 1) ^ (x : ℂ) = _
          rw [ih.2, hx, tail_step hs]
          abel
        exact ⟨hr, build (n + 1) hr⟩
  funext n
  cases n with
  | zero => rfl
  | succ n => exact (hall n).2

private theorem partial_bound (a : ℕ → ℂ) (τ : ℝ) (hτ : 0 ≤ τ)
    (ha : LSeriesSummable a (τ : ℂ)) :
    ∃ C : ℝ, ∀ {m n : ℕ}, m ≤ n → 0 < n → ‖partialCoeff a m‖ ≤ C * (n : ℝ) ^ τ := by
  let u : ℕ → ℝ := fun k => ‖term a (τ : ℂ) (k + 1)‖
  have hu : Summable u := ha.norm.comp_injective Nat.succ_injective
  refine ⟨(∑' k, u k) + ‖a 0‖, fun {m n} hmn hn => ?_⟩
  have H : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hk (k : ℕ) (hm : k ∈ Finset.range m) :
      ‖a (k + 1)‖ ≤ u k * (n : ℝ) ^ τ := by
    have hkn : (k + 1 : ℕ) ≤ n := (Finset.mem_range.mp hm).trans_le hmn
    have hpow : ((k + 1 : ℕ) : ℝ) ^ τ ≤ (n : ℝ) ^ τ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkn) hτ
    have heq : u k * ((k + 1 : ℕ) : ℝ) ^ τ = ‖a (k + 1)‖ := by
      simp only [u, norm_term_eq, Nat.succ_ne_zero, if_false, Complex.ofReal_re]
      exact div_mul_cancel₀ _ (by positivity)
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
  rw [partialCoeff, Finset.sum_range_succ']
  calc
    _ ≤ (∑ k ∈ Finset.range m, ‖a (k + 1)‖) + ‖a 0‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
    _ ≤ (∑ k ∈ Finset.range m, u k) * (n : ℝ) ^ τ + ‖a 0‖ := by
      rw [Finset.sum_mul]
      exact add_le_add_left (Finset.sum_le_sum hk) _
    _ ≤ ((∑' k, u k) + ‖a 0‖) * (n : ℝ) ^ τ := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hu.sum_le_tsum _ fun k _ => norm_nonneg _) (by positivity))
        (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow H hτ))

private noncomputable def shifted (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => partialCoeff a n

private theorem shifted_term (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    term (shifted a) s (n + 2) = partialCoeff a (n + 1) / ((n : ℂ) + 2) ^ s := by
  simp [shifted, Nat.cast_add]

end OMA.P_mo_257923_c3

open OMA.S_mo_257923_c3 OMA.P_mo_257923_c3 LSeries

set_option maxHeartbeats 500000 in
theorem OMA.solution : type_of% @OMA.S_mo_257923_c3.main := by
  intro a G hG σ ha s hs
  let τ := max σ 0
  have hτ : LSeriesSummable a (τ : ℂ) :=
    ha.of_re_le_re (by simp [τ])
  obtain ⟨C, hC⟩ := partial_bound a τ (le_max_right σ 0) hτ
  have hexp : τ + 1 - 1 = τ := by ring
  have hb : LSeriesSummable (partialCoeff a) s :=
    LSeriesSummable_of_le_const_mul_rpow (x := τ + 1) hs
      ⟨C, fun n hn => by simpa only [hexp] using hC (m := n) le_rfl (Nat.pos_of_ne_zero hn)⟩
  have hshift : LSeriesSummable (shifted a) s := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := τ + 1) hs
    refine ⟨C, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simpa only [hexp, shifted] using hC (Nat.le_succ m) (Nat.succ_pos m)
  have hshiftSummable : Summable fun n : ℕ =>
      partialCoeff a (n + 1) / ((n : ℂ) + 2) ^ s := by
    simpa only [shifted_term] using (summable_nat_add_iff 2).mpr hshift
  refine ⟨hb, by rw [recover_eq a G hG σ ha], hshiftSummable, ?_⟩
  have hrel : LSeries (partialCoeff a) s - LSeries (shifted a) s = LSeries a s := by
    rw [← LSeries_sub hb hshift]
    refine LSeries_congr (fun {n} hn => ?_) s
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [shifted, partialCoeff, Finset.sum_range_succ]
  have htail : LSeries (shifted a) s =
      a 0 + ∑' n : ℕ, partialCoeff a (n + 1) / ((n : ℂ) + 2) ^ s := by
    have hsum : Summable (term (shifted a) s) := hshift
    have he := (hsum.sum_add_tsum_nat_add 2).symm
    simpa [LSeries, Finset.sum_range_succ, shifted_term, shifted, partialCoeff] using he
  calc
    _ = a 0 + (LSeries (partialCoeff a) s - LSeries (shifted a) s) := by rw [htail]; abel
    _ = a 0 + LSeries a s := by rw [hrel]
