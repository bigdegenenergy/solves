import OMAStatements.S_mse_604121_c2

open OMA.S_mse_604121_c2
open Set Real

namespace OMA.P_mse_604121_c2

lemma den_bound (a b : ℤ) (hb : b ≠ 0) : ((a : ℚ) / b).den ≤ b.natAbs := by
  have h := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (by simpa [Rat.divInt_eq_div] using h)

lemma pair_injective : Function.Injective (fun r : ℚ => (r.num, r.den)) := by
  intro a b h
  have hn := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  change a.num = b.num at hn
  change a.den = b.den at hd
  rw [← Rat.num_div_den a, ← Rat.num_div_den b, hn, hd]

lemma infinite_large {α : Type*} (s : Set α) (f : α → ℝ)
    (h : ∀ B : ℝ, ∃ x ∈ s, B < f x) : s.Infinite := by
  intro hf
  obtain ⟨B, hB⟩ := (hf.image f).bddAbove
  obtain ⟨x, hx, hxB⟩ := h B
  exact hxB.not_ge (hB ⟨x, hx, rfl⟩)

lemma large_int (s : Set ℤ) (hs : s.Infinite) (B : ℝ) : ∃ n ∈ s, B < |(n : ℝ)| := by
  by_contra! h
  refine hs ((finite_Icc ⌈-B⌉ ⌊B⌋).subset fun n hn => ?_)
  exact ⟨Int.ceil_le.mpr (abs_le.mp (h n hn)).1, Int.le_floor.mpr (abs_le.mp (h n hn)).2⟩

lemma abs_cast_num (r : ℚ) : |(r.num : ℝ)| = |(r : ℝ)| * (r.den : ℝ) := by
  rw [Rat.cast_def, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ r.den from Nat.cast_nonneg _),
    div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]

lemma approx_bounds {ξ E : ℝ} {r : ℚ} (h : |ξ - (r : ℝ)| < E / (r.den : ℝ)^2) :
    |ξ - (r : ℝ)| * (r.den : ℝ) < E ∧ |(r : ℝ)| < |ξ| + E := by
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hh := (lt_div_iff₀ (by positivity : 0 < (r.den : ℝ)^2)).mp h
  have h₁ : |ξ - (r : ℝ)| ≤ |ξ - (r : ℝ)| * (r.den : ℝ) :=
    le_mul_of_one_le_right (abs_nonneg _) hd
  have h₂ : |ξ - (r : ℝ)| * (r.den : ℝ) ≤ |ξ - (r : ℝ)| * (r.den : ℝ)^2 := by
    rw [pow_two, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hd
  have ht := abs_add_le (r - ξ : ℝ) ξ
  rw [sub_add_cancel, abs_sub_comm] at ht
  exact ⟨h₂.trans_lt hh, by linarith⟩

lemma large_num {ξ E : ℝ} (hξ : 0 < ξ)
    (hs : {r : ℚ | |ξ - (r : ℝ)| < E / (r.den : ℝ)^2}.Infinite) (B : ℝ) :
    ∃ r : ℚ, |ξ - (r : ℝ)| < E / (r.den : ℝ)^2 ∧ B < |(r.num : ℝ)| := by
  by_contra! h
  apply hs
  refine (Finite.subset ((finite_Icc ⌈-B⌉ ⌊B⌋).prod (finite_le_nat ⌈(B + E) / ξ⌉₊)) ?_).of_finite_image pair_injective.injOn
  rintro _ ⟨r, hr, rfl⟩
  have hr' := (approx_bounds hr).1
  have hl : ξ ≤ |ξ - (r : ℝ)| + |(r : ℝ)| := by
    simpa [abs_of_pos hξ] using abs_add_le (ξ - (r : ℝ)) (r : ℝ)
  have hmul := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg r.den : (0 : ℝ) ≤ r.den)
  have hd : (r.den : ℝ) ≤ (B + E) / ξ := by
    apply (le_div_iff₀ hξ).2
    rw [add_mul, ← abs_cast_num] at hmul
    linarith [h r hr]
  exact ⟨⟨Int.ceil_le.mpr (abs_le.mp (h r hr)).1, Int.le_floor.mpr (abs_le.mp (h r hr)).2⟩,
    Nat.cast_le.mp (hd.trans (Nat.le_ceil _))⟩

lemma transfer {m : ℕ} (hm : 0 < m) (r : ℚ) :
    |((r.num : ℝ) / m) * sin ((r.num : ℝ) / m)| ≤
      |(r : ℝ)| * (|((m : ℝ) * π) - (r : ℝ)| * (r.den : ℝ)^2) / (m : ℝ)^2 := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hD : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have he : (r.num : ℝ) / m - (r.den : ℤ) * π =
      ((r : ℝ) - m * π) * (r.den : ℝ) / m := by
    push_cast
    rw [Rat.cast_def]
    field_simp
    <;> ring
  have hsin := abs_sin_sub_sin_le ((r.num : ℝ) / m) ((r.den : ℤ) * π)
  rw [sin_int_mul_pi, sub_zero, he, abs_div, abs_mul, abs_sub_comm,
    abs_of_pos hD, abs_of_pos hM] at hsin
  rw [abs_mul, abs_div, abs_of_pos hM, abs_cast_num]
  refine (mul_le_mul_of_nonneg_left hsin (by positivity)).trans_eq ?_
  ring

lemma sin_nmul_bound (d : ℕ) (x : ℝ) : |sin (d * x)| ≤ d * |sin x| := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (abs_cos_le_one x) (abs_nonneg _)).trans (by simpa using ih)))
      ((abs_mul _ _).trans_le (by simpa using mul_le_mul_of_nonneg_right (abs_cos_le_one (d * x)) (abs_nonneg (sin x)))))

lemma close_rat (n : ℤ) (hn : 2 < |(n : ℝ)|) (e : ℝ)
    (he : |(n : ℝ) * sin n| < 2 * e / π) :
    ∃ r : ℚ, |π - (r : ℝ)| < e / (r.den : ℝ)^2 := by
  let k := round ((n : ℝ) / π)
  have hp := pi_pos
  have hdist : |(n : ℝ) - (k : ℝ) * π| ≤ π / 2 := by
    have h := mul_le_mul_of_nonneg_right (abs_sub_round ((n : ℝ) / π)) hp.le
    rw [← abs_of_pos hp, ← abs_mul] at h
    rw [abs_of_pos hp] at h
    have hf : ((n : ℝ) / π - (k : ℝ)) * π = n - (k : ℝ) * π := by field_simp
    rw [hf] at h
    linarith
  have hk : k ≠ 0 := by
    intro hz
    simp [hz] at hdist
    linarith [pi_lt_four]
  have hkabs : |(k : ℝ)| ≤ |(n : ℝ)| := by
    have hv := abs_add_le (n : ℝ) (-((n : ℝ) - (k : ℝ) * π))
    rw [show (n : ℝ) + -((n : ℝ) - (k : ℝ) * π) = (k : ℝ) * π by ring,
      abs_neg, abs_mul, abs_of_pos hp] at hv
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) hp, mul_pos (sub_pos.mpr hn) (sub_pos.mpr (show 2 < π by linarith [pi_gt_three]))]
  have hsin := mul_abs_le_abs_sin hdist
  rw [sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul] at hsin
  let r : ℚ := (n : ℚ) / k
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hka : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr hkr
  have hr : |π - (r : ℝ)| * |(k : ℝ)| = |(n : ℝ) - (k : ℝ) * π| := by
    rw [← abs_mul, abs_sub_comm]
    congr 1
    push_cast [r]
    field_simp
  have hden : (r.den : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast (show r.den ≤ k.natAbs from den_bound n k hk)
  have hh := mul_le_mul_of_nonneg_left hsin hka.le
  rw [abs_mul] at he
  have hprod : 2 / π * (|π - (r : ℝ)| * |(k : ℝ)| ^ 2) < 2 * e / π := by
    calc
      _ = (2 / π * |(n : ℝ) - (k : ℝ) * π|) * |(k : ℝ)| := by rw [← hr]; ring
      _ ≤ |sin (n : ℝ)| * |(k : ℝ)| := by simpa only [mul_comm |(k : ℝ)|] using hh
      _ ≤ |(n : ℝ)| * |sin (n : ℝ)| := by grw [hkabs]; rw [mul_comm]
      _ < _ := he
  refine ⟨r, (lt_div_iff₀ (by positivity)).2 ?_⟩
  have hsq : (r.den : ℝ)^2 ≤ |(k : ℝ)|^2 := by gcongr
  refine (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)).trans_lt ?_
  apply (mul_lt_mul_iff_of_pos_left (show 0 < 2 / π by positivity)).mp
  rw [show 2 / π * e = 2 * e / π by ring]
  exact hprod

end OMA.P_mse_604121_c2

open OMA.P_mse_604121_c2

theorem OMA.solution : type_of% @OMA.S_mse_604121_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc m hm
    have hM : (0 : ℝ) < m := (div_pos pi_pos hc).trans hm
    have hmN : 0 < m := by exact_mod_cast hM
    have hgap : 0 < c * (m : ℝ)^2 - m * π := by
      have := (div_lt_iff₀ hc).mp hm
      nlinarith [mul_pos hM (sub_pos.mpr this)]
    let K := (m : ℝ) * π + 1
    have hK : 0 < K := by dsimp [K]; positivity
    apply infinite_large _ (fun q : ℚ => |(q : ℝ)|)
    intro B
    obtain ⟨r, hr, hrN⟩ := large_num (mul_pos hM pi_pos)
      (infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational (irrational_pi.natCast_mul hmN.ne'))
      (max (B * m) (K * (1 + 1 / (c * (m : ℝ)^2 - m * π))))
    have hb := approx_bounds hr
    have hrK : |(r : ℝ)| < K := by simpa [K, abs_of_pos (mul_pos hM pi_pos)] using hb.2
    have hd : 1 / (c * (m : ℝ)^2 - m * π) < (r.den : ℝ) := by
      have h := (le_max_right _ _).trans_lt hrN
      rw [abs_cast_num] at h
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_left hn hK.le,
        mul_lt_mul_of_pos_right hrK (show (0 : ℝ) < r.den by positivity)]
    have hsmall : |(m : ℝ) * π - (r : ℝ)| < c * (m : ℝ)^2 - m * π := by
      have hh := (div_lt_iff₀ hgap).mp hd
      apply (mul_lt_mul_iff_of_pos_right (show (0 : ℝ) < r.den by positivity)).mp
      exact hb.1.trans (by simpa only [mul_comm] using hh)
    have hrB : |(r : ℝ)| < c * (m : ℝ)^2 := by
      have ht := abs_add_le ((r : ℝ) - m * π) ((m : ℝ) * π)
      rw [sub_add_cancel, abs_sub_comm, abs_of_pos (mul_pos hM pi_pos)] at ht
      linarith
    let q : ℚ := (r.num : ℚ) / (m : ℤ)
    have hq : (q : ℝ) = (r.num : ℝ) / m := by simp [q]
    refine ⟨q, ⟨?_, ?_⟩, ?_⟩
    · simpa [q, RatDenLE] using den_bound r.num (m : ℤ) (by exact_mod_cast hmN.ne')
    · rw [hq]
      apply (transfer hmN r).trans_lt
      apply (div_lt_iff₀ (by positivity)).2
      have hh := (lt_div_iff₀ (by positivity : 0 < (r.den : ℝ)^2)).mp hr
      have := mul_le_mul_of_nonneg_left hh.le (abs_nonneg (r : ℝ))
      linarith
    · rw [hq, abs_div, abs_of_pos hM]
      exact (lt_div_iff₀ hM).2 ((le_max_left _ _).trans_lt hrN)
  · intro m hm
    constructor
    · intro h c hc
      have hM : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hs := h (c / (m : ℝ)^2) (by positivity)
      let s := {q : ℚ | q ∈ RatDenLE m ∧ |(q : ℝ) * sin (q : ℝ)| < c / (m : ℝ)^2}
      have hi : (Rat.num '' s).Infinite := by
        intro hf
        apply hs
        apply (Finite.subset (hf.prod (finite_le_nat m)) ?_).of_finite_image pair_injective.injOn
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, hq.1⟩
      refine hi.mono ?_
      rintro _ ⟨q, hq, rfl⟩
      have hd : (q.den : ℝ) ≤ m := by exact_mod_cast hq.1
      have hnum : (q.num : ℝ) = q.den * (q : ℝ) := by
        rw [Rat.cast_def]
        field_simp
      change |(q.num : ℝ) * sin (q.num : ℝ)| < c
      rw [hnum, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg q.den)]
      have h₁ := sin_nmul_bound q.den (q : ℝ)
      have h₂ := (lt_div_iff₀ (by positivity : 0 < (m : ℝ)^2)).mp hq.2
      have hh : (q.den : ℝ)^2 ≤ (m : ℝ)^2 := by gcongr
      rw [abs_mul] at h₂
      calc
        _ ≤ (q.den * |(q : ℝ)|) * (q.den * |sin (q : ℝ)|) := by gcongr
        _ = (|(q : ℝ)| * |sin (q : ℝ)|) * (q.den : ℝ)^2 := by ring
        _ ≤ (|(q : ℝ)| * |sin (q : ℝ)|) * (m : ℝ)^2 := by gcongr
        _ < _ := h₂
    · intro h c hc
      refine ((h c hc).image (show Function.Injective (fun n : ℤ => (n : ℚ)) from Int.cast_injective).injOn).mono ?_
      rintro _ ⟨n, hn, rfl⟩
      exact ⟨by simpa [RatDenLE] using hm, by simpa using hn⟩
  · constructor
    · intro h e he hf
      have hag : ∀ δ : ℝ, 0 < δ → ∃ r : ℚ,
          r ∈ {r : ℚ | |π - (r : ℝ)| < e / (r.den : ℝ)^2} ∧ |π - (r : ℝ)| < δ := by
        intro δ hδ
        have hp : 0 < min e δ := lt_min he hδ
        obtain ⟨n, hn, hnB⟩ := large_int _ (h (2 * min e δ / π) (by positivity)) 2
        obtain ⟨r, hr⟩ := close_rat n hnB _ hn
        have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
        refine ⟨r, hr.trans_le ?_, ?_⟩
        · gcongr
          exact min_le_left _ _
        · have hh := approx_bounds hr
          exact (lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) hd) hh.1).trans_le (min_le_right _ _)
      obtain ⟨r₀, hr₀, _⟩ := hag e he
      obtain ⟨r, _, hmin⟩ := exists_min_image _ (fun q : ℚ => |π - (q : ℝ)|) hf ⟨r₀, hr₀⟩
      obtain ⟨t, ht, htlt⟩ := hag _ (abs_pos.mpr (sub_ne_zero.mpr (irrational_pi.ne_rat r)))
      exact (hmin t ht).not_gt htlt
    · intro h c hc
      let E := min 1 (c / (π + 1))
      have hE : 0 < E := lt_min zero_lt_one (by positivity)
      apply infinite_large _ (fun n : ℤ => |(n : ℝ)|)
      intro B
      obtain ⟨r, hr, hrN⟩ := large_num pi_pos (h E hE) B
      refine ⟨r.num, ?_, hrN⟩
      have hab := (approx_bounds hr).2
      have hrB : |(r : ℝ)| < π + 1 := by
        rw [abs_of_pos pi_pos] at hab
        exact hab.trans_le (add_le_add_right (min_le_left 1 (c / (π + 1))) _)
      have hD := (lt_div_iff₀ (by positivity : 0 < (r.den : ℝ)^2)).mp hr
      have hT := transfer Nat.one_pos r
      simp only [Nat.cast_one, div_one, one_mul, one_pow] at hT
      refine hT.trans_lt ?_
      calc
        _ ≤ |(r : ℝ)| * E := by gcongr
        _ < (π + 1) * E := mul_lt_mul_of_pos_right hrB hE
        _ ≤ c := by
          rw [mul_comm]
          exact (le_div_iff₀ (by positivity : 0 < π + 1)).mp (min_le_right 1 _)
