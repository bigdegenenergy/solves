import OMAStatements.S_mo_80753_c2

open OMA.S_mo_80753_c2
open Polynomial

namespace OMA.P_mo_80753_c2

lemma real_fixed (f : ℝ ≃+* ℝ) (x : ℝ) : f x = x := by
  have hm : Monotone f := by
    intro a b hab
    have h : 0 ≤ f (b - a) := by
      rw [← Real.sq_sqrt (sub_nonneg.mpr hab), map_pow]
      exact sq_nonneg _
    simpa only [map_sub, sub_nonneg] using h
  apply le_antisymm
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    exact hq'.not_ge (by simpa only [map_ratCast] using hm hq.le)
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    exact hq.not_ge (by simpa only [map_ratCast] using hm hq'.le)

variable {p : ℕ} [Fact p.Prime]

lemma unit_root {l : ℕ} (hl : 0 < l) (hc : p.Coprime l)
    (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ∃ y : ℚ_[p], y ^ l = 1 + p * x ^ l := by
  let a : ℤ_[p] := ⟨x, hx⟩
  let F : Polynomial ℤ_[p] := X ^ l - C (1 + (p : ℤ_[p]) * a ^ l)
  have hd : F.derivative.aeval (1 : ℤ_[p]) = (l : ℤ_[p]) := by
    simp [F, derivative_pow]
  have he : F.aeval (1 : ℤ_[p]) = -((p : ℤ_[p]) * a ^ l) := by
    simp [F]
  have hh : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hd, PadicInt.norm_natCast_eq_one_iff.mpr hc, one_pow, he, norm_neg, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans_lt
      (PadicInt.norm_natCast_lt_one_iff.mpr (dvd_refl p))
  obtain ⟨y, hy, _⟩ := hensels_lemma hh
  have hy' : y ^ l = 1 + (p : ℤ_[p]) * a ^ l := by simpa [F, sub_eq_zero] using hy
  refine ⟨y, ?_⟩
  have hmap := congrArg (PadicInt.Coe.ringHom (p := p)) hy'
  simp only [map_pow, map_add, map_one, map_mul, map_natCast] at hmap
  exact hmap

variable (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

lemma spectral_power (x : K) (hx : x ≠ 0) :
    ∃ a : ℤ, spectralNorm ℚ_[p] K x ^ (minpoly ℚ_[p] x).natDegree = (p : ℝ) ^ a := by
  let c := (minpoly ℚ_[p] x).coeff 0
  have hc : c ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral x) hx
  have hd : ((minpoly ℚ_[p] x).natDegree : ℝ) ≠ 0 := by
    exact_mod_cast (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)).ne'
  refine ⟨-c.valuation, ?_⟩
  rw [← Padic.norm_eq_zpow_neg_valuation hc, ← Real.rpow_natCast]
  apply (Real.eq_rpow_inv (spectralNorm_nonneg x) (norm_nonneg c) hd).mp
  simpa [one_div, c] using spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] K x

set_option maxHeartbeats 1000000 in
lemma padic_fixed (f : ℚ_[p] →+* K) (x : ℚ_[p]) : f x = algebraMap ℚ_[p] K x := by
  letI : NormedField K := spectralNorm.normedField ℚ_[p] K
  let g := algebraMap ℚ_[p] K
  have hg (z : ℚ_[p]) : ‖g z‖ = ‖z‖ := spectralNorm_extends z
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp
  obtain ⟨l, hl, hlp⟩ := Nat.exists_infinite_primes (max p (Module.finrank ℚ_[p] K) + 1)
  have hl₁ : p < l := lt_of_le_of_lt (le_max_left ..) (Nat.lt_of_succ_le hl)
  have hl₂ : Module.finrank ℚ_[p] K < l := lt_of_le_of_lt (le_max_right ..) (Nat.lt_of_succ_le hl)
  have hc : p.Coprime l := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h => hl₁.ne ((Nat.dvd_prime hlp).mp h |>.resolve_left (Fact.out : p.Prime).ne_one))
  have hb (z : ℚ_[p]) (hz : ‖z‖ ≤ 1) : ‖f z‖ < (p : ℝ) := by
    by_contra! h
    obtain ⟨y, hy⟩ := unit_root hlp.pos hc z hz
    let u := f z
    let v := f y
    let w := (p : K) * u ^ l
    have hvw : v ^ l = 1 + w := by
      simpa only [v, w, u, map_pow, map_add, map_one, map_mul, map_natCast] using congrArg f hy
    have hn : ‖(p : K)‖ = (p : ℝ) ^ (-1 : ℤ) := by
      rw [← map_natCast g, hg, Padic.norm_p, zpow_neg_one]
    have hw : 1 < ‖w‖ := by
      have hpow : (p : ℝ) ^ 2 ≤ ‖u‖ ^ l :=
        (pow_le_pow_left₀ hp₀.le h 2).trans
          (pow_le_pow_right₀ (hp.le.trans h) hlp.two_le)
      dsimp [w]
      rw [norm_mul, norm_pow, hn, zpow_neg_one, inv_mul_eq_div, lt_div_iff₀ hp₀, one_mul]
      nlinarith
    have he : ‖v‖ ^ l = (p : ℝ) ^ (-1 : ℤ) * ‖u‖ ^ l := by
      rw [← norm_pow, hvw]
      have hh : ‖(1 : K) + w‖ = max ‖(1 : K)‖ ‖w‖ :=
        IsNonarchimedean.add_eq_max_of_ne' (fun z : K => ‖z‖)
          isNonarchimedean_spectralNorm (fun z => (norm_neg z).symm) (by simpa using hw.ne)
      rw [hh, norm_one, max_eq_right hw.le]
      simp only [w, norm_mul, norm_pow, hn]
    have hu : u ≠ 0 := by
      change (p : ℝ) ≤ ‖u‖ at h
      intro e
      rw [e, norm_zero] at h
      exact hp₀.not_ge h
    have hv : v ≠ 0 := by
      intro e
      rw [e, norm_zero, zero_pow hlp.ne_zero] at he
      exact (mul_pos (zpow_pos hp₀ _) (pow_pos (norm_pos_iff.mpr hu) _)).ne' he.symm
    obtain ⟨a, ha⟩ := spectral_power (p := p) K u hu
    obtain ⟨b, hb⟩ := spectral_power (p := p) K v hv
    let d := (minpoly ℚ_[p] u).natDegree
    let e := (minpoly ℚ_[p] v).natDegree
    change ‖u‖ ^ d = _ at ha
    change ‖v‖ ^ e = _ at hb
    have H := congrArg (fun r : ℝ => r ^ (e * d)) he
    change (‖v‖ ^ l) ^ (e * d) = ((p : ℝ) ^ (-1 : ℤ) * ‖u‖ ^ l) ^ (e * d) at H
    have Hve : (‖v‖ ^ l) ^ (e * d) = (((p : ℝ) ^ b) ^ d) ^ l := by
      rw [pow_right_comm ‖v‖ l, pow_mul ‖v‖ e d, hb]
    have Hue : (‖u‖ ^ l) ^ (e * d) = (((p : ℝ) ^ a) ^ e) ^ l := by
      rw [pow_right_comm ‖u‖ l, Nat.mul_comm e d, pow_mul ‖u‖ d e, ha]
    rw [mul_pow, Hve, Hue] at H
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp₀.ne'] at H
    have H' := (zpow_right_inj₀ hp₀ hp.ne').mp H
    have hdvd : (l : ℤ) ∣ (↑d * ↑e : ℤ) := by
      refine ⟨a * e - b * d, ?_⟩
      push_cast at H'
      linear_combination H'
    have hdvd' : l ∣ d * e := by exact_mod_cast hdvd
    rcases hlp.dvd_mul.mp hdvd' with hd | he
    · exact (hl₂.not_ge ((Nat.le_of_dvd (minpoly.natDegree_pos
        (Algebra.IsIntegral.isIntegral u)) hd).trans (minpoly.natDegree_le u)))
    · exact (hl₂.not_ge ((Nat.le_of_dvd (minpoly.natDegree_pos
        (Algebra.IsIntegral.isIntegral v)) he).trans (minpoly.natDegree_le v)))
  have hf : Continuous f := by
    refine continuous_of_continuousAt_zero f.toAddMonoidHom (Metric.continuousAt_iff.2 ?_)
    intro ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p (div_pos hε hp₀)
    let t : ℚ_[p] := (p : ℚ_[p]) ^ n
    have ht : ‖t‖ = (p : ℝ) ^ (-(n : ℤ)) := Padic.norm_p_pow n
    have ht₀ : 0 < ‖t‖ := ht ▸ zpow_pos hp₀ _
    refine ⟨‖t‖, ht₀, ?_⟩
    intro z hz
    simp only [dist_zero_right, RingHom.toAddMonoidHom_eq_coe, map_zero] at hz ⊢
    have hz' : ‖z / t‖ ≤ 1 := by rw [norm_div, div_le_one ht₀]; exact hz.le
    have h := hb (z / t) hz'
    have htmap : f t = g t := by simp [t]
    have hft : ‖f t‖ = ‖t‖ := htmap ▸ hg t
    rw [map_div₀ f z t, norm_div, hft, div_lt_iff₀ ht₀] at h
    exact h.trans (by rwa [ht, mul_comm, ← lt_div_iff₀ hp₀])
  have hg' : Continuous g := by
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg]
  have hfg := (Padic.denseRange_ratCast (p := p)).equalizer hf hg' (by
    funext q
    simp [g, Function.comp_def])
  exact congr_fun hfg x

end OMA.P_mo_80753_c2

open OMA.P_mo_80753_c2

theorem OMA.solution : type_of% @OMA.S_mo_80753_c2.main := by
  refine ⟨⟨real_fixed, ?_⟩, ?_⟩
  · intro p hp f x
    simpa using padic_fixed ℚ_[p] f.toRingHom x
  · intro p hp K _ _ _
    refine ⟨fun f => padic_fixed K (f.comp (algebraMap ℚ_[p] K)), ?_⟩
    let F (f : K ≃+* K) : K →ₐ[ℚ_[p]] K :=
      ⟨f.toRingHom, padic_fixed K (f.toRingHom.comp (algebraMap ℚ_[p] K))⟩
    exact Finite.of_injective F (fun a b h => RingEquiv.ext (fun x => congrArg (fun f => f x) h))
