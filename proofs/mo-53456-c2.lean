import OMAStatements.S_mo_53456_c2

open OMA.S_mo_53456_c2
open Filter Topology Polynomial Finset

private theorem factorial_norm (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(n.factorial : ℚ_[p])‖ =
      critical p ^ n * (p : ℝ) ^ ((p.digits n).sum / ((p : ℝ) - 1)) := by
  have hp : p.Prime := Fact.out
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have he := sub_one_mul_padicValNat_factorial (p := p) n
  have hreal : ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) =
      (n : ℝ) - (p.digits n).sum := by
    have he' := congrArg (fun a : ℕ => (a : ℝ)) he
    simpa only [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
      Nat.cast_sub (Nat.digit_sum_le p n)] using he' 
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
    Padic.valuation_natCast, critical, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity), ← Real.rpow_intCast]
  congr 1
  simp only [Int.cast_neg, Int.cast_natCast]
  rw [show -1 / ((p : ℝ) - 1) * n + (p.digits n).sum / ((p : ℝ) - 1) =
      (-(n : ℝ) + (p.digits n).sum) / ((p : ℝ) - 1) by ring]
  apply (eq_div_iff (by linarith : (p : ℝ) - 1 ≠ 0)).mpr
  nlinarith

private theorem product_bound {p : ℕ} [Fact p.Prime] {r : ℝ} (hr : 0 < r)
    {f : PowerSeries ℚ_[p]} (hf : f ≠ 0) (hc : convergesOnDisc f r) :
    ∃ M : ℝ, 0 < M ∧ ∀ (B : Polynomial ℚ_[p]), B ≠ 0 →
      ∃ k : ℕ, ‖B.leadingCoeff‖ * r ^ B.natDegree * M ≤
        ‖PowerSeries.coeff k ((↑B : PowerSeries ℚ_[p]) * f)‖ * r ^ k := by
  classical
  let w (n : ℕ) := ‖PowerSeries.coeff n f‖ * r ^ n
  obtain ⟨i, hi⟩ : ∃ i, PowerSeries.coeff i f ≠ 0 := by
    by_contra! h
    exact hf (PowerSeries.ext fun n => by simpa using h n)
  have hwi : 0 < w i := mul_pos (norm_pos_iff.mpr hi) (pow_pos hr _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.eventually_lt_const hwi)
  obtain ⟨j, hj, hmax⟩ := (Finset.range (max i N + 1)).exists_max_image w
    ⟨i, Finset.mem_range.mpr (by omega)⟩
  have hM : ∀ k, w k ≤ w j := by
    intro k
    by_cases hk : k < max i N + 1
    · exact hmax _ (Finset.mem_range.mpr hk)
    · exact (hN _ (by omega)).le.trans (hmax _ (Finset.mem_range.mpr (by omega)))
  have hjp : 0 < w j := hwi.trans_le (hM i)
  let l := Nat.find (show ∃ k, w k = w j from ⟨j, rfl⟩)
  have hl : w l = w j := Nat.find_spec (show ∃ k, w k = w j from ⟨j, rfl⟩)
  have hlt (k : ℕ) (hk : k < l) : w k < w j :=
    lt_of_le_of_ne (hM k) (Nat.find_min (show ∃ k, w k = w j from ⟨j, rfl⟩) hk)
  refine ⟨w j, hjp, fun B hB => ?_⟩
  let v := normRingSeminorm ℚ_[p]
  obtain ⟨b, hb, hbmin⟩ := B.exists_min_eq_gaussNorm v hr.le
  have hBl (k : ℕ) : ‖B.coeff k‖ * r ^ k ≤ B.gaussNorm v r := B.le_gaussNorm v hr.le k
  have hbpos : 0 < ‖B.coeff b‖ * r ^ b := by
    rw [← show B.gaussNorm v r = ‖B.coeff b‖ * r ^ b from hb]
    exact (mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hB)) (pow_pos hr _)).trans_le
      (hBl B.natDegree)
  have key (x y : ℕ) : ‖B.coeff x * PowerSeries.coeff y f‖ * r ^ (x + y) =
      (‖B.coeff x‖ * r ^ x) * w y := by rw [norm_mul, pow_add]; dsimp [w]; ring
  have hterm (x : ℕ) (hx : x ∈ Finset.range (b + l + 1)) (hne : x ≠ b) :
      ‖B.coeff x * PowerSeries.coeff (b + l - x) f‖ <
        ‖B.coeff b * PowerSeries.coeff (b + l - b) f‖ := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hr.le (b + l))
    have hx' : x + (b + l - x) = b + l := by simp at hx; omega
    have hxkey := key x (b + l - x)
    rw [hx'] at hxkey
    rw [Nat.add_sub_cancel_left, key b l, hxkey, hl]
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact (mul_le_mul_of_nonneg_left (hM _) (by positivity)).trans_lt
        (mul_lt_mul_of_pos_right (by
          have := hbmin x hh
          change ‖B.coeff x‖ * r ^ x < B.gaussNorm v r at this
          rwa [hb] at this) hjp)
    · apply (mul_le_mul_of_nonneg_right (hBl x) (by dsimp [w]; positivity)).trans_lt
      rw [hb]
      exact mul_lt_mul_of_pos_left (hlt _ (by omega)) hbpos
  refine ⟨b + l, ?_⟩
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe]
  rw [IsNonarchimedean.apply_sum_eq_of_lt IsUltrametricDist.isNonarchimedean_norm
    (k := b) (by simp) (by simp) hterm, Nat.add_sub_cancel_left, key, hl]
  apply mul_le_mul_of_nonneg_right _ hjp.le
  rw [← show B.gaussNorm v r = ‖B.coeff b‖ * r ^ b from hb]
  exact hBl B.natDegree

private theorem disc_bound {p : ℕ} [Fact p.Prime] (A : Polynomial ℚ_[p])
    (f : PowerSeries ℚ_[p]) (hA : A ≠ 0)
    (hder : PowerSeries.derivative ℚ_[p] f = ↑A * f) :
    ∀ r : ℝ, 0 < r →
      (f ≠ 0 → convergesOnDisc f r → ‖A.leadingCoeff‖ * r ^ (A.natDegree + 1) < critical p) ∧
      (A.natDegree = 0 → ‖A.leadingCoeff‖ * r < critical p → convergesOnDisc f r) := by
  intro r hr
  let B : ℕ → Polynomial ℚ_[p] := Nat.rec 1 (fun _ b => b.derivative + A * b)
  have hB (n : ℕ) : (PowerSeries.derivative ℚ_[p])^[n] f =
      (B n).toPowerSeries * f := by
    induction n with
    | zero => simp [B]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Derivation.leibniz, PowerSeries.derivative_coe, hder]
      simp [Algebra.smul_def, B, Polynomial.coe_add, Polynomial.coe_mul, add_mul, mul_add, mul_assoc, mul_left_comm, mul_comm, add_comm]
  have hdata (n : ℕ) : (B n).natDegree = n * A.natDegree ∧
      (B n).leadingCoeff = A.leadingCoeff ^ n := by
    induction n with
    | zero => simp [B]
    | succ n ih =>
      have hn : B n ≠ 0 := leadingCoeff_ne_zero.mp
        (by rw [ih.2]; exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hA))
      have hmul : A * B n ≠ 0 := mul_ne_zero hA hn
      have hdeg : (B n).derivative.degree < (A * B n).degree := by
        apply (degree_derivative_lt hn).trans_le
        rw [degree_eq_natDegree hn, degree_eq_natDegree hmul, natDegree_mul hA hn]
        exact WithBot.coe_le_coe.mpr (Nat.le_add_left _ _)
      change ((B n).derivative + A * B n).natDegree = _ ∧
        ((B n).derivative + A * B n).leadingCoeff = _
      simp only [natDegree_add_eq_right_of_degree_lt hdeg, leadingCoeff_add_of_degree_lt hdeg,
        natDegree_mul hA hn, leadingCoeff_mul, ih.1, ih.2, pow_succ', Nat.succ_mul]
      exact ⟨Nat.add_comm .., trivial⟩
  have hpos : 0 < critical p := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  constructor
  · intro hf hc
    obtain ⟨M, hM, hprod⟩ := product_bound hr hf hc
    by_contra! hbad
    have hp : p.Prime := Fact.out
    let C : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) - 1))
    have hC : 0 < C := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.eventually_lt_const (div_pos hM hC))
    obtain ⟨s, hs⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually (eventually_ge_atTop N))
    let n := p ^ s
    have hn : N ≤ n := hs s le_rfl
    have hfact : ‖(n.factorial : ℚ_[p])‖ = critical p ^ n * C := by
      rw [factorial_norm]
      have hd : (p.digits n).sum = 1 := by
        dsimp [n]
        rw [← Nat.mul_one (p ^ s), Nat.digits_base_pow_mul hp.one_lt Nat.zero_lt_one,
          Nat.digits_of_lt p 1 (one_ne_zero : (1 : ℕ) ≠ 0) hp.one_lt]
        simp
      simp [hd, C]
    obtain ⟨k, hk⟩ := hprod (B n)
      (leadingCoeff_ne_zero.mp (by rw [(hdata n).2]; exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hA)))
    have hu := hN (k + n) (by omega)
    change ‖PowerSeries.coeff (k + n) f‖ * r ^ (k + n) < M / C at hu
    change _ ≤ ‖PowerSeries.coeff k ((B n).toPowerSeries * f)‖ * r ^ k at hk
    rw [← hB, PowerSeries.coeff_iterate_derivative, Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, norm_mul, norm_mul, (hdata n).1, (hdata n).2, norm_pow] at hk
    have hchoose := IsUltrametricDist.norm_natCast_le_one ℚ_[p] ((k + n).choose n)
    have hle : (critical p) ^ n * M ≤ ‖(n.factorial : ℚ_[p])‖ *
        (‖PowerSeries.coeff (k + n) f‖ * r ^ (k + n)) := calc
      _ ≤ (‖A.leadingCoeff‖ * r ^ (A.natDegree + 1)) ^ n * M :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hbad _) hM.le
      _ = (‖A.leadingCoeff‖ ^ n * r ^ (n * A.natDegree) * M) * r ^ n := by
        rw [mul_pow, ← pow_mul, Nat.add_mul, one_mul, mul_comm A.natDegree n, pow_add]
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hk (pow_nonneg hr.le n)
        rw [pow_add]
        calc
          _ ≤ _ := hh
          _ ≤ _ := by
            have hz : ‖((k + n).choose n : ℚ_[p])‖ ≤ 1 := hchoose
            calc
              _ ≤ (‖(n.factorial : ℚ_[p])‖ * 1 * ‖PowerSeries.coeff (k + n) f‖ *
                  r ^ k) * r ^ n := by gcongr
              _ = _ := by ring
    rw [hfact, mul_assoc] at hle
    have hcancel := le_of_mul_le_mul_left hle (pow_pos hpos n)
    exact (not_lt_of_ge hcancel) (by
      rw [mul_comm C]
      exact (lt_div_iff₀ hC).mp hu)
  · intro hd hb
    have hcoef (n : ℕ) : (n.factorial : ℚ_[p]) * PowerSeries.coeff n f =
        A.leadingCoeff ^ n * PowerSeries.coeff 0 f := by
      have hBn : B n = Polynomial.C (A.leadingCoeff ^ n) := by
        have hd' : (B n).natDegree = 0 := by simp [(hdata n).1, hd]
        rw [eq_C_of_natDegree_eq_zero hd', ← (hdata n).2, leadingCoeff, hd']
      have h := congrArg (PowerSeries.coeff 0) (hB n)
      rw [hBn, Polynomial.coe_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_iterate_derivative] at h
      simpa using h
    have hgeom : Tendsto (fun n : ℕ => (‖A.leadingCoeff‖ * r / critical p) ^ n *
        ‖PowerSeries.coeff 0 f‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (by positivity) hpos.le) ((div_lt_one hpos).mpr hb)).mul_const
        ‖PowerSeries.coeff 0 f‖
    apply squeeze_zero (fun n => by positivity) _ hgeom
    intro n
    have hlow : critical p ^ n ≤ ‖(n.factorial : ℚ_[p])‖ := by
      rw [factorial_norm]
      apply le_mul_of_one_le_right (by positivity)
      apply Real.one_le_rpow (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      exact div_nonneg (by positivity) (by linarith)
    have he := congrArg (fun x : ℚ_[p] => ‖x‖) (hcoef n)
    simp only [norm_mul, norm_pow] at he
    rw [div_pow, mul_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hpos n)]
    calc
      _ ≤ (‖(n.factorial : ℚ_[p])‖ * ‖PowerSeries.coeff n f‖) * r ^ n := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow (norm_nonneg (PowerSeries.coeff n f)))
            (pow_nonneg hr.le n)
      _ = _ := by rw [he]; ring

theorem OMA.solution : type_of% @OMA.S_mo_53456_c2.main := by
  intro p hp
  constructor
  · intro P t f hP hf hder r hr
    have ha : Polynomial.taylor t P ≠ 0 := by
      rw [← leadingCoeff_ne_zero, leadingCoeff_taylor]
      exact leadingCoeff_ne_zero.mpr hP
    obtain ⟨h₁, h₂⟩ := disc_bound _ f ha hder r hr
    simpa [natDegree_taylor, leadingCoeff_taylor] using And.intro (h₁ hf) h₂
  · refine ⟨PowerSeries.derivative_exp _, fun r hr => ?_⟩
    have h := disc_bound (1 : Polynomial ℚ_[p]) (PowerSeries.exp ℚ_[p]) one_ne_zero
      (by simp [PowerSeries.derivative_exp, Polynomial.coe_one]) r hr
    have hn : PowerSeries.exp ℚ_[p] ≠ 0 := by
      intro he
      have hh := congrArg (PowerSeries.coeff 0) he
      simpa [PowerSeries.coeff_exp] using hh
    exact ⟨by simpa using h.1 hn, by simpa using h.2 natDegree_one⟩
