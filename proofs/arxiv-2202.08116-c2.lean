import OMAStatements.S_arxiv_2202_08116_c2

namespace OMA.P_arxiv_2202_08116_c2

open Filter Finset ArithmeticFunction
open scoped Topology BigOperators ArithmeticFunction.sigma

private noncomputable def frequency (P : ℕ → Prop) (N : ℕ) : ℝ :=
  by classical exact ((Finset.Icc 1 N).filter P |>.card : ℝ) / (N : ℝ)

private def Vanishes (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, frequency P N < ε

private theorem frequency_mono {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (N : ℕ) :
    frequency P N ≤ frequency Q N := by
  classical
  unfold frequency
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (by
    intro n hn
    simp only [mem_filter] at hn ⊢
    exact ⟨hn.1, h n hn.2⟩)

private theorem Vanishes.mono {P Q : ℕ → Prop} (hQ : Vanishes Q)
    (h : ∀ n, P n → Q n) : Vanishes P := by
  intro ε hε
  filter_upwards [hQ ε hε] with N hN using (frequency_mono h N).trans_lt hN

private theorem frequency_or (P Q : ℕ → Prop) (N : ℕ) :
    frequency (fun n => P n ∨ Q n) N ≤ frequency P N + frequency Q N := by
  classical
  unfold frequency
  rw [← add_div, ← Nat.cast_add]
  gcongr
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro n hn
  simp only [mem_filter] at hn
  obtain ⟨hN, hₙ⟩ := hn
  exact mem_union.mpr (hₙ.imp (fun hp => mem_filter.mpr ⟨hN, hp⟩)
    (fun hq => mem_filter.mpr ⟨hN, hq⟩))

private theorem Vanishes.or {P Q : ℕ → Prop} (hP : Vanishes P) (hQ : Vanishes Q) :
    Vanishes (fun n => P n ∨ Q n) := by
  intro ε hε
  filter_upwards [hP (ε / 2) (by positivity), hQ (ε / 2) (by positivity)] with N hN hN'
  linarith [frequency_or P Q N]

private theorem vanishes_exists_finset (s : Finset ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ p ∈ s, Vanishes (P p)) : Vanishes (fun n => ∃ p ∈ s, P p n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact Eventually.of_forall fun N => by simpa [frequency] using hε
  | insert p s hp ih =>
    refine ((h p (mem_insert_self _ _)).or (ih fun q hq => h q (mem_insert_of_mem hq))).mono ?_
    intro n hn
    simpa only [mem_insert, exists_eq_or_imp] using hn

private def hits (p n : ℕ) : Prop := p ∣ n ∧ ¬ p ^ 2 ∣ n

private noncomputable def hitRate (p : ℕ) : ℝ :=
  1 / (p : ℝ) - 1 / (p : ℝ)^2

private theorem hitRate_lower {p : ℕ} (hp : p.Prime) :
    (1 / (p : ℝ)) / 2 ≤ hitRate p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold hitRate
  have hpos : (0 : ℝ) < p := by linarith
  apply (le_of_mul_le_mul_right ?_ (show 0 < (p : ℝ)^2 by positivity))
  field_simp
  linarith

-- The excluded residues modulo p squared are p, 2p, through (p - 1)p.
private theorem residues_single {p : ℕ} (hp : p.Prime) :
    ∃ R : Finset (ZMod (p ^ 2)),
      (∀ n : ℕ, (n : ZMod (p ^ 2)) ∈ R ↔ ¬ hits p n) ∧
      (R.card : ℝ) / ((p ^ 2 : ℕ) : ℝ) = 1 - hitRate p := by
  classical
  letI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let bad := (Ico 1 p).image (fun k : ℕ => (↑(p * k) : ZMod (p ^ 2)))
  have hb (n : ℕ) : (n : ZMod (p ^ 2)) ∈ bad ↔ hits p n := by
    have hcast (x : ℕ) :
        ((n : ZMod (p ^ 2)) = (x : ZMod (p ^ 2))) ↔ n % p ^ 2 = x % p ^ 2 :=
      ZMod.natCast_eq_natCast_iff' _ _ _
    have hd : p ∣ p ^ 2 := dvd_pow_self _ (by decide)
    have hdvd : p ∣ n % p ^ 2 ↔ p ∣ n := by
      simp only [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hd]
    constructor
    · intro hn
      obtain ⟨k, hk, he⟩ := mem_image.mp hn
      have hk' := mem_Ico.mp hk
      have hlt : p * k < p ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hk'.2 hp.pos
      have he' : n % p ^ 2 = p * k :=
        ((hcast _).mp he.symm).trans (Nat.mod_eq_of_lt hlt)
      refine ⟨hdvd.mp (he' ▸ dvd_mul_right p k), ?_⟩
      intro hc
      have : 0 < p * k := Nat.mul_pos hp.pos (by omega)
      rw [Nat.mod_eq_zero_of_dvd hc] at he'
      omega
    · rintro ⟨hn, hnot⟩
      obtain ⟨k, hk⟩ := hdvd.mpr hn
      have hlt := Nat.mod_lt n (pow_pos hp.pos 2)
      have hne : n % p ^ 2 ≠ 0 := by rwa [ne_eq, ← Nat.dvd_iff_mod_eq_zero]
      have hk0 : k ≠ 0 := by
        intro he
        simp [he] at hk
        exact hne hk
      have hkp : k < p := by
        rw [hk, pow_two] at hlt
        exact lt_of_not_ge fun h => (Nat.mul_le_mul_left p h).not_gt hlt
      refine mem_image.mpr ⟨k, mem_Ico.mpr ⟨by omega, hkp⟩, ?_⟩
      exact ((hcast _).mpr (hk.trans (Nat.mod_eq_of_lt (hk ▸ hlt)).symm)).symm
  have hcard : bad.card = p - 1 := by
    rw [card_image_of_injOn, Nat.card_Ico]
    intro a ha b hb hab
    change a ∈ Ico 1 p at ha
    change b ∈ Ico 1 p at hb
    have hlt (k : ℕ) (hk : k < p) : p * k < p ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left hk hp.pos
    have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hab
    rw [Nat.mod_eq_of_lt (hlt _ (mem_Ico.mp ha).2),
      Nat.mod_eq_of_lt (hlt _ (mem_Ico.mp hb).2)] at he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he
  refine ⟨univ \ bad, fun n => by simp [hb], ?_⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, hcard,
    Nat.cast_sub ((Nat.sub_le _ _).trans (Nat.le_self_pow (by decide) p) : p - 1 ≤ p ^ 2), Nat.cast_sub hp.one_lt.le, Nat.cast_one,
    Nat.cast_pow, hitRate]
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  field_simp

-- The Chinese remainder theorem multiplies the fractions of allowed residues.
private theorem sieve_residues (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∃ R : Finset (ZMod (∏ p ∈ s, p ^ 2)),
      (∀ n : ℕ, (n : ZMod (∏ p ∈ s, p ^ 2)) ∈ R ↔ ∀ p ∈ s, ¬ hits p n) ∧
        (R.card : ℝ) / ((∏ p ∈ s, p ^ 2 : ℕ) : ℝ) = ∏ p ∈ s, (1 - hitRate p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨univ, fun _ => iff_of_true (mem_univ _) (by simp), by simp⟩
  | insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    obtain ⟨A, hA, hAc⟩ := residues_single hprime
    obtain ⟨B, hB, hBc⟩ := ih fun q hq => hs q (mem_insert_of_mem hq)
    have hc : (p ^ 2).Coprime (∏ q ∈ s, q ^ 2) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes hprime (hs q (mem_insert_of_mem hq))).mpr
        (fun he => hp (he ▸ hq)) |>.pow _ _
    let e := ZMod.chineseRemainder hc
    have he (n : ℕ) : e ((n : ℕ) : ZMod (p ^ 2 * ∏ q ∈ s, q ^ 2)) =
        ((n : ZMod (p ^ 2)), (n : ZMod (∏ q ∈ s, q ^ 2))) := by
      rw [map_natCast]
      rfl
    rw [prod_insert hp]
    refine ⟨(A ×ˢ B).map e.toEquiv.symm.toEmbedding, ?_, ?_⟩
    · intro n
      rw [mem_map_equiv, Equiv.symm_symm]
      change e (n : ZMod (p ^ 2 * ∏ q ∈ s, q ^ 2)) ∈ A ×ˢ B ↔ _
      rw [he, mem_product, hA, hB, forall_mem_insert]
    · rw [card_map, card_product, Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm, hAc, hBc,
        prod_insert hp]

private theorem eventually_frequency_residues_lt {M : ℕ} (hM : 0 < M)
    (R : Finset (ZMod M)) {P : ℕ → Prop} (hP : ∀ n, P n → (n : ZMod M) ∈ R)
    {ε : ℝ} (hε : (R.card : ℝ) / M < ε) :
    ∀ᶠ N in atTop, frequency P N < ε := by
  classical
  letI : NeZero M := ⟨hM.ne'⟩
  have hcount (N : ℕ) : ((Icc 1 N).filter P).card ≤ R.card * (N / M + 1) := by
    rw [← card_range (N / M + 1), ← card_product]
    refine card_le_card_of_injOn (Nat.residueClassesEquiv M) ?_ (Nat.residueClassesEquiv M).injective.injOn
    intro n hn
    change n ∈ (Icc 1 N).filter P at hn
    change ((n : ZMod M), n / M) ∈ R ×ˢ range (N / M + 1)
    exact mem_product.mpr ⟨hP n (mem_filter.mp hn).2,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))⟩
  have hlimit : Tendsto (fun N : ℕ => (R.card : ℝ) / M + (R.card : ℝ) / N) atTop
      (𝓝 ((R.card : ℝ) / M)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (R.card : ℝ)).const_add ((R.card : ℝ) / M)
  filter_upwards [hlimit.eventually_lt_const hε, eventually_ge_atTop (1 : ℕ)] with N hN hp
  apply lt_of_le_of_lt _ hN
  have hp' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := by
    rw [le_div_iff₀ hM']
    exact_mod_cast Nat.div_mul_le_self N M
  unfold frequency
  apply (div_le_iff₀ hp').mpr
  have hh : (((Icc 1 N).filter P).card : ℝ) ≤ (R.card : ℝ) * (((N / M : ℕ) : ℝ) + 1) := by
    exact_mod_cast hcount N
  calc
    _ ≤ (R.card : ℝ) * ((N : ℝ) / M + 1) := hh.trans (by gcongr)
    _ = _ := by field_simp

private theorem eventually_avoid_lt (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {ε : ℝ} (hε : Real.exp (-(∑ p ∈ s, hitRate p)) < ε) :
    ∀ᶠ N in atTop, frequency (fun n => ∀ p ∈ s, ¬ hits p n) N < ε := by
  obtain ⟨R, hR, hcard⟩ := sieve_residues s hs
  refine eventually_frequency_residues_lt
    (prod_pos fun p hp => pow_pos (hs p hp).pos _) R (fun n => (hR n).mpr) ?_
  rw [hcard]
  apply lt_of_le_of_lt _ hε
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod ?_ (fun p _ => Real.one_sub_le_exp_neg _)
  intro p hp
  have h : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
  unfold hitRate
  linarith [div_le_one_of_le₀ h (by positivity), show (0 : ℝ) ≤ 1 / (p : ℝ)^2 by positivity]


-- The pole gives a positive lower bound after multiplying by x - 1.
-- Summable prime reciprocals would force this product to tend to zero.
private theorem prime_ap_divergence {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) := by
  classical
  intro H
  let f (x : ℝ) (n : ℕ) : ℝ := (x - 1) * (vonMangoldt.residueClass a n / (n : ℝ) ^ x)
  let g (n : ℕ) : ℝ :=
    (if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) +
    (if n.Prime then 0 else vonMangoldt.residueClass a n) / n
  have hg : Summable g := H.add (vonMangoldt.summable_residueClass_non_primes_div a)
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 1, x ∈ Set.Ioc (1 : ℝ) 2 := by
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1),
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with x h1 h2
    exact ⟨h1, h2.le⟩
  have hbound : ∀ᶠ x : ℝ in 𝓝[>] 1, ∀ n, ‖f x n‖ ≤ g n := by
    filter_upwards [hx] with x hx n
    have hx1 : 0 < x - 1 := sub_pos.mpr hx.1
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity [vonMangoldt.residueClass_nonneg a n])]
    by_cases hp : n.Prime
    · by_cases hn : (n : ZMod q) = a
      · simp only [g, hp, hn, and_self, if_true, zero_div, add_zero,
          vonMangoldt.residueClass, Set.indicator_of_mem (show n ∈ {k : ℕ | (k : ZMod q) = a} from hn),
          vonMangoldt_apply_prime hp]
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
        have hlog := Real.log_le_rpow_div hn0.le hx1
        rw [show (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) * n by
          conv_rhs => enter [2]; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0]
          ring_nf]
        calc
          _ = ((x - 1) * Real.log n) / ((n : ℝ) ^ (x - 1) * n) := by ring
          _ ≤ (n : ℝ) ^ (x - 1) / ((n : ℝ) ^ (x - 1) * n) :=
            div_le_div_of_nonneg_right (by
              simpa [mul_comm] using (le_div_iff₀ hx1).mp hlog) (by positivity)
          _ = _ := by field_simp
      · simp [g, hp, hn, vonMangoldt.residueClass]
    · simp only [g, hp, false_and, if_false, zero_add]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hpow : (n : ℝ) ≤ (n : ℝ)^x := by
          conv_lhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hx.1.le
        calc
          _ ≤ 1 * (vonMangoldt.residueClass a n / (n : ℝ) ^ x) := by
            exact mul_le_mul_of_nonneg_right (by linarith [hx.2])
              (div_nonneg (vonMangoldt.residueClass_nonneg a n) (by positivity))
          _ ≤ _ := by
            rw [one_mul]
            exact div_le_div_of_nonneg_left (vonMangoldt.residueClass_nonneg a n)
              (by exact_mod_cast hn) hpow
  have hpoint (n : ℕ) : Tendsto (fun x : ℝ => f x n) (𝓝[>] 1) (𝓝 (0 : ℝ)) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hc : ContinuousAt (fun x : ℝ => f x n) 1 := by
        unfold f
        fun_prop (disch := positivity)
      simpa [ContinuousWithinAt, f] using hc.continuousWithinAt (s := Set.Ioi 1)
  have hlim : Tendsto (fun x : ℝ => ∑' n, f x n) (𝓝[>] 1) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hg hpoint hbound
  obtain ⟨C, hC⟩ := vonMangoldt.LSeries_residueClass_lower_bound ha
  have hsmall : Tendsto (fun x : ℝ => (q.totient : ℝ)⁻¹ - C * (x - 1)) (𝓝[>] 1)
      (𝓝 ((q.totient : ℝ)⁻¹)) := by
    have hc : ContinuousAt (fun x : ℝ => (q.totient : ℝ)⁻¹ - C * (x - 1)) 1 := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 1)
  have hle : ∀ᶠ x : ℝ in 𝓝[>] 1, (q.totient : ℝ)⁻¹ - C * (x - 1) ≤ ∑' n, f x n := by
    filter_upwards [hx] with x hx
    have hpos : 0 < x - 1 := sub_pos.mpr hx.1
    simp only [f, tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left (hC hx) hpos.le
    rw [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_comm (x - 1) C] at h
    exact h
  have hpos : 0 < (q.totient : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  exact hpos.not_ge (le_of_tendsto_of_tendsto hsmall hlim hle)

private theorem choose_sieve {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (excluded : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ZMod q) = a) ∧ Disjoint s excluded ∧
      ∀ᶠ N in atTop, frequency (fun n => ∀ p ∈ s, ¬ hits p n) N < ε := by
  classical
  let B : ℝ := 1 - Real.log ε
  have large : ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ZMod q) = a) ∧
      Disjoint s excluded ∧ B < ∑ p ∈ s, hitRate p := by
    by_contra! H
    apply prime_ap_divergence ha
    apply summable_of_sum_le (c := 2 * B + ∑ p ∈ excluded, (1 : ℝ) / p)
    · intro p
      change 0 ≤ (if p.Prime ∧ (p : ZMod q) = a then (1 : ℝ) / p else 0)
      split <;> positivity
    · intro u
      let t : Finset ℕ := u.filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)
      let s := t \ excluded
      have ht (p : ℕ) (hp : p ∈ t) : p.Prime ∧ (p : ZMod q) = a := (mem_filter.mp hp).2
      have hs : s ⊆ t := sdiff_subset
      have hd : Disjoint s excluded :=
        disjoint_left.mpr fun p hp he => (mem_sdiff.mp hp).2 he
      have hB := H s (fun p hp => ht p (hs hp)) hd
      rw [← sum_filter]
      change (∑ p ∈ t, (1 : ℝ) / p) ≤ _
      have hsplit : (∑ p ∈ s, (1 : ℝ) / p) + (∑ p ∈ t ∩ excluded, (1 : ℝ) / p) =
          ∑ p ∈ t, (1 : ℝ) / p := by
        rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
      have hrem : (∑ p ∈ t ∩ excluded, (1 : ℝ) / p) ≤ ∑ p ∈ excluded, (1 : ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ => by positivity
      have hsum : (∑ p ∈ s, (1 : ℝ) / p) ≤ 2 * (∑ p ∈ s, hitRate p) := by
        rw [mul_sum]
        exact sum_le_sum fun p hp => by linarith [hitRate_lower (ht p (hs hp)).1]
      linarith
  obtain ⟨s, hs, hd, hB⟩ := large
  refine ⟨s, hs, hd, eventually_avoid_lt s (fun p hp => (hs p hp).1) ?_⟩
  rw [← Real.exp_log hε, Real.exp_lt_exp]
  change 1 - Real.log ε < _ at hB
  linarith

private theorem root_for_prime {p : ℕ} (hp : p.Prime) (hr : (p : ZMod 3) = 1) :
    ∃ a : ZMod p, IsUnit a ∧ a ^ 2 + a + 1 = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hr' : p % 3 = 1 := by
    simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val hr
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  have hu' : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one _
  have hcube : (u : ZMod p) ^ 3 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) hu'
  have hnot : (u : ZMod p) - 1 ≠ 0 := by
    intro H
    have h : u = 1 := Units.ext (sub_eq_zero.mp H)
    simp [h] at hu
  refine ⟨u, u.isUnit, (mul_eq_zero.mp ?_).resolve_left hnot⟩
  linear_combination hcube

private theorem sigma_prime_sq {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_apply_prime_pow hq]
  simp [Finset.sum_range_succ]
  ac_rfl

private theorem two_hits_sigma {n p q r : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hqn : hits q n) (hrn : hits r n)
    (hqp : p ∣ σ 1 (q ^ 2)) (hrp : p ∣ σ 1 (r ^ 2)) :
    p ^ 2 ∣ σ 1 (n ^ 2) := by
  have hexp {a : ℕ} (ha : a.Prime) (han : hits a n) : (n ^ 2).factorization a = 2 := by
    have h1 := ha.factorization_pos_of_dvd hn han.1
    have h2 := mt (ha.pow_dvd_iff_le_factorization hn).mpr han.2
    have he : n.factorization a = 1 := by omega
    simp [Nat.factorization_pow, he]
  have hm {a : ℕ} (ha : a.Prime) (han : hits a n) : a ∈ (n ^ 2).factorization.support := by
    rw [Finsupp.mem_support_iff, hexp ha han]
    decide
  let f (a : ℕ) := σ 1 (a ^ (n ^ 2).factorization a)
  have hsub : {q, r} ⊆ (n ^ 2).factorization.support := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hm hq hqn
    · exact hm hr hrn
  have hdiv := prod_dvd_prod_of_subset _ _ f hsub
  rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hn)]
  apply dvd_trans _ hdiv
  simpa only [prod_insert (notMem_singleton.mpr hqr), prod_singleton, f, hexp hq hqn,
    hexp hr hrn, pow_two (a := p)]
    using Nat.mul_dvd_mul hqp hrp

-- Choose two disjoint finite sets of primes in the same residue class.
-- A prime dividing n exactly once from each set supplies two factors of p.
private theorem vanishes_sigma_failure {p : ℕ} (hp : p.Prime) (hr : (p : ZMod 3) = 1) :
    Vanishes (fun n => 0 < n ∧ ¬ p ^ 2 ∣ σ 1 (n ^ 2)) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, ha, haeq⟩ := root_for_prime hp hr
  intro ε hε
  obtain ⟨s, hs, _, hsε⟩ := choose_sieve ha ∅ (show 0 < ε / 2 by positivity)
  obtain ⟨t, ht, hts, htε⟩ := choose_sieve ha s (show 0 < ε / 2 by positivity)
  have hdiv {q : ℕ} (hq : q.Prime ∧ (q : ZMod p) = a) : p ∣ σ 1 (q ^ 2) := by
    rw [← ZMod.natCast_eq_zero_iff, sigma_prime_sq hq.1]
    push_cast
    simpa only [hq.2] using haeq
  have hcover (n : ℕ) (hn : 0 < n ∧ ¬ p ^ 2 ∣ σ 1 (n ^ 2)) :
      (∀ q ∈ s, ¬ hits q n) ∨ (∀ r ∈ t, ¬ hits r n) := by
    by_contra! h
    obtain ⟨⟨q, hqs, hqn⟩, ⟨r, hrt, hrn⟩⟩ := h
    have hne : q ≠ r := fun he => (disjoint_left.mp hts) hrt (he ▸ hqs)
    exact hn.2 (two_hits_sigma hn.1.ne' (hs q hqs).1 (ht r hrt).1 hne hqn hrn
      (hdiv (hs q hqs)) (hdiv (ht r hrt)))
  filter_upwards [hsε, htε] with N hNs hNt
  have hmono := frequency_mono hcover N
  linarith [frequency_or (fun n => ∀ q ∈ s, ¬ hits q n) (fun n => ∀ r ∈ t, ¬ hits r n) N]

private theorem vanishes_gcd_equality :
    Vanishes (fun n => 0 < n ∧ Nat.gcd n (σ 1 (n ^ 2)) = Nat.gcd (n ^ 2) (σ 1 (n ^ 2))) := by
  classical
  intro ε hε
  obtain ⟨s, hs, _, hS⟩ := choose_sieve (isUnit_one : IsUnit (1 : ZMod 3)) ∅
    (show 0 < ε / 2 by positivity)
  have hF := vanishes_exists_finset s (fun p n => 0 < n ∧ ¬ p ^ 2 ∣ σ 1 (n ^ 2))
    (fun p hp => vanishes_sigma_failure (hs p hp).1 (hs p hp).2)
    (ε / 2) (by positivity)
  have hcover (n : ℕ) (hn : 0 < n ∧ Nat.gcd n (σ 1 (n ^ 2)) =
      Nat.gcd (n ^ 2) (σ 1 (n ^ 2))) :
      (∀ p ∈ s, ¬ hits p n) ∨ (∃ p ∈ s, 0 < n ∧ ¬ p ^ 2 ∣ σ 1 (n ^ 2)) := by
    by_cases h : ∀ p ∈ s, ¬ hits p n
    · exact Or.inl h
    · push Not at h
      obtain ⟨p, hp, hpn⟩ := h
      refine Or.inr ⟨p, hp, hn.1, fun hd => hpn.2 ?_⟩
      have he := Nat.dvd_gcd (pow_dvd_pow_of_dvd hpn.1 2) hd
      rw [← hn.2] at he
      exact he.trans (Nat.gcd_dvd_left n _)
  filter_upwards [hS, hF] with N hNs hNf
  have hmono := frequency_mono hcover N
  linarith [frequency_or (fun n => ∀ p ∈ s, ¬ hits p n)
    (fun n => ∃ p ∈ s, 0 < n ∧ ¬ p ^ 2 ∣ σ 1 (n ^ 2)) N]

theorem result : type_of% @OMA.S_arxiv_2202_08116_c2.main := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [vanishes_gcd_equality ε hε] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  unfold frequency at hN
  convert hN using 2
  unfold S_arxiv_2202_08116_c2.count
  congr 2
  ext n
  simp only [mem_filter, mem_Icc]
  omega

end OMA.P_arxiv_2202_08116_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08116_c2.main :=
  OMA.P_arxiv_2202_08116_c2.result
