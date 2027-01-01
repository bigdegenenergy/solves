import OMAStatements.S_mo_379558_c2

open OMA.S_mo_379558_c2
open scoped BigOperators

private theorem fermat_of_passes {a n : ℕ} (h : Passes a n) :
    (a : ZMod n) ^ (n - 1) = 1 := by
  obtain ⟨k, r, hn, hr, h | ⟨m, hm, h⟩⟩ := h
  · have hex : n - 1 = r * 2 ^ k := by rw [hn, Nat.add_sub_cancel_left, mul_comm]
    rw [hex, pow_mul, h, one_pow]
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, k = m + 1 + d := ⟨k - m - 1, by omega⟩
    have hex : n - 1 = (2 ^ m * r) * 2 * 2 ^ d := by
      rw [hn, Nat.add_sub_cancel_left, hd, pow_add, pow_succ]
      ring
    rw [hex, pow_mul, pow_mul, h, neg_one_sq, one_pow]

private theorem large_order {a p K : ℕ} (ha : 1 < a) (hp : a ^ K < p) (hp1 : 1 < p)
    (ho : 0 < orderOf (a : ZMod p)) :
    K < orderOf (a : ZMod p) := by
  by_contra! h
  have hlt : a ^ orderOf (a : ZMod p) < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) h) hp
  have hone : ((a ^ orderOf (a : ZMod p) : ℕ) : ZMod p) = 1 := by
    push_cast
    exact pow_orderOf_eq_one _
  have hval := congrArg ZMod.val hone
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (by omega : 1 < p)] at hval
  exact (ne_of_gt (one_lt_pow₀ ha (Nat.ne_of_gt ho))) hval

open Finset Filter
open scoped Topology

private theorem prime_batch (B : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ B < p) ∧
      L < ∑ p ∈ s, (1 / p : ℝ) ∧ (∑ p ∈ s, (1 / p : ℝ)) ≤ L + 1 := by
  classical
  let f (p : ℕ) : ℝ := if p.Prime ∧ B < p then 1 / p else 0
  have hf : ¬ Summable f := by
    intro hs
    let g := Set.indicator {p : ℕ | p.Prime} (fun p ↦ (1 / p : ℝ))
    have hg : Summable (g - f) := by
      apply summable_of_ne_finset_zero (s := range (B + 1))
      intro p hp
      have hb : B < p := by simpa [mem_range, Nat.lt_succ_iff] using hp
      by_cases h : p.Prime <;> simp [g, f, h, hb]
    exact not_summable_one_div_on_primes (by simpa [g] using hg.add hs)
  have hbig : ∃ s : Finset ℕ, L < ∑ p ∈ s, f p := by
    by_contra! h
    exact hf (summable_of_sum_le (fun p ↦ by dsimp [f]; positivity) h)
  obtain ⟨s, hs⟩ := hbig
  rw [show (∑ p ∈ s, f p) = ∑ p ∈ s.filter (fun p ↦ p.Prime ∧ B < p), (1 / p : ℝ) by
    rw [sum_filter]] at hs
  generalize he : s.filter (fun p ↦ p.Prime ∧ B < p) = t at hs
  have ht : ∀ p ∈ t, p.Prime ∧ B < p := by
    intro p hp
    rw [← he] at hp
    exact (mem_filter.mp hp).2
  clear he s
  induction t using Finset.induction_on with
  | empty => simp at hs; linarith
  | insert p t hpt ih =>
    by_cases h : L < ∑ q ∈ t, (1 / q : ℝ)
    · exact ih h (fun q hq ↦ ht q (mem_insert_of_mem hq))
    refine ⟨insert p t, ht, hs, ?_⟩
    have hp : (1 / p : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (ht p (mem_insert_self p t)).1.pos)).2
      (by exact_mod_cast (ht p (mem_insert_self p t)).1.one_lt.le)
    rw [sum_insert hpt]
    linarith

private theorem card_congruence (P : ℕ → Prop) [DecidablePred P] (x d : ℕ)
    (h : ∀ i j, P i → P j → i + 1 ≡ j + 1 [MOD d]) :
    ((range x).filter P).card ≤ x / d + 1 := by
  rw [← card_range (x / d + 1)]
  apply card_le_card_of_injOn (fun n : ℕ ↦ (n + 1) / d)
  · intro n hn
    have hn' := mem_range.mp (mem_filter.mp hn).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro i hi j hj hij
    have hm := h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    change (i + 1) % d = (j + 1) % d at hm
    change (i + 1) / d = (j + 1) / d at hij
    have hsum := Nat.mod_add_div (i + 1) d
    rw [hm, hij, Nat.mod_add_div] at hsum
    omega

open scoped Classical in
private theorem card_bad (a p K x : ℕ) (ha : 1 < a) (hK : 0 < K) (hp : p.Prime)
    (hpa : a ^ K < p) :
    (((range x).filter fun n ↦ p ∣ n + 1 ∧ Passes a (n + 1)).card : ℝ)
      ≤ (x : ℝ) / ((p : ℝ) * K) + 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let d := orderOf (a : ZMod p)
  have hap : a < p := (show a ≤ a ^ K by
    simpa using Nat.pow_le_pow_right (by omega : 0 < a) (show 1 ≤ K by omega)).trans_lt hpa
  have hnz : (a : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (not_le_of_gt hap) (Nat.le_of_dvd (by omega) h)
  have hd : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hnz
  have hdk : K < d := large_order ha hpa hp.one_lt (Nat.pos_of_dvd_of_pos hd (by omega))
  have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr
    fun h ↦ (not_le_of_gt (show p - 1 < p by omega)) (Nat.le_of_dvd (by omega) (h.trans hd))
  have hfer (n : ℕ) (hn : p ∣ n + 1 ∧ Passes a (n + 1)) : d ∣ n := by
    have hh := congrArg (ZMod.castHom hn.1 (ZMod p)) (fermat_of_passes hn.2)
    exact orderOf_dvd_of_pow_eq_one (by simpa only [map_pow, map_natCast, map_one, Nat.add_sub_cancel] using hh)
  have hc := card_congruence (fun n ↦ p ∣ n + 1 ∧ Passes a (n + 1)) x (p * d)
    (fun i j hi hj ↦ by
      rw [← hcop.lcm_eq_mul]
      exact Nat.mod_lcm (hi.1.modEq_zero_nat.trans hj.1.zero_modEq_nat)
        (((hfer i hi).modEq_zero_nat.trans (hfer j hj).zero_modEq_nat).add_right 1))
  calc
    _ ≤ ((x / (p * d) : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    _ ≤ (x : ℝ) / ((p : ℝ) * d) + 1 := by
      simpa only [Nat.cast_mul] using
        add_le_add (Nat.cast_div_le (α := ℝ) (m := x) (n := p * d)) (le_refl (1 : ℝ))
    _ ≤ _ := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
      gcongr <;> positivity

private theorem sieve_bound (S : Set ℕ) (a K : ℕ) (haS : a ∈ S) (ha : 1 < a)
    (hK : 0 < K) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a ^ K < p) (x : ℕ) :
    (count S x : ℝ) ≤ x * (∏ p ∈ s, (1 - (1 / p : ℝ))) +
      x * (∑ p ∈ s, (1 / p : ℝ)) / K + ((∏ p ∈ s, p).totient + s.card : ℕ) := by
  classical
  let M := ∏ p ∈ s, p
  have hM : 0 < M := prod_pos fun p hp ↦ (hs p hp).1.pos
  have hMs : M.primeFactors = s := Nat.primeFactors_prod fun p hp ↦ (hs p hp).1
  let A := (range x).filter fun n ↦ M.Coprime (n + 1)
  let D (p : ℕ) := (range x).filter fun n ↦ p ∣ n + 1 ∧ Passes a (n + 1)
  have hcover : count S x ≤ A.card + ∑ p ∈ s, (D p).card := by
    refine (card_le_card (t := A ∪ s.biUnion D) ?_).trans ((card_union_le A (s.biUnion D)).trans ?_)
    · intro n hn
      obtain ⟨hnx, hps⟩ := mem_filter.mp hn
      by_cases h : M.Coprime (n + 1)
      · exact mem_union_left _ (mem_filter.mpr ⟨hnx, h⟩)
      · obtain ⟨p, hp, hpM, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        have hpm : p ∈ s := hMs ▸ Nat.mem_primeFactors.mpr ⟨hp, hpM, hM.ne'⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨p, hpm, mem_filter.mpr ⟨hnx, hpn, hps.2.2 a haS⟩⟩)
    · exact Nat.add_le_add_left card_biUnion_le _
  have hA : A.card ≤ M.totient * (x / M + 1) := by
    refine (card_le_card_of_injOn (fun n : ℕ ↦ n + 1) (t := (Ico 1 (1 + x)).filter (M.Coprime))
      ?_ (fun i _ j _ h ↦ Nat.add_right_cancel h)).trans (Nat.Ico_filter_coprime_le 1 x hM.ne')
    intro n hn
    obtain ⟨hx, hc⟩ := mem_filter.mp hn
    change n + 1 ∈ (Ico 1 (1 + x)).filter (M.Coprime)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by have := mem_range.mp hx; omega⟩, hc⟩
  have hratio : (M.totient : ℝ) / M = ∏ p ∈ s, (1 - (1 / p : ℝ)) := by
    have h := Nat.totient_eq_mul_prod_factors M
    rw [hMs] at h
    have hh : (M.totient : ℝ) = M * ∏ p ∈ s, (1 - (1 / p : ℝ)) := by
      have hr := congrArg (fun r : ℚ ↦ (r : ℝ)) h
      push_cast at hr
      simpa only [one_div] using hr
    rw [hh, mul_comm, mul_div_cancel_right₀ _ (by positivity : (M : ℝ) ≠ 0)]
  have hAr : (A.card : ℝ) ≤ (x : ℝ) * (M.totient / (M : ℝ)) + M.totient := calc
    _ ≤ (M.totient : ℝ) * (((x / M : ℕ) : ℝ) + 1) := by exact_mod_cast hA
    _ ≤ (M.totient : ℝ) * ((x : ℝ) / M + 1) := by gcongr; exact Nat.cast_div_le
    _ = _ := by ring
  have hD : (∑ p ∈ s, ((D p).card : ℝ)) ≤ x * (∑ p ∈ s, (1 / p : ℝ)) / K + s.card := calc
    _ ≤ ∑ p ∈ s, ((x : ℝ) / ((p : ℝ) * K) + 1) :=
      sum_le_sum fun p hp ↦ card_bad a p K x ha hK (hs p hp).1 (hs p hp).2
    _ = (x : ℝ) * (∑ p ∈ s, (1 / p : ℝ)) / K + s.card := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum, sum_div]
      congr 1
      apply sum_congr rfl
      intro p hp
      rw [div_mul_eq_div_div, mul_one_div]
  have hcr : (count S x : ℝ) ≤ A.card + ∑ p ∈ s, ((D p).card : ℝ) := by exact_mod_cast hcover
  rw [hratio] at hAr
  push_cast
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_379558_c2.main := by
  classical
  intro S _ hS
  obtain ⟨a, haS, ha⟩ := hS
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨L, hL, hExp⟩ : ∃ L : ℝ, 0 ≤ L ∧ Real.exp (-L) < ε / 4 := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ ↦ -x) atTop atBot)
    exact ((eventually_ge_atTop 0).and (h.eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity)))).exists
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * (L + 1) / ε)
  have hK0 : 0 < K := by
    exact_mod_cast (lt_trans (by positivity : 0 < 4 * (L + 1) / ε) hK)
  obtain ⟨s, hs, hsum, hsum'⟩ := prime_batch (a ^ K) L hL
  have hprod : (∏ p ∈ s, (1 - (1 / p : ℝ))) ≤ ε / 4 := by
    calc
      _ ≤ Real.exp (∑ p ∈ s, -(1 / p : ℝ)) := by
        rw [Real.exp_sum]
        apply Finset.prod_le_prod
        · intro p hp
          have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).1.one_lt.le
          exact sub_nonneg.mpr ((div_le_one (by linarith)).2 hp')
        · intro p hp
          linarith [Real.add_one_le_exp (-(1 / p : ℝ))]
      _ ≤ Real.exp (-L) := by rw [sum_neg_distrib]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := hExp.le
  have hdiv : (∑ p ∈ s, (1 / p : ℝ)) / K ≤ ε / 4 := by
    have hk : 0 < (K : ℝ) := by exact_mod_cast hK0
    apply (div_le_iff₀ hk).2
    have hh := (div_lt_iff₀ hε).1 hK
    nlinarith
  let C : ℝ := ((∏ p ∈ s, p).totient + s.card : ℕ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (4 * C / ε),
    eventually_gt_atTop (0 : ℕ)] with x hx hx0
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx0
  have h := sieve_bound S a K haS ha hK0 s hs x
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hx').2
  have hc := (div_lt_iff₀ hε).1 hx
  have hp := mul_le_mul_of_nonneg_left hprod hx'.le
  have hd := mul_le_mul_of_nonneg_left hdiv hx'.le
  rw [← mul_div_assoc] at hd
  change 4 * C < (x : ℝ) * ε at hc
  change (count S x : ℝ) ≤ x * (∏ p ∈ s, (1 - (1 / p : ℝ))) +
    x * (∑ p ∈ s, (1 / p : ℝ)) / K + C at h
  nlinarith
