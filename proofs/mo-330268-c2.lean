import OMAStatements.S_mo_330268_c2

open OMA.S_mo_330268_c2
open Polynomial UniqueFactorizationMonoid

private theorem count_scale (a b : ℕ → ℕ) (B K : ℕ) (hB : 0 < B)
    (hK : 0 < K) (ha : ∀ n, a n ≤ n) (hb : ∀ n, b n ≤ a n) (hab : ∀ n, a n ≤ K * b (B * n))
    (X : ℕ) (haX : 0 < a X) :
    ∃ N, X ≤ N ∧ 0 < a N ∧ a N ≤ (K * (2 * B)) * b N := by
  by_contra! h
  have hg (n : ℕ) (hn : X ≤ n) (hp : 0 < a n) :
      2 * B * a n < a (B * n) := by
    have hx : X ≤ B * n := hn.trans (by nlinarith)
    have hpos : 0 < a (B * n) := by
      have hmul := hab n
      by_contra! hh
      have hz : b (B * n) = 0 := by have := hb (B * n); omega
      simp [hz, Nat.not_le_of_gt hp] at hmul
    calc
      2 * B * a n ≤ 2 * B * (K * b (B * n)) := Nat.mul_le_mul_left _ (hab n)
      _ = K * (2 * B) * b (B * n) := by ac_rfl
      _ < a (B * n) := h _ hx hpos
  have hi (i : ℕ) : X ≤ B ^ i * X ∧ (2 * B) ^ i ≤ a (B ^ i * X) := by
    induction i with
    | zero => simpa using (Nat.succ_le_of_lt haX)
    | succ i ih =>
      have hh := hg _ ih.1 (lt_of_lt_of_le (pow_pos (by positivity) _) ih.2)
      rw [pow_succ', pow_succ', mul_assoc]
      exact ⟨ih.1.trans (by nlinarith), (Nat.mul_le_mul_left _ ih.2).trans hh.le⟩
  have hh := (hi X).2.trans (ha _)
  rw [mul_pow, mul_comm (2 ^ X)] at hh
  have hx : 2 ^ X ≤ X := Nat.le_of_mul_le_mul_left hh (pow_pos hB _)
  exact (X.lt_two_pow_self).not_ge hx

private theorem totient_mul_supported (a b : ℕ)
    (h : ∀ q, q.Prime → q ∣ b → q ∣ a) : (a * b).totient = a.totient * b := by
  induction b using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p b hp ih =>
    have hpa := h p hp (dvd_mul_right p b)
    have h₀ := ih (fun q hq hqb => h q hq (dvd_mul_of_dvd_right hqb _))
    rw [show a * (p * b) = p * (a * b) by ac_rfl,
      Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_left hpa _), h₀]
    ac_rfl

private theorem totient_finset {s : Finset ℕ} (h : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp' := h p (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul,
      Nat.totient_prime hp', ih (fun q hq => h q (Finset.mem_insert_of_mem hq))]
    apply Nat.Coprime.prod_right
    intro q hq
    apply (Nat.coprime_primes hp' (h q (Finset.mem_insert_of_mem hq))).mpr
    rintro rfl
    exact hp hq

private theorem totient_bound (n : ℕ) :
    n ≤ (if 2 ∣ n then 2 else 1) * n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p j hp hj =>
    have ht : 2 ∣ p ^ j ↔ 2 ∣ p := ⟨Nat.prime_two.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self _ hj.ne')⟩
    have h₁ : p ≤ (if 2 ∣ p then 2 else 1) * (p - 1) ^ 2 := by
      by_cases h : 2 ∣ p
      · have he : p = 2 := by
          by_contra hne
          exact Nat.prime_two.coprime_iff_not_dvd.mp
            ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hne)) h
        simp [he]
      · have hp3 : 3 ≤ p := by have := hp.two_le; by_contra! hh; interval_cases p; simp at h
        simp only [if_neg h, one_mul]
        have : p ≤ 2 * (p - 1) := by omega
        exact this.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega))
    simp only [ht, Nat.totient_prime_pow hp hj, mul_pow, mul_left_comm]
    have hpos : 1 ≤ p ^ (j - 1) := pow_pos hp.pos _
    calc
      p ^ j = p ^ (j - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hj]
      _ ≤ (p ^ (j - 1)) ^ 2 * ((if 2 ∣ p then 2 else 1) * (p - 1) ^ 2) :=
        Nat.mul_le_mul (by rw [pow_two]; simpa using Nat.mul_le_mul_left (p ^ (j - 1)) hpos) h₁
      _ = _ := by ac_rfl
  | coprime a b ha hb hc ih₁ ih₂ =>
    have he : (if 2 ∣ a * b then 2 else 1) =
        (if 2 ∣ a then 2 else 1) * (if 2 ∣ b then 2 else 1) := by
      by_cases h₁ : 2 ∣ a <;> by_cases h₂ : 2 ∣ b
      · exact False.elim (Nat.prime_two.not_dvd_one (hc ▸ Nat.dvd_gcd h₁ h₂))
      all_goals simp [Nat.prime_two.dvd_mul, h₁, h₂]
    rw [Nat.totient_mul hc, mul_pow, he]
    exact (Nat.mul_le_mul ih₁ ih₂).trans_eq (by ac_rfl)

private theorem small_prime_bound {k C m e p : ℕ} (hm : 0 < m) (he : 1 < e)
    (heq : m.totient = e ^ k) (hlog : (p : ℝ) ≤ C * |Real.logb e m|) :
    p ≤ C * (2 * k + 1) := by
  have heb : (1 : ℝ) < e := by exact_mod_cast he
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have hpow : m ≤ e ^ (2 * k + 1) := by
    calc
      m ≤ 2 * m.totient ^ 2 := (totient_bound m).trans
        (Nat.mul_le_mul_right _ (by split <;> omega))
      _ ≤ e ^ (2 * k + 1) := by
        rw [heq, ← pow_mul, pow_succ, Nat.mul_comm 2 k, mul_comm 2]
        exact Nat.mul_le_mul_left _ he
  have hl : Real.logb e m ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    apply (Real.logb_le_iff_le_rpow heb (by positivity)).2
    rw [Real.rpow_natCast]
    exact_mod_cast hpow
  rw [abs_of_nonneg (Real.logb_nonneg heb hm1)] at hlog
  exact_mod_cast hlog.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg C))

private theorem bad_multiple (k C n : ℕ) (hk : 2 ≤ k) (hn : 0 < n) (hel : Eligible k n) :
    let M := C * (2 * k + 1) + 2
    ∃ r, 0 < r ∧ r ≤ (M ^ M) ^ k ∧ Eligible k (n * r) ∧ ¬ Success k C (n * r) := by
  classical
  dsimp only
  obtain ⟨d, hd, ht⟩ := hel
  let M := C * (2 * k + 1) + 2
  let P := (Finset.Icc 2 M).filter fun q => q.Prime ∧ ¬ q ∣ n
  let s := ∏ q ∈ P, q
  let t := s.totient
  let r := s * t ^ (k - 1)
  have hpP (q : ℕ) (hq : q ∈ P) := Finset.mem_filter.mp hq
  have hs : n.Coprime s := Nat.Coprime.prod_right fun q hq =>
    ((hpP q hq).2.1.coprime_iff_not_dvd.mpr (hpP q hq).2.2).symm
  have hspos : 0 < s := Finset.prod_pos fun q hq => (hpP q hq).2.1.pos
  have htpos : 0 < t := Nat.totient_pos.mpr hspos
  have hr : 0 < r := mul_pos hspos (pow_pos htpos _)
  have hdiv (q : ℕ) (hq : q.Prime) (hqM : q ≤ M) : q ∣ n * s := by
    by_cases hqn : q ∣ n
    · exact dvd_mul_of_dvd_left hqn _
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, hqM⟩, hq, hqn⟩)) _
  have htot : (n * r).totient = (d * t) ^ k := by
    rw [show n * r = n * s * t ^ (k - 1) by simp [r, mul_assoc]]
    rw [totient_mul_supported, Nat.totient_mul hs, ht, mul_pow, mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
    intro q hq hqt
    apply hdiv q hq
    have hqt' := hq.dvd_of_dvd_pow hqt
    change q ∣ s.totient at hqt'
    rw [totient_finset (fun p hp => (hpP p hp).2.1)] at hqt'
    obtain ⟨p, hp, hqp⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff (fun p : ℕ => p - 1)).mp hqt'
    exact (Nat.le_of_dvd (by have := (hpP p hp).2.1.two_le; omega) hqp).trans
      ((Finset.mem_Icc.mp (hpP p hp).1).2 |> (Nat.sub_le p 1).trans)
  refine ⟨r, hr, ?_, ⟨d * t, hd.trans_le (by simpa using Nat.mul_le_mul_left d htpos), htot⟩, ?_⟩
  · have hP : P.card ≤ M := (Finset.card_le_card (show P ⊆ Finset.Icc 1 M from
        fun q hq => Finset.mem_Icc.mpr ⟨(hpP q hq).2.1.pos, (Finset.mem_Icc.mp (hpP q hq).1).2⟩)).trans_eq (by simp)
    have hb : s ≤ M ^ M := (Finset.prod_le_pow_card _ _ _ fun q hq =>
      (Finset.mem_Icc.mp (hpP q hq).1).2).trans (Nat.pow_le_pow_right (by dsimp [M]; omega) hP)
    calc
      r ≤ M ^ M * (M ^ M) ^ (k - 1) :=
        Nat.mul_le_mul hb (Nat.pow_le_pow_left ((Nat.totient_le s).trans hb) _)
      _ = (M ^ M) ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  · rintro ⟨e, p, he, heq, hp, hlog, hmod⟩
    have hpd : p ∣ n * r := by
      rw [show n * r = n * s * t ^ (k - 1) by simp [r, mul_assoc]]
      exact dvd_mul_of_dvd_left (hdiv p hp ((small_prime_bound (mul_pos hn hr) he heq hlog).trans
        (Nat.le_add_right ..))) _
    have hzero := Nat.modEq_zero_iff_dvd.mpr (dvd_pow (dvd_refl p) (by omega : e ≠ 0))
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp ((hmod.of_dvd hpd).symm.trans hzero))

theorem OMA.solution : type_of% @OMA.S_mo_330268_c2.main := by
  constructor
  · intro n p d instn instp h hd
    dsimp only
    have hK : Fintype.card (ZMod p) = p ^ 1 := by simp [ZMod.card]
    have hc : (normalizedFactors (cyclotomic n (ZMod p))).toFinset.card =
        n.totient / orderOf (ZMod.unitOfCoprime p h) := by
      simpa using normalizedFactors_cyclotomic_card hK h
    refine ⟨fun f hf => ?_, hc, ?_⟩
    · simpa using natDegree_of_mem_normalizedFactors_cyclotomic hK h hf
    · have he : p ^ d ≡ 1 [MOD n] ↔ orderOf (ZMod.unitOfCoprime p h) ∣ d := by
        rw [orderOf_dvd_iff_pow_eq_one, ← Units.val_inj]
        rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow]
        simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff (p ^ d) 1 n).symm
      rw [he, hc]
      exact ⟨fun hh => ⟨hh, Nat.div_le_div_left (Nat.le_of_dvd hd hh) (orderOf_pos _)⟩,
        And.left⟩
  · intro k hk C hC
    classical
    let M := C * (2 * k + 1) + 2
    let B := (M ^ M) ^ k
    have hB : 0 < B := by dsimp [B, M]; positivity
    have ha (N : ℕ) : (sample k N).card ≤ N := by
      simpa [sample] using (Finset.card_filter_le (Finset.Icc 1 N) (Eligible k))
    have hb (N : ℕ) : (failures k C N).card ≤ (sample k N).card :=
      Finset.card_filter_le _ _
    have hab (N : ℕ) : (sample k N).card ≤ B * (failures k C (B * N)).card := by
      let T := (Finset.Icc 1 B) ×ˢ failures k C (B * N)
      have hsub : sample k N ⊆ T.image (fun z => z.2 / z.1) := by
        intro n hn
        obtain ⟨hn, hel⟩ := Finset.mem_filter.mp hn
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
        obtain ⟨r, hr, hrB, he, hf⟩ := bad_multiple k C n hk hl hel
        refine Finset.mem_image.mpr ⟨(r, n * r), Finset.mem_product.mpr ⟨
          Finset.mem_Icc.mpr ⟨hr, hrB⟩, Finset.mem_filter.mpr ⟨?_, hf⟩⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨mul_pos hl hr,
            mul_comm B N ▸ Nat.mul_le_mul hu hrB⟩, he⟩
        · exact Nat.mul_div_cancel _ hr
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp [T]))
    refine ⟨B * (2 * B), by positivity, fun X => ?_⟩
    let Y := max X (2 ^ (k + 1))
    have hY : 0 < (sample k Y).card := Finset.card_pos.mpr ⟨2 ^ (k + 1),
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos (by decide) _), le_max_right _ _⟩,
        ⟨2, by decide, by simp [Nat.totient_prime_pow_succ Nat.prime_two]⟩⟩⟩
    obtain ⟨N, hN, hp, hcard⟩ := count_scale (fun N => (sample k N).card)
      (fun N => (failures k C N).card) B B hB hB ha hb hab Y hY
    exact ⟨N, (le_max_left _ _).trans hN, hp, hcard⟩
