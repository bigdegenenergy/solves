import OMAStatements.S_oeis_a052130_c3

/-!
Proof of `OMA.S_oeis_a052130_c3.main`.
The `threshold` and `step` lemmas adapt the argument from `oeis-a052130-c2` to the subtraction-free
definition `counted m n` (using `n + cardFactors k = m`), and are extended here to all `m, n : ℕ`,
eventual constancy, the Beatty complement identity `A117630 n = T n`, the A126281 identities, and
the refutation of the shifted printed indexing `T n = A117630 (n + 1) = A126281 n`.
-/

namespace OMA.P_oeis_a052130_c3

open OMA.S_oeis_a052130_c3 ArithmeticFunction

private noncomputable def T (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊

private lemma log_three_halves_pos : 0 < Real.log (3 / 2) :=
  Real.log_pos (by norm_num)

private lemma log_three_nonneg : 0 ≤ Real.log 3 :=
  Real.log_nonneg (by norm_num)

private lemma ratio_gt_two : (2 : ℝ) < Real.log 3 / Real.log (3 / 2) := by
  rw [lt_div_iff₀ log_three_halves_pos]
  have h1 : (2 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ (2 : ℕ)) := by
    rw [Real.log_pow]
    norm_num
  rw [h1]
  exact Real.log_lt_log (by positivity) (by norm_num)

private lemma two_mul_le_T (n : ℕ) : 2 * n ≤ T n := by
  unfold T
  rw [Nat.le_floor_iff (div_nonneg (mul_nonneg (Nat.cast_nonneg n) log_three_nonneg)
    log_three_halves_pos.le)]
  push_cast
  rw [mul_div_assoc]
  nlinarith [ratio_gt_two, Nat.cast_nonneg (α := ℝ) n]

private lemma strictMono_T : StrictMono T := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hle : (T n : ℝ) ≤ (n : ℝ) * Real.log 3 / Real.log (3 / 2) :=
    Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg n) log_three_nonneg)
      log_three_halves_pos.le)
  have hstep : ((T n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log 3 / Real.log (3 / 2) := by
    push_cast
    rw [add_mul, add_div, one_mul]
    linarith [ratio_gt_two]
  have hsucc : T n + 1 ≤ T (n + 1) := Nat.le_floor hstep
  omega

private lemma threshold {m n : ℕ} (h : n ≤ m) :
    T n ≤ m ↔ (2 : ℕ) ^ (m + 1) < 3 ^ (m + 1 - n) := by
  unfold T
  rw [← Nat.lt_succ_iff,
    Nat.floor_lt (div_nonneg (mul_nonneg (Nat.cast_nonneg n) log_three_nonneg)
      log_three_halves_pos.le),
    div_lt_iff₀ log_three_halves_pos]
  have eq : (2 : ℕ) ^ (m + 1) < 3 ^ (m + 1 - n) ↔
      (2 : ℝ) ^ (m + 1) < 3 ^ (m + 1 - n) := by norm_cast
  rw [eq, ← Real.log_lt_log_iff (by positivity : (0 : ℝ) < 2 ^ (m + 1))
      (by positivity : (0 : ℝ) < 3 ^ (m + 1 - n)),
    Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num),
    Nat.cast_sub (by omega : n ≤ m + 1)]
  constructor <;> intro H <;> linarith

private lemma threshold_le {m n : ℕ} (h : n ≤ m) :
    m ≤ T n ↔ (3 : ℕ) ^ (m - n) ≤ 2 ^ m := by
  unfold T
  rw [Nat.le_floor_iff (div_nonneg (mul_nonneg (Nat.cast_nonneg n) log_three_nonneg)
      log_three_halves_pos.le),
    le_div_iff₀ log_three_halves_pos]
  have eq : (3 : ℕ) ^ (m - n) ≤ 2 ^ m ↔ (3 : ℝ) ^ (m - n) ≤ (2 : ℝ) ^ m := by norm_cast
  rw [eq, ← Real.log_le_log_iff (by positivity : (0 : ℝ) < 3 ^ (m - n))
      (by positivity : (0 : ℝ) < 2 ^ m),
    Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num),
    Nat.cast_sub h]
  constructor <;> intro H <;> linarith

private lemma lower_prod (c : ℕ) (l : List ℕ) (h : ∀ p ∈ l, c ≤ p) :
    c ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun p hp => h p (by simp [hp]))

private lemma N_zero (m : ℕ) : N m 0 = 1 := by
  have hset : counted m 0 = {2 ^ m} := by
    ext k
    simp only [counted, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, zero_add]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hcf⟩
      have b := lower_prod 2 k.primeFactorsList (fun p hp =>
        (Nat.prime_of_mem_primeFactorsList hp).two_le)
      rw [Nat.prod_primeFactorsList (by omega), ← cardFactors_apply, hcf] at b
      omega
    · rintro rfl
      refine ⟨⟨Nat.one_le_pow m 2 (by decide), le_rfl⟩, ?_⟩
      exact cardFactors_apply_prime_pow Nat.prime_two
  simp [N, hset]

private lemma N_le_succ (m n : ℕ) : N m n ≤ N (m + 1) n := by
  let s := (counted m n).image (fun x => 2 * x)
  have sc : s.card = N m n :=
    Finset.card_image_of_injective _ (fun x y e =>
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e)
  have sub : s ⊆ counted (m + 1) n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [counted, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    rw [pow_succ, cardFactors_mul (by decide) (by omega : x ≠ 0),
      cardFactors_apply_prime Nat.prime_two]
    omega
  rw [← sc]
  exact Finset.card_le_card sub

private lemma N_mono (n : ℕ) : Monotone (fun m => N m n) :=
  monotone_nat_of_le_succ fun m => N_le_succ m n

private lemma step {m n : ℕ} (h : n ≤ m) :
    N (m + 1) n = N m n ↔ 2 ^ (m + 1) < (3 : ℕ) ^ (m + 1 - n) := by
  let s := (counted m n).image (fun x => 2 * x)
  have sc : s.card = N m n :=
    Finset.card_image_of_injective _ (fun x y e =>
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e)
  have sub : s ⊆ counted (m + 1) n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [counted, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    rw [pow_succ, cardFactors_mul (by decide) (by omega : x ≠ 0),
      cardFactors_apply_prime Nat.prime_two]
    omega
  constructor
  · intro e
    by_contra! le
    have same : s = counted (m + 1) n := Finset.eq_of_subset_of_card_le sub (by
      change N (m + 1) n ≤ s.card
      rw [sc, e])
    have mem : 3 ^ (m + 1 - n) ∈ s := by
      rw [same]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.one_le_pow _ 3 (by decide), le⟩, ?_⟩
      rw [cardFactors_apply_prime_pow Nat.prime_three]
      omega
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp mem
    exact (by decide : ¬ (2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow ⟨x, hx.symm⟩)
  · intro lt
    have rev : counted (m + 1) n ⊆ s := by
      intro y hy
      simp only [counted, Finset.mem_filter, Finset.mem_Icc, pow_succ] at hy
      have dvd : 2 ∣ y := by
        by_contra no
        have b := lower_prod 3 y.primeFactorsList (by
          intro p hp
          have a := (Nat.prime_of_mem_primeFactorsList hp).two_le
          have ne : p ≠ 2 := by
            rintro rfl
            exact no (Nat.dvd_of_mem_primeFactorsList hp)
          omega)
        rw [Nat.prod_primeFactorsList (by omega), ← cardFactors_apply] at b
        have hlen : cardFactors y = m + 1 - n := by omega
        rw [hlen] at b
        rw [pow_succ] at lt
        omega
      obtain ⟨x, rfl⟩ := dvd
      refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      rw [cardFactors_mul (by decide) (by omega : x ≠ 0),
        cardFactors_apply_prime Nat.prime_two] at hy
      simp only [counted, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← sc, Finset.Subset.antisymm sub rev]
    rfl

private lemma part1 (n : ℕ) :
    ∃ a : ℕ, ∀ m : ℕ, N m n = a ↔ T n ≤ m := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, fun m => ?_⟩
    have hT0 : T 0 = 0 := by simp [T]
    simp [N_zero, hT0]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hTn : n + 1 ≤ T n := by
      have := two_mul_le_T n
      omega
    refine ⟨N (T n) n, fun m => ?_⟩
    constructor
    · intro hm
      by_contra! hlt
      let p := T n - 1
      have hp_succ : p + 1 = T n := by omega
      have hnp : n ≤ p := by omega
      have hmp : m ≤ p := by omega
      have hnot_lt : ¬ (2 : ℕ) ^ (p + 1) < 3 ^ (p + 1 - n) := by
        rw [← threshold hnp]
        omega
      have hne : N (p + 1) n ≠ N p n := by
        intro heq
        exact hnot_lt ((step hnp).mp heq)
      have hle_step : N p n ≤ N (p + 1) n := N_le_succ p n
      have hlt_step : N p n < N (T n) n := by
        rw [← hp_succ]
        omega
      have hle_m : N m n ≤ N p n := N_mono n hmp
      omega
    · intro hle
      induction m, hle using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        have hnj : n ≤ j := by omega
        exact ((step hnj).mpr ((threshold hnj).mp hj)).trans ih

private lemma pow_two_ne_pow_three {a b : ℕ} (ha : 1 ≤ a) : (2 : ℕ) ^ a ≠ 3 ^ b := by
  intro h
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  rw [h] at h2
  exact (by decide : ¬ (2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h2)

private lemma compl_A056576_iff (m : ℕ) :
    m ∉ Set.range A056576 ↔ m ∈ Set.range (fun i : ℕ => T (i + 1)) := by
  constructor
  · intro hm
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      exact hm ⟨0, by simp [A056576]⟩
    let k := Nat.log 3 (2 ^ m)
    have hk1 : 3 ^ k ≤ 2 ^ m := Nat.pow_log_le_self 3 (by positivity)
    have hk2 : 2 ^ m < 3 ^ (k + 1) :=
      (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 3) (by positivity)).mp (Nat.lt_succ_self k)
    have hk3_le : 2 ^ (m + 1) ≤ 3 ^ (k + 1) := by
      by_contra! hlt
      exact hm ⟨k + 1, Nat.log_eq_of_pow_le_of_lt_pow (le_of_lt hk2) hlt⟩
    have hk3 : 2 ^ (m + 1) < 3 ^ (k + 1) :=
      lt_of_le_of_ne hk3_le (pow_two_ne_pow_three (by omega))
    have hk_lt_m : k < m := by
      have hlt3 : 3 ^ k < 2 ^ m :=
        lt_of_le_of_ne hk1 (Ne.symm (pow_two_ne_pow_three hm1))
      have h2le3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h2le3 hlt3)
    let n := m - k
    have hn1 : 1 ≤ n := by omega
    have hnm : n ≤ m := by omega
    have hsub1 : m - n = k := by omega
    have hsub2 : m + 1 - n = k + 1 := by omega
    have hle1 : m ≤ T n := (threshold_le hnm).mpr (by rw [hsub1]; exact hk1)
    have hle2 : T n ≤ m := (threshold hnm).mpr (by rw [hsub2]; exact hk3)
    refine ⟨n - 1, ?_⟩
    have hnsucc : n - 1 + 1 = n := by omega
    dsimp only
    rw [hnsucc]
    exact le_antisymm hle2 hle1
  · rintro ⟨i, rfl⟩ ⟨r, hr⟩
    have hm1 : 2 * (i + 1) ≤ T (i + 1) := two_mul_le_T (i + 1)
    have hnm : i + 1 ≤ T (i + 1) := by omega
    have hbounds : 2 ^ T (i + 1) ≤ 3 ^ r ∧ 3 ^ r < 2 ^ (T (i + 1) + 1) :=
      (Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)).mp hr
    have hlo : 3 ^ (T (i + 1) - (i + 1)) ≤ 2 ^ T (i + 1) :=
      (threshold_le hnm).mp le_rfl
    have hhi : 2 ^ (T (i + 1) + 1) < 3 ^ (T (i + 1) + 1 - (i + 1)) :=
      (threshold hnm).mp le_rfl
    let k := T (i + 1) - (i + 1)
    have hlo_lt : 3 ^ k < 2 ^ T (i + 1) :=
      lt_of_le_of_ne hlo (Ne.symm (pow_two_ne_pow_three (by omega)))
    have hhi' : 2 ^ (T (i + 1) + 1) < 3 ^ (k + 1) := by
      have hk1 : T (i + 1) + 1 - (i + 1) = k + 1 := by omega
      rwa [hk1] at hhi
    by_cases hrk : r ≤ k
    · have hpow : 3 ^ r ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hrk
      omega
    · have hrk1 : k + 1 ≤ r := by omega
      have hpow : 3 ^ (k + 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hrk1
      omega

private lemma T_eq_A117630 {n : ℕ} (hn : 1 ≤ n) : T n = A117630 n := by
  let p : ℕ → Prop := fun m => m ∉ Set.range A056576
  let f : ℕ → ℕ := fun i => T (i + 1)
  have hf : StrictMono f := strictMono_T.comp fun _ _ h => Nat.succ_lt_succ h
  have hset : Set.ofPred p = Set.range f := by
    ext m
    exact compl_A056576_iff m
  have hinf : (Set.ofPred p).Infinite := by
    rw [hset]
    exact Set.infinite_range_of_injective hf.injective
  have heq : Set.EqOn f (Nat.nth p)
      { k : ℕ | ∀ hfi : Set.Finite (Set.ofPred p), k < hfi.toFinset.card } := by
    refine Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f ?_ ?_ (hf.strictMonoOn _)
    · intro m hm
      obtain ⟨i, rfl⟩ := (compl_A056576_iff m).mp hm
      exact ⟨i, fun hfi => (hinf hfi).elim, rfl⟩
    · intro i _
      exact (compl_A056576_iff (f i)).mpr ⟨i, rfl⟩
  have hmem : n - 1 ∈ { k : ℕ | ∀ hfi : Set.Finite (Set.ofPred p), k < hfi.toFinset.card } :=
    fun hfi => (hinf hfi).elim
  have hres := heq hmem
  have hnsucc : n - 1 + 1 = n := by omega
  simpa [f, A117630, p, hnsucc] using hres

private lemma A126281_one : A126281 1 = 1 := by
  unfold A126281
  apply le_antisymm
  · exact Nat.sInf_le ⟨le_rfl, fun j _ => by simp [N_zero]⟩
  · exact le_csInf ⟨1, le_rfl, fun j _ => by simp [N_zero]⟩ (fun _ hm => hm.1)

private lemma T_eq_A126281_succ {n : ℕ} (hn : 1 ≤ n) : T n = A126281 (n + 1) := by
  obtain ⟨a, ha⟩ := part1 n
  let S : Set ℕ := { m : ℕ | n + 1 ≤ m ∧ ∀ j : ℕ, m ≤ j → N j n = N m n }
  have hT_mem : T n ∈ S := by
    refine ⟨?_, fun j hj => ?_⟩
    · have := two_mul_le_T n
      omega
    · rw [(ha j).mpr hj, (ha (T n)).mpr le_rfl]
  change T n = sInf S
  apply le_antisymm
  · refine le_csInf ⟨T n, hT_mem⟩ fun m hm => ?_
    have hj1 : m ≤ max m (T n) := le_max_left _ _
    have hj2 : T n ≤ max m (T n) := le_max_right _ _
    have hEq : N m n = a := by
      rw [← hm.2 (max m (T n)) hj1]
      exact (ha (max m (T n))).mpr hj2
    exact (ha m).mp hEq
  · exact Nat.sInf_le hT_mem

private lemma printed_indexing_false {n : ℕ} (hn : 1 ≤ n) :
    T n ≠ A117630 (n + 1) ∧ T n ≠ A126281 n ∧ A117630 (n + 1) ≠ A126281 n := by
  have hhi : T n < A117630 (n + 1) := by
    rw [← T_eq_A117630 (by omega : 1 ≤ n + 1)]
    exact strictMono_T (Nat.lt_succ_self n)
  have hlo : A126281 n < T n := by
    by_cases hn1 : n = 1
    · subst hn1
      rw [A126281_one]
      have h2 := two_mul_le_T 1
      omega
    · have h2 : 1 ≤ n - 1 := by omega
      have hpred : n - 1 + 1 = n := by omega
      have heq : A126281 n = T (n - 1) := by
        simpa [hpred] using (T_eq_A126281_succ h2).symm
      rw [heq]
      exact strictMono_T (by omega)
  omega

end OMA.P_oeis_a052130_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a052130_c3.main := by
  refine ⟨OMA.P_oeis_a052130_c3.part1, OMA.P_oeis_a052130_c3.A126281_one, fun n hn => ?_,
    fun n hn => OMA.P_oeis_a052130_c3.printed_indexing_false hn⟩
  have h1 := OMA.P_oeis_a052130_c3.T_eq_A117630 hn
  have h2 := OMA.P_oeis_a052130_c3.T_eq_A126281_succ hn
  exact ⟨h1, h1.symm.trans h2⟩
