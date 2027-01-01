import OMAStatements.S_mo_281008_c2

open OMA.S_mo_281008_c2
open scoped BigOperators

open Finset

private theorem inclusion_bound (m n k : ℕ) (hn : n ≤ m) (hk : k ≤ n) :
    ((m - k).choose (n - k) : ℝ) ≤ (m.choose n : ℝ) * ((n : ℝ) / m)^k := by
  induction k generalizing m n with
  | zero => simp
  | succ k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hp : (n : ℝ) / m ≤ ((n : ℝ) + 1) / ((m : ℝ) + 1) := by
      by_cases h : m = 0
      · subst m
        simp
        positivity
      · have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h
        apply (div_le_div_iff₀ hm0 hm).2
        nlinarith
    have hc : (m.choose n : ℝ) =
        ((m+1).choose (n+1) : ℝ) * (((n : ℝ) + 1) / ((m : ℝ) + 1)) := by
      have h : ((m : ℝ)+1) * (m.choose n : ℝ) =
          ((m+1).choose (n+1) : ℝ) * ((n : ℝ)+1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m n
      rw [← mul_div_assoc]
      apply (eq_div_iff hm.ne').2
      simpa [mul_comm] using h
    simp only [Nat.succ_sub_succ_eq_sub, Nat.cast_succ]
    calc
      _ ≤ (m.choose n : ℝ) * ((n : ℝ) / m)^k := ih m n (by omega) (by omega)
      _ ≤ (m.choose n : ℝ) * (((n : ℝ)+1) / ((m : ℝ)+1))^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _) (by positivity)
      _ = _ := by rw [hc, pow_succ']; ring

private theorem subset_product_bound (m n : ℕ) (hn : n ≤ m) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) :
    ∑ S ∈ (univ : Finset (Fin m)).powersetCard n, ∏ i ∈ S, (1 + b i) ≤
      (m.choose n : ℝ) * ∏ i, (1 + (n : ℝ) / m * b i) := by
  classical
  let U : Finset (Fin m) := univ
  let F := U.powersetCard n
  let w (T : Finset (Fin m)) := ∏ i ∈ T, b i
  let p : ℝ := (n : ℝ) / m
  have hcnt (T : Finset (Fin m)) :
      ((F.filter (T ⊆ ·)).card : ℝ) ≤ (m.choose n : ℝ) * p^T.card := by
    by_cases h : T.card ≤ n
    · rw [card_filter_powersetCard_subset T U n (subset_univ _) h]
      simpa [U, p] using inclusion_bound m n T.card hn h
    · have hempty : F.filter (T ⊆ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro S hS
        obtain ⟨hSF, hTS⟩ := mem_filter.mp hS
        exact h ((card_le_card hTS).trans_eq (mem_powersetCard.mp hSF).2)
      rw [hempty]
      simp only [card_empty, Nat.cast_zero]
      positivity
  change ∑ S ∈ F, ∏ i ∈ S, (1 + b i) ≤ (m.choose n : ℝ) * ∏ i ∈ U, (1 + p * b i)
  calc
    _ = ∑ S ∈ F, ∑ T ∈ U.powerset, if T ⊆ S then w T else 0 := by
      apply sum_congr rfl
      intro S hS
      rw [prod_one_add, ← sum_filter]
      congr 1
      ext T
      simp [mem_powerset, (mem_powersetCard.mp hS).1, and_iff_right_of_imp
        (fun hTS : T ⊆ S => hTS.trans (mem_powersetCard.mp hS).1)]
    _ = ∑ T ∈ U.powerset, ((F.filter (T ⊆ ·)).card : ℝ) * w T := by
      rw [sum_comm]
      simp only [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ T ∈ U.powerset, ((m.choose n : ℝ) * p^T.card) * w T :=
      sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hcnt T) (prod_nonneg fun i _ => hb i)
    _ = _ := by
      rw [prod_one_add, mul_sum]
      apply sum_congr rfl
      intro T _
      rw [prod_mul_distrib, prod_const, ← mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_281008_c2.main := by
  refine ⟨1/4, by norm_num, ?_⟩
  intro m n x hn hnm hx ε he he1
  classical
  have hm : 0 < m := hn.trans_le hnm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (0 : ℝ) < m.choose n := by exact_mod_cast Nat.choose_pos hnm
  let t := ε / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1/2 := by dsimp [t]; linarith
  let z := (∑ i, x i) / (m : ℝ)
  have hz : 0 ≤ z := div_nonneg (Finset.sum_nonneg fun i _ => (hx i).1) hm'.le
  have hμ : sampleMean m n x = n * z := by
    unfold sampleMean z
    ring
  have heq : ∀ u : ℝ, 0 ≤ u → u ≤ 1/2 → Real.exp u ≤ 1 + u + u^2 := by
    intro u hu hu'
    have hh := Real.exp_bound' hu (hu'.trans (by norm_num)) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ] at hh
    nlinarith
  let b (i : Fin m) := (t+t^2) * x i
  have hb (i : Fin m) : 0 ≤ b i := mul_nonneg (by positivity) (hx i).1
  have hpoint (i : Fin m) : Real.exp (t * x i) ≤ 1 + b i := by
    have htx : t * x i ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr (hx i).2)]
    have hxx : (x i)^2 ≤ x i := by nlinarith [mul_nonneg (hx i).1 (sub_nonneg.mpr (hx i).2)]
    have hh := heq (t * x i) (mul_nonneg ht (hx i).1) (htx.trans ht1)
    dsimp [b]
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hxx)]
  let F := (Finset.univ : Finset (Fin m)).powersetCard n
  let G := F.filter (fun S => (1+ε) * sampleMean m n x ≤ S.sum x)
  have hmark : (G.card : ℝ) * Real.exp (t * ((1+ε) * sampleMean m n x)) ≤
      ∑ S ∈ F, ∏ i ∈ S, Real.exp (t * x i) := by
    calc
      _ = ∑ S ∈ G, Real.exp (t * ((1+ε) * sampleMean m n x)) := by simp
      _ ≤ ∑ S ∈ G, ∏ i ∈ S, Real.exp (t * x i) := Finset.sum_le_sum fun S hS => by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hS).2 ht)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun S _ _ => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
  have hmgf := subset_product_bound m n hnm b hb
  have hprod : (∏ i, (1 + (n : ℝ) / m * b i)) ≤ Real.exp ((n : ℝ) * ((t+t^2) * z)) := by
    calc
      _ ≤ ∏ i, Real.exp ((n : ℝ) / m * b i) :=
        prod_le_prod (fun i _ => add_nonneg zero_le_one (mul_nonneg (by positivity) (hb i))) (fun i _ => by
          simpa [add_comm] using Real.add_one_le_exp ((n : ℝ) / m * b i))
      _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        simp only [b, z, ← Finset.mul_sum]
        ring
  have hsum : (∑ S ∈ F, ∏ i ∈ S, Real.exp (t * x i)) ≤
      ∑ S ∈ F, ∏ i ∈ S, (1 + b i) :=
    sum_le_sum fun S _ => prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => hpoint i)
  have hfinal := hmark.trans (hsum.trans (hmgf.trans (mul_le_mul_of_nonneg_left hprod hc.le)))
  have hdiv := (le_div_iff₀ (Real.exp_pos (t * ((1+ε) * sampleMean m n x)))).2 hfinal
  rw [mul_div_assoc, ← Real.exp_sub] at hdiv
  have hex : (n : ℝ) * ((t+t^2) * z) - t * ((1+ε) * sampleMean m n x) =
      -(1/4:ℝ) * ε^2 * sampleMean m n x := by
    rw [hμ]
    dsimp [t]
    ring
  rw [hex] at hdiv
  change (G.card : ℝ) / (m.choose n : ℝ) ≤ _
  exact (div_le_iff₀ hc).2 (by simpa [mul_comm] using hdiv)
