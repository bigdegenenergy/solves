import OMAStatements.S_mo_401078_c2

open Finset

private noncomputable def theta (n : ℕ) : ℝ :=
  ∑ p ∈ (range (n+1)).filter Nat.Prime, Real.log p

private lemma theta_bound (n : ℕ) : theta n ≤ Real.log 4 * n := by
  have he : theta n = Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
    have hr : range (n+1) = Icc 0 n := by
      ext p
      simp [Nat.lt_succ_iff]
    rw [theta, hr]
  rw [he]
  exact Chebyshev.theta_le_log4_mul_x (by positivity)

private lemma prime_weight (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Icc a b).filter Nat.Prime, Real.log p / p ≤
      theta b / b + Real.log 4 * Real.log ((b : ℝ) / a) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha0 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
    rw [div_self ha0.ne', Real.log_one, mul_zero, add_zero]
    by_cases hp : a.Prime
    · simp only [Icc_self, filter_singleton, if_pos hp, sum_singleton]
      apply div_le_div_of_nonneg_right _ ha0.le
      exact single_le_sum (f := fun p : ℕ => Real.log p)
        (fun p hp' => Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp').2.one_lt.le))
        (by simp [hp])
    · simp only [Icc_self, filter_singleton, if_neg hp, sum_empty]
      exact div_nonneg (sum_nonneg (s := (range (a+1)).filter Nat.Prime) fun p hp' =>
        Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp').2.one_lt.le)) ha0.le
  | succ b hab ih =>
    classical
    let d : ℝ := if (b+1).Prime then Real.log (↑b+1) else 0
    have hθ : theta (b+1) = theta b + d := by
      have hr : range (b+1+1) = insert (b+1) (range (b+1)) := by
        ext p
        simp
        omega
      unfold theta
      rw [hr]
      by_cases hp : (b+1).Prime <;> simp [filter_insert, d, hp, add_comm]
    have hs : (∑ p ∈ (Icc a (b+1)).filter Nat.Prime, Real.log p / p) =
        (∑ p ∈ (Icc a b).filter Nat.Prime, Real.log p / p) + d / (↑b+1) := by
      have hi : Icc a (b+1) = insert (b+1) (Icc a b) := by ext p; simp; omega
      by_cases hp : (b+1).Prime <;> simp [hi, filter_insert, d, hp, add_comm]
    have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hlog : 1 / (↑b+1 : ℝ) ≤ Real.log ((↑b+1) / b) := by
      have hh := Real.log_le_sub_one_of_pos (show 0 < (b:ℝ) / (↑b+1) by positivity)
      rw [Real.log_div hb.ne' (by positivity : (↑b+1:ℝ) ≠ 0)] at hh
      rw [Real.log_div (by positivity : (↑b+1:ℝ) ≠ 0) hb.ne']
      linarith [show (b:ℝ)/(↑b+1) + 1/(↑b+1) = 1 by field_simp]
    have hdiff : theta b / b - theta b / (↑b+1) ≤ Real.log 4 / (↑b+1) := by
      have hh : theta b / b ≤ Real.log 4 := (div_le_iff₀ hb).2 (theta_bound b)
      calc
        _ = (theta b / b) / (↑b+1) := by field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_right hh (by positivity)
    have hsplit : Real.log ((↑b+1:ℝ)/a) = Real.log ((↑b+1)/b) + Real.log ((b:ℝ)/a) := by
      rw [Real.log_div (by positivity : (↑b+1:ℝ) ≠ 0) ha'.ne',
        Real.log_div (by positivity : (↑b+1:ℝ) ≠ 0) hb.ne', Real.log_div hb.ne' ha'.ne']
      ring
    push_cast at *
    rw [hs, hθ, add_div, hsplit, mul_add]
    have hh := mul_le_mul_of_nonneg_left hlog (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
    rw [mul_one_div] at hh
    linarith

private lemma root_count (p N : ℕ) (hp : p.Prime) :
    ((Icc p N).filter (fun n => p ∣ n^2+1)).card ≤ 2 * (N/p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let S := (Icc p N).filter (fun n => p ∣ n^2+1)
  change S.card ≤ _
  by_cases he : S.Nonempty
  · obtain ⟨r, hr⟩ := he
    have root (n : ℕ) (hn : n ∈ S) : (n : ZMod p)^2 = -1 := by
      have hd := (ZMod.natCast_eq_zero_iff (n^2+1) p).2 (mem_filter.mp hn).2
      push_cast at hd
      exact eq_neg_of_add_eq_zero_left hd
    let T : Finset (ℕ × ZMod p) := (Icc 1 (N/p)).product {(r : ZMod p), -(r : ZMod p)}
    have hm (n : ℕ) (hn : n ∈ S) : (n/p, (n : ZMod p)) ∈ T := by
      have hn' := mem_Icc.mp (mem_filter.mp hn).1
      have hh := sq_eq_sq_iff_eq_or_eq_neg.mp ((root n hn).trans (root r hr).symm)
      simp [T, hh, Nat.div_le_div_right hn'.2, (Nat.one_le_div_iff hp.pos).2 hn'.1]
    have hi : S.card ≤ T.card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/p, (n : ZMod p))) hm
      intro i hi j hj hij
      have hq := congrArg Prod.fst hij
      have hrem := congrArg ZMod.val (congrArg Prod.snd hij)
      change i/p = j/p at hq
      simp only [ZMod.val_natCast] at hrem
      calc
        i = i % p + p * (i/p) := (Nat.mod_add_div i p).symm
        _ = j := by rw [hrem, hq, Nat.mod_add_div]
    refine hi.trans ?_
    rw [show T.card = (Icc 1 (N/p)).card * ({(r : ZMod p), -(r : ZMod p)} : Finset _).card by simp [T]]
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Nat.mul_comm 2]
    apply Nat.mul_le_mul_left
    exact (card_insert_le _ _).trans (by simp)
  · simp [not_nonempty_iff_eq_empty.mp he]

theorem OMA.solution : type_of% @OMA.S_mo_401078_c2.main := by
  classical
  intro x α hx hα
  let N := ⌊x⌋₊
  let a := ⌈x^α⌉₊
  let P := (Icc a N).filter Nat.Prime
  have hx0 : 0 < x := by linarith
  have hα0 : 0 < α := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have ha : 1 ≤ a := by
    have h : 0 < x^α := Real.rpow_pos_of_pos hx0 _
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr h)
  have hN : (N:ℝ) ≤ x := Nat.floor_le hx0.le
  let S := (Icc 1 N).filter (fun n =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x^α ≤ (p:ℝ) ∧ x^α ≤ (q:ℝ) ∧ p*q ∣ n^2+1)
  change (S.card : ℝ) ≤ _
  have hn : S ⊆ P.biUnion (fun p => (Icc p N).filter (fun n => p ∣ n^2+1)) := by
    intro n h
    obtain ⟨p,q,hp,hq,hpx,hqx,hd⟩ := (mem_filter.mp h).2
    have hb := mem_Icc.mp (mem_filter.mp h).1
    have hle : p*q ≤ n^2+1 := Nat.le_of_dvd (by positivity) hd
    have hmin : min p q ≤ n := by
      by_contra! hh
      have hh' : (n+1)*(n+1) ≤ p*q :=
        Nat.mul_le_mul (le_trans hh (min_le_left ..)) (le_trans hh (min_le_right ..))
      nlinarith
    refine mem_biUnion.mpr ⟨min p q, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr (by simpa using le_min hpx hqx),
        hmin.trans hb.2⟩, by rcases le_total p q with h' | h' <;> simp [min_eq_left, min_eq_right, h', hp, hq]⟩
    · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hmin,hb.2⟩, ?_⟩
      rcases le_total p q with h' | h'
      · rw [min_eq_left h']; exact (dvd_mul_right p q).trans hd
      · rw [min_eq_right h']; exact (dvd_mul_left q p).trans hd
  have hcard := (card_le_card hn).trans (card_biUnion_le (s := P)
    (t := fun p => (Icc p N).filter (fun n => p ∣ n^2+1)))
  by_cases hα1 : α ≤ 1
  · rw [if_pos hα1]
    by_cases hab : a ≤ N
    · have hh (p : ℕ) (hp : p ∈ P) : α * Real.log x ≤ Real.log p := by
        rw [← Real.log_rpow hx0]
        exact Real.strictMonoOn_log.monotoneOn (Real.rpow_pos_of_pos hx0 _)
          (show (p:ℝ) ∈ Set.Ioi 0 from by
            change 0 < (p:ℝ)
            exact_mod_cast (mem_filter.mp hp).2.pos)
          ((Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1))
      have hpos : 0 < α * Real.log x := mul_pos hα0 hlog
      have hterm (p : ℕ) (hp : p ∈ P) :
          (((Icc p N).filter (fun n => p ∣ n^2+1)).card : ℝ) ≤
            2*x/(α*Real.log x) * (Real.log p/p) := by
        have hpp : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
        calc
          _ ≤ ((2*(N/p) : ℕ) : ℝ) := by exact_mod_cast root_count p N (mem_filter.mp hp).2
          _ ≤ 2*x/p := by
            push_cast
            apply (le_div_iff₀ hpp).2
            have hd : ((N/p : ℕ):ℝ) * p ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
            linarith
          _ = (2*x/(α*Real.log x)) * (α*Real.log x/p) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hh p hp) hpp.le) (by positivity)
      have hcard' : (S.card : ℝ) ≤
          ∑ p ∈ P, (((Icc p N).filter (fun n => p ∣ n^2+1)).card : ℝ) := by exact_mod_cast hcard
      have hsum := hcard'.trans (sum_le_sum hterm)
      rw [← mul_sum] at hsum
      have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hapos : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
      have hab' : Real.log ((N:ℝ)/a) ≤ (1-α)*Real.log x := by
        rw [Real.log_div hNpos.ne' hapos.ne']
        have h1 := Real.strictMonoOn_log.monotoneOn hNpos hx0 hN
        have h2 := Real.strictMonoOn_log.monotoneOn (Real.rpow_pos_of_pos hx0 α) hapos (Nat.le_ceil _)
        rw [Real.log_rpow hx0] at h2
        linarith
      have hb := (div_le_iff₀ hNpos).2 (theta_bound N)
      have hs := prime_weight a N ha hab
      have hk := mul_le_mul_of_nonneg_left hab' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
      have hu : ∑ p ∈ P, Real.log p / p ≤ Real.log 4 * (1 + (1-α)*Real.log x) := by
        change (∑ p ∈ P, Real.log p / p) ≤ _ at hs
        rw [mul_add, mul_one]
        linarith
      refine hsum.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
      field_simp
      <;> ring
    · have hP : P = ∅ := by
        ext p
        simp [P]
        omega
      simp [hP] at hcard
      have hc : S.card = 0 := card_eq_zero.mpr hcard
      rw [hc, Nat.cast_zero]
      have hε : 0 ≤ 1-α := sub_nonneg.mpr hα1
      exact div_nonneg (by positivity : 0 ≤ 2 * Real.log 4 * x * (1 + (1-α)*Real.log x))
        (mul_nonneg hα0.le hlog.le)
  · rw [if_neg hα1]
    have hax : x < x^α := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < x) (lt_of_not_ge hα1)
    have hP : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hh := mem_Icc.mp (mem_filter.mp hp).1
      have hp1 : (p:ℝ) ≤ x := (by exact_mod_cast hh.2 : (p:ℝ) ≤ N).trans hN
      have hp2 : x^α ≤ (p:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hh.1)
      linarith
    have hc : S.card = 0 := card_eq_zero.mpr (by simpa [hP] using hcard)
    simp [hc]
