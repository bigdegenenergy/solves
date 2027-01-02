import OMAStatements.S_mo_308419_c3

/-! The probability estimates come from mo-308419-c2. The new argument classifies attainable gaps by modulus and identifies the equality families. -/
namespace OMA.P_mo_308419_c3

open OMA.S_mo_308419_c3 Filter Finset
open scoped Topology

private lemma centered {a b : ℤ} (hab : a ≠ b) (h : IsCoprime a b) :
    ∃ u v : ℤ, u*b-v*a = 1 ∧ root a b (u*a+v*b) := by
  obtain ⟨s,t,hs⟩ := h
  let q := a^2+b^2
  have hq : 0 < q := by
    unfold q
    rcases ne_or_eq a 0 with ha|ha
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · subst a
      nlinarith [sq_pos_of_ne_zero (Ne.symm hab)]
  let z := t*a-s*b
  let k := (z+q/2)/q
  have hi := Int.emod_lt_of_pos (z+q/2) hq
  have lo := Int.emod_nonneg (z+q/2) hq.ne'
  have he : (z+q/2)%q + q*k = z+q/2 := Int.emod_add_mul_ediv _ _
  let u := t-k*a
  let v := -s-k*b
  have hu : u*b-v*a = 1 := by unfold u v; linear_combination hs
  have hz : u*a+v*b = z-q*k := by unfold u v z q; ring
  refine ⟨u,v,hu,?_,?_,?_,?_⟩
  · change -q ≤ _
    omega
  · change _ < q
    omega
  · rw [Int.modEq_iff_dvd]
    exact ⟨-v, by linear_combination -a*hu⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-(u^2+v^2), by linear_combination (u*b-v*a+1)*hu⟩

private lemma normId {a b u v : ℤ} (h : u*b-v*a = 1) :
    ((u*a+v*b : ℤ) : ℝ)^2 + 1 =
      ((a : ℝ)^2+(b : ℝ)^2)*((u : ℝ)^2+(v : ℝ)^2) := by
  have e : (u : ℝ)*b-v*a = 1 := by exact_mod_cast h
  push_cast
  linear_combination -(u*b-v*a+1)*e

private lemma positiveQ {a b : ℤ} (h : a ≠ b) : 0 < (a : ℝ)^2+(b : ℝ)^2 := by
  have e : (a : ℝ) ≠ b := by exact_mod_cast h
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e), sq_nonneg ((a : ℝ)+b)]

private lemma dataOfRoot {a b x : ℤ} (h : IsCoprime a b) (hr : root a b x) :
    ∃ u v : ℤ, u*b-v*a = 1 ∧ x = u*a+v*b := by
  obtain ⟨s,t,hs⟩ := h
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hr.2.2.1
  refine ⟨s*(x+k*b)+t*(1-k*a),-k,?_,?_⟩
  · linear_combination (1-k*a)*hs - s*hk
  · linear_combination -(x+k*b)*hs - t*hk


private lemma pairData {a d : ℕ} (ha : 2 ≤ a) (hc : a.Coprime d) :
    (a : ℤ) ≠ (↑(a+d : ℕ) : ℤ) ∧ IsCoprime (a : ℤ) (↑(a+d : ℕ) : ℤ) := by
  have : d ≠ 0 := by
    intro hd
    subst d
    rw [Nat.coprime_zero_right] at hc
    omega
  exact ⟨by omega, Nat.isCoprime_iff_coprime.mpr (by
    rw [Nat.add_comm, Nat.coprime_add_self_right]; exact hc)⟩

private lemma smallCoeff {a d : ℕ} {ε : ℝ} (ha : 2 ≤ a)
    (hε : ε ∈ Set.Icc (0 : ℝ) (1/2)) (hd : d ∈ hits ε a) :
    d < a ∧ ∃ u : ℤ, |(u : ℝ)| ≤ 6*(a : ℝ)^(2*ε) ∧
      ∃ v : ℤ, u*d-v*a = 1 := by
  classical
  rw [hits, mem_filter, mem_range] at hd
  obtain ⟨hlt,hc,x,hr,hx⟩ := hd
  obtain ⟨hne,hco⟩ := pairData ha hc
  obtain ⟨u,v,hu,rfl⟩ := dataOfRoot hco hr
  refine ⟨hlt,u,?_,v-u,?_⟩
  · let q := (a : ℝ)^2 + ((a+d : ℕ) : ℝ)^2
    have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hd' : ((a+d : ℕ) : ℝ) ≤ 2*a := by exact_mod_cast (show a+d ≤ 2*a by omega)
    have hq : 1 ≤ q := by unfold q; nlinarith [sq_nonneg ((a+d : ℕ) : ℝ)]
    have hq' : q ≤ 5*(a : ℝ)^2 := by
      unfold q
      nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr hd']
    have hp : 0 < q := by linarith
    have hb : q^ε ≤ 5*(a : ℝ)^(2*ε) := by
      calc
        _ ≤ (5*(a : ℝ)^2)^ε := Real.rpow_le_rpow hp.le hq' hε.1
        _ = (5 : ℝ)^ε * (a : ℝ)^(2*ε) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.rpow_mul (by positivity : 0 ≤ (a : ℝ)),Real.rpow_two]
        _ ≤ _ := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5)
            (show ε ≤ 1 by linarith [hε.2])
    have hn := normId hu
    rw [ratio] at hx
    simp only [Int.cast_natCast] at hn hx
    have hs := (div_lt_iff₀ (Real.sqrt_pos.2 hp)).mp hx
    have ht := pow_le_pow_left₀ (abs_nonneg _) hs.le 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hp.le] at ht
    have he : (u : ℝ)^2 ≤ (q^ε)^2+1 := by
      apply le_of_mul_le_mul_left _ hp
      change _ = q * _ at hn
      nlinarith [mul_nonneg hp.le (sq_nonneg (v : ℝ))]
    have h1 : 1 ≤ (a : ℝ)^(2*ε) :=
      Real.one_le_rpow (by linarith) (by linarith [hε.1])
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hp.le ε) hb 2
    nlinarith [sq_abs (u : ℝ), abs_nonneg (u : ℝ)]
  · push_cast at hu
    linear_combination hu

private lemma countBound {a : ℕ} {ε : ℝ} (ha : 2 ≤ a)
    (hε : ε ∈ Set.Icc (0 : ℝ) (1/2)) :
    ((hits ε a).card : ℝ) ≤ 13*(a : ℝ)^(2*ε) := by
  classical
  let R := 6*(a : ℝ)^(2*ε)
  have hR : 0 ≤ R := by unfold R; positivity
  have aux : ∀ d ∈ hits ε a, ∃ u : ℤ, |(u : ℝ)| ≤ R ∧ ∃ v : ℤ, u*d-v*a = 1 :=
    fun d hd => (smallCoeff ha hε hd).2
  choose! f hf using aux
  have hcard : (hits ε a).card ≤ (Icc (-⌊R⌋) ⌊R⌋).card := by
    apply card_le_card_of_injOn f
    · intro d hd
      have h : |f d| ≤ ⌊R⌋ := Int.le_floor.mpr (by rw [Int.cast_abs]; exact (hf d hd).1)
      exact mem_Icc.mpr (abs_le.mp h)
    · intro d hd e he h
      obtain ⟨v,hv⟩ := (hf d hd).2
      obtain ⟨w,hw⟩ := (hf e he).2
      rw [h] at hv
      have eq : (d : ℤ)-e = (a : ℤ)*(v*e-w*d) := by
        linear_combination e*hv - d*hw
      have hd' := (smallCoeff ha hε hd).1
      have he' := (smallCoeff ha hε he).1
      rcases lt_trichotomy (v*e-w*d) 0 with hl|hz|hg
      · have : (a : ℤ)*(v*e-w*d) ≤ -a := by
          nlinarith [show v*e-w*d ≤ -1 by omega]
        omega
      · rw [hz,mul_zero] at eq
        omega
      · have : (a : ℤ) ≤ (a : ℤ)*(v*e-w*d) := by
          nlinarith [show 1 ≤ v*e-w*d by omega]
        omega
  rw [Int.card_Icc] at hcard
  have hf0 := Int.floor_nonneg.mpr hR
  have hh : ((hits ε a).card : ℤ) ≤ ⌊R⌋+1- -⌊R⌋ := by omega
  have hh' : ((hits ε a).card : ℝ) ≤ (⌊R⌋ : ℝ)+1- -(⌊R⌋ : ℝ) := by exact_mod_cast hh
  have h1 : 1 ≤ (a : ℝ)^(2*ε) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ a by omega)) (by linarith [hε.1])
  have hh2 := Int.floor_le R
  unfold R at hh2
  linarith


private lemma totientBound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n : ℝ) ≤ n.totient * (C * (n : ℝ)^δ) := by
  have ht : Tendsto (fun p : ℕ => (p : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 2))
  refine ⟨2^K,by positivity,fun n hn => ?_⟩
  have hnat : n ≤ n.totient * 2^n.primeFactors.card := by
    have hp : 0 < ∏ p ∈ n.primeFactors, (p-1) := by
      apply prod_pos
      intro p h
      have := (Nat.prime_of_mem_primeFactors h).two_le
      omega
    apply le_of_mul_le_mul_right _ hp
    rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
    apply Nat.mul_le_mul_left
    rw [← prod_const, ← prod_mul_distrib]
    first | apply prod_le_prod₀ (fun i _ => Nat.zero_le _) | apply prod_le_prod (fun i _ => Nat.zero_le _)
    intro p h
    have := (Nat.prime_of_mem_primeFactors h).two_le
    omega
  have hsmall : (∏ p ∈ n.primeFactors, if p < K then (2 : ℝ) else 1) ≤ 2^K := by
    rw [← prod_filter,prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    exact (card_le_card (show n.primeFactors.filter (· < K) ⊆ range K from
      fun p h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range K)
  have hbig : (∏ p ∈ n.primeFactors, (p : ℝ)^δ) ≤ (n : ℝ)^δ := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  calc
    _ ≤ (n.totient : ℝ) * 2^n.primeFactors.card := by exact_mod_cast hnat
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (mul_le_mul hsmall hbig (by positivity) (by positivity))
      rw [← prod_mul_distrib, ← prod_const]
      first | apply prod_le_prod₀ (fun i _ => by norm_num) | apply prod_le_prod (fun i _ => by norm_num)
      intro p h
      split_ifs with hl
      · have h1 : 1 ≤ (p : ℝ)^δ := Real.one_le_rpow
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le) hδ.le
        linarith
      · rw [one_mul]
        exact hK p (le_of_not_gt hl)

private lemma endpoint {a : ℕ} (ha : 2 ≤ a) :
    (hits (1/2) a).card = a.totient := by
  classical
  rw [Nat.totient_eq_card_coprime, hits]
  congr 1
  ext d
  simp only [mem_filter,mem_range]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  obtain ⟨hne,hco⟩ := pairData ha h.2
  obtain ⟨u,v,hu,hr⟩ := centered hne hco
  refine ⟨_,hr,?_⟩
  generalize hx : u*(a : ℤ)+v*(↑(a+d : ℕ) : ℤ) = x at *
  have hp := positiveQ hne
  have hl := hr.1
  have hh := hr.2.1
  have hab : |x| < (a : ℤ)^2 + (↑(a+d : ℕ) : ℤ)^2 := by
    rw [abs_lt]
    constructor <;> omega
  rw [ratio, ← Real.sqrt_eq_rpow]
  simp only [Int.cast_natCast] at hp ⊢
  rw [div_lt_iff₀ (Real.sqrt_pos.2 hp),Real.mul_self_sqrt hp.le]
  exact_mod_cast hab


private lemma rowLimit {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1/2)) (hlt : ε < 1/2) :
    Tendsto (fun a : ℕ => ((hits ε a).card : ℝ) / a.totient) atTop (𝓝 0) := by
  let δ := (1-2*ε)/2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨C,hC,hbound⟩ := totientBound hd
  have ht : Tendsto (fun a : ℕ => (a : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 13*C)).div_atTop ht) (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with a ha
  have ha0 : 0 < a := by omega
  have ht0 : 0 < (a.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha0
  have hp : 0 < (a : ℝ) := by positivity
  apply (div_le_div_iff₀ ht0 (by positivity : 0 < (a : ℝ)^δ)).2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (a : ℝ)^δ)
  calc
    _ ≤ 13*(a : ℝ)^(2*ε) * (a : ℝ)^δ * (a : ℝ)^δ := by
      gcongr
      exact countBound ha hε
    _ = 13*(a : ℝ) := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hp, ← Real.rpow_add hp,
        show 2*ε+(δ+δ) = 1 by unfold δ; ring, Real.rpow_one]
    _ ≤ _ := by linarith [hbound a ha0]

private lemma sumLarge : Tendsto (fun N : ℕ => ∑ a ∈ Ico 2 N, (a.totient : ℝ)) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)-2) atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b+2))] with n hn
      change b+2 ≤ (n : ℝ) at hn
      linarith
  apply tendsto_atTop_mono _ ht
  intro n
  calc
    _ ≤ ∑ _a ∈ Ico 2 n, (1 : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
      exact_mod_cast (show (n : ℤ)-2 ≤ ((n-2 : ℕ) : ℤ) by omega)
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      have := (mem_Ico.mp ha).1
      exact_mod_cast Nat.totient_pos.mpr (show 0 < a by omega)

private lemma jointLimit {ε : ℝ}
    (h : Tendsto (fun a : ℕ => ((hits ε a).card : ℝ) / a.totient) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ a ∈ Ico 2 N, ((hits ε a).card : ℝ)) /
        (∑ a ∈ Ico 2 N, (a.totient : ℝ))) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun c hc => Eventually.of_forall fun n =>
    hc.trans_le (by positivity),fun c hc => ?_⟩
  have hc2 : 0 < c/2 := by linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((h.eventually (gt_mem_nhds hc2)).and
    (eventually_ge_atTop 2))
  have hm : 2 ≤ M := (hM M le_rfl).2
  let A := ∑ a ∈ Ico 2 M, ((hits ε a).card : ℝ)
  filter_upwards [eventually_ge_atTop M, sumLarge.eventually (eventually_gt_atTop (A/(c/2))),
    sumLarge.eventually (eventually_gt_atTop 0)] with N hN hA hpos
  have hp := (div_lt_iff₀ hc2).mp hA
  apply (div_lt_iff₀ hpos).mpr
  rw [← sum_Ico_consecutive (fun a => ((hits ε a).card : ℝ)) hm hN]
  have htail : (∑ a ∈ Ico M N, ((hits ε a).card : ℝ)) ≤
      c/2 * ∑ a ∈ Ico M N, (a.totient : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    have hh := hM a (mem_Ico.mp ha).1
    have ha2 := hh.2
    have ht : 0 < (a.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < a by omega)
    exact ((div_lt_iff₀ ht).mp hh.1).le
  have hs := sum_Ico_consecutive (fun a => (a.totient : ℝ)) hm hN
  have hnon : 0 ≤ c*(∑ a ∈ Ico 2 M, (a.totient : ℝ)) := by positivity
  unfold A at hp
  linarith [congrArg (fun z : ℝ => c*z) hs]

private lemma represent {q x : ℤ} (hq : 0 < q)
    (hx : Int.ModEq q (x^2) (-1 : ℤ)) :
    ∃ a b : ℤ, a ≠ b ∧ IsCoprime a b ∧ q = a^2 + b^2 ∧ Int.ModEq q (x*b) a := by
  let n := q.natAbs
  have hn : (n : ℤ) = q := Int.natAbs_of_nonneg hq.le
  have hx' : (-(x : ZMod n)) * (-(x : ZMod n)) = (↑(-1 : ℤ) : ZMod n) := by
    have h := (ZMod.intCast_eq_intCast_iff (x^2) (-1) n).2 (hn ▸ hx)
    simpa [pow_two] using h
  let f : GaussianInt →+* ZMod n := Zsqrtd.lift ⟨-(x : ZMod n), hx'⟩
  have f_apply (y : GaussianInt) : f y = (y.re : ZMod n) + y.im * (-(x : ZMod n)) := by
    simp [f, Zsqrtd.lift_apply_apply, mul_comm]
  let I := RingHom.ker f
  let d := Submodule.IsPrincipal.generator I
  have hspan : Ideal.span {d} = I := Ideal.span_singleton_generator I
  have hd : f d = 0 := by
    change d ∈ I
    rw [← hspan]
    exact Ideal.subset_span (Set.mem_singleton d)
  let z : GaussianInt := ⟨x, 1⟩
  have hz : z ∈ I := by
    change f z = 0
    rw [f_apply]
    simp [z]
  have hQ : (q : GaussianInt) ∈ I := by
    change f (q : GaussianInt) = 0
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, hn]
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hspan.symm ▸ hz)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hspan.symm ▸ hQ)
  have hab : Int.ModEq q (x*d.im) d.re := by
    rw [f_apply] at hd
    have h : ((x*d.im : ℤ) : ZMod n) = (d.re : ZMod n) := by
      push_cast
      linear_combination (norm := ring) -hd
    simpa [hn] using (ZMod.intCast_eq_intCast_iff _ _ n).mp h
  have hdvd : q ∣ d.re^2 + d.im^2 := by
    have hmul := hx.mul (Int.ModEq.refl (d.im^2))
    have hpol : (x*d.im)^2 = x^2 * d.im^2 := by ring
    rw [← hpol, neg_one_mul] at hmul
    have hneg := (hab.pow 2).symm.trans hmul
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hneg
    exact ⟨-k, by linarith⟩
  have hnorm : d.norm = d.re^2 + d.im^2 := by
    simp [Zsqrtd.norm]
    ring
  rw [← hnorm] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hd0 : d ≠ 0 := by
    intro he
    have := congrArg Zsqrtd.im hv
    simp [he, z] at this
  have hstar : star d = w * (k : GaussianInt) := by
    apply mul_left_cancel₀ hd0
    rw [← Zsqrtd.norm_eq_mul_conj, hk, Int.cast_mul, hw]
    ring
  have hvim : 1 = d.re*v.im + d.im*v.re := by
    simpa [z, Zsqrtd.im_mul] using congrArg Zsqrtd.im hv
  have hprim : IsCoprime d.re d.im := ⟨v.im, v.re, by linarith⟩
  have hunit : k ∣ (1 : ℤ) := by
    have hzstar : star z = (w * star v) * (k : GaussianInt) := by
      calc
        star z = star (d * v) := congrArg star hv
        _ = (w * star v) * (k : GaussianInt) := by rw [star_mul, hstar]; ring
    have hi := congrArg Zsqrtd.im hzstar
    simp [z, Zsqrtd.im_mul] at hi
    exact ⟨-(-(w.re * v.im) + w.im * v.re), by linear_combination -hi⟩
  have hkpos : 0 < k := by
    have hdpos : 0 < d.norm := GaussianInt.norm_pos.mpr hd0
    by_contra! hnpos
    have := mul_nonpos_of_nonneg_of_nonpos hq.le hnpos
    linarith
  have hk1 : k = 1 := le_antisymm (Int.le_of_dvd (by decide) hunit) (by omega)
  have hQnorm : q = d.re^2 + d.im^2 := by simpa [hnorm, hk1] using hk.symm
  by_cases he : d.re = d.im
  · refine ⟨d.im, -d.re, ?_, ?_, by rw [hQnorm]; ring, ?_⟩
    · intro h
      have h0 : d.re = 0 := by omega
      simp [h0, ← he] at hQnorm
      omega
    · exact ⟨v.re, -v.im, by nlinarith [hvim]⟩
    · have hh := hab.mul (Int.ModEq.refl x)
      have hh' := hx.mul (Int.ModEq.refl d.im)
      have hh₁ : x*d.im*x = x^2*d.im := by ring
      rw [hh₁] at hh
      have hh₂ : d.re*x = x*d.re := mul_comm _ _
      rw [hh₂] at hh
      have hh₃ := (hh.symm.trans hh').neg
      simpa [mul_neg, neg_one_mul] using hh₃
  · exact ⟨d.re, d.im, he, hprim, hQnorm, hab⟩

private lemma mulModTwo (a b : ℤ) : a*b % 2 = (a % 2)*(b % 2) := by
  rw [Int.mul_emod]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

private lemma sqPlusOneModTwo (a : ℤ) : (a^2+1) % 2 = 1 - a % 2 := by
  rw [Int.add_emod, pow_two, mulModTwo]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha <;> simp [ha]

private lemma sqPlusOneNotFour (a : ℤ) : ¬ (4 : ℤ) ∣ a^2+1 := by
  intro h
  have he := Int.emod_eq_zero_of_dvd h
  rw [Int.add_emod, pow_two, Int.mul_emod a a] at he
  have hlo : 0 ≤ a % 4 := by omega
  have hhi : a % 4 < 4 := by omega
  interval_cases a % 4 <;> norm_num at he

private lemma coprimeTwo {a : ℤ} (ha : a % 2 = 1) : IsCoprime a 2 :=
  ⟨1, -(a/2), by omega⟩

private lemma mulEven {a b : ℤ} (ha : a % 2 = 1) (hab : a*b % 2 = 0) :
    b % 2 = 0 := by simpa [mulModTwo, ha] using hab

private lemma occurs_iff {q g : ℤ} (hq : 0 < q) : occurs q g ↔ gapProfile q g := by
  constructor
  · rintro ⟨a, b, x, _, _, hnorm, hx, rfl⟩
    have hcenter : -q ≤ 2*x ∧ 2*x < q := by
      simpa only [hnorm] using (show -(a^2+b^2) ≤ 2*x ∧ 2*x < a^2+b^2 from ⟨hx.1, hx.2.1⟩)
    have hs : q ∣ x^2+1 := by
      have hm : Int.ModEq q (x^2) (-1 : ℤ) := hnorm.symm ▸ hx.2.2.2
      exact Int.modEq_zero_iff_dvd.mp (by simpa using hm.add (Int.ModEq.refl 1))
    let t := |x|
    have ht : q ∣ t^2+1 := by simpa [t, sq_abs] using hs
    have ht0 : 0 ≤ t := abs_nonneg _
    have htg : 2*t ≤ q := by
      dsimp [t]
      rcases abs_choice x with h | h <;> omega
    refine ⟨by omega, by omega, ?_⟩
    by_cases hodd : q % 2 = 1
    · left
      refine ⟨hodd, by omega, ?_⟩
      obtain ⟨k, hk⟩ := ht
      exact ⟨q - 4*t + 4*k, by linear_combination 4*hk⟩
    · right
      let m := q/2
      have hqm : q = 2*m := by dsimp [m]; omega
      have hm : 0 < m := by omega
      have hmpar : m % 2 = 1 := by
        by_contra! hmpar
        apply sqPlusOneNotFour t
        have h4 : (4 : ℤ) ∣ q := ⟨m/2, by omega⟩
        exact h4.trans ht
      have htpar : t % 2 = 1 := by
        have h2 : (2 : ℤ) ∣ q := ⟨m, hqm⟩
        have h := Int.emod_eq_zero_of_dvd (h2.trans ht)
        rw [sqPlusOneModTwo] at h
        omega
      refine ⟨m, m-t, hqm, by omega, by omega, ?_⟩
      have hd : m ∣ q := ⟨2, by omega⟩
      obtain ⟨k, hk⟩ := hd.trans ht
      exact ⟨m - 2*t + k, by linear_combination hk⟩
  · rintro ⟨hg, hgq, hp⟩
    have hpar : (g-q) % 2 = 0 := by
      rcases hp with ⟨hqpar, hgpar, _⟩ | ⟨m,h,rfl,rfl,_,_⟩ <;> omega
    let x := (g-q)/2
    have hxg : 2*x = g-q := by dsimp [x]; omega
    have hx0 : x ≤ 0 := by omega
    have hxgap : g = q - 2 * |x| := by rw [abs_of_nonpos hx0]; omega
    have hs : q ∣ x^2+1 := by
      rcases hp with ⟨hqpar, _, k, hk⟩ | ⟨m, h, hqm, hgh, hhpar, k, hk⟩
      · have hd : q ∣ (x^2+1)*2*2 := by
          refine ⟨k - q - 4*x, ?_⟩
          linear_combination hk + (g+q+2*x)*hxg
        exact (coprimeTwo hqpar).dvd_of_dvd_mul_right
          ((coprimeTwo hqpar).dvd_of_dvd_mul_right hd)
      · have hmp : m % 2 = 1 := by
          have he := congrArg (fun z : ℤ => z % 2) hk
          simp only [sqPlusOneModTwo, hhpar, sub_zero, mulModTwo] at he
          have h0 : m % 2 = 0 ∨ m % 2 = 1 := by omega
          rcases h0 with h0 | h0
          · simp [h0] at he
          · exact h0
        have hxh : x = h-m := by omega
        have hmdiv : x^2+1 = m*(m-2*h+k) := by
          rw [hxh]
          linear_combination hk
        have hxpar : x % 2 = 1 := by omega
        have he := congrArg (fun z : ℤ => z % 2) hmdiv
        rw [sqPlusOneModTwo, hxpar, sub_self] at he
        have hke := mulEven hmp he.symm
        refine ⟨(m-2*h+k)/2, ?_⟩
        have hf : m-2*h+k = 2*((m-2*h+k)/2) := by omega
        rw [hmdiv, hqm]
        linear_combination m*hf
    have hxmod : Int.ModEq q (x^2) (-1 : ℤ) := by
      have hh := (Int.modEq_zero_iff_dvd.mpr hs).sub (Int.ModEq.refl 1)
      simpa using hh
    obtain ⟨a,b,hab,hcop,hn,hm⟩ := represent hq hxmod
    refine ⟨a,b,x,hab,hcop,hn,?_,hxgap⟩
    unfold root
    rw [← hn]
    exact ⟨by omega, by omega, hm, hxmod⟩

private lemma ratioGap {a b x q g : ℤ} (hq : 0 < q) (hn : q = a^2+b^2)
    (hg : g = q - 2*|x|) (R : ℝ) :
    R ≤ ratio a b x ↔ 2*R*Real.sqrt (q : ℝ) ≤ (q : ℝ) - g := by
  have hn' : (q : ℝ) = (a : ℝ)^2 + (b : ℝ)^2 := by exact_mod_cast hn
  have hg' : (g : ℝ) = (q : ℝ) - 2*|(x : ℝ)| := by exact_mod_cast hg
  have hp : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
  rw [ratio, ← hn', le_div_iff₀ hp, hg']
  constructor <;> intro h <;> linarith only [h]

private lemma oddBounds {q : ℤ} (hq : 0 < q) (hp : q % 2 = 1) :
    (∀ g : ℤ, occurs q g → q - 4 ≤ g^2) ∧
    ((∃ g : ℤ, occurs q g ∧ g^2 = q - 4) ↔
      ∃ t : ℤ, t % 2 = 1 ∧ q = t^2 + 4) := by
  have hOdd (g : ℤ) (hg : occurs q g) : g % 2 = 1 ∧ q ∣ g^2+4 := by
    rcases ((occurs_iff hq).1 hg).2.2 with h | ⟨m, t, hqm, _⟩
    · exact h.2
    · omega
  constructor
  · intro g hg
    have hl := Int.le_of_dvd (show 0 < g^2+4 by positivity) (hOdd g hg).2
    linarith
  · constructor
    · rintro ⟨g, hg, he⟩
      exact ⟨g,(hOdd g hg).1, by linarith⟩
    · rintro ⟨t, ht, hqt⟩
      have he : |t|^2 = t^2 := sq_abs t
      refine ⟨|t|, (occurs_iff hq).2 ⟨abs_nonneg _, ?_, Or.inl ⟨hp, ?_, ?_⟩⟩, by linarith⟩
      · nlinarith [sq_nonneg (|t|-1), abs_nonneg t]
      · rcases abs_choice t with h | h <;> omega
      · rw [he, ← hqt]

private lemma evenBounds {q : ℤ} (hq : 0 < q) (hp : q % 2 = 0) :
    (∀ g : ℤ, occurs q g → 2*q - 4 ≤ g^2) ∧
    ((∃ g : ℤ, occurs q g ∧ g^2 = 2*q - 4) ↔
      ∃ h : ℤ, h % 2 = 0 ∧ q = 2*(h^2 + 1)) := by
  have hEven (g : ℤ) (hg : occurs q g) :
      ∃ m h : ℤ, q = 2*m ∧ g = 2*h ∧ h % 2 = 0 ∧ m ∣ h^2+1 := by
    rcases ((occurs_iff hq).1 hg).2.2 with ⟨h, _⟩ | h
    · omega
    · exact h
  constructor
  · intro g hg
    obtain ⟨m, h, hm, hh, _, hd⟩ := hEven g hg
    have hl := Int.le_of_dvd (show 0 < h^2+1 by positivity) hd
    rw [hm, hh]
    nlinarith
  · constructor
    · rintro ⟨g, hg, he⟩
      obtain ⟨m,h,hm,hh,hp',_⟩ := hEven g hg
      refine ⟨h,hp',?_⟩
      rw [hh] at he
      nlinarith
    · rintro ⟨h, hh, hqh⟩
      have he : |h|^2 = h^2 := sq_abs h
      refine ⟨2*|h|, (occurs_iff hq).2 ⟨by positivity, ?_,
        Or.inr ⟨h^2+1, |h|, hqh, rfl, ?_, ?_⟩⟩, by nlinarith⟩
      · nlinarith [sq_nonneg (|h|-1), abs_nonneg h]
      · rcases abs_choice h with hp | hp <;> omega
      · rw [he]

private lemma modulusPart (q : ℤ) (hq : 0 < q) :
    (∀ g : ℤ, occurs q g ↔ gapProfile q g) ∧
    (∀ R : ℝ,
      (∃ a b x : ℤ, a ≠ b ∧ IsCoprime a b ∧ q = a^2 + b^2 ∧
        root a b x ∧ R ≤ ratio a b x) ↔
      (∃ g : ℤ, gapProfile q g ∧ 2 * R * Real.sqrt (q : ℝ) ≤ (q : ℝ) - g)) ∧
    (q % 2 = 1 →
      (∀ g : ℤ, occurs q g → q - 4 ≤ g^2) ∧
      ((∃ g : ℤ, occurs q g ∧ g^2 = q - 4) ↔
        ∃ t : ℤ, t % 2 = 1 ∧ q = t^2 + 4)) ∧
    (q % 2 = 0 →
      (∀ g : ℤ, occurs q g → 2*q - 4 ≤ g^2) ∧
      ((∃ g : ℤ, occurs q g ∧ g^2 = 2*q - 4) ↔
        ∃ h : ℤ, h % 2 = 0 ∧ q = 2*(h^2 + 1))) := by
  refine ⟨fun _ => occurs_iff hq, ?_, oddBounds hq, evenBounds hq⟩
  intro R
  constructor
  · rintro ⟨a,b,x,hab,hc,hn,hx,hR⟩
    exact ⟨_, (occurs_iff hq).1 ⟨a,b,x,hab,hc,hn,hx,rfl⟩, (ratioGap hq hn rfl R).1 hR⟩
  · rintro ⟨g,hg,hR⟩
    obtain ⟨a,b,x,hab,hc,hn,hx,he⟩ := (occurs_iff hq).2 hg
    exact ⟨a,b,x,hab,hc,hn,hx,(ratioGap hq hn he R).2 hR⟩

end OMA.P_mo_308419_c3

open OMA.P_mo_308419_c3 OMA.S_mo_308419_c3 Filter Finset
theorem OMA.solution : type_of% @OMA.S_mo_308419_c3.main := by
  refine ⟨modulusPart,fun ε hε => ?_⟩
  dsimp only
  split_ifs with he
  · subst ε
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 2] with a ha
      have ht := Nat.totient_pos.mpr (show 0 < a by omega)
      rw [endpoint ha, div_self (by positivity)]
    · apply tendsto_const_nhds.congr'
      filter_upwards [sumLarge.eventually (eventually_gt_atTop 0)] with n hn
      have heq : (∑ a ∈ Ico 2 n, ((hits (1/2) a).card : ℝ)) =
          ∑ a ∈ Ico 2 n, (a.totient : ℝ) := by
        apply sum_congr rfl
        intro a ha
        rw [endpoint (mem_Ico.mp ha).1]
      rw [heq,div_self hn.ne']
  · have h := rowLimit hε (lt_of_le_of_ne hε.2 he)
    exact ⟨h,jointLimit h⟩

