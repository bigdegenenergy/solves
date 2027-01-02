import OMAStatements.S_mo_337793_c2

open OMA.S_mo_337793_c2
open Filter Topology

private lemma asymptotic (a : ℝ) (ha : 1 < |a|) (u : ℕ → ℝ) (L : ℝ)
    (h : Tendsto (fun n => u (n+1) - a*u n) atTop (𝓝 L)) :
    ∃ C, Tendsto (fun n => u n - C*a^n) atTop (𝓝 (L/(1-a))) := by
  have ha0 : a ≠ 0 := by intro he; norm_num [he] at ha
  have ha1 : a ≠ 1 := by intro he; norm_num [he] at ha
  let d := L/(1-a)
  let r := |a⁻¹|
  have hr0 : 0 < r := abs_pos.mpr (inv_ne_zero ha0)
  have hr1 : r < 1 := by dsimp [r]; rw [abs_inv]; exact inv_lt_one_of_one_lt₀ ha
  have hr : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  let w := fun n : ℕ => (u n-d)*(a⁻¹)^n
  have hd : d - a*d = L := by dsimp [d]; field_simp <;> ring
  have herr : Tendsto (fun n => u (n+1)-a*u n-L) atTop (𝓝 0) := by
    simpa using h.sub_const L
  have hstep (n : ℕ) :
      |w (n+1)-w n| = |u (n+1)-a*u n-L| * r^(n+1) := by
    have he : w (n+1)-w n = (u (n+1)-a*u n-L)*(a⁻¹)^(n+1) := by
      dsimp [w]
      rw [pow_succ]
      have hai : a*a⁻¹=1 := mul_inv_cancel₀ ha0
      linear_combination -(a⁻¹)^n*a⁻¹ * hd + (u n-d)*(a⁻¹)^n * hai
    rw [he, abs_mul, abs_pow]
  have hbound (e : ℝ) (he : 0 < e) : ∃ k : ℕ, ∀ n ≥ k, ∀ m ≥ n,
      |w m-w n| ≤ e*(r^n-r^m) := by
    have hev := (Metric.tendsto_atTop.mp herr) (e*(1-r)) (by positivity)
    obtain ⟨k,hk⟩ := hev
    refine ⟨k, fun n hn m hm => ?_⟩
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hs := hk m (hn.trans hm)
      rw [Real.dist_eq, sub_zero] at hs
      have ht : |w (m+1)-w m| ≤ e*(r^m-r^(m+1)) := by
        rw [hstep, pow_succ]
        calc
          _ ≤ e*(1-r)*(r^m*r) := mul_le_mul_of_nonneg_right hs.le (by positivity)
          _ ≤ e*(1-r)*r^m := mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by positivity) hr1.le) (by positivity)
          _ = _ := by ring
      calc
        _ = |(w (m+1)-w m)+(w m-w n)| := by ring_nf
        _ ≤ |w (m+1)-w m|+|w m-w n| := abs_add_le ..
        _ ≤ _ := by linarith
  have hc : CauchySeq w := by
    rw [Metric.cauchySeq_iff']
    intro e he
    obtain ⟨k,hk⟩ := hbound 1 zero_lt_one
    obtain ⟨j,hj⟩ := Metric.tendsto_atTop.mp hr e he
    refine ⟨max k j, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hb := hk (max k j) (le_max_left ..) n hn
    have hj' := hj (max k j) (le_max_right ..)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hj'
    linarith [pow_nonneg hr0.le n]
  obtain ⟨C,hC⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨C, Metric.tendsto_atTop.mpr fun e he => ?_⟩
  obtain ⟨k,hk⟩ := hbound (e/2) (by positivity)
  refine ⟨k, fun n hn => ?_⟩
  have hb : |C-w n| ≤ (e/2)*r^n := by
    apply le_of_tendsto ((hC.sub_const (w n)).abs)
    filter_upwards [eventually_ge_atTop n] with m hm
    have := hk n hn m hm
    nlinarith [mul_nonneg (show 0 ≤ e/2 by positivity) (pow_nonneg hr0.le m)]
  have heq : u n-C*a^n-d = (w n-C)*a^n := by
    have hmul : (a⁻¹)^n*a^n = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha0, one_pow]
    dsimp [w]
    linear_combination -(u n-d)*hmul
  change dist (u n-C*a^n) d < e
  rw [Real.dist_eq, heq, abs_mul, abs_sub_comm, abs_pow]
  calc
    _ ≤ (e/2)*r^n*|a|^n := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = e/2 := by rw [mul_assoc, ← mul_pow]; simp [r, abs_inv, inv_mul_cancel₀ (abs_ne_zero.mpr ha0)]
    _ < e := by linarith

private lemma normalized (a C D : ℝ) (ha : 1 < |a|) (u : ℕ → ℝ)
    (h : Tendsto (fun n => u n-C*a^n) atTop (𝓝 D)) :
    Tendsto (fun n => u n/a^n) atTop (𝓝 C) := by
  have ha0 : a ≠ 0 := by intro he; norm_num [he] at ha
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (show |a⁻¹| < 1 by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ ha)
  have hh := (h.mul hp).const_add C
  simp only [mul_zero, add_zero] at hh
  convert hh using 1
  ext n
  rw [inv_pow, ← div_eq_mul_inv]
  field_simp
  <;> ring

private lemma doubling (a C : ℝ) (N : ℕ) (u : ℕ → ℝ) (hC : C ≠ 0)
    (h : Tendsto (fun n => u n/a^n) atTop (𝓝 C)) :
    Tendsto (fun n => u (2*n+N)/(u n)^2) atTop (𝓝 (a^N/C)) := by
  have hj : Tendsto (fun n : ℕ => 2*n+N) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+N; omega) tendsto_id
  have hh := (((h.comp hj).const_mul (a^N)).div (h.pow 2) (pow_ne_zero 2 hC))
  have ha0 : a ≠ 0 := by
    intro ha
    have hz : (fun n => u n/a^n) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [ha, zero_pow (by omega : n ≠ 0)]
    exact hC (tendsto_nhds_unique h ((tendsto_congr' hz).2 tendsto_const_nhds))
  convert hh using 1
  · ext n
    dsimp
    rw [pow_add, show 2*n = n*2 by omega, pow_mul, div_pow]
    simp only [div_div_eq_mul_div, mul_comm (a^N)]
    by_cases hu : u n = 0
    · simp [hu]
    · field_simp
  · congr 1
    field_simp
    <;> ring

private lemma shiftLimit {X : Type*} [TopologicalSpace X] {f : ℕ → X} {x : X}
    (h : Tendsto f atTop (𝓝 x)) (N : ℕ) :
    Tendsto (fun n => f (n+N)) atTop (𝓝 x) := (tendsto_add_atTop_iff_nat N).2 h

private lemma absGrowth (a C : ℝ) (ha : 1 < |a|) (u : ℕ → ℝ) (hC : C ≠ 0)
    (h : Tendsto (fun n => u n/a^n) atTop (𝓝 C)) :
    Tendsto (fun n => |u n|) atTop atTop := by
  have ha0 : a ≠ 0 := by intro he; norm_num [he] at ha
  refine (Tendsto.atTop_mul_pos (abs_pos.mpr hC) (tendsto_pow_atTop_atTop_of_one_lt ha)
    h.abs).congr fun n => ?_
  rw [← abs_pow, ← abs_mul, mul_comm (a^n), div_mul_cancel₀ _ (pow_ne_zero n ha0)]

private lemma stepLimit (a C D : ℝ) (u : ℕ → ℝ)
    (h : Tendsto (fun n => u n-C*a^n) atTop (𝓝 D)) :
    Tendsto (fun n => u (n+1)-a*u n) atTop (𝓝 (D-a*D)) := by
  refine ((shiftLimit h 1).sub (h.const_mul a)).congr fun n => ?_
  rw [pow_succ]
  ring

private lemma forward (a : ℝ) (ha : 1 < |a|) (x : UnitAddCircle)
    (hx : Tendsto (fun n : ℕ => (↑(a^n) : UnitAddCircle)) atTop (𝓝 x)) :
    ∃ (p q : ℤ) (N : ℕ), let u := sums p q
      Tendsto (fun n => |u n|) atTop atTop ∧
      Tendsto (fun n => u (2*n+N)/(u n)^2) atTop (𝓝 1) ∧
      ∃ L : ℝ, Tendsto (fun n => u (n+1)-a*u n) atTop (𝓝 L) := by
  have ha0 : a ≠ 0 := by intro he; norm_num [he] at ha
  have ha1 : a-1 ≠ 0 := by
    intro he
    have : a = 1 := by linarith
    simp [this] at ha
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective x
  let k := fun n : ℕ => round (a^n-b)
  have hk : Tendsto (fun n => (k n : ℝ)-a^n) atTop (𝓝 (-b)) := by
    have hz : Tendsto (fun n : ℕ => (↑(a^n-b) : UnitAddCircle)) atTop (𝓝 0) := by
      simpa only [AddCircle.coe_sub, sub_self] using hx.sub (tendsto_const_nhds (x := (b : UnitAddCircle)))
    have hn := hz.norm
    simp only [UnitAddCircle.norm_eq, norm_zero] at hn
    have he : Tendsto (fun n : ℕ => a^n-b-(k n : ℝ)) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.mpr
      intro e he
      simpa only [Real.dist_eq, sub_zero, abs_abs] using Metric.tendsto_atTop.mp hn e he
    simpa only [neg_zero, zero_sub] using (he.neg.sub_const b).congr (show
      ∀ n, -(a^n-b-(k n : ℝ))-b = (k n : ℝ)-a^n from by intro n; ring)
  let z := fun n : ℕ => k (n+1)-k n
  let v := fun n : ℕ => (z n : ℝ)
  have hv : Tendsto (fun n => v n-(a-1)*a^n) atTop (𝓝 0) := by
    simpa only [sub_self] using ((shiftLimit hk 1).sub hk).congr (show
      ∀ n, (k (n+1) : ℝ)-a^(n+1)-((k n : ℝ)-a^n) = v n-(a-1)*a^n from by
        intro n
        dsimp [v,z]
        rw [Int.cast_sub, pow_succ]
        ring)
  have hnv := normalized a (a-1) 0 ha v hv
  have hnon : ∀ᶠ n in atTop, v n ≠ 0 := by
    filter_upwards [(hnv.eventually_ne ha1)] with n hn hvz
    exact hn (by simp [hvz])
  have hratio : Tendsto (fun n => v (n+1)/v n) atTop (𝓝 a) := by
    have hh := ((shiftLimit hnv 1).const_mul a).div hnv ha1
    have h := hh.congr (show ∀ n, a*(v (n+1)/a^(n+1))/(v n/a^n) = v (n+1)/v n from by
      intro n
      rw [pow_succ]
      by_cases hn : v n = 0
      · simp [hn]
      · field_simp
        <;> ring)
    convert h using 1
    field_simp
  have hd : Tendsto (fun n => v (n+1)-a*v n) atTop (𝓝 0) := by
    simpa using stepLimit a (a-1) 0 v hv
  have hr : Tendsto (fun n => v (n+1)^2/v n-v (n+2)) atTop (𝓝 0) := by
    have hh := (hratio.mul hd).sub (shiftLimit hd 1)
    simp only [mul_zero, sub_zero] at hh
    apply hh.congr'
    filter_upwards [hnon] with n hn
    field_simp
    <;> ring
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hr (1/2) (by norm_num)
  have hrec (n : ℕ) (hn : N ≤ n) : round (v (n+1)^2/v n) = z (n+2) := by
    have hh := hN n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at hh
    rw [round_eq_iff]
    change (v (n+2)-1/2 ≤ v (n+1)^2/v n) ∧ (v (n+1)^2/v n < v (n+2)+1/2)
    constructor <;> linarith [hh.1, hh.2]
  let p := z N
  let q := z (1+N)
  have hs (n : ℕ) : steps p q n = z (n+N) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [steps,p]
    | one => rfl
    | more n h₀ h₁ =>
      rw [steps, h₀, h₁]
      simpa only [Nat.add_right_comm] using hrec (n+N) (by omega)
  let u := sums p q
  have hu (n : ℕ) : u n = (k (n+N) : ℝ)-k N := by
    induction n with
    | zero => simp [u,sums]
    | succ n ih =>
      change (∑ i ∈ Finset.range (n+1), (steps p q i : ℝ)) = _
      rw [Finset.sum_range_succ]
      change u n + (steps p q n : ℝ) = _
      rw [ih, hs]
      dsimp [z]
      rw [Int.cast_sub, Nat.add_right_comm n 1 N]
      ring
  have huLim : Tendsto (fun n => u n-a^N*a^n) atTop (𝓝 (-b-(k N : ℝ))) := by
    refine ((shiftLimit hk N).sub_const (k N : ℝ)).congr fun n => ?_
    rw [hu, pow_add]
    ring
  have hnz := pow_ne_zero N ha0
  have hnu := normalized a (a^N) _ ha u huLim
  refine ⟨p,q,N,absGrowth a (a^N) ha u hnz hnu,?_,⟨_,stepLimit a (a^N) _ u huLim⟩⟩
  simpa only [div_self hnz] using doubling a (a^N) N u hnz hnu

theorem OMA.solution : type_of% @OMA.S_mo_337793_c2.main := by
  intro a ha
  constructor
  · rintro ⟨x,hx⟩
    exact forward a ha x hx
  · rintro ⟨p,q,N,hbig,hdbl,L,hL⟩
    let u := sums p q
    obtain ⟨C,hC⟩ := asymptotic a ha u L hL
    have hCn : C ≠ 0 := by
      intro hz
      have hh : Tendsto (fun n => |u n|) atTop (𝓝 |L/(1-a)|) := by
        simpa [hz] using hC.abs
      exact not_tendsto_atTop_of_tendsto_nhds hh hbig
    have he := tendsto_nhds_unique hdbl (doubling a C N u hCn (normalized a C _ ha u hC))
    have hpow : C = a^N := by
      rw [eq_div_iff hCn, one_mul] at he
      exact he
    have hcast : Continuous fun x : ℝ => (x : UnitAddCircle) := continuous_quotient_mk'
    have hzero : ∀ n, ((u n : ℝ) : UnitAddCircle) = 0 := by
      intro n
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).2
      refine ⟨∑ i ∈ Finset.range n, steps p q i, ?_⟩
      simp [u,sums,zsmul_eq_mul]
    have hh := (hcast.tendsto _).comp hC.neg
    have hh' : Tendsto (fun n : ℕ => (↑(a^(n+N)) : UnitAddCircle)) atTop
        (𝓝 (↑(-(L/(1-a))) : UnitAddCircle)) := by
      convert hh using 1
      ext n
      change (↑(a^(n+N)) : UnitAddCircle) = ↑(-(u n-C*a^n))
      rw [neg_sub, AddCircle.coe_sub, hzero, sub_zero, hpow, pow_add, mul_comm]
    exact ⟨_, (tendsto_add_atTop_iff_nat N).mp hh'⟩
