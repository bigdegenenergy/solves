import OMAStatements.S_mo_361276_c3

/-!
The inverse integral construction and mean value estimates are adapted from
mo-361276-c2. The weight here depends on the iteration count. The same
estimate yields uniqueness on every ray, including at the power-law endpoint.
-/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section

namespace OMA.P_mo_361276_c3

open S_mo_361276_c3

structure Good (c : ℝ) (g : ℝ → ℝ) : Prop where
  fix : g c = c
  inc : ∀ x y : ℝ, x ≤ y → g x ≤ g y ∧ g y - g x ≤ y - x

variable {c : ℝ} {g h : ℝ → ℝ}

lemma Good.lip (hg : Good c g) (x y : ℝ) : |g x - g y| ≤ |x - y| := by
  rcases le_total x y with e | e
  · rw [abs_of_nonpos (sub_nonpos.mpr (hg.inc x y e).1), abs_of_nonpos (sub_nonpos.mpr e)]
    linarith [(hg.inc x y e).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hg.inc y x e).1), abs_of_nonneg (sub_nonneg.mpr e)]
    exact (hg.inc y x e).2

lemma Good.cont (hg : Good c g) : Continuous g := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hg.lip

lemma Good.bounds (hg : Good c g) (m : ℕ) {x : ℝ} (hx : c ≤ x) :
    c ≤ g^[m] x ∧ g^[m] x ≤ x := by
  induction m with
  | zero => exact ⟨hx, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a,b⟩ := hg.inc c _ ih.1
    rw [hg.fix] at a b
    exact ⟨a, by linarith [ih.2]⟩

lemma constGood (c : ℝ) : Good c (fun _ => c) :=
  ⟨rfl, fun x y e => ⟨le_rfl, by linarith⟩⟩

def rate (c : ℝ) (n : ℕ) (g : ℝ → ℝ) (x : ℝ) := (g^[n+1] (max c x))⁻¹

variable (n : ℕ)

lemma Good.rc (hg : Good c g) (hc : 1 < c) : Continuous (rate c n g) := by
  apply ((hg.cont.iterate (n+1)).comp (continuous_const.max continuous_id')).inv₀
  intro x
  exact ne_of_gt (lt_of_lt_of_le (by linarith) (hg.bounds (n+1) (le_max_left c x)).1)

lemma Good.rpos (hg : Good c g) (hc : 1 < c) (x : ℝ) :
    0 < rate c n g x ∧ rate c n g x ≤ 1 := by
  have a := (hg.bounds (n+1) (le_max_left c x)).1
  unfold rate
  have b : 0 < g^[n+1] (max c x) := by linarith
  exact ⟨inv_pos.mpr b, (inv_le_iff_one_le_mul₀ b).mpr (by linarith)⟩

lemma Good.der (hg : Good c g) (hc : 1 < c) (x : ℝ) :
    HasDerivAt (step c n g) (rate c n g x) x := by
  have hr := hg.rc n hc
  exact (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable c x)
    (hr.stronglyMeasurableAtFilter volume _) hr.continuousAt).const_add c

lemma Good.next (hg : Good c g) (hc : 1 < c) : Good c (step c n g) := by
  refine ⟨by simp [step], ?_⟩
  intro x y e
  rcases e.eq_or_lt with rfl | lt
  · simp
  have H : Continuous (step c n g) := continuous_iff_continuousAt.mpr fun z =>
    (hg.der n hc z).continuousAt
  obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope _ _ lt H.continuousOn
    (fun t _ => hg.der n hc t)
  have he := (eq_div_iff (sub_pos.mpr lt).ne').mp hz
  obtain ⟨a,b⟩ := hg.rpos n hc z
  exact ⟨by linarith [mul_pos a (sub_pos.mpr lt)],
    by linarith [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr lt.le)]⟩

lemma Good.low (hg : Good c g) {x : ℝ} (hx : x ≤ c) :
    step c n g x = c + (x-c) * c⁻¹ := by
  unfold step
  have e : EqOn (rate c n g) (fun _ => c⁻¹) (uIcc c x) := by
    rw [uIcc_of_ge hx]
    intro t ht
    simp [rate, max_eq_left ht.2, Function.iterate_fixed hg.fix]
  rw [show (fun t => (g^[n+1] (max c t))⁻¹) = rate c n g from rfl,
    intervalIntegral.integral_congr e, intervalIntegral.integral_const, smul_eq_mul]

def scale (n : ℕ) : ℝ := 2 * (↑n + 1)
def weight (n : ℕ) (x : ℝ) := Real.exp (scale n * x)

lemma weight_pos (x : ℝ) : 0 < weight n x := Real.exp_pos _
lemma weight_mono : Monotone (weight n) := fun _ _ e =>
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left e (by unfold scale; positivity))

def Close (c : ℝ) (n : ℕ) (C : ℝ) (g h : ℝ → ℝ) :=
  ∀ x : ℝ, c ≤ x → |g x - h x| ≤ C * weight n x

lemma iterClose (hg : Good c g) (hh : Good c h) {C : ℝ} (hC : 0 ≤ C)
    (e : Close c n C g h) (m : ℕ) {x : ℝ} (hx : c ≤ x) :
    |g^[m] x - h^[m] x| ≤ (m : ℝ) * (C * weight n x) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ]
    obtain ⟨a,b⟩ := hh.bounds k hx
    have d := (e _ a).trans (mul_le_mul_of_nonneg_left (weight_mono n b) hC)
    calc
      _ ≤ |g (g^[k] x) - g (h^[k] x)| + |g (h^[k] x) - h (h^[k] x)| := abs_sub_le ..
      _ ≤ (k : ℝ) * (C * weight n x) + C * weight n x :=
        add_le_add ((hg.lip _ _).trans ih) d
      _ = _ := by ring

lemma contract (hg : Good c g) (hh : Good c h) (hc : 1 < c)
    {C : ℝ} (hC : 0 ≤ C) (e : Close c n C g h) :
    Close c n (C * (1/2)) (step c n g) (step c n h) := by
  intro x hx
  change |(c + ∫ t in c..x, rate c n g t) - (c + ∫ t in c..x, rate c n h t)| ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    ((hg.rc n hc).intervalIntegrable _ _) ((hh.rc n hc).intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs hx).trans
  let D : ℝ → ℝ := fun t => (C * (1/2)) * (weight n t * scale n)
  have dcont : Continuous D :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
      continuous_const)
  have dder (t : ℝ) : HasDerivAt (fun u => C * (1/2) * weight n u) (D t) t :=
    ((hasDerivAt_const_mul (scale n)).exp).const_mul _
  apply (intervalIntegral.integral_mono_on hx
    (((hg.rc n hc).sub (hh.rc n hc)).abs.intervalIntegrable _ _)
    (dcont.intervalIntegrable _ _) ?_).trans
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dder t)
      (dcont.intervalIntegrable _ _)]
    exact sub_le_self _ (mul_nonneg (by positivity) (weight_pos n c).le)
  intro t ht
  simp only [Pi.sub_apply, rate]
  rw [max_eq_right ht.1]
  have a := (hg.bounds (n+1) ht.1).1
  have b := (hh.bounds (n+1) ht.1).1
  have ap : 0 < g^[n+1] t := by linarith
  have bp : 0 < h^[n+1] t := by linarith
  have ab : 1 ≤ g^[n+1] t * h^[n+1] t := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  rw [inv_sub_inv ap.ne' bp.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos ap bp)]
  calc
    _ ≤ |g^[n+1] t - h^[n+1] t| := div_le_self (abs_nonneg _) ab
    _ ≤ ((n + 1 : ℕ) : ℝ) * (C * weight n t) := iterClose n hg hh hC e (n+1) ht.1
    _ = D t := by simp only [D, scale, Nat.cast_succ]; ring

lemma succApprox (k : ℕ) : approx c n (k+1) = step c n (approx c n k) :=
  Function.iterate_succ_apply' _ _ _

lemma approxGood (hc : 1 < c) (k : ℕ) : Good c (approx c n k) := by
  induction k with
  | zero => exact (constGood c).next n hc
  | succ k ih => rw [succApprox]; exact ih.next n hc

lemma initialClose (hg : Good c g) (hh : Good c h) (hc : 1 < c) : Close c n 1 g h := by
  intro x hx
  rw [one_mul]
  have a := hg.inc c x hx
  have b := hh.inc c x hx
  rw [hg.fix] at a
  rw [hh.fix] at b
  have x0 : 0 ≤ x := by linarith
  have sn : 1 ≤ scale n := by unfold scale; linarith [Nat.cast_nonneg (α := ℝ) n]
  have w := Real.add_one_le_exp (scale n * x)
  change scale n * x + 1 ≤ weight n x at w
  exact abs_le.mpr (by constructor <;> linarith [mul_le_mul_of_nonneg_right sn x0])

lemma delta (hc : 1 < c) (k : ℕ) :
    Close c n ((1/2)^k) (approx c n k) (approx c n (k+1)) := by
  induction k with
  | zero => simpa only [pow_zero] using initialClose n (approxGood n hc 0) (approxGood n hc 1) hc
  | succ k ih =>
    rw [pow_succ, succApprox n k, succApprox n (k+1)]
    exact contract n (approxGood n hc k) (approxGood n hc (k+1)) hc (by positivity) ih

lemma estimate (hc : 1 < c) (x : ℝ) (k : ℕ) :
    dist (approx c n k x) (approx c n (k+1) x) ≤ weight n x * (1/2)^k := by
  rw [Real.dist_eq, mul_comm]
  rcases le_total c x with a | a
  · exact delta n hc k x a
  have low : ∀ i, approx c n i x = c + (x-c) * c⁻¹ := by
    intro i
    cases i with
    | zero => exact (constGood c).low n a
    | succ i => rw [succApprox]; exact (approxGood n hc i).low n a
  rw [low, low, sub_self, abs_zero]
  exact mul_nonneg (by positivity) (weight_pos n x).le

lemma halfLimit : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma fixed (hc : 1 < c) :
    ∃ g, Good c g ∧ step c n g = g ∧
      ∀ x, Tendsto (fun k => approx c n k x) atTop (𝓝 (g x)) := by
  have lim : ∀ x : ℝ, ∃ y, Tendsto (fun k => approx c n k x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) (weight n x)
      (by norm_num) (estimate n hc x))
  choose g hg using lim
  have good : Good c g := by
    constructor
    · exact tendsto_nhds_unique (hg c) (by
        simp only [(approxGood n hc _).fix]
        exact tendsto_const_nhds)
    intro x y hxy
    exact ⟨le_of_tendsto_of_tendsto (hg x) (hg y)
      (Eventually.of_forall fun k => ((approxGood n hc k).inc x y hxy).1),
      le_of_tendsto ((hg y).sub (hg x))
        (Eventually.of_forall fun k => ((approxGood n hc k).inc x y hxy).2)⟩
  refine ⟨g, good, ?_, hg⟩
  have tail : ∀ k : ℕ, Close c n (2 * (1/2)^k) (approx c n k) g := by
    intro k x _
    have e := dist_le_of_le_geometric_of_tendsto (1/2) (weight n x)
      (by norm_num) (estimate n hc x) (hg x) k
    rw [Real.dist_eq] at e
    exact e.trans (le_of_eq (by ring))
  funext x
  have shifted : Tendsto (fun k => approx c n (k+1) x) atTop (𝓝 (g x)) :=
    (hg x).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique _ shifted
  rw [tendsto_iff_dist_tendsto_zero]
  have b : Tendsto (fun k : ℕ => (1/2:ℝ)^k * weight n x) atTop (𝓝 0) := by
    simpa using halfLimit.mul_const (weight n x)
  apply squeeze_zero (fun k => dist_nonneg) _ b
  intro k
  rw [succApprox, Real.dist_eq]
  rcases le_total c x with a | a
  · exact (contract n (approxGood n hc k) good hc (by positivity) (tail k) x a).trans
      (le_of_eq (by ring))
  rw [(approxGood n hc k).low n a, good.low n a, sub_self, abs_zero]
  exact mul_nonneg (by positivity) (weight_pos n x).le

lemma onto (hg : Good c g) (hc : 1 < c) (eq : step c n g = g)
    (hd : ∀ x, HasDerivAt g (rate c n g x) x) : Function.Surjective g := by
  intro y
  rcases le_total y c with hy | hy
  · refine ⟨c + c*(y-c), ?_⟩
    have hc0 : 0 < c := by linarith
    have e : c + c * (y-c) ≤ c := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hc0.le (sub_nonpos.mpr hy)]
    rw [← congrFun eq _, hg.low n e]
    field_simp
    ring
  have yp : 0 < y := by linarith
  let B := c + y*y
  have lt : c < B := by unfold B; nlinarith
  have up : y ≤ g B := by
    by_contra! bad
    obtain ⟨t, ht, d⟩ := exists_hasDerivAt_eq_slope g (rate c n g) lt
      hg.cont.continuousOn (fun x _ => hd x)
    have b := (hg.bounds n ht.1.le).2
    have small : g^[n+1] t ≤ y := by
      rw [Function.iterate_succ_apply']
      exact ((hg.inc _ _ (b.trans ht.2.le)).1).trans bad.le
    have p : 0 < g^[n+1] t := by linarith [(hg.bounds (n+1) ht.1.le).1]
    unfold rate at d
    rw [max_eq_right ht.1.le, hg.fix] at d
    have low := (inv_le_inv₀ yp p).mpr small
    rw [d, le_div_iff₀ (sub_pos.mpr lt)] at low
    have aux : y⁻¹ * (B-c) = y := by unfold B; field_simp; ring
    linarith
  obtain ⟨x, _, h⟩ := intermediate_value_Icc lt.le hg.cont.continuousOn
    (show y ∈ Icc (g c) (g B) from ⟨hg.fix.le.trans hy, up⟩)
  exact ⟨x,h⟩

lemma existsSolution (hc : 1 < c) : ∃ f g, Solution c n f g ∧ Good c g ∧
    step c n g = g ∧ ∀ x, Tendsto (fun k => approx c n k x) atTop (𝓝 (g x)) := by
  obtain ⟨g,hg,eq,lim⟩ := fixed n hc
  have hd (x : ℝ) : HasDerivAt g (rate c n g x) x := by
    have d := hg.der n hc x
    rw [eq] at d
    exact d
  have mono : StrictMono g := by
    intro x y h
    obtain ⟨t, _, e⟩ := exists_hasDerivAt_eq_slope g (rate c n g) h
      hg.cont.continuousOn (fun z _ => hd z)
    have ep := (eq_div_iff (sub_pos.mpr h).ne').mp e
    linarith [mul_pos (hg.rpos n hc t).1 (sub_pos.mpr h)]
  let E := mono.orderIsoOfSurjective g (onto n hg hc eq hd)
  let f : ℝ → ℝ := E.symm
  have fg : ∀ x, f (g x) = x := fun x => E.symm_apply_apply x
  have gf : ∀ x, g (f x) = x := fun x => E.apply_symm_apply x
  have fix : f c = c := by simpa only [hg.fix] using fg c
  have hi : ∀ x : ℝ, c ≤ x → c ≤ f x := fun x hx => fix.symm.le.trans (E.symm.monotone hx)
  have derivF (x : ℝ) (hx : c ≤ x) : HasDerivAt f (g^[n] x) x := by
    have H : Continuous f := E.symm.continuous
    have d := HasDerivAt.of_local_left_inverse H.continuousAt (hd (f x))
      (hg.rpos n hc (f x)).1.ne' (Eventually.of_forall gf)
    simpa only [rate, max_eq_right (hi x hx), Function.iterate_succ_apply, gf, inv_inv] using d
  exact ⟨f, g, ⟨fun x hx => ⟨hi x hx, gf x⟩,
    fun y hy => ⟨(hg.bounds 1 hy).1, fg y⟩,
    fun x hx => (derivF x hx).hasDerivWithinAt⟩, hg, eq, lim⟩

lemma iterate_mem {c : ℝ} {G : ℝ → ℝ}
    (h : ∀ x, c ≤ x → c ≤ G x) (k : ℕ) {x : ℝ} (hx : c ≤ x) : c ≤ G^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih

lemma iterate_agree {G H : ℝ → ℝ}
    (h : ∀ x, c ≤ x → c ≤ G x) (e : EqOn G H (Ici c)) (k : ℕ) {x : ℝ} (hx : c ≤ x) :
    G^[k] x = H^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      e (iterate_mem h k hx), ih]

lemma solution_growth {F G : ℝ → ℝ} (hs : Solution c n F G)
    {x y : ℝ} (hx : c ≤ x) (hxy : x ≤ y) : c * (y-x) ≤ F y - F x := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hcont : ContinuousOn F (Ici c) := fun t ht => (hs.2.2 t ht).continuousWithinAt
  obtain ⟨t, ht, d⟩ := exists_hasDerivAt_eq_slope F (G^[n]) hxy
    (hcont.mono (fun _ h => hx.trans h.1))
    (fun t ht => (hs.2.2 t (hx.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (hx.trans_lt ht.1)))
  have mem := iterate_mem (fun u hu => (hs.2.1 u hu).1) n (hx.trans ht.1.le)
  rw [d, le_div_iff₀ (sub_pos.mpr hxy)] at mem
  exact mem

lemma solution_strict {F G : ℝ → ℝ} (hc : 1 < c) (hs : Solution c n F G) :
    StrictMonoOn F (Ici c) := by
  intro x hx y _ lt
  have p := mul_pos (show 0 < c by linarith) (sub_pos.mpr lt)
  linarith [solution_growth n hs hx lt.le]

lemma solution_fix {F G : ℝ → ℝ} (hc : 1 < c) (hs : Solution c n F G) :
    F c = c ∧ G c = c := by
  have hi := hs.2.1 c le_rfl
  have hf : F c = c := by
    refine le_antisymm ?_ (hs.1 c le_rfl).1
    exact ((solution_strict n hc hs).monotoneOn (show c ∈ Ici c from le_refl c) hi.1 hi.1).trans hi.2.le
  exact ⟨hf, by simpa only [hf] using (hs.1 c le_rfl).2⟩

lemma inverse_fixed {F G : ℝ → ℝ} (hc : 1 < c) (hs : Solution c n F G) :
    ∃ H, Good c H ∧ EqOn G H (Ici c) ∧ EqOn (step c n H) H (Ici c) := by
  have fix := solution_fix n hc hs
  let H : ℝ → ℝ := fun x => G (max c x)
  have agree : EqOn G H (Ici c) := fun x hx => by simp [H, max_eq_right (show c ≤ x from hx)]
  have maps : ∀ x, c ≤ x → c ≤ G x := fun x hx => (hs.2.1 x hx).1
  have good : Good c H := by
    refine ⟨by simpa [H] using fix.2, ?_⟩
    intro x y hxy
    let X := max c x
    let Y := max c y
    have leXY : X ≤ Y := max_le_max_left _ hxy
    have xmem := maps X (le_max_left c x)
    have ymem := maps Y (le_max_left c y)
    have FX := (hs.2.1 X (le_max_left c x)).2
    have FY := (hs.2.1 Y (le_max_left c y)).2
    have leG : G X ≤ G Y := by
      by_contra! hlt
      have e := solution_strict n hc hs ymem xmem hlt
      rw [FX, FY] at e
      exact (not_lt_of_ge leXY) e
    have e := solution_growth n hs xmem leG
    rw [FX, FY] at e
    change G X ≤ G Y ∧ G Y - G X ≤ y - x
    refine ⟨leG, ?_⟩
    have bound : Y - X ≤ y-x := by
      rcases le_total y c with hy | hy
      · dsimp [X, Y]; rw [max_eq_left hy, max_eq_left (hxy.trans hy)]; linarith
      · dsimp [X, Y]; rw [max_eq_right hy]; linarith [le_max_right c x]
    have p := mul_le_mul_of_nonneg_right hc.le (sub_nonneg.mpr leG)
    linarith
  have der (x : ℝ) (hx : c < x) : HasDerivAt H (rate c n H x) x := by
    have ymem := maps x hx.le
    have ylt : c < G x := by
      rcases ymem.eq_or_lt with e | e
      · have h := (hs.2.1 x hx.le).2
        rw [← e, fix.1] at h
        exact (hx.ne h).elim
      · exact e
    have atx : H x = G x := (agree hx.le).symm
    have d := (hs.2.2 (G x) ymem).hasDerivAt (Ici_mem_nhds ylt)
    have nz : G^[n] (G x) ≠ 0 := by
      have := iterate_mem maps n ymem
      exact ne_of_gt (by linarith)
    have ei : ∀ᶠ t in 𝓝 x, F (H t) = t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have htx : c ≤ t := (show c < t from ht).le
      rw [← agree htx]
      exact (hs.2.1 t htx).2
    have dd := HasDerivAt.of_local_left_inverse (good.cont.continuousAt (x := x))
      (by rw [atx]; exact d) nz ei
    have iden : G^[n] (G x) = H^[n+1] (max c x) := by
      rw [max_eq_right hx.le, ← Function.iterate_succ_apply, iterate_agree maps agree (n+1) hx.le]
    simpa only [rate, iden] using dd
  refine ⟨H, good, agree, ?_⟩
  intro x hx
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx good.cont.continuousOn
    (fun t ht => der t ht.1) ((good.rc n hc).intervalIntegrable _ _)
  change c + (∫ t in c..x, rate c n H t) = H x
  rw [eq, good.fix]
  ring

lemma unique_inverse (hc : 1 < c) (hg : Good c g) (hh : Good c h)
    (eg : EqOn (step c n g) g (Ici c)) (eh : EqOn (step c n h) h (Ici c)) :
    EqOn g h (Ici c) := by
  have bound (k : ℕ) : Close c n ((1/2)^k) g h := by
    induction k with
    | zero => simpa only [pow_zero] using initialClose n hg hh hc
    | succ k ih =>
      intro x hx
      have e := contract n hg hh hc (by positivity) ih x hx
      rw [eg hx, eh hx] at e
      simpa only [pow_succ] using e
  intro x hx
  have lim : Tendsto (fun k : ℕ => (1/2:ℝ)^k * weight n x) atTop (𝓝 0) := by
    simpa using halfLimit.mul_const (weight n x)
  have z := ge_of_tendsto lim (Eventually.of_forall fun k => bound k x hx)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm z (abs_nonneg _)))

lemma unique_solution {F G f g : ℝ → ℝ} (hc : 1 < c)
    (hf : Solution c n f g) (hs : Solution c n F G) (hg : Good c g)
    (eg : step c n g = g) :
    ∀ x, c ≤ x → F x = f x ∧ G x = g x := by
  obtain ⟨H, hH, aH, eH⟩ := inverse_fixed n hc hs
  have e := unique_inverse n hc hH hg eH (fun x _ => congrFun eg x)
  have a : EqOn G g (Ici c) := aH.trans e
  intro x hx
  have xx := (hs.1 x hx).2
  rw [a (hs.1 x hx).1] at xx
  have yy := (hf.2.1 (F x) (hs.1 x hx).1).2
  rw [xx] at yy
  exact ⟨yy.symm, a hx⟩

def normalized (c b x : ℝ) : ℝ := c * (x/c)^b

lemma normalized_mem (hc : 0 < c) {b x : ℝ} (hb : 0 ≤ b) (hx : c ≤ x) :
    c ≤ normalized c b x := by
  have e := Real.one_le_rpow ((le_div_iff₀ hc).mpr (by simpa using hx)) hb
  simpa [normalized] using mul_le_mul_of_nonneg_left e hc.le

lemma normalized_comp (hc : 0 < c) (a b : ℝ) {x : ℝ} (hx : c ≤ x) :
    normalized c b (normalized c a x) = normalized c (a*b) x := by
  have e : c * (x / c) ^ a / c = (x/c)^a := by field_simp
  simp only [normalized, e, Real.rpow_mul (div_nonneg (hc.le.trans hx) hc.le)]

lemma normalized_iter (hc : 0 < c) (b : ℝ) (k : ℕ) {x : ℝ} (hx : c ≤ x) :
    (normalized c b)^[k] x = normalized c (b^k) x := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, normalized, Real.rpow_one]
    field_simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, normalized_comp hc _ _ hx, pow_succ]

lemma normalized_der (hc : 0 < c) (b : ℝ) {x : ℝ} (hx : c ≤ x) :
    HasDerivAt (normalized c b) (b * (x/c)^(b-1)) x := by
  have nz : x/c ≠ 0 := div_ne_zero (hc.trans_le hx).ne' hc.ne'
  have d := (((hasDerivAt_id' x).div_const c).rpow_const (p := b) (Or.inl nz)).const_mul c
  have e : c * (1 / c * b * (x/c)^(b-1)) = b * (x/c)^(b-1) := by
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hc.ne', one_mul]
  change HasDerivAt (fun y : ℝ => c * (y/c)^b) (b * (x/c)^(b-1)) x
  rw [← e]
  exact d

lemma normalized_eq (hc : 0 < c) (b : ℝ) {x : ℝ} (hx : c ≤ x) :
    normalized c b x = (c / c^b) * x^b := by
  have f : x = c * (x/c) := by field_simp
  have e : x ^ b = c ^ b * (x/c)^b := by
    conv_lhs => rw [f]
    exact Real.mul_rpow hc.le (div_nonneg (hc.le.trans hx) hc.le)
  rw [e, normalized]
  field_simp [(Real.rpow_pos_of_pos hc b).ne']

lemma powerSolution (hc : 1 < c) (he : c - 1 = (c⁻¹)^n) :
    Solution c n (normalized c c) (normalized c c⁻¹) := by
  have cp : 0 < c := by linarith
  have ip := inv_pos.mpr cp
  refine ⟨fun x hx => ⟨normalized_mem cp cp.le hx, ?_⟩,
    fun x hx => ⟨normalized_mem cp ip.le hx, ?_⟩, fun x hx => ?_⟩
  · rw [normalized_comp cp _ _ hx, mul_inv_cancel₀ cp.ne']
    simp only [normalized, Real.rpow_one]
    field_simp
  · rw [normalized_comp cp _ _ hx, inv_mul_cancel₀ cp.ne']
    simp only [normalized, Real.rpow_one]
    field_simp
  · rw [normalized_iter cp _ n hx, ← he]
    exact (normalized_der cp c hx).hasDerivWithinAt

lemma powerClassified {f g : ℝ → ℝ} (hc : 1 < c) (hs : Solution c n f g)
    (hg : Good c g) (eg : step c n g = g) (a b : ℝ) :
    (∀ x, c ≤ x → f x = a * x^b) ↔
      c - 1 = (c⁻¹)^n ∧ a = c/c^c ∧ b = c := by
  have cp : 0 < c := by linarith
  have fix := solution_fix n hc hs
  constructor
  · intro H
    have ca : a = c/c^b := by
      have e := H c le_rfl
      rw [fix.1] at e
      exact (eq_div_iff (Real.rpow_pos_of_pos cp b).ne').mpr e.symm
    have eqnorm : EqOn f (normalized c b) (Ici c) := fun x hx => by
      rw [H x hx, ca, normalized_eq cp b hx]
    have derivEq (x : ℝ) (hx : c ≤ x) : g^[n] x = b * (x/c)^(b-1) :=
      UniqueDiffWithinAt.eq_deriv (Ici c) (uniqueDiffOn_Ici c x hx)
        (hs.2.2 x hx) ((normalized_der cp b hx).hasDerivWithinAt.congr eqnorm (eqnorm hx))
    have bc : b = c := by
      have e := derivEq c le_rfl
      simpa [Function.iterate_fixed fix.2, div_self cp.ne'] using e.symm
    subst b
    have ge : EqOn g (normalized c c⁻¹) (Ici c) := by
      intro x hx
      have zmem := normalized_mem cp (inv_nonneg.mpr cp.le) hx
      have e := eqnorm zmem
      rw [normalized_comp cp _ _ hx, inv_mul_cancel₀ cp.ne'] at e
      have fg : f (normalized c c⁻¹ x) = x := by
        rw [e, normalized, Real.rpow_one]
        field_simp
      have gf := (hs.1 (normalized c c⁻¹ x) zmem).2
      rwa [fg] at gf
    have xm : c ≤ 2*c := by linarith
    have de := derivEq (2*c) xm
    rw [iterate_agree (fun x hx => (hs.2.1 x hx).1) ge n xm,
      normalized_iter cp _ n xm] at de
    change c * (2*c/c)^((c⁻¹)^n) = c * (2*c/c)^(c-1) at de
    have two : 2*c/c = 2 := by field_simp
    rw [two] at de
    have he := (Real.rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num)).mp
      (mul_left_cancel₀ cp.ne' de)
    exact ⟨he.symm, ca, rfl⟩
  · rintro ⟨he, ha, hb⟩ x hx
    subst a
    subst b
    have e := (unique_solution n hc hs (powerSolution n hc he) hg eg x hx).1
    rw [← e, normalized_eq cp c hx]

lemma unique_endpoint (hn : 1 ≤ n) : ∃! c : ℝ, 1 < c ∧ c - 1 = (c⁻¹)^n := by
  let D : ℝ → ℝ := fun t => t - 1 - (t⁻¹)^n
  have ci : ContinuousOn (fun t : ℝ => t⁻¹) (Icc 1 2) :=
    continuousOn_id.inv₀ (fun x hx => ne_of_gt (zero_lt_one.trans_le hx.1))
  have cd : ContinuousOn D (Icc 1 2) :=
    (continuousOn_id.sub continuousOn_const).sub (ci.pow n)
  have e1 : D 1 = -1 := by simp [D]
  have e2 : 0 < D 2 := by
    have p := pow_lt_one₀ (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)
      (by norm_num : (2:ℝ)⁻¹ < 1) (by omega : n ≠ 0)
    dsimp [D]
    linarith
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) cd
    (show 0 ∈ Icc (D 1) (D 2) from ⟨by rw [e1]; norm_num, e2.le⟩)
  have xlt : 1 < x := by
    rcases hx.1.eq_or_lt with rfl | h
    · rw [e1] at ex
      norm_num at ex
    · exact h
  have xe : x - 1 = (x⁻¹)^n := sub_eq_zero.mp ex
  refine ⟨x, ⟨xlt, xe⟩, ?_⟩
  intro y hy
  have inc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
      (b⁻¹)^n ≤ (a⁻¹)^n :=
    pow_le_pow_left₀ (inv_nonneg.mpr hb.le) ((inv_le_inv₀ hb ha).mpr hab) n
  have xp := zero_lt_one.trans xlt
  have yp := zero_lt_one.trans hy.1
  rcases lt_trichotomy y x with h | h | h
  · linarith [inc yp xp h.le, hy.2]
  · exact h
  · linarith [inc xp yp h.le, hy.2]

end OMA.P_mo_361276_c3

open OMA.P_mo_361276_c3

theorem OMA.solution : type_of% @OMA.S_mo_361276_c3.main := by
  refine ⟨unique_endpoint, ?_⟩
  intro c n hc _
  obtain ⟨f, g, hs, hg, e, lim⟩ := existsSolution n hc
  exact ⟨f, g, hs, fun x _ => lim x, fun F G h => unique_solution n hc hs h hg e,
    powerClassified n hc hs hg e⟩
