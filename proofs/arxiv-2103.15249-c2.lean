import OMAStatements.S_arxiv_2103_15249_c2

open OMA.S_arxiv_2103_15249_c2
open MeasureTheory ProbabilityTheory Finset

namespace OMA.P_arxiv_2103_15249_c2

noncomputable def w (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

noncomputable def gap (p k : ℝ) : ℝ :=
  (Real.sqrt p - Real.sqrt k)^2 + (Real.sqrt (1-p) - Real.sqrt (1-k))^2

lemma w_mem {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    w p b ∈ Set.Icc (0 : ℝ) 1 := by
  rcases h with ⟨h0, h1⟩
  cases b <;> simp [w, h0, h1]

lemma weighted_sqrt {r s : ℝ} (hr : 0 ≤ r) (hs : r / 2 ≤ s) :
    2 * r * (Real.sqrt r - Real.sqrt s)^2 ≤ (r - s)^2 := by
  have hs0 : 0 ≤ s := by linarith
  have h₁ := Real.sq_sqrt hr
  have h₂ := Real.sq_sqrt hs0
  have h₃ : Real.sqrt r ≤ 2 * Real.sqrt s := by
    nlinarith [Real.sqrt_nonneg r, Real.sqrt_nonneg s,
      mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg s)]
  have h₄ : 2 * r ≤ (Real.sqrt r + Real.sqrt s)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (Real.sqrt_nonneg r)]
  calc
    _ ≤ (Real.sqrt r + Real.sqrt s)^2 * (Real.sqrt r - Real.sqrt s)^2 :=
      mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      nlinarith only [h₁, h₂]

lemma diluted_sqrt {r q : ℝ} (hr : 0 ≤ r) (hq : q ≤ 1/2) :
    (Real.sqrt r - Real.sqrt ((1-q)*r))^2 ≤ q^2*r/2 := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  have H := weighted_sqrt hr (s := (1-q)*r) (by nlinarith [mul_nonneg hr (show 0 ≤ 1/2-q by linarith)])
  apply le_of_mul_le_mul_left (a := 2*r) _ (by positivity)
  calc
    _ ≤ (r - (1-q)*r)^2 := H
    _ = _ := by ring

lemma mixed_gap {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    p * gap p ((1-q)*p+q) + (1-p) * gap p ((1-q)*p) ≤ q^2/2 := by
  rcases hp with ⟨hp0, hp1⟩
  have hp' : 0 ≤ 1-p := by linarith
  have h₁ := weighted_sqrt hp0 (s := (1-q)*p+q)
    (by nlinarith [mul_nonneg hp0 (show 0 ≤ 1/2-q by linarith)])
  have h₂ := weighted_sqrt hp' (s := 1-(1-q)*p)
    (by nlinarith [mul_nonneg hp' (show 0 ≤ 1/2-q by linarith)])
  have h₃ := mul_le_mul_of_nonneg_left (diluted_sqrt hp0 hq') hp'
  have h₄ := mul_le_mul_of_nonneg_left (diluted_sqrt hp' hq') hp0
  have he : 1 - ((1-q)*p+q) = (1-q)*(1-p) := by ring
  unfold gap
  rw [he]
  nlinarith only [h₁,h₂,h₃,h₄]

lemma prod_defect {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∏ i ∈ s, g i ≤ ∑ i ∈ s, (1 - g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hm := mul_nonneg (sub_nonneg.mpr (hg i).2)
      (sub_nonneg.mpr (prod_le_one (s := s) (fun j _ => (hg j).1) (fun j _ => (hg j).2)))
    nlinarith only [hm, ih]

lemma sum_tensor {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℝ) :
    (∑ a : ι → Bool, ∏ i, f i (a i)) = ∏ i, ∑ b, f i b := by
  simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset Finset.univ f

lemma affinity {A : Type*} [Fintype A] (f g : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hf₁ : ∑ a, f a = 1) (hg₁ : ∑ a, g a = 1) :
    (∑ a, (Real.sqrt (f a) - Real.sqrt (g a))^2) =
      2 * (1 - ∑ a, Real.sqrt (f a) * Real.sqrt (g a)) := by
  calc
    _ = ∑ a, (f a + g a - 2 * (Real.sqrt (f a) * Real.sqrt (g a))) := by
      apply sum_congr rfl
      intro a _
      nlinarith only [Real.sq_sqrt (hf a), Real.sq_sqrt (hg a)]
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hf₁, hg₁]; ring

lemma finite_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (k : ι → ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hk : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ a : ι → Bool, |(∏ i, w p (a i)) - ∏ i, w (k i) (a i)|)^2 ≤
      4 * ∑ i, gap p (k i) := by
  classical
  let F := fun a : ι → Bool => ∏ i, w p (a i)
  let G := fun a : ι → Bool => ∏ i, w (k i) (a i)
  let L := fun i => ∑ b, Real.sqrt (w p b) * Real.sqrt (w (k i) b)
  have hF a : 0 ≤ F a := prod_nonneg fun i _ => (w_mem hp (a i)).1
  have hG a : 0 ≤ G a := prod_nonneg fun i _ => (w_mem (hk i) (a i)).1
  have hsum (r : ℝ) : ∑ b, w r b = 1 := by simp [Fintype.sum_bool, w]
  have hF₁ : ∑ a, F a = 1 := by
    change (∑ a : ι → Bool, ∏ i, w p (a i)) = 1
    rw [sum_tensor (fun _ : ι => w p)]
    simp only [hsum, prod_const_one]
  have hG₁ : ∑ a, G a = 1 := by
    change (∑ a : ι → Bool, ∏ i, w (k i) (a i)) = 1
    rw [sum_tensor (fun i => w (k i))]
    simp only [hsum, prod_const_one]
  have hgap i : gap p (k i) = 2 * (1-L i) := by
    simpa [gap, L, Fintype.sum_bool, w, add_comm] using
      affinity (w p) (w (k i)) (fun b => (w_mem hp b).1) (fun b => (w_mem (hk i) b).1)
        (hsum p) (hsum (k i))
  have hL i : L i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sum_nonneg fun _ _ => by positivity, by
      have H : 0 ≤ gap p (k i) := by unfold gap; positivity
      linarith [hgap i]⟩
  have hprod : (∑ a, Real.sqrt (F a) * Real.sqrt (G a)) = ∏ i, L i := by
    calc
      _ = ∑ a : ι → Bool, ∏ i, Real.sqrt (w p (a i)) * Real.sqrt (w (k i) (a i)) := by
        apply sum_congr rfl
        intro a _
        dsimp [F, G]
        rw [Real.sqrt_prod _ (fun i _ => (w_mem hp (a i)).1),
          Real.sqrt_prod _ (fun i _ => (w_mem (hk i) (a i)).1), prod_mul_distrib]
      _ = _ := sum_tensor (fun i b => Real.sqrt (w p b) * Real.sqrt (w (k i) b))
  let U := fun a => |Real.sqrt (F a) - Real.sqrt (G a)|
  let V := fun a => Real.sqrt (F a) + Real.sqrt (G a)
  have huv a : U a * V a = |F a - G a| := by
    dsimp [U, V]
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (F a) + Real.sqrt (G a) by positivity), ← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt (hF a), Real.sq_sqrt (hG a)]
  have hu : (∑ a, U a ^ 2) ≤ ∑ i, gap p (k i) := by
    simp only [U, sq_abs, affinity F G hF hG hF₁ hG₁, hprod, hgap, ← mul_sum]
    linarith [prod_defect univ L hL]
  have hv : (∑ a, V a ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ a, 2*(F a + G a) := sum_le_sum fun a _ => by
        dsimp [V]
        nlinarith only [Real.sq_sqrt (hF a), Real.sq_sqrt (hG a),
          sq_nonneg (Real.sqrt (F a) - Real.sqrt (G a))]
      _ = _ := by rw [← mul_sum, sum_add_distrib, hF₁, hG₁]; norm_num
  change (∑ a, |F a - G a|)^2 ≤ _
  simp_rw [← huv]
  have hd : (0 : ℝ) ≤ ∑ i, gap p (k i) := sum_nonneg fun i _ => by
    unfold gap
    positivity
  exact (sum_mul_sq_le_sq_mul_sq univ U V).trans <|
    by simpa [mul_comm] using mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) hd

lemma card_pair (n : ℕ) : 2 * Fintype.card (Pair n) ≤ n*n := by
  let f : Bool × Pair n → Fin n × Fin n :=
    fun z => if z.1 then z.2.1 else (z.2.1.2, z.2.1.1)
  have hf : Function.Injective f := by
    rintro ⟨b, ⟨⟨i,j⟩, hij⟩⟩ ⟨c, ⟨⟨u,v⟩, huv⟩⟩ h
    change i < j at hij
    change u < v at huv
    cases b <;> cases c <;> simp [f] at h <;> obtain ⟨h₁,h₂⟩ := h <;>
      subst_vars <;> first | rfl | exact (lt_asymm hij huv).elim
  simpa using Fintype.card_le_of_injective f hf

lemma unif_prob (d : ℕ) (hd : 1 ≤ d) : IsProbabilityMeasure (unif d) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  have hn : ν ≠ 0 := Measure.toSphere_ne_zero _
  refine ⟨?_⟩
  change ((ν Set.univ)⁻¹ • ν) Set.univ = 1
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hn) (measure_ne_top _ _)

lemma integrable_mix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) (a b : ℝ) :
    Integrable (fun x => if x ∈ s then a else b) μ := by
  refine Integrable.of_bound (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable
    (max ‖a‖ ‖b‖) (ae_of_all _ fun x => ?_)
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma integral_mix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) (a b : ℝ) :
    (∫ x, if x ∈ s then a else b ∂μ) = a * μ.real s + b * (1 - μ.real s) := by
  classical
  have h : (fun x => if x ∈ s then a else b) =
      fun x => s.indicator (fun _ => a - b) x + b := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [h, integral_add ((integrable_const _).indicator hs) (integrable_const _),
    integral_indicator_const _ hs, integral_const]
  simp [smul_eq_mul]
  ring

end OMA.P_arxiv_2103_15249_c2

open OMA.P_arxiv_2103_15249_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15249_c2.main := by
  classical
  intro n d p q t hd hp0 hp1 hq0 hq1 hthreshold
  letI := unif_prob d hd
  let μ := Measure.pi fun _ : Fin n => unif d
  let X := Fin n → Sph d
  let s : Set (Sph d × Sph d) := {z | t ≤ inner ℝ (z.1 : EuclideanSpace ℝ (Fin d))
    (z.2 : EuclideanSpace ℝ (Fin d))}
  let loc (e : Pair n) (x : X) := (x e.1.1, x e.1.2)
  let k (x : X) (e : Pair n) := if x ∈ loc e ⁻¹' s then (1-q)*p+q else (1-q)*p
  have hs : MeasurableSet s := by
    apply measurableSet_le measurable_const
    fun_prop
  have hloc (e : Pair n) : Measurable (loc e) :=
    (measurable_pi_apply e.1.1).prodMk (measurable_pi_apply e.1.2)
  have hpre (e : Pair n) : μ.real (loc e ⁻¹' s) = p := by
    have hI : iIndepFun (fun (i : Fin n) (x : X) => x i) μ :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have hm := (hI.indepFun (ne_of_lt e.2)).map_prod_eq_prod_map_map
      (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
    change Measure.map (loc e) μ = _ at hm
    rw [(measurePreserving_eval (fun _ : Fin n => unif d) e.1.1).map_eq,
      (measurePreserving_eval (fun _ : Fin n => unif d) e.1.2).map_eq] at hm
    have H := congrArg (fun ν : Measure (Sph d × Sph d) => ν s) hm
    rw [Measure.map_apply (hloc e) hs] at H
    rw [show ((unif d).prod (unif d)) s = ENNReal.ofReal p from hthreshold] at H
    simp [Measure.real, H, hp0]
  have hk x e : k x e ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [k]
    have h : 0 ≤ 1-q := by linarith
    constructor <;> split_ifs <;> nlinarith [mul_nonneg h hp0, mul_nonneg h (sub_nonneg.mpr hp1)]
  have hm e : Measurable (fun x => k x e) :=
    Measurable.ite (hs.preimage (hloc e)) measurable_const measurable_const
  let F (a : Pair n → Bool) := ∏ e, w p (a e)
  let G (a : Pair n → Bool) (x : X) := ∏ e, w (k x e) (a e)
  let T (x : X) := ∑ a, |F a - G a x|
  let D (x : X) := ∑ e, gap p (k x e)
  have hG a : Integrable (G a) μ := by
    apply Integrable.of_bound (C := 1)
    · have H e : Measurable (fun x => w (k x e) (a e)) := by
        cases h : a e <;> simp [w,h] <;> fun_prop
      exact (Finset.measurable_prod _ (fun e _ => H e)).aestronglyMeasurable
    · exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun e _ => (w_mem (hk x e) (a e)).1)]
        exact prod_le_one (fun e _ => (w_mem (hk x e) (a e)).1) (fun e _ => (w_mem (hk x e) (a e)).2)
  have hT₁ a : Integrable (fun x => |F a - G a x|) μ := ((integrable_const _).sub (hG a)).abs
  have hT : Integrable T μ := integrable_finsetSum _ (fun a _ => hT₁ a)
  have hD₁ (e : Pair n) : Integrable (fun x => gap p (k x e)) μ := by
    simpa only [k, apply_ite (gap p)] using
      (integrable_mix (μ := μ) (hs.preimage (hloc e)) (gap p ((1-q)*p+q)) (gap p ((1-q)*p)))
  have hD : Integrable D μ := integrable_finsetSum _ (fun e _ => hD₁ e)
  have hdint : (∫ x, D x ∂μ) ≤ (n*q)^2/4 := by
    change (∫ x, ∑ e, gap p (k x e) ∂μ) ≤ _
    rw [integral_finsetSum _ (fun e _ => hD₁ e)]
    calc
      _ ≤ ∑ _ : Pair n, q^2/2 := sum_le_sum fun e _ => by
        simp only [k, apply_ite (gap p)]
        rw [integral_mix (hs.preimage (hloc e)), hpre e]
        simpa [mul_comm] using mixed_gap ⟨hp0,hp1⟩ hq0 hq1
      _ ≤ _ := by
        have hc : 2 * (Fintype.card (Pair n) : ℝ) ≤ (n : ℝ)*n := by exact_mod_cast card_pair n
        rw [sum_const, card_univ, nsmul_eq_mul]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg q)]
  let B := ∫ x, T x ∂μ
  have hv : B^2 ≤ (n*q)^2 := by
    have hi := integral_mono (hT.const_mul B)
      ((hD.const_mul 2).add (integrable_const (B^2/2))) (fun x => show B * T x ≤ 2 * D x + B^2/2 by
        have H : (T x)^2 ≤ 4 * D x := finite_bound p (k x) ⟨hp0,hp1⟩ (hk x)
        nlinarith only [H, sq_nonneg (T x - B)])
    change (∫ x, B * T x ∂μ) ≤ (∫ x, 2 * D x + B^2/2 ∂μ) at hi
    rw [integral_const_mul, integral_add (hD.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const] at hi
    change B * B ≤ 2 * (∫ x, D x ∂μ) + μ.real Set.univ • (B^2/2) at hi
    simp at hi
    linarith only [hi, hdint]
  have hb : B ≤ n*q := by
    have H : 0 ≤ (n : ℝ)*q := by positivity
    by_contra! h
    have hh := mul_self_lt_mul_self H h
    nlinarith only [hh, hv]
  have hTV : (∑ a, |F a - ∫ x, G a x ∂μ|) ≤ B := by
    change _ ≤ ∫ x, ∑ a, |F a - G a x| ∂μ
    rw [integral_finsetSum _ (fun a _ => hT₁ a)]
    apply sum_le_sum
    intro a _
    have he := norm_integral_le_integral_norm (μ := μ) (fun x => F a - G a x)
    rw [integral_sub (integrable_const _) (hG a), integral_const] at he
    simpa [Real.norm_eq_abs] using he
  change (1/2 : ℝ) * (∑ a, |probER n p a - probSoft n d p q t a|) ≤ _
  have he a : probSoft n d p q t a = ∫ x, G a x ∂μ := by
    unfold probSoft
    congr 1
    funext x
    apply prod_congr rfl
    intro e _
    simp only [G, w, k, Set.mem_preimage, loc, s, Set.mem_setOf_eq, phi]
    split_ifs <;> ring
  simp_rw [he]
  change (1/2 : ℝ) * (∑ a, |F a - ∫ x, G a x ∂μ|) ≤ _
  linarith only [hTV, hb]
