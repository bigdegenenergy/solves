import OMAStatements.S_mo_485351_c3

/-!
Proof of `OMA.S_mo_485351_c3.main`.

The Bernoulli-geometric edge-summation lemmas, product-measure tensorization, and primal
entropy-concavity setup (`atom`, `tensor`, `tensor_one`, `edge_sums`, `extraH`, `edgeH`,
`extra_mix`, `small_mix_half`, and compact-region maximization) are adapted from `mo-485351-c2`.
This file extends them with strict boundary-face characterization, KKT extraction of
node-level Lagrange multipliers `(α, β)` via linear-algebraic potentials, concavity and
coordinate-derivative formulas for the dual log-likelihood, the exact Gibbs exponential-family
representation on the feasible support, strict Gibbs duality and uniqueness of the canonical
ensemble, equivalence of saddle points and dual maximizers, and the explicit positive-fitness
BiECM specialization in the strictly interior regime.
-/

open OMA.S_mo_485351_c3 Finset Real Filter Topology
open scoped Classical

noncomputable section

namespace OMA.P_mo_485351_c3

variable {m n : ℕ}

/-! Section 1: Product measures, moments, and edge sums (adapted from `mo-485351-c2`) -/

private lemma atom {A : Type} {f : A → ℝ} {a : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hs : HasSum f a) (i : A) : f i ≤ a :=
  (hs.summable.le_tsum i (fun j _ => hf j)).trans_eq hs.tsum_eq

private lemma tensor {E : Type} [Fintype E] (f : E → ℕ → ℝ) (z : E → ℝ)
    (hf : ∀ e k, 0 ≤ f e k) (hs : ∀ e, HasSum (f e) (z e)) :
    HasSum (fun g : E → ℕ => ∏ e, f e (g e)) (∏ e, z e) := by
  apply hasSum_of_isLUB_of_nonneg _ (fun g => prod_nonneg fun e _ => hf e _)
  constructor
  · rintro _ ⟨s, rfl⟩
    let t : E → Finset ℕ := fun e => s.image fun g => g e
    have sub : s ⊆ Fintype.piFinset t := by
      intro g hg
      exact Fintype.mem_piFinset.mpr fun e => mem_image_of_mem _ hg
    refine (sum_le_sum_of_subset_of_nonneg sub
      (fun g _ _ => prod_nonneg fun e _ => hf e (g e))).trans ?_
    rw [← prod_univ_sum]
    exact prod_le_prod (fun e _ => sum_nonneg fun i _ => hf e i) fun e _ =>
      ((hs e).summable.sum_le_tsum _ (fun k _ => hf e k)).trans_eq (hs e).tsum_eq
  · intro b hb
    have ht := tendsto_finsetProd (f := fun e (s : Finset ℕ) => ∑ k ∈ s, f e k)
      (a := z) (x := atTop) univ (fun e _ => hs e)
    apply le_of_tendsto ht
    filter_upwards with s
    rw [prod_univ_sum (fun _ : E => s) f]
    exact hb ⟨_, rfl⟩

private lemma tensor_one {E : Type} [Fintype E] (f : E → ℕ → ℝ)
    (hf : ∀ e k, 0 ≤ f e k) (hs : ∀ e, HasSum (f e) 1)
    (i : E) (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) {z : ℝ}
    (hz : HasSum (fun k => f i k * u k) z) :
    HasSum (fun g : E → ℕ => (∏ e, f e (g e)) * u (g i)) z := by
  have h := tensor (fun e k => f e k * (if i = e then u k else 1))
    (fun e => if i = e then z else 1)
    (fun e k => mul_nonneg (hf e k) (by split <;> [exact hu k; exact zero_le_one]))
    (by
      intro e
      by_cases he : i = e
      · subst e
        simpa using hz
      · simpa [he] using hs e)
  simpa only [prod_mul_distrib, prod_ite_eq, mem_univ, if_true] using h

private lemma link_bounds (k : ℕ) : link k ∈ Set.Icc (0 : ℝ) 1 ∧ link k ≤ k := by
  cases k with
  | zero => norm_num [link]
  | succ k => simp [link, Nat.cast_add, Nat.cast_one]

private def ratio (p t : ℝ) : ℝ := t / (p + t)

private lemma ratio_props {p t : ℝ} (h : goodMoment p t) :
    ratio p t ∈ Set.Ico (0 : ℝ) 1 ∧ p * ratio p t / (1 - ratio p t) = t := by
  obtain ⟨⟨hp, _⟩, ht, hz⟩ := h
  rcases hp.eq_or_lt with he | he
  · subst p
    simp [ratio, hz rfl]
  have hs : 0 < p + t := by linarith
  have hr : ratio p t < 1 := (div_lt_one hs).mpr (by linarith)
  refine ⟨⟨div_nonneg ht hs.le, hr⟩, (div_eq_iff (sub_pos.mpr hr).ne').mpr ?_⟩
  unfold ratio
  field_simp
  ring

private lemma edge_sums {p t : ℝ} (h : goodMoment p t) :
    let f := edgeMass p (ratio p t)
    (∀ k, 0 ≤ f k) ∧ HasSum f 1 ∧ HasSum (fun k => f k * link k) p ∧
      HasSum (fun k => f k * (k : ℝ)) (p + t) := by
  obtain ⟨⟨hr, hr'⟩, he⟩ := ratio_props h
  let r := ratio p t
  have h1 : 0 < 1 - r := sub_pos.mpr hr'
  have h0 : 0 ≤ p := h.1.1
  have hg : HasSum (fun k : ℕ => p * (1 - r) * r ^ k) p := by
    have hh := (hasSum_geometric_of_lt_one hr hr').mul_left (p * (1 - r))
    rwa [mul_assoc, mul_inv_cancel₀ h1.ne', mul_one] at hh
  have hw : HasSum (fun k : ℕ => p * (1 - r) * r ^ k * (k : ℝ)) t := by
    have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr]; exact hr'
    have hh := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (p * (1 - r))
    have heq : p * (1 - r) * (r / (1 - r) ^ 2) = t := by
      calc
        _ = p * r / (1 - r) := by field_simp
        _ = t := he
    rw [heq] at hh
    exact hh.congr_fun fun k => by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | k)
    · exact sub_nonneg.mpr h.1.2
    · exact mul_nonneg (mul_nonneg h0 h1.le) (pow_nonneg hr _)
  · apply (hasSum_nat_add_iff' 1).mp
    simpa [edgeMass, r] using hg
  · apply (hasSum_nat_add_iff' 1).mp
    simpa [edgeMass, link, r] using hg
  · apply (hasSum_nat_add_iff' 1).mp
    simp only [sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    exact (hg.add hw).congr_fun fun k => by
      simp only [edgeMass, Nat.cast_add, Nat.cast_one, r]
      ring

private def realizes (P : Network m n → ℝ) (x : Moments m n) : Prop :=
  ∀ e, HasSum (fun g => P g * link (g e)) (x e).1 ∧
    HasSum (fun g => P g * (g e : ℝ)) ((x e).1 + (x e).2)

private def draw (x : Moments m n) : Network m n → ℝ :=
  sample (fun e => (x e).1) (fun e => ratio (x e).1 (x e).2)

private lemma draw_spec {x : Moments m n} (hx : ∀ e, goodMoment (x e).1 (x e).2) :
    law (draw x) ∧ realizes (draw x) x := by
  let f := fun e => edgeMass (x e).1 (ratio (x e).1 (x e).2)
  have hf : ∀ e k, 0 ≤ f e k := fun e => (edge_sums (hx e)).1
  have hs : ∀ e, HasSum (f e) 1 := fun e => (edge_sums (hx e)).2.1
  refine ⟨⟨fun g => prod_nonneg fun e _ => hf e (g e), ?_⟩, fun e => ⟨?_, ?_⟩⟩
  · have ht := tensor f (fun _ => 1) hf hs
    rw [prod_const_one] at ht
    exact ht
  · exact tensor_one f hf hs e link (fun k => (link_bounds k).1.1) (edge_sums (hx e)).2.2.1
  · exact tensor_one f hf hs e (fun k => k) (fun k => Nat.cast_nonneg _) (edge_sums (hx e)).2.2.2

private lemma excess {Q : Network m n → ℝ} {x : Moments m n}
    (hx : realizes Q x) (e : Edge m n) :
    HasSum (fun g => Q g * ((g e : ℝ) - link (g e))) (x e).2 := by
  simpa only [mul_sub, add_sub_cancel_left] using (hx e).2.sub (hx e).1

private lemma legal {Q : Network m n → ℝ} {x : Moments m n}
    (hq : law Q) (hx : realizes Q x) (e : Edge m n) : goodMoment (x e).1 (x e).2 := by
  have hn : ∀ g, 0 ≤ Q g * link (g e) :=
    fun g => mul_nonneg (hq.1 g) (link_bounds _).1.1
  refine ⟨⟨(hx e).1.nonneg hn, hasSum_le (fun g => ?_) (hx e).1 hq.2⟩,
    (excess hx e).nonneg (fun g => mul_nonneg (hq.1 g) (sub_nonneg.mpr (link_bounds _).2)), ?_⟩
  · exact mul_le_of_le_one_right (hq.1 g) (link_bounds _).1.2
  · intro hz
    apply (excess hx e).unique
    apply hasSum_zero.congr_fun
    intro g
    by_cases hg : g e = 0
    · simp [hg, link]
    · have hl := atom hn (hx e).1 g
      simp only [link, if_neg hg, mul_one, hz] at hl
      rw [le_antisymm hl (hq.1 g), zero_mul]

private lemma realizes_imp_matches {w : Network m n} {P : Network m n → ℝ} {x : Moments m n}
    (hm : margins w x) (hr : realizes P x) : matchesConstraints w P := by
  intro v
  constructor
  · have h := hasSum_sum (s := star v) (fun e _ => (hr e).1)
    rw [(hm v).1] at h
    exact h.congr_fun fun g => by simp only [degree, mul_sum]
  · have h := hasSum_sum (s := star v) (fun e _ => (hr e).2)
    rw [(hm v).2] at h
    exact h.congr_fun fun g => by simp only [strength, mul_sum]

private lemma matches_imp_realizes {w : Network m n} {P : Network m n → ℝ}
    (hp : law P) (hm : matchesConstraints w P) : ∃ x, margins w x ∧ realizes P x := by
  have hmem : ∀ e : Edge m n, e ∈ star (Sum.inl e.1 : Node m n) := by
    intro e; simp [OMA.S_mo_485351_c3.star]
  have hs1 : ∀ e : Edge m n, Summable (fun g => P g * link (g e)) := by
    intro e
    refine Summable.of_nonneg_of_le (fun g => mul_nonneg (hp.1 g) (link_bounds _).1.1)
      (fun g => ?_) (hm (.inl e.1)).1.summable
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun i => link (g i)) (fun i _ => (link_bounds _).1.1) (hmem e))
      (hp.1 g)
  have hs2 : ∀ e : Edge m n, Summable (fun g => P g * (g e : ℝ)) := by
    intro e
    refine Summable.of_nonneg_of_le (fun g => mul_nonneg (hp.1 g) (Nat.cast_nonneg _))
      (fun g => ?_) (hm (.inl e.1)).2.summable
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun i => (g i : ℝ)) (fun i _ => Nat.cast_nonneg _) (hmem e))
      (hp.1 g)
  let x : Moments m n :=
    fun e => (∑' g, P g * link (g e), (∑' g, P g * (g e : ℝ)) - ∑' g, P g * link (g e))
  have hr : realizes P x := by
    intro e
    exact ⟨(hs1 e).hasSum, by simpa only [x, add_sub_cancel] using (hs2 e).hasSum⟩
  refine ⟨x, fun v => ⟨?_, ?_⟩, hr⟩
  · have h := hasSum_sum (s := star v) (fun e _ => (hr e).1)
    have h' : HasSum (fun g => P g * degree g v) (∑ e ∈ star v, (x e).1) :=
      h.congr_fun fun g => by simp only [degree, mul_sum]
    exact h'.unique (hm v).1
  · have h := hasSum_sum (s := star v) (fun e _ => (hr e).2)
    have h' : HasSum (fun g => P g * strength g v) (∑ e ∈ star v, ((x e).1 + (x e).2)) :=
      h.congr_fun fun g => by simp only [strength, mul_sum]
    exact h'.unique (hm v).2

/-! Section 2: Primal entropy maximization and strict boundary characterization -/

private def extraH (p t : ℝ) : ℝ := negMulLog p + negMulLog t - negMulLog (p + t)
private def edgeH (p t : ℝ) : ℝ := negMulLog p + negMulLog (1 - p) + extraH p t
private def score (x : Moments m n) : ℝ := ∑ e, edgeH (x e).1 (x e).2

private lemma gibbs_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    negMulLog a ≤ -a * log b + (b - a) ∧
    (negMulLog a = -a * log b + (b - a) ↔ a = b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · refine ⟨by simpa using hb, ?_⟩
    simp only [negMulLog_zero, neg_zero, zero_mul, sub_zero, zero_add]
  · have hb' := hab ha'
    have hdiv := div_pos hb' ha'
    have hle := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hdiv) ha
    rw [log_div hb'.ne' ha'.ne', mul_sub a (b / a), mul_div_cancel₀ _ ha'.ne'] at hle
    rw [negMulLog_def]
    refine ⟨by linarith, ⟨fun heq => ?_, fun heq => by subst heq; ring⟩⟩
    by_contra hne
    have hne1 : b / a ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq ha'.ne').mp h1).symm
    have hlt := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos hdiv hne1) ha'
    rw [log_div hb'.ne' ha'.ne', mul_sub a (b / a), mul_div_cancel₀ _ ha'.ne'] at hlt
    linarith

private lemma gibbs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    negMulLog a ≤ -a * log b + (b - a) :=
  (gibbs_strict ha hb hab).1

private lemma scaled_bound {a s x z : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hz : 0 < z) (h : 0 < a → 0 < s ∧ 0 < x) :
    negMulLog a ≤ -a * (log s + log x - log z) + (s * x / z - a) := by
  rcases ha.eq_or_lt with he | he
  · simpa [← he] using div_nonneg (mul_nonneg hs hx) hz.le
  obtain ⟨hs', hx'⟩ := h he
  have h' := mul_pos hs' hx'
  have hg := gibbs ha (div_nonneg h'.le hz.le) (fun _ => div_pos h' hz)
  rwa [log_div h'.ne' hz.ne', log_mul hs'.ne' hx'.ne'] at hg

private lemma extra_bound {p t x y : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hpx : 0 < p → 0 < x) (hty : 0 < t → 0 < y) :
    extraH p t ≤ -p * (log x - log (x + y)) - t * (log y - log (x + y)) := by
  rcases (add_nonneg hx hy).eq_or_lt with hz | hz
  · have hp0 : p = 0 := by by_contra hh; linarith [hpx (lt_of_le_of_ne hp (Ne.symm hh))]
    have ht0 : t = 0 := by by_contra hh; linarith [hty (lt_of_le_of_ne ht (Ne.symm hh))]
    simp [hp0, ht0, extraH]
  have ha := scaled_bound hp (add_nonneg hp ht) hx hz
    (fun h => ⟨add_pos_of_pos_of_nonneg h ht, hpx h⟩)
  have hb := scaled_bound ht (add_nonneg hp ht) hy hz
    (fun h => ⟨add_pos_of_nonneg_of_pos hp h, hty h⟩)
  have hc : (p + t) * x / (x + y) + (p + t) * y / (x + y) = p + t := by
    rw [← add_div, ← mul_add, mul_div_cancel_right₀ _ hz.ne']
  unfold extraH
  rw [show negMulLog (p + t) = -(p + t) * log (p + t) by rfl]
  linarith

private lemma extra_mix {p t q u a b : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b) :
    a * extraH p t + b * extraH q u ≤ extraH (a * p + b * q) (a * t + b * u) := by
  have hx := add_nonneg (mul_nonneg ha.le hp) (mul_nonneg hb.le hq)
  have hy := add_nonneg (mul_nonneg ha.le ht) (mul_nonneg hb.le hu)
  have h1 := extra_bound hp ht hx hy
    (fun h => add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le hq))
    (fun h => add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le hu))
  have h2 := extra_bound hq hu hx hy
    (fun h => add_pos_of_nonneg_of_pos (mul_nonneg ha.le hp) (mul_pos hb h))
    (fun h => add_pos_of_nonneg_of_pos (mul_nonneg ha.le ht) (mul_pos hb h))
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 ha.le)
    (mul_le_mul_of_nonneg_left h2 hb.le)).trans_eq ?_
  simp only [extraH, negMulLog_def]
  ring

private lemma nml_mix {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * negMulLog p + b * negMulLog q ≤ negMulLog (a * p + b * q) :=
  concaveOn_negMulLog.2 hp hq ha.le hb.le hab

private lemma edge_mix_general {p t q u a b : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * edgeH p t + b * edgeH q u ≤ edgeH (a * p + b * q) (a * t + b * u) := by
  have he := extra_mix hp.1 ht hq.1 hu ha hb
  have hc := nml_mix (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2) ha hb hab
  rw [show a * (1 - p) + b * (1 - q) = 1 - (a * p + b * q) by linarith] at hc
  have hd := nml_mix hp.1 hq.1 ha hb hab
  unfold edgeH
  linarith

private lemma edge_mix_zero {p t q u a b : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hp0 : p = 0) :
    a * edgeH p t + b * edgeH q u + q * negMulLog b ≤
      edgeH (a * p + b * q) (a * t + b * u) := by
  have he := extra_mix hp.1 ht hq.1 hu ha hb
  have hc := nml_mix (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2) ha hb hab
  rw [show a * (1 - p) + b * (1 - q) = 1 - (a * p + b * q) by linarith] at hc
  have hd : a * negMulLog p + b * negMulLog q + q * negMulLog b = negMulLog (a * p + b * q) := by
    simp [hp0, negMulLog_mul, add_comm]
  unfold edgeH
  linarith

private lemma edge_mix_one {p t q u a b : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hp1 : p = 1) :
    a * edgeH p t + b * edgeH q u + (1 - q) * negMulLog b ≤
      edgeH (a * p + b * q) (a * t + b * u) := by
  have he := extra_mix hp.1 ht hq.1 hu ha hb
  have hd := nml_mix hp.1 hq.1 ha hb hab
  have hc : a * negMulLog (1 - p) + b * negMulLog (1 - q) + (1 - q) * negMulLog b =
      negMulLog (1 - (a * p + b * q)) := by
    rw [show 1 - (a * p + b * q) = b * (1 - q) by rw [hp1]; linarith]
    simp [hp1, negMulLog_mul, add_comm]
  unfold edgeH
  linarith

private lemma edge_mix_zero_t {p q u a b : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp_pos : 0 < p) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : 0 < u)
    (ha : 1 / 2 ≤ a) (hb : 0 < b) (hab : a + b = 1) :
    a * edgeH p 0 + b * edgeH q u +
      (u * negMulLog b + b * (u * log (p / 2) - u * log u - extraH q u)) ≤
      edgeH (a * p + b * q) (a * 0 + b * u) := by
  have ha_pos : 0 < a := by linarith
  have hc := nml_mix (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2) ha_pos hb hab
  rw [show a * (1 - p) + b * (1 - q) = 1 - (a * p + b * q) by linarith] at hc
  have hd := nml_mix hp.1 hq.1 ha_pos hb hab
  have hp' : p / 2 ≤ a * p + b * q := by
    have h1 : p / 2 ≤ a * p := by nlinarith
    have h2 : 0 ≤ b * q := mul_nonneg hb.le hq.1
    linarith
  have hp'_pos : 0 < a * p + b * q := lt_of_lt_of_le (half_pos hp_pos) hp'
  have hbu_pos : 0 < b * u := mul_pos hb hu
  have hlog1 : log (a * p + b * q) ≤ log (a * p + b * q + b * u) :=
    log_le_log hp'_pos (by linarith)
  have hlog2 : log (p / 2) ≤ log (a * p + b * q + b * u) :=
    log_le_log (half_pos hp_pos) (by linarith)
  have hstep1 : 0 ≤ (a * p + b * q) * (log (a * p + b * q + b * u) - log (a * p + b * q)) :=
    mul_nonneg hp'_pos.le (sub_nonneg.mpr hlog1)
  have hstep2 : (b * u) * log (p / 2) ≤ (b * u) * log (a * p + b * q + b * u) :=
    mul_le_mul_of_nonneg_left hlog2 hbu_pos.le
  have hextra : u * negMulLog b + b * (u * log (p / 2) - u * log u) ≤
      extraH (a * p + b * q) (b * u) := by
    unfold extraH
    simp only [negMulLog_def]
    rw [log_mul hb.ne' hu.ne']
    nlinarith
  have hex0 : extraH p 0 = 0 := by simp [extraH]
  unfold edgeH
  rw [hex0, mul_zero, zero_add]
  linarith

private lemma small_mix_half (d : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 2 ∧ b * d < q * negMulLog b := by
  let c := max (|d / q| + 1) 1
  have hc1 : 1 ≤ c := le_max_right _ _
  have hcd : d / q < c :=
    ((le_abs_self _).trans_lt (lt_add_one _)).trans_le (le_max_left _ _)
  have he := (div_lt_iff₀ hq).mp hcd
  have hb_half : exp (-c) ≤ 1 / 2 := by
    have h1 : exp (-c) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ exp 1 := by
      have := add_one_le_exp (1 : ℝ)
      linarith
    have h3 : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2
    exact h1.trans h3
  refine ⟨exp (-c), exp_pos _, hb_half, ?_⟩
  simp only [negMulLog_def, log_exp]
  linarith [mul_lt_mul_of_pos_left he (exp_pos (-c))]

private def region (w : Network m n) : Set (Moments m n) :=
  {x | margins w x ∧ (∀ e, (x e).1 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ (x e).2) ∧
    ∀ e, forcedAbsent w e → (x e).2 = 0}

private lemma in_region {w : Network m n} {x : Moments m n} (hx : feasibleMoment w x) :
    x ∈ region w :=
  ⟨hx.1, fun e => ⟨(hx.2 e).1, (hx.2 e).2.1⟩, fun e h => (hx.2 e).2.2 (h x hx)⟩

private lemma w_feasible (w : Network m n) :
    feasibleMoment w (fun e => (link (w e), (w e : ℝ) - link (w e))) := by
  refine ⟨fun v => ⟨by simp [degree], by simp [strength]⟩, fun e => ?_⟩
  refine ⟨(link_bounds _).1, sub_nonneg.mpr (link_bounds _).2, ?_⟩
  cases h : w e <;> simp [h, link]

private lemma region_nonempty (w : Network m n) : (region w).Nonempty :=
  ⟨_, in_region (w_feasible w)⟩

private lemma region_closed (w : Network m n) : IsClosed (region w) := by
  unfold region margins
  simp only [Set.ofPred_and, Set.ofPred_forall, Set.mem_Icc]
  refine IsClosed.inter (isClosed_iInter fun v => IsClosed.inter ?_ ?_)
    (IsClosed.inter (isClosed_iInter fun e => IsClosed.inter (IsClosed.inter ?_ ?_) ?_)
      (isClosed_iInter fun e => isClosed_iInter fun _ => ?_))
  all_goals first | exact isClosed_eq (by fun_prop) (by fun_prop)
                  | exact isClosed_le (by fun_prop) (by fun_prop)

private lemma region_compact (w : Network m n) : IsCompact (region w) := by
  let top : Moments m n := fun e => (1, strength w (.inl e.1))
  apply (isCompact_Icc (a := (0 : Moments m n)) (b := top)).of_isClosed_subset (region_closed w)
  intro x hx
  refine ⟨fun e => ⟨(hx.2.1 e).1.1, (hx.2.1 e).2⟩, fun e => ⟨(hx.2.1 e).1.2, ?_⟩⟩
  let v : Node m n := .inl e.1
  change (x e).2 ≤ strength w v
  rw [← (hx.1 v).2]
  exact (le_add_of_nonneg_left (hx.2.1 e).1.1).trans
    (single_le_sum (f := fun i => (x i).1 + (x i).2)
      (fun i _ => add_nonneg (hx.2.1 i).1.1 (hx.2.1 i).2) (by simp [v, OMA.S_mo_485351_c3.star]))

private def mix (x y : Moments m n) (a b : ℝ) : Moments m n :=
  fun e => (a * (x e).1 + b * (y e).1, a * (x e).2 + b * (y e).2)

private lemma mix_mem {w : Network m n} {x y : Moments m n}
    (hx : x ∈ region w) (hy : y ∈ region w) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) : mix x y a b ∈ region w := by
  refine ⟨fun v => ⟨?_, ?_⟩, fun e => ⟨⟨?_, ?_⟩, ?_⟩, fun e he => ?_⟩
  · simp only [mix, sum_add_distrib, ← mul_sum, (hx.1 v).1, (hy.1 v).1, ← add_mul, hab, one_mul]
  · have eq (i : Edge m n) :
        (mix x y a b i).1 + (mix x y a b i).2 =
        a * ((x i).1 + (x i).2) + b * ((y i).1 + (y i).2) := by simp only [mix]; ring
    simp_rw [eq]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, (hx.1 v).2, (hy.1 v).2, ← add_mul, hab, one_mul]
  · exact add_nonneg (mul_nonneg ha.le (hx.2.1 e).1.1) (mul_nonneg hb.le (hy.2.1 e).1.1)
  · exact (add_le_add (mul_le_of_le_one_right ha.le (hx.2.1 e).1.2)
      (mul_le_of_le_one_right hb.le (hy.2.1 e).1.2)).trans_eq hab
  · exact add_nonneg (mul_nonneg ha.le (hx.2.1 e).2) (mul_nonneg hb.le (hy.2.1 e).2)
  · simp [mix, hx.2.2 e he, hy.2.2 e he]

private lemma score_mix_single {w : Network m n} {x y : Moments m n}
    (hx : x ∈ region w) (hy : y ∈ region w) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (e : Edge m n) (g : ℝ)
    (hg : a * edgeH (x e).1 (x e).2 + b * edgeH (y e).1 (y e).2 + g ≤
      edgeH (mix x y a b e).1 (mix x y a b e).2) :
    a * score x + b * score y + g ≤ score (mix x y a b) := by
  have hsum : ∀ i, a * edgeH (x i).1 (x i).2 + b * edgeH (y i).1 (y i).2 +
      (if i = e then g else 0) ≤ edgeH (mix x y a b i).1 (mix x y a b i).2 := by
    intro i
    by_cases hi : i = e
    · subst hi; simpa using hg
    · simp only [hi, if_false, add_zero]
      exact edge_mix_general (hx.2.1 i).1 (hx.2.1 i).2 (hy.2.1 i).1 (hy.2.1 i).2 ha hb hab
  have := sum_le_sum (s := univ) fun i _ => hsum i
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true] at this
  exact this

private lemma optimum_strict (w : Network m n) :
    ∃ x : Moments m n, feasibleMoment w x ∧
      (∀ y, feasibleMoment w y → score y ≤ score x) ∧
      (∀ e, (x e).1 = 0 ↔ forcedAbsent w e) ∧
      (∀ e, (x e).1 = 1 ↔ forcedPresent w e) ∧
      (∀ e, (x e).2 = 0 ↔ forcedUnit w e) := by
  have hc : Continuous (score (m := m) (n := n)) := by
    unfold score edgeH extraH
    fun_prop
  obtain ⟨x, hx, hmax⟩ := (region_compact w).exists_isMaxOn
    (region_nonempty w) hc.continuousOn
  have hzero : ∀ e, (x e).1 = 0 → forcedAbsent w e := by
    intro e he y hy
    by_contra hne
    have hpos : 0 < (y e).1 := lt_of_le_of_ne (hy.2 e).1.1 (Ne.symm hne)
    obtain ⟨b, hb, hb', hlt⟩ := small_mix_half (score x - score y) hpos
    have ha : 0 < 1 - b := by linarith
    have hab : 1 - b + b = 1 := sub_add_cancel _ _
    have hle := (score_mix_single hx (in_region hy) ha hb hab e ((y e).1 * negMulLog b)
      (edge_mix_zero (hx.2.1 e).1 (hx.2.1 e).2 (hy.2 e).1 (hy.2 e).2.1 ha hb hab he)).trans
      (hmax (mix_mem hx (in_region hy) ha hb hab))
    linarith
  have hfeas : feasibleMoment w x :=
    ⟨hx.1, fun e => ⟨(hx.2.1 e).1, (hx.2.1 e).2, fun he => hx.2.2 e (hzero e he)⟩⟩
  have hone : ∀ e, (x e).1 = 1 → forcedPresent w e := by
    intro e he y hy
    by_contra hne
    have hpos : 0 < 1 - (y e).1 := sub_pos.mpr (lt_of_le_of_ne (hy.2 e).1.2 hne)
    obtain ⟨b, hb, hb', hlt⟩ := small_mix_half (score x - score y) hpos
    have ha : 0 < 1 - b := by linarith
    have hab : 1 - b + b = 1 := sub_add_cancel _ _
    have hle := (score_mix_single hx (in_region hy) ha hb hab e ((1 - (y e).1) * negMulLog b)
      (edge_mix_one (hx.2.1 e).1 (hx.2.1 e).2 (hy.2 e).1 (hy.2 e).2.1 ha hb hab he)).trans
      (hmax (mix_mem hx (in_region hy) ha hb hab))
    linarith
  have hunit : ∀ e, (x e).2 = 0 → forcedUnit w e := by
    intro e he y hy
    by_contra hne
    have hupos : 0 < (y e).2 := lt_of_le_of_ne (hy.2 e).2.1 (Ne.symm hne)
    have hppos : 0 < (x e).1 := by
      by_contra hle0
      have hp0 : (x e).1 = 0 := le_antisymm (not_lt.mp hle0) (hx.2.1 e).1.1
      have hy0 : (y e).1 = 0 := hzero e hp0 y hy
      exact hne ((hy.2 e).2.2 hy0)
    let C := (y e).2 * log ((x e).1 / 2) - (y e).2 * log (y e).2 - extraH (y e).1 (y e).2
    obtain ⟨b, hb, hb', hlt⟩ := small_mix_half (score x - score y - C) hupos
    have ha_half : 1 / 2 ≤ 1 - b := by linarith
    have ha : 0 < 1 - b := by linarith
    have hab : 1 - b + b = 1 := sub_add_cancel _ _
    have hedge : (1 - b) * edgeH (x e).1 (x e).2 + b * edgeH (y e).1 (y e).2 +
        ((y e).2 * negMulLog b + b * C) ≤
        edgeH (mix x y (1 - b) b e).1 (mix x y (1 - b) b e).2 := by
      simpa only [mix, he] using edge_mix_zero_t (hx.2.1 e).1 hppos (hy.2 e).1 hupos ha_half hb hab
    have hle := (score_mix_single hx (in_region hy) ha hb hab e
      ((y e).2 * negMulLog b + b * C) hedge).trans (hmax (mix_mem hx (in_region hy) ha hb hab))
    linarith
  refine ⟨x, hfeas, fun y hy => hmax (in_region hy),
    fun e => ⟨hzero e, fun h => h x hfeas⟩,
    fun e => ⟨hone e, fun h => h x hfeas⟩,
    fun e => ⟨hunit e, fun h => h x hfeas⟩⟩

private lemma forcedAbsent_not_present {w : Network m n} {e : Edge m n}
    (h0 : forcedAbsent w e) : ¬ forcedPresent w e := by
  intro h1
  have := (h0 _ (w_feasible w)).symm.trans (h1 _ (w_feasible w))
  norm_num at this

private lemma forcedAbsent_imp_unit {w : Network m n} {e : Edge m n}
    (h0 : forcedAbsent w e) : forcedUnit w e :=
  fun x hx => (hx.2 e).2.2 (h0 x hx)

/-! Section 3: Linear algebra and KKT extraction of node multipliers -/

private lemma exists_node_potentials (S : Edge m n → Prop) (g : Edge m n → ℝ)
    (h : ∀ δ : Edge m n → ℝ, (∀ e, ¬ S e → δ e = 0) →
      (∀ v : Node m n, ∑ e ∈ star v, δ e = 0) → ∑ e, g e * δ e = 0) :
    ∃ lam : Node m n → ℝ, ∀ e, S e → g e = lam (.inl e.1) + lam (.inr e.2) := by
  let T : (Subtype S → ℝ) →ₗ[ℝ] (Node m n → ℝ) :=
    { toFun := fun δ v => ∑ e : Subtype S, if e.1 ∈ star v then δ e else 0
      map_add' := fun x y => by
        ext v; simp only [Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by split_ifs <;> ring
      map_smul' := fun c x => by
        ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun e _ => by split_ifs <;> ring }
  let φ : (Subtype S → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun δ => ∑ e : Subtype S, g e.1 * δ e
      map_add' := fun x y => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun e _ => by ring }
  have hsum_sub : ∀ (hfun : Edge m n → ℝ), (∀ e, ¬ S e → hfun e = 0) →
      ∀ s : Finset (Edge m n),
        ∑ e ∈ s, hfun e = ∑ e : Subtype S, if e.1 ∈ s then hfun e.1 else 0 := by
    intro hfun hzero s
    have h1 : ∑ e ∈ s, hfun e = ∑ e : Edge m n, if e ∈ s then hfun e else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [h1, ← Fintype.sum_subtype_add_sum_subtype S (fun e => if e ∈ s then hfun e else 0)]
    have h2 : ∑ e : {x // ¬ S x}, (if e.1 ∈ s then hfun e.1 else 0) = 0 :=
      sum_eq_zero fun e _ => by split_ifs <;> simp [hzero e.1 e.2]
    rw [h2, add_zero]
  have hker : LinearMap.ker T ≤ LinearMap.ker φ := by
    intro δ hδ
    rw [LinearMap.mem_ker] at hδ ⊢
    let δ' : Edge m n → ℝ := fun e => if he : S e then δ ⟨e, he⟩ else 0
    have h1 : ∀ e, ¬ S e → δ' e = 0 := fun e he => dif_neg he
    have h2 : ∀ v : Node m n, ∑ e ∈ star v, δ' e = 0 := by
      intro v
      rw [hsum_sub δ' h1 (star v)]
      calc ∑ e : Subtype S, (if e.1 ∈ star v then δ' e.1 else 0)
        _ = T δ v := sum_congr rfl fun e _ => by simp [δ', e.2]
        _ = 0 := congr_fun hδ v
    have h3 := h δ' h1 h2
    have h4 : ∑ e : Edge m n, g e * δ' e = φ δ := by
      have hz : ∀ e, ¬ S e → g e * δ' e = 0 := fun e he => by simp [δ', he]
      rw [hsum_sub (fun e => g e * δ' e) hz univ]
      exact sum_congr rfl fun e _ => by simp [δ', e.2]
    linarith
  let ψ₀ : LinearMap.range T →ₗ[ℝ] ℝ :=
    (Submodule.liftQ (LinearMap.ker T) φ hker).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range T)
  let proj : (Node m n → ℝ) →ₗ[ℝ] LinearMap.range T :=
    Submodule.projectionOnto (LinearMap.range T) K hK
  let ψ : (Node m n → ℝ) →ₗ[ℝ] ℝ := ψ₀.comp proj
  have hψ : ∀ δ, ψ (T δ) = φ δ := by
    intro δ
    have hmem : T δ ∈ LinearMap.range T := ⟨δ, rfl⟩
    have hproj : proj (T δ) = ⟨T δ, hmem⟩ :=
      Submodule.projectionOnto_apply_left hK ⟨T δ, hmem⟩
    change ψ₀ (proj (T δ)) = φ δ
    rw [hproj]
    change (Submodule.liftQ (LinearMap.ker T) φ hker) (T.quotKerEquivRange.symm ⟨T δ, hmem⟩) = φ δ
    have hq : T.quotKerEquivRange.symm ⟨T δ, hmem⟩ = Submodule.Quotient.mk δ := by
      apply T.quotKerEquivRange.injective
      simp
    rw [hq]
    rfl
  refine ⟨fun v => ψ (Pi.single v 1), fun e he => ?_⟩
  have hT_single :
      T (Pi.single ⟨e, he⟩ 1) = Pi.single (.inl e.1) 1 + Pi.single (.inr e.2) 1 := by
    ext v
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    rw [sum_eq_single ⟨e, he⟩]
    · cases v with
      | inl i =>
        by_cases hi : e.1 = i
        · subst hi; simp [OMA.S_mo_485351_c3.star]
        · simp [OMA.S_mo_485351_c3.star, hi, Ne.symm hi]
      | inr j =>
        by_cases hj : e.2 = j
        · subst hj; simp [OMA.S_mo_485351_c3.star]
        · simp [OMA.S_mo_485351_c3.star, hj, Ne.symm hj]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hmem; exact absurd (mem_univ _) hmem
  have hφ_single : φ (Pi.single ⟨e, he⟩ 1) = g e := by
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sum_eq_single ⟨e, he⟩]
    · simp [Pi.single_eq_same]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro hmem; exact absurd (mem_univ _) hmem
  calc g e = φ (Pi.single ⟨e, he⟩ 1) := hφ_single.symm
    _ = ψ (T (Pi.single ⟨e, he⟩ 1)) := (hψ _).symm
    _ = ψ (Pi.single (.inl e.1) 1 + Pi.single (.inr e.2) 1) := by rw [hT_single]
    _ = ψ (Pi.single (.inl e.1) 1) + ψ (Pi.single (.inr e.2) 1) := map_add ψ _ _

private lemma hasDerivAt_negMulLog' {x : ℝ} (hx : 0 < x) :
    HasDerivAt negMulLog (-log x - 1) x := by
  have h := (hasDerivAt_id x).neg.mul (hasDerivAt_log hx.ne')
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp [negMulLog_def]
  · simp only [Pi.neg_apply, id_eq]
    field_simp [hx.ne']
    ring

private lemma hasDerivAt_edgeH_t {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    HasDerivAt (fun u => edgeH p u) (-log (ratio p t)) t := by
  have hpt : 0 < p + t := by linarith
  have h1 := hasDerivAt_negMulLog' ht
  have h2 := (hasDerivAt_negMulLog' hpt).comp t ((hasDerivAt_id t).const_add p)
  have h3 := (hasDerivAt_const t (negMulLog p + negMulLog (1 - p) + negMulLog p)).add (h1.sub h2)
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, id_eq]
    unfold edgeH extraH
    ring
  · simp only [ratio, log_div ht.ne' hpt.ne']
    ring

private lemma hasDerivAt_edgeH_p {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    HasDerivAt (fun u => edgeH u t) (log ((1 - p) / (p * (1 - ratio p t)))) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1 := hasDerivAt_negMulLog' hp0
  have h2 := (hasDerivAt_negMulLog' h1p).comp p ((hasDerivAt_id p).const_sub 1)
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h3 := h1.add h2
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
    · dsimp only [Pi.add_apply, Function.comp_apply, id_eq]
      simp [edgeH, extraH]
    · simp only [ratio, zero_div, sub_zero, mul_one, log_div h1p.ne' hp0.ne']
      ring
  · have hpt : 0 < p + t := by linarith
    have h4 := (hasDerivAt_negMulLog' hpt).comp p ((hasDerivAt_id p).add_const t)
    have h5 := (h1.add h2).add ((h1.add (hasDerivAt_const p (negMulLog t))).sub h4)
    refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
    · dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, id_eq]
      unfold edgeH extraH
      ring
    · have h1r : 1 - ratio p t = p / (p + t) := by
        unfold ratio; field_simp [hpt.ne']; ring
      have hden : p * (1 - ratio p t) = p * p / (p + t) := by rw [h1r]; ring
      rw [hden, div_div_eq_mul_div,
        log_div (mul_pos h1p hpt).ne' (mul_pos hp0 hp0).ne',
        log_mul h1p.ne' hpt.ne', log_mul hp0.ne' hp0.ne']
      ring

private lemma exists_multipliers (w : Network m n) :
    ∃ (α β : Node m n → ℝ) (x : Moments m n),
      (α, β) ∈ dualDom w ∧
      feasibleMoment w x ∧
      (∀ e, pParam w α β e = (x e).1) ∧
      (∀ e, rParam w β e = ratio (x e).1 (x e).2) := by
  obtain ⟨x, hfeas, hmax, hzero, hone, hunit⟩ := optimum_strict w
  let r : Edge m n → ℝ := fun e => ratio (x e).1 (x e).2
  have hβ_orth : ∀ δ : Edge m n → ℝ,
      (∀ e, forcedUnit w e → δ e = 0) →
      (∀ v : Node m n, ∑ e ∈ star v, δ e = 0) →
      ∑ e, (-log (r e)) * δ e = 0 := by
    intro δ hδ0 hδsum
    let f : ℝ → ℝ := fun ε => score (fun e => ((x e).1, (x e).2 + ε * δ e))
    have hloc : IsLocalMax f 0 := by
      have hev : ∀ e : Edge m n, ∀ᶠ ε in 𝓝 (0 : ℝ),
          ¬ forcedUnit w e → 0 < (x e).2 + ε * δ e := by
        intro e
        by_cases hu : forcedUnit w e
        · exact Eventually.of_forall fun _ h => absurd hu h
        · have htpos : 0 < (x e).2 :=
            lt_of_le_of_ne (hfeas.2 e).2.1 (Ne.symm ((hunit e).not.mpr hu))
          have hcont : Continuous (fun ε : ℝ => (x e).2 + ε * δ e) := by fun_prop
          have hopen : IsOpen {ε : ℝ | 0 < (x e).2 + ε * δ e} := isOpen_lt continuous_const hcont
          have hmem : (0 : ℝ) ∈ {ε : ℝ | 0 < (x e).2 + ε * δ e} := by simpa using htpos
          filter_upwards [hopen.mem_nhds hmem] with ε hε _
          exact hε
      filter_upwards [eventually_all.mpr hev] with ε hε
      have hfeas_ε : feasibleMoment w (fun e => ((x e).1, (x e).2 + ε * δ e)) := by
        refine ⟨fun v => ⟨(hfeas.1 v).1, ?_⟩, fun e => ⟨(hfeas.2 e).1, ?_, ?_⟩⟩
        · have : ∑ e ∈ star v, ((x e).1 + ((x e).2 + ε * δ e)) =
              (∑ e ∈ star v, ((x e).1 + (x e).2)) + ε * ∑ e ∈ star v, δ e := by
            rw [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun e _ => by ring
          rw [this, (hfeas.1 v).2, hδsum v, mul_zero, add_zero]
        · dsimp only
          by_cases hu : forcedUnit w e
          · rw [hδ0 e hu, mul_zero, add_zero]; exact (hfeas.2 e).2.1
          · exact (hε e hu).le
        · dsimp only
          intro hp0
          have hu : forcedUnit w e := forcedAbsent_imp_unit ((hzero e).mp hp0)
          rw [hδ0 e hu, mul_zero, add_zero]
          exact (hfeas.2 e).2.2 hp0
      simpa [f] using hmax _ hfeas_ε
    have hderiv : HasDerivAt f (∑ e, (-log (r e)) * δ e) 0 := by
      have hterm : ∀ e : Edge m n,
          HasDerivAt (fun ε => edgeH (x e).1 ((x e).2 + ε * δ e)) ((-log (r e)) * δ e) 0 := by
        intro e
        by_cases hu : forcedUnit w e
        · rw [hδ0 e hu, mul_zero]
          simpa using hasDerivAt_const (0 : ℝ) (edgeH (x e).1 (x e).2)
        · have htpos : 0 < (x e).2 :=
            lt_of_le_of_ne (hfeas.2 e).2.1 (Ne.symm ((hunit e).not.mpr hu))
          have hppos : 0 < (x e).1 := by
            by_contra hle
            have hp0 : (x e).1 = 0 := le_antisymm (not_lt.mp hle) (hfeas.2 e).1.1
            exact hu (forcedAbsent_imp_unit ((hzero e).mp hp0))
          have hlin : HasDerivAt (fun ε : ℝ => (x e).2 + ε * δ e) (δ e) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ e)).const_add (x e).2
          have h0eq : (x e).2 + 0 * δ e = (x e).2 := by ring
          have hout : HasDerivAt (fun u => edgeH (x e).1 u) (-log (r e)) ((x e).2 + 0 * δ e) := by
            rw [h0eq]; exact hasDerivAt_edgeH_t hppos htpos
          exact (hout.comp (0 : ℝ) hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      simpa [f, score] using HasDerivAt.fun_sum fun e _ => hterm e
    exact hloc.hasDerivAt_eq_zero hderiv
  obtain ⟨β, hβ⟩ := exists_node_potentials (fun e => ¬ forcedUnit w e) (fun e => -log (r e))
    (fun δ h1 h2 => hβ_orth δ (fun e hu => h1 e (not_not.mpr hu)) h2)
  have hdom_β : ∀ e, ¬ forcedUnit w e → 0 < β (.inl e.1) + β (.inr e.2) := by
    intro e hu
    rw [← hβ e hu]
    have htpos : 0 < (x e).2 := lt_of_le_of_ne (hfeas.2 e).2.1 (Ne.symm ((hunit e).not.mpr hu))
    have hppos : 0 < (x e).1 := by
      by_contra hle
      exact hu (forcedAbsent_imp_unit ((hzero e).mp (le_antisymm (not_lt.mp hle) (hfeas.2 e).1.1)))
    have hrpos : 0 < r e := div_pos htpos (add_pos hppos htpos)
    have hrlt1 : r e < 1 := (ratio_props (hfeas.2 e)).1.2
    exact neg_pos.mpr (log_neg hrpos hrlt1)
  have hr_eq : ∀ e, rParam w β e = r e := by
    intro e
    unfold rParam
    by_cases hu : forcedUnit w e
    · simp only [hu, if_true, r, ratio, (hunit e).mpr hu, zero_div]
    · simp only [hu, if_false]
      rw [← hβ e hu, neg_neg]
      have htpos : 0 < (x e).2 := lt_of_le_of_ne (hfeas.2 e).2.1 (Ne.symm ((hunit e).not.mpr hu))
      have hppos : 0 < (x e).1 := by
        by_contra hle
        exact hu (forcedAbsent_imp_unit ((hzero e).mp (le_antisymm (not_lt.mp hle) (hfeas.2 e).1.1)))
      exact exp_log (div_pos htpos (add_pos hppos htpos))
  let Sfree : Edge m n → Prop := fun e => ¬ forcedAbsent w e ∧ ¬ forcedPresent w e
  let gp : Edge m n → ℝ := fun e => log ((1 - (x e).1) / ((x e).1 * (1 - r e)))
  have hα_orth : ∀ δ : Edge m n → ℝ,
      (∀ e, ¬ Sfree e → δ e = 0) →
      (∀ v : Node m n, ∑ e ∈ star v, δ e = 0) →
      ∑ e, gp e * δ e = 0 := by
    intro δ hδ0 hδsum
    let f : ℝ → ℝ := fun ε => score (fun e => ((x e).1 + ε * δ e, (x e).2))
    have hloc : IsLocalMax f 0 := by
      have hev : ∀ e : Edge m n, ∀ᶠ ε in 𝓝 (0 : ℝ),
          Sfree e → 0 < (x e).1 + ε * δ e ∧ (x e).1 + ε * δ e < 1 := by
        intro e
        by_cases hs : Sfree e
        · have hp0 : 0 < (x e).1 := lt_of_le_of_ne (hfeas.2 e).1.1 (Ne.symm ((hzero e).not.mpr hs.1))
          have hp1 : (x e).1 < 1 := lt_of_le_of_ne (hfeas.2 e).1.2 ((hone e).not.mpr hs.2)
          have hcont : Continuous (fun ε : ℝ => (x e).1 + ε * δ e) := by fun_prop
          have ho1 : IsOpen {ε : ℝ | 0 < (x e).1 + ε * δ e} := isOpen_lt continuous_const hcont
          have ho2 : IsOpen {ε : ℝ | (x e).1 + ε * δ e < 1} := isOpen_lt hcont continuous_const
          filter_upwards [ho1.mem_nhds (by simpa using hp0), ho2.mem_nhds (by simpa using hp1)]
            with ε h1 h2 _
          exact ⟨h1, h2⟩
        · exact Eventually.of_forall fun _ h => absurd h hs
      filter_upwards [eventually_all.mpr hev] with ε hε
      have hfeas_ε : feasibleMoment w (fun e => ((x e).1 + ε * δ e, (x e).2)) := by
        refine ⟨fun v => ⟨?_, ?_⟩, fun e => ⟨⟨?_, ?_⟩, (hfeas.2 e).2.1, ?_⟩⟩
        · have : ∑ e ∈ star v, ((x e).1 + ε * δ e) =
              (∑ e ∈ star v, (x e).1) + ε * ∑ e ∈ star v, δ e := by
            rw [mul_sum, ← sum_add_distrib]
          rw [this, (hfeas.1 v).1, hδsum v, mul_zero, add_zero]
        · have : ∑ e ∈ star v, (((x e).1 + ε * δ e) + (x e).2) =
              (∑ e ∈ star v, ((x e).1 + (x e).2)) + ε * ∑ e ∈ star v, δ e := by
            rw [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun e _ => by ring
          rw [this, (hfeas.1 v).2, hδsum v, mul_zero, add_zero]
        · dsimp only
          by_cases hs : Sfree e
          · exact (hε e hs).1.le
          · rw [hδ0 e hs, mul_zero, add_zero]; exact (hfeas.2 e).1.1
        · dsimp only
          by_cases hs : Sfree e
          · exact (hε e hs).2.le
          · rw [hδ0 e hs, mul_zero, add_zero]; exact (hfeas.2 e).1.2
        · dsimp only
          intro hp0
          by_cases hs : Sfree e
          · linarith [(hε e hs).1]
          · rw [hδ0 e hs, mul_zero, add_zero] at hp0
            exact (hfeas.2 e).2.2 hp0
      simpa [f] using hmax _ hfeas_ε
    have hderiv : HasDerivAt f (∑ e, gp e * δ e) 0 := by
      have hterm : ∀ e : Edge m n,
          HasDerivAt (fun ε => edgeH ((x e).1 + ε * δ e) (x e).2) (gp e * δ e) 0 := by
        intro e
        by_cases hs : Sfree e
        · have hp0 : 0 < (x e).1 := lt_of_le_of_ne (hfeas.2 e).1.1 (Ne.symm ((hzero e).not.mpr hs.1))
          have hp1 : (x e).1 < 1 := lt_of_le_of_ne (hfeas.2 e).1.2 ((hone e).not.mpr hs.2)
          have hlin : HasDerivAt (fun ε : ℝ => (x e).1 + ε * δ e) (δ e) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ e)).const_add (x e).1
          have h0eq : (x e).1 + 0 * δ e = (x e).1 := by ring
          have hout : HasDerivAt (fun u => edgeH u (x e).2) (gp e) ((x e).1 + 0 * δ e) := by
            rw [h0eq]; exact hasDerivAt_edgeH_p hp0 hp1 (hfeas.2 e).2.1
          exact (hout.comp (0 : ℝ) hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        · rw [hδ0 e hs, mul_zero]
          simpa using hasDerivAt_const (0 : ℝ) (edgeH (x e).1 (x e).2)
      simpa [f, score] using HasDerivAt.fun_sum fun e _ => hterm e
    exact hloc.hasDerivAt_eq_zero hderiv
  obtain ⟨α, hα⟩ := exists_node_potentials Sfree gp hα_orth
  refine ⟨α, β, x, hdom_β, hfeas, ?_, hr_eq⟩
  intro e
  unfold pParam
  rw [hr_eq e]
  by_cases h0 : forcedAbsent w e
  · simp [h0, (hzero e).mpr h0]
  · by_cases h1 : forcedPresent w e
    · simp [h0, h1, (hone e).mpr h1]
    · simp only [h0, h1, if_false]
      have hs : Sfree e := ⟨h0, h1⟩
      have hp0 : 0 < (x e).1 := lt_of_le_of_ne (hfeas.2 e).1.1 (Ne.symm ((hzero e).not.mpr h0))
      have hp1 : (x e).1 < 1 := lt_of_le_of_ne (hfeas.2 e).1.2 ((hone e).not.mpr h1)
      have h1r : 0 < 1 - r e := sub_pos.mpr (ratio_props (hfeas.2 e)).1.2
      have h1p : 0 < 1 - (x e).1 := sub_pos.mpr hp1
      have hratio : exp (-(α (.inl e.1) + α (.inr e.2))) = (x e).1 * (1 - r e) / (1 - (x e).1) := by
        rw [← hα e hs]
        simp only [gp]
        rw [exp_neg, exp_log (div_pos h1p (mul_pos hp0 h1r)), inv_div]
      rw [hratio]
      have hden : 1 - r e + (x e).1 * (1 - r e) / (1 - (x e).1) ≠ 0 := by
        have hpos : 0 < (x e).1 * (1 - r e) / (1 - (x e).1) := div_pos (mul_pos hp0 h1r) h1p
        linarith
      field_simp [h1p.ne', hden]
      ring

/-! Section 4: Dual domain, concavity, and coordinate derivatives -/

private lemma dualDom_isOpen (w : Network m n) : IsOpen (dualDom w) := by
  have heq : dualDom w = ⋂ e : Edge m n, ⋂ (_ : ¬ forcedUnit w e),
      {θ : (Node m n → ℝ) × (Node m n → ℝ) | 0 < θ.2 (.inl e.1) + θ.2 (.inr e.2)} := by
    ext θ; simp [dualDom]
  rw [heq]
  refine isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt continuous_const (by fun_prop)

private lemma dualDom_convex (w : Network m n) : Convex ℝ (dualDom w) := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab e hu
  simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := h₁ e hu
  have h2 := h₂ e hu
  have hsum : a * (θ₁.2 (.inl e.1) + θ₁.2 (.inr e.2)) +
      b * (θ₂.2 (.inl e.1) + θ₂.2 (.inr e.2)) =
      a * θ₁.2 (.inl e.1) + b * θ₂.2 (.inl e.1) +
        (a * θ₁.2 (.inr e.2) + b * θ₂.2 (.inr e.2)) := by ring
  rw [← hsum]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hb h2.le)

private lemma convexOn_neg_log_one_sub_exp :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u => -log (1 - exp (-u))) := by
  let f : ℝ → ℝ := fun u => -log (1 - exp (-u))
  let f' : ℝ → ℝ := fun u => -exp (-u) / (1 - exp (-u))
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < 1 - exp (-u) := fun u hu =>
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  have hd1 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' u) u := by
    intro u hu
    have he : HasDerivAt (fun x => exp (-x)) (-exp (-u)) u :=
      (((hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x => 1 - exp (-x)) (exp (-u)) u :=
      (he.const_sub 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => log (1 - exp (-x))) (exp (-u) / (1 - exp (-u))) u :=
      h1.log (hpos u hu).ne'
    exact (h2.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
      (by simp only [f', neg_div])
  have hd2 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt f' (exp (-u) / (1 - exp (-u)) ^ 2) u := by
    intro u hu
    have he : HasDerivAt (fun x => exp (-x)) (-exp (-u)) u :=
      (((hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x => -exp (-x)) (exp (-u)) u :=
      (he.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => 1 - exp (-x)) (exp (-u)) u :=
      (he.const_sub 1).congr_deriv (by ring)
    have hq := h1.div h2 (hpos u hu).ne'
    refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    ring
  have hderiv_eq : ∀ u ∈ Set.Ioi (0 : ℝ), deriv f u = f' u := fun u hu => (hd1 u hu).deriv
  apply convexOn_of_deriv2_nonneg (convex_Ioi 0)
  · intro u hu; exact (hd1 u hu).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro u hu; exact (hd1 u hu).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro u hu
    have hev : deriv f =ᶠ[𝓝 u] f' :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) hderiv_eq
    exact ((hd2 u hu).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro u hu
    have hev : deriv f =ᶠ[𝓝 u] f' :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) hderiv_eq
    have h2 := ((hd2 u hu).congr_of_eventuallyEq hev).deriv
    change 0 ≤ deriv (deriv f) u
    rw [h2]
    exact div_nonneg (exp_pos (-u)).le (sq_nonneg _)

private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun z : ℝ => log (1 + exp z)) := by
  let ψ : ℝ → ℝ := fun z => log (1 + exp z)
  let ψ' : ℝ → ℝ := fun z => exp z / (1 + exp z)
  have hpos : ∀ z : ℝ, 0 < 1 + exp z := fun z => by linarith [exp_pos z]
  have hd1 : ∀ z : ℝ, HasDerivAt ψ (ψ' z) z := by
    intro z
    have h1 : HasDerivAt (fun x => 1 + exp x) (exp z) z := by
      simpa using (hasDerivAt_exp z).const_add 1
    simpa [ψ, ψ'] using h1.log (hpos z).ne'
  have hd2 : ∀ z : ℝ, HasDerivAt ψ' (exp z / (1 + exp z) ^ 2) z := by
    intro z
    have h1 := hasDerivAt_exp z
    have h2 : HasDerivAt (fun x => 1 + exp x) (exp z) z :=
      (hasDerivAt_exp z).const_add 1
    have hq := h1.div h2 (hpos z).ne'
    refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    ring
  have hderiv_eq : deriv ψ = ψ' := funext fun z => (hd1 z).deriv
  apply convexOn_of_deriv2_nonneg convex_univ
  · intro z _; exact (hd1 z).continuousAt.continuousWithinAt
  · intro z _; exact (hd1 z).differentiableAt.differentiableWithinAt
  · rw [hderiv_eq]
    intro z _; exact (hd2 z).differentiableAt.differentiableWithinAt
  · intro z _
    change 0 ≤ deriv (deriv ψ) z
    rw [hderiv_eq, (hd2 z).deriv]
    exact div_nonneg (exp_pos z).le (sq_nonneg _)

private lemma mono_log_one_add_exp : Monotone (fun z : ℝ => log (1 + exp z)) := by
  intro a b hab
  exact log_le_log (by linarith [exp_pos a]) (by linarith [exp_le_exp.mpr hab])

private lemma convexOn_comp_mono {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {g : E → ℝ} {ψ : ℝ → ℝ}
    (hg : ConvexOn ℝ D g) (hψ : ConvexOn ℝ Set.univ ψ) (hmono : Monotone ψ) :
    ConvexOn ℝ D (fun x => ψ (g x)) := by
  refine ⟨hg.1, fun x hx y hy a b ha hb hab => ?_⟩
  calc ψ (g (a • x + b • y))
    _ ≤ ψ (a * g x + b * g y) := hmono (hg.2 hx hy ha hb hab)
    _ ≤ a * ψ (g x) + b * ψ (g y) := hψ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma convexOn_log_edgeZ (w : Network m n) (e : Edge m n) :
    ConvexOn ℝ (dualDom w) (fun θ => log (edgeZ w θ.1 θ.2 e)) := by
  have hD := dualDom_convex w
  have hlin_α : ConvexOn ℝ (dualDom w)
      (fun θ : (Node m n → ℝ) × (Node m n → ℝ) => -(θ.1 (.inl e.1) + θ.1 (.inr e.2))) := by
    refine ⟨hD, fun θ₁ _ θ₂ _ a b _ _ _ => le_of_eq ?_⟩
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  by_cases h0 : forcedAbsent w e
  · have : (fun θ : (Node m n → ℝ) × (Node m n → ℝ) => log (edgeZ w θ.1 θ.2 e)) = fun _ => 0 := by
      ext θ; simp [edgeZ, h0]
    rw [this]; exact convexOn_const 0 hD
  · by_cases hu : forcedUnit w e
    · by_cases h1 : forcedPresent w e
      · have : (fun θ : (Node m n → ℝ) × (Node m n → ℝ) => log (edgeZ w θ.1 θ.2 e)) =
            fun θ => -(θ.1 (.inl e.1) + θ.1 (.inr e.2)) := by
          ext θ; simp [edgeZ, rParam, h0, h1, hu]
        rw [this]; exact hlin_α
      · have : (fun θ : (Node m n → ℝ) × (Node m n → ℝ) => log (edgeZ w θ.1 θ.2 e)) =
            fun θ => log (1 + exp (-(θ.1 (.inl e.1) + θ.1 (.inr e.2)))) := by
          ext θ; simp [edgeZ, rParam, h0, h1, hu]
        rw [this]
        exact convexOn_comp_mono (ψ := fun z => log (1 + exp z))
          hlin_α convexOn_log_one_add_exp mono_log_one_add_exp
    · have hβ_conv : ConvexOn ℝ (dualDom w)
          (fun θ : (Node m n → ℝ) × (Node m n → ℝ) =>
            -log (1 - exp (-(θ.2 (.inl e.1) + θ.2 (.inr e.2))))) := by
        refine ⟨hD, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab => ?_⟩
        have hv1 : θ₁.2 (.inl e.1) + θ₁.2 (.inr e.2) ∈ Set.Ioi (0 : ℝ) := hθ₁ e hu
        have hv2 : θ₂.2 (.inl e.1) + θ₂.2 (.inr e.2) ∈ Set.Ioi (0 : ℝ) := hθ₂ e hu
        have hlin : (a • θ₁ + b • θ₂).2 (.inl e.1) + (a • θ₁ + b • θ₂).2 (.inr e.2) =
            a * (θ₁.2 (.inl e.1) + θ₁.2 (.inr e.2)) +
              b * (θ₂.2 (.inl e.1) + θ₂.2 (.inr e.2)) := by
          simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        dsimp only
        rw [hlin]
        exact convexOn_neg_log_one_sub_exp.2 hv1 hv2 ha hb hab
      have hcomb : ConvexOn ℝ (dualDom w)
          (fun θ : (Node m n → ℝ) × (Node m n → ℝ) =>
            -(θ.1 (.inl e.1) + θ.1 (.inr e.2)) +
              (-log (1 - exp (-(θ.2 (.inl e.1) + θ.2 (.inr e.2)))))) :=
        hlin_α.add hβ_conv
      by_cases h1 : forcedPresent w e
      · refine hcomb.congr fun θ hθ => ?_
        have hpos : 0 < 1 - exp (-(θ.2 (.inl e.1) + θ.2 (.inr e.2))) :=
          sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (hθ e hu)))
        simp only [edgeZ, rParam, h0, h1, hu, if_false, if_true]
        rw [log_div (exp_pos _).ne' hpos.ne', log_exp]
        ring
      · have hcomp := convexOn_comp_mono (ψ := fun z => log (1 + exp z))
          hcomb convexOn_log_one_add_exp mono_log_one_add_exp
        refine hcomp.congr fun θ hθ => ?_
        have hpos : 0 < 1 - exp (-(θ.2 (.inl e.1) + θ.2 (.inr e.2))) :=
          sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (hθ e hu)))
        simp only [edgeZ, rParam, h0, h1, hu, if_false]
        rw [exp_add, exp_neg (log _), exp_log hpos, div_eq_mul_inv]

private lemma concaveOn_dualLogLik (w : Network m n) :
    ConcaveOn ℝ (dualDom w) (dualLogLik w) := by
  have hD := dualDom_convex w
  have hlin : ConcaveOn ℝ (dualDom w)
      (fun θ : (Node m n → ℝ) × (Node m n → ℝ) =>
        -(∑ v, (θ.1 v * degree w v + θ.2 v * excessStrength w v))) := by
    refine ⟨hD, fun θ₁ _ θ₂ _ a b _ _ _ => le_of_eq ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_neg, mul_sum]
    rw [← neg_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun v _ => by ring
  have hsum_s : ∀ s : Finset (Edge m n), ConvexOn ℝ (dualDom w)
      (fun θ : (Node m n → ℝ) × (Node m n → ℝ) => ∑ e ∈ s, log (edgeZ w θ.1 θ.2 e)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (convexOn_const (0 : ℝ) hD)
    | @insert a s ha ih =>
      have := (convexOn_log_edgeZ w a).add ih
      refine this.congr fun θ _ => ?_
      simp [sum_insert ha]
  have hneg : ConcaveOn ℝ (dualDom w)
      (fun θ : (Node m n → ℝ) × (Node m n → ℝ) => -∑ e, log (edgeZ w θ.1 θ.2 e)) :=
    (hsum_s univ).neg
  refine (hlin.add hneg).congr fun θ _ => ?_
  dsimp only [Pi.add_apply]
  unfold dualLogLik
  ring

private lemma mem_star_iff (v : Node m n) (e : Edge m n) :
    e ∈ star v ↔ .inl e.1 = v ∨ .inr e.2 = v := by
  cases v with
  | inl i => simp [OMA.S_mo_485351_c3.star]
  | inr j => simp [OMA.S_mo_485351_c3.star]

private lemma update_sum_star (f : Node m n → ℝ) (v : Node m n) (e : Edge m n) (t : ℝ) :
    Function.update f v t (.inl e.1) + Function.update f v t (.inr e.2) =
      if e ∈ star v then t + (f (.inl e.1) + f (.inr e.2) - f v)
      else f (.inl e.1) + f (.inr e.2) := by
  cases v with
  | inl i =>
    by_cases h : e.1 = i
    · subst h; simp [OMA.S_mo_485351_c3.star, Function.update_self]
    · simp [OMA.S_mo_485351_c3.star, h]
  | inr j =>
    by_cases h : e.2 = j
    · subst h; simp [OMA.S_mo_485351_c3.star, Function.update_self]; ring
    · simp [OMA.S_mo_485351_c3.star, h]

private lemma hasDerivAt_dualLogLik_alpha (w : Network m n)
    {θ : (Node m n → ℝ) × (Node m n → ℝ)} (hθ : θ ∈ dualDom w) (v : Node m n) :
    HasDerivAt (fun t => dualLogLik w (Function.update θ.1 v t, θ.2))
      ((∑ e ∈ star v, pParam w θ.1 θ.2 e) - degree w v) (θ.1 v) := by
  have hlin : HasDerivAt
      (fun t => -(∑ u, (Function.update θ.1 v t u * degree w u + θ.2 u * excessStrength w u)))
      (-degree w v) (θ.1 v) := by
    have hterm : ∀ u : Node m n, HasDerivAt
        (fun t => Function.update θ.1 v t u * degree w u + θ.2 u * excessStrength w u)
        (if u = v then degree w v else 0) (θ.1 v) := by
      intro u
      by_cases hu : u = v
      · subst hu
        simpa [Function.update_self] using
          ((hasDerivAt_id (θ.1 u)).mul_const (degree w u)).add_const (θ.2 u * excessStrength w u)
      · simpa [Function.update_of_ne hu, hu] using
          hasDerivAt_const (θ.1 v) (θ.1 u * degree w u + θ.2 u * excessStrength w u)
    have hs := (HasDerivAt.fun_sum (u := (univ : Finset (Node m n))) fun u _ => hterm u).neg
    refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    simp [sum_ite_eq', mem_univ]
  have hZ : HasDerivAt
      (fun t => -(∑ e, log (edgeZ w (Function.update θ.1 v t) θ.2 e)))
      (∑ e ∈ star v, pParam w θ.1 θ.2 e) (θ.1 v) := by
    have hterm : ∀ e : Edge m n, HasDerivAt
        (fun t => -log (edgeZ w (Function.update θ.1 v t) θ.2 e))
        (if e ∈ star v then pParam w θ.1 θ.2 e else 0) (θ.1 v) := by
      intro e
      by_cases he : e ∈ star v
      · simp only [he, if_true]
        let c := θ.1 (.inl e.1) + θ.1 (.inr e.2) - θ.1 v
        have hsum_eq : ∀ t, Function.update θ.1 v t (.inl e.1) +
            Function.update θ.1 v t (.inr e.2) = t + c := fun t => by
          rw [update_sum_star, if_pos he]
        have htc : θ.1 v + c = θ.1 (.inl e.1) + θ.1 (.inr e.2) := by ring
        have hr_lt : rParam w θ.2 e < 1 := by
          unfold rParam
          split_ifs with hu
          · norm_num
          · exact exp_lt_one_iff.mpr (neg_neg_of_pos (hθ e hu))
        have h1r : 0 < 1 - rParam w θ.2 e := sub_pos.mpr hr_lt
        let a := exp (-(θ.1 (.inl e.1) + θ.1 (.inr e.2)))
        have ha : 0 < a := exp_pos _
        by_cases h0 : forcedAbsent w e
        · have hfn : (fun t => -log (edgeZ w (Function.update θ.1 v t) θ.2 e)) = fun _ => 0 := by
            ext t; simp [edgeZ, h0]
          rw [hfn]; simpa [pParam, h0] using hasDerivAt_const (θ.1 v) (0 : ℝ)
        · by_cases h1 : forcedPresent w e
          · have hfn : (fun t => -log (edgeZ w (Function.update θ.1 v t) θ.2 e)) =
                fun t => (t + c) + log (1 - rParam w θ.2 e) := by
              ext t
              simp only [edgeZ, h0, h1, if_false, if_true, hsum_eq]
              rw [log_div (exp_pos _).ne' h1r.ne', log_exp]
              ring
            rw [hfn]
            simpa [pParam, h0, h1] using
              ((hasDerivAt_id (θ.1 v)).add_const c).add_const (log (1 - rParam w θ.2 e))
          · have hfn : (fun t => -log (edgeZ w (Function.update θ.1 v t) θ.2 e)) =
                fun t => -log (1 + exp (-(t + c)) / (1 - rParam w θ.2 e)) := by
              ext t; simp [edgeZ, h0, h1, hsum_eq]
            rw [hfn]
            have hlin1 : HasDerivAt (fun t => -(t + c)) (-1) (θ.1 v) :=
              (((hasDerivAt_id (θ.1 v)).add_const c).neg.congr_of_eventuallyEq
                (Eventually.of_forall fun _ => rfl)).congr_deriv rfl
            have hexp : HasDerivAt (fun t => exp (-(t + c))) (-a) (θ.1 v) := by
              have hcomp := (hasDerivAt_exp (-(θ.1 v + c))).comp (θ.1 v) hlin1
              exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
                (by rw [htc]; simp [a])
            have hdiv : HasDerivAt (fun t => 1 + exp (-(t + c)) / (1 - rParam w θ.2 e))
                (-a / (1 - rParam w θ.2 e)) (θ.1 v) :=
              ((hexp.div_const (1 - rParam w θ.2 e)).const_add 1).congr_of_eventuallyEq
                (Eventually.of_forall fun _ => rfl)
            have hpos : 0 < 1 + a / (1 - rParam w θ.2 e) := by positivity
            have hpos' : 1 + exp (-(θ.1 v + c)) / (1 - rParam w θ.2 e) ≠ 0 := by
              rw [htc]; exact hpos.ne'
            have hlog := (hdiv.log hpos').neg
            refine (hlog.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
            simp only [pParam, h0, h1, if_false, htc]
            change -(-a / (1 - rParam w θ.2 e) / (1 + a / (1 - rParam w θ.2 e))) =
              a / (1 - rParam w θ.2 e + a)
            have hden : 1 - rParam w θ.2 e + a ≠ 0 := by linarith
            field_simp [h1r.ne', hden, hpos.ne']
      · simp only [he, if_false]
        have hfn : (fun t => -log (edgeZ w (Function.update θ.1 v t) θ.2 e)) =
            fun _ => -log (edgeZ w θ.1 θ.2 e) := by
          ext t; simp only [edgeZ, update_sum_star, he, if_false]
        rw [hfn]; exact hasDerivAt_const (θ.1 v) _
    have hs := HasDerivAt.fun_sum (u := (univ : Finset (Edge m n))) fun e _ => hterm e
    have hsum_eq : ∑ e : Edge m n, (if e ∈ star v then pParam w θ.1 θ.2 e else 0) =
        ∑ e ∈ star v, pParam w θ.1 θ.2 e := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv hsum_eq
    simp [sum_neg_distrib]
  refine ((hlin.add hZ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by ring)
  dsimp only [Pi.add_apply]
  unfold dualLogLik
  ring

private lemma hasDerivAt_dualLogLik_beta (w : Network m n)
    {θ : (Node m n → ℝ) × (Node m n → ℝ)} (hθ : θ ∈ dualDom w) (v : Node m n) :
    HasDerivAt (fun t => dualLogLik w (θ.1, Function.update θ.2 v t))
      ((∑ e ∈ star v, pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e)) -
        excessStrength w v) (θ.2 v) := by
  have hlin : HasDerivAt
      (fun t => -(∑ u, (θ.1 u * degree w u + Function.update θ.2 v t u * excessStrength w u)))
      (-excessStrength w v) (θ.2 v) := by
    have hterm : ∀ u : Node m n, HasDerivAt
        (fun t => θ.1 u * degree w u + Function.update θ.2 v t u * excessStrength w u)
        (if u = v then excessStrength w v else 0) (θ.2 v) := by
      intro u
      by_cases hu : u = v
      · subst hu
        simpa [Function.update_self] using
          ((hasDerivAt_id (θ.2 u)).mul_const (excessStrength w u)).const_add (θ.1 u * degree w u)
      · simpa [Function.update_of_ne hu, hu] using
          hasDerivAt_const (θ.2 v) (θ.1 u * degree w u + θ.2 u * excessStrength w u)
    have hs := (HasDerivAt.fun_sum (u := (univ : Finset (Node m n))) fun u _ => hterm u).neg
    refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    simp [sum_ite_eq', mem_univ]
  have hZ : HasDerivAt
      (fun t => -(∑ e, log (edgeZ w θ.1 (Function.update θ.2 v t) e)))
      (∑ e ∈ star v, pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e)) (θ.2 v) := by
    have hterm : ∀ e : Edge m n, HasDerivAt
        (fun t => -log (edgeZ w θ.1 (Function.update θ.2 v t) e))
        (if e ∈ star v then pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e) else 0)
        (θ.2 v) := by
      intro e
      by_cases he : e ∈ star v
      · simp only [he, if_true]
        by_cases hu : forcedUnit w e
        · have hfn : (fun t => -log (edgeZ w θ.1 (Function.update θ.2 v t) e)) =
              fun _ => -log (edgeZ w θ.1 θ.2 e) := by
            ext t; simp [edgeZ, rParam, hu]
          rw [hfn]
          simpa [rParam, hu] using hasDerivAt_const (θ.2 v) (-log (edgeZ w θ.1 θ.2 e))
        · have h0 : ¬ forcedAbsent w e := fun ha => hu (forcedAbsent_imp_unit ha)
          let c := θ.2 (.inl e.1) + θ.2 (.inr e.2) - θ.2 v
          have hsum_eq : ∀ t, Function.update θ.2 v t (.inl e.1) +
              Function.update θ.2 v t (.inr e.2) = t + c := fun t => by
            rw [update_sum_star, if_pos he]
          have htc : θ.2 v + c = θ.2 (.inl e.1) + θ.2 (.inr e.2) := by ring
          let a := exp (-(θ.1 (.inl e.1) + θ.1 (.inr e.2)))
          let r := exp (-(θ.2 (.inl e.1) + θ.2 (.inr e.2)))
          have ha : 0 < a := exp_pos _
          have hr_lt : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (hθ e hu))
          have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
          have h1r' : 0 < 1 - exp (-(θ.2 v + c)) := by rw [htc]; exact h1r
          have hlin1 : HasDerivAt (fun t => -(t + c)) (-1) (θ.2 v) :=
            (((hasDerivAt_id (θ.2 v)).add_const c).neg.congr_of_eventuallyEq
              (Eventually.of_forall fun _ => rfl)).congr_deriv rfl
          have hexp : HasDerivAt (fun t => exp (-(t + c))) (-r) (θ.2 v) := by
            have hcomp := (hasDerivAt_exp (-(θ.2 v + c))).comp (θ.2 v) hlin1
            exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
              (by rw [htc]; simp [r])
          have hsub : HasDerivAt (fun t => 1 - exp (-(t + c))) r (θ.2 v) :=
            (hexp.const_sub 1).congr_deriv (by ring)
          by_cases h1 : forcedPresent w e
          · have hfn : (fun t => -log (edgeZ w θ.1 (Function.update θ.2 v t) e)) =ᶠ[𝓝 (θ.2 v)]
                fun t => (θ.1 (.inl e.1) + θ.1 (.inr e.2)) + log (1 - exp (-(t + c))) := by
              have hopen : IsOpen {t : ℝ | 0 < 1 - exp (-(t + c))} :=
                isOpen_lt continuous_const (by fun_prop)
              filter_upwards [hopen.mem_nhds h1r'] with t ht
              simp only [edgeZ, rParam, h0, h1, hu, if_false, if_true, hsum_eq]
              rw [log_div (exp_pos _).ne' ht.ne', log_exp]
              ring
            have hd := (hsub.log h1r'.ne').const_add (θ.1 (.inl e.1) + θ.1 (.inr e.2))
            refine (hd.congr_of_eventuallyEq hfn).congr_deriv ?_
            simp only [pParam, rParam, h0, h1, hu, if_false, if_true, one_mul, htc, r]
          · have hfn : (fun t => -log (edgeZ w θ.1 (Function.update θ.2 v t) e)) =
                fun t => -log (1 + a / (1 - exp (-(t + c)))) := by
              ext t; simp [edgeZ, rParam, h0, h1, hu, hsum_eq, a]
            rw [hfn]
            have hinv : HasDerivAt (fun t => a / (1 - exp (-(t + c))))
                (-(a * r) / (1 - r) ^ 2) (θ.2 v) := by
              have hd := (hasDerivAt_const (θ.2 v) a).div hsub h1r'.ne'
              refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
              rw [htc]; change (0 * (1 - r) - a * r) / (1 - r) ^ 2 = -(a * r) / (1 - r) ^ 2; ring
            have hadd := hinv.const_add 1
            have hpos : 0 < 1 + a / (1 - r) := by positivity
            have hpos' : 1 + a / (1 - exp (-(θ.2 v + c))) ≠ 0 := by rw [htc]; exact hpos.ne'
            have hlog := (hadd.log hpos').neg
            refine (hlog.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
            simp only [pParam, rParam, h0, h1, hu, if_false, htc]
            change -(-(a * r) / (1 - r) ^ 2 / (1 + a / (1 - r))) =
              a / (1 - r + a) * r / (1 - r)
            have hden : 1 - r + a ≠ 0 := by linarith
            field_simp [h1r.ne', hden, hpos.ne']
      · simp only [he, if_false]
        have hfn : (fun t => -log (edgeZ w θ.1 (Function.update θ.2 v t) e)) =
            fun _ => -log (edgeZ w θ.1 θ.2 e) := by
          ext t; simp only [edgeZ, rParam, update_sum_star, he, if_false]
        rw [hfn]; exact hasDerivAt_const (θ.2 v) _
    have hs := HasDerivAt.fun_sum (u := (univ : Finset (Edge m n))) fun e _ => hterm e
    have hsum_eq : ∑ e : Edge m n,
        (if e ∈ star v then pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e) else 0) =
        ∑ e ∈ star v, pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e) := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv hsum_eq
    simp [sum_neg_distrib]
  refine ((hlin.add hZ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by ring)
  dsimp only [Pi.add_apply]
  unfold dualLogLik
  ring

/-! Section 5: Gibbs representation, strict duality, uniqueness, and interior BiECM -/

private lemma sum_node_mul_star (c : Node m n → ℝ) (f : Edge m n → ℝ) :
    ∑ v : Node m n, c v * ∑ e ∈ star v, f e =
      ∑ e : Edge m n, (c (.inl e.1) + c (.inr e.2)) * f e := by
  rw [Fintype.sum_sum_type]
  have hL : ∑ i : Fin m, c (.inl i) * ∑ e ∈ star (.inl i), f e =
      ∑ e : Edge m n, c (.inl e.1) * f e := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_bij (fun e _ => e.2) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      simp only [OMA.S_mo_485351_c3.star, mem_filter, mem_univ, true_and] at ha hb
      exact Prod.ext (ha.trans hb.symm) hab
    · intro j _
      exact ⟨(i, j), by simp [OMA.S_mo_485351_c3.star], rfl⟩
    · intro e he
      simp only [OMA.S_mo_485351_c3.star, mem_filter, mem_univ, true_and] at he
      rw [← he]
  have hR : ∑ j : Fin n, c (.inr j) * ∑ e ∈ star (.inr j), f e =
      ∑ e : Edge m n, c (.inr e.2) * f e := by
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_bij (fun e _ => e.1) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      simp only [OMA.S_mo_485351_c3.star, mem_filter, mem_univ, true_and] at ha hb
      exact Prod.ext hab (ha.trans hb.symm)
    · intro i _
      exact ⟨(i, j), by simp [OMA.S_mo_485351_c3.star], rfl⟩
    · intro e he
      simp only [OMA.S_mo_485351_c3.star, mem_filter, mem_univ, true_and] at he
      rw [← he]
  rw [hL, hR, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

private lemma param_props {w : Network m n} {θ : (Node m n → ℝ) × (Node m n → ℝ)}
    (hθ : θ ∈ dualDom w) (e : Edge m n) :
    pParam w θ.1 θ.2 e ∈ Set.Icc (0 : ℝ) 1 ∧
    rParam w θ.2 e ∈ Set.Ico (0 : ℝ) 1 ∧
    0 < edgeZ w θ.1 θ.2 e ∧
    goodMoment (pParam w θ.1 θ.2 e)
      (pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e)) ∧
    ratio (pParam w θ.1 θ.2 e)
      (pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e)) = rParam w θ.2 e := by
  have hr : rParam w θ.2 e ∈ Set.Ico (0 : ℝ) 1 := by
    unfold rParam
    split_ifs with hu
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact ⟨(exp_pos _).le, exp_lt_one_iff.mpr (neg_neg_of_pos (hθ e hu))⟩
  have h1r : 0 < 1 - rParam w θ.2 e := sub_pos.mpr hr.2
  let a := exp (-(θ.1 (.inl e.1) + θ.1 (.inr e.2)))
  have ha : 0 < a := exp_pos _
  have hp : pParam w θ.1 θ.2 e ∈ Set.Icc (0 : ℝ) 1 := by
    unfold pParam
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(div_pos ha (by linarith)).le, (div_le_one (by linarith)).mpr (by linarith)⟩
  have hZ : 0 < edgeZ w θ.1 θ.2 e := by
    unfold edgeZ
    split_ifs
    · exact zero_lt_one
    · exact div_pos ha h1r
    · linarith [div_pos ha h1r]
  have ht_nonneg : 0 ≤ pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e) :=
    div_nonneg (mul_nonneg hp.1 hr.1) h1r.le
  have hgood : goodMoment (pParam w θ.1 θ.2 e)
      (pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e)) :=
    ⟨hp, ht_nonneg, fun hp0 => by simp [hp0]⟩
  have hrat : ratio (pParam w θ.1 θ.2 e)
      (pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e)) = rParam w θ.2 e := by
    by_cases h0 : forcedAbsent w e
    · have hu : forcedUnit w e := forcedAbsent_imp_unit h0
      simp [pParam, rParam, h0, hu, ratio]
    · have hp_pos : 0 < pParam w θ.1 θ.2 e := by
        unfold pParam
        split_ifs
        · exact zero_lt_one
        · exact div_pos ha (by linarith)
      unfold ratio
      field_simp [h1r.ne', hp_pos.ne']
      ring
  exact ⟨hp, hr, hZ, hgood, hrat⟩

private lemma sample_param_spec {w : Network m n} {θ : (Node m n → ℝ) × (Node m n → ℝ)}
    (hθ : θ ∈ dualDom w) :
    let P := sample (pParam w θ.1 θ.2) (rParam w θ.2)
    let x : Moments m n := fun e =>
      (pParam w θ.1 θ.2 e, pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e))
    law P ∧ realizes P x := by
  intro P x
  have hgood : ∀ e, goodMoment (x e).1 (x e).2 := fun e => (param_props hθ e).2.2.2.1
  have hdraw : draw x = P := by
    ext g
    simp only [draw, sample, P]
    exact prod_congr rfl fun e _ => by rw [(param_props hθ e).2.2.2.2]
  simpa [hdraw] using draw_spec hgood

private lemma gibbs_formula {w : Network m n} {θ : (Node m n → ℝ) × (Node m n → ℝ)}
    (hθ : θ ∈ dualDom w) (g : Network m n) :
    sample (pParam w θ.1 θ.2) (rParam w θ.2) g =
      if validSupport w g then
        exp (-(∑ v, (θ.1 v * degree g v + θ.2 v * excessStrength g v))) /
          ∏ e, edgeZ w θ.1 θ.2 e
      else 0 := by
  by_cases hsup : validSupport w g
  · rw [if_pos hsup]
    have hedge : ∀ e : Edge m n,
        edgeMass (pParam w θ.1 θ.2 e) (rParam w θ.2 e) (g e) =
          exp (-((θ.1 (.inl e.1) + θ.1 (.inr e.2)) * link (g e) +
            (θ.2 (.inl e.1) + θ.2 (.inr e.2)) * ((g e : ℝ) - link (g e)))) /
          edgeZ w θ.1 θ.2 e := by
      intro e
      let a := exp (-(θ.1 (.inl e.1) + θ.1 (.inr e.2)))
      let r := rParam w θ.2 e
      have h1r : 0 < 1 - r := sub_pos.mpr (param_props hθ e).2.1.2
      have ha : 0 < a := exp_pos _
      by_cases h0 : forcedAbsent w e
      · have hge : g e = 0 := hsup.1 e h0
        simp [hge, edgeMass, pParam, edgeZ, link, h0]
      · by_cases h1 : forcedPresent w e
        · have hge1 : 1 ≤ g e := hsup.2.1 e h1
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge1
          rw [hk]
          by_cases hu : forcedUnit w e
          · have hge_le : k + 1 ≤ 1 := hk ▸ hsup.2.2 e hu
            have hk0 : k = 0 := by omega
            subst hk0
            simp only [edgeMass, pParam, edgeZ, rParam, link, h0, h1, hu, if_false, if_true,
              one_ne_zero, pow_zero, mul_one, sub_zero, div_one,
              Nat.cast_one, zero_add, sub_self, mul_zero, add_zero]
            exact (div_self (exp_pos _).ne').symm
          · have hr_eq : r = exp (-(θ.2 (.inl e.1) + θ.2 (.inr e.2))) := by
              simp [r, rParam, hu]
            simp only [edgeMass, pParam, edgeZ, h0, h1, if_false, if_true, link,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, one_mul, Nat.cast_add, Nat.cast_one,
              add_sub_cancel_right]
            change (1 - r) * r ^ k =
              exp (-((θ.1 (.inl e.1) + θ.1 (.inr e.2)) * 1 +
                (θ.2 (.inl e.1) + θ.2 (.inr e.2)) * (k : ℝ))) / (a / (1 - r))
            have hexp_eq : exp (-((θ.1 (.inl e.1) + θ.1 (.inr e.2)) * 1 +
                (θ.2 (.inl e.1) + θ.2 (.inr e.2)) * (k : ℝ))) = a * r ^ k := by
              rw [hr_eq, ← exp_nat_mul, ← exp_add]
              congr 1; ring
            rw [hexp_eq]
            field_simp [ha.ne', h1r.ne']
        · by_cases hu : forcedUnit w e
          · have hge_le : g e ≤ 1 := hsup.2.2 e hu
            have hr0 : r = 0 := by simp [r, rParam, hu]
            cases hge : g e with
            | zero =>
              simp only [edgeMass, pParam, edgeZ, link, h0, h1, if_false, if_true,
                Nat.cast_zero, sub_self, mul_zero, add_zero, neg_zero, exp_zero]
              change 1 - a / (1 - r + a) = 1 / (1 + a / (1 - r))
              rw [hr0]
              have hden : 1 + a ≠ 0 := by linarith
              field_simp [hden]; ring
            | succ k =>
              have hk0 : k = 0 := by omega
              subst hk0
              simp only [edgeMass, pParam, edgeZ, link, h0, h1, if_false, Nat.succ_ne_zero,
                pow_zero, mul_one, Nat.cast_one, zero_add, sub_self, mul_zero, add_zero]
              change a / (1 - r + a) * (1 - r) = a / (1 + a / (1 - r))
              rw [hr0]
              have hden : 1 + a ≠ 0 := by linarith
              field_simp [hden]
          · have hr_eq : r = exp (-(θ.2 (.inl e.1) + θ.2 (.inr e.2))) := by
              simp [r, rParam, hu]
            cases hge : g e with
            | zero =>
              simp only [edgeMass, pParam, edgeZ, link, h0, h1, if_false, if_true,
                Nat.cast_zero, sub_self, mul_zero, add_zero, neg_zero, exp_zero]
              change 1 - a / (1 - r + a) = 1 / (1 + a / (1 - r))
              have hden1 : 1 - r + a ≠ 0 := by linarith
              have hden2 : 1 + a / (1 - r) ≠ 0 := by linarith [div_pos ha h1r]
              field_simp [h1r.ne', hden1, hden2]
              ring
            | succ k =>
              simp only [edgeMass, pParam, edgeZ, link, h0, h1, if_false, Nat.succ_ne_zero,
                Nat.cast_succ, add_sub_cancel_right]
              change a / (1 - r + a) * (1 - r) * r ^ k =
                exp (-((θ.1 (.inl e.1) + θ.1 (.inr e.2)) * 1 +
                  (θ.2 (.inl e.1) + θ.2 (.inr e.2)) * (k : ℝ))) / (1 + a / (1 - r))
              have hexp_eq : exp (-((θ.1 (.inl e.1) + θ.1 (.inr e.2)) * 1 +
                  (θ.2 (.inl e.1) + θ.2 (.inr e.2)) * (k : ℝ))) = a * r ^ k := by
                rw [hr_eq, ← exp_nat_mul, ← exp_add]
                congr 1; ring
              rw [hexp_eq]
              have hden1 : 1 - r + a ≠ 0 := by linarith
              have hden2 : 1 + a / (1 - r) ≠ 0 := by linarith [div_pos ha h1r]
              field_simp [h1r.ne', hden1, hden2]
    unfold sample
    simp_rw [hedge]
    rw [prod_div_distrib, ← exp_sum]
    congr 2
    rw [sum_neg_distrib]
    congr 1
    have h1 := sum_node_mul_star θ.1 (fun e => link (g e))
    have h2 := sum_node_mul_star θ.2 (fun e => (g e : ℝ) - link (g e))
    have hdeg : ∀ v, ∑ e ∈ star v, link (g e) = degree g v := fun _ => rfl
    have hexc : ∀ v, ∑ e ∈ star v, ((g e : ℝ) - link (g e)) = excessStrength g v := by
      intro v; simp [excessStrength, strength, degree, sum_sub_distrib]
    simp_rw [hdeg] at h1
    simp_rw [hexc] at h2
    rw [sum_add_distrib, ← h1, ← h2, ← sum_add_distrib]
  · rw [if_neg hsup]
    unfold sample
    have hex : ∃ e : Edge m n, edgeMass (pParam w θ.1 θ.2 e) (rParam w θ.2 e) (g e) = 0 := by
      by_cases h1 : ∃ e, forcedAbsent w e ∧ g e ≠ 0
      · obtain ⟨e, h0, hne⟩ := h1
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        exact ⟨e, by simp [hk, edgeMass, pParam, h0]⟩
      · by_cases h2 : ∃ e, forcedPresent w e ∧ g e = 0
        · obtain ⟨e, hp, h0⟩ := h2
          have hna : ¬ forcedAbsent w e := fun ha => forcedAbsent_not_present ha hp
          exact ⟨e, by simp [h0, edgeMass, pParam, hna, hp]⟩
        · have h3 : ∃ e, forcedUnit w e ∧ 1 < g e := by
            by_contra hall
            apply hsup
            refine ⟨fun e h0 => ?_, fun e hp => ?_, fun e hu => ?_⟩
            · by_contra hne; exact h1 ⟨e, h0, hne⟩
            · by_contra hlt
              exact h2 ⟨e, hp, by omega⟩
            · by_contra hgt
              exact hall ⟨e, hu, by omega⟩
          obtain ⟨e, hu, hgt⟩ := h3
          obtain ⟨k, hk⟩ : ∃ k, g e = k + 2 := ⟨g e - 2, by omega⟩
          exact ⟨e, by simp [hk, edgeMass, rParam, hu]⟩
    obtain ⟨e, he⟩ := hex
    exact prod_eq_zero (mem_univ e) he

private lemma validSupport_of_pos {w : Network m n} {Q : Network m n → ℝ}
    (hq : law Q) (hm : matchesConstraints w Q) {g : Network m n} (hg : 0 < Q g) :
    validSupport w g := by
  obtain ⟨y, hym, hyr⟩ := matches_imp_realizes hq hm
  have hyf : feasibleMoment w y := ⟨hym, legal hq hyr⟩
  refine ⟨fun e h0 => ?_, fun e h1 => ?_, fun e hu => ?_⟩
  · have hy0 : (y e).1 = 0 := h0 y hyf
    have hl := atom (fun b => mul_nonneg (hq.1 b) (link_bounds (b e)).1.1) (hyr e).1 g
    rw [hy0] at hl
    by_contra hne
    simp only [link, if_neg hne, mul_one] at hl
    linarith
  · have hy1 : (y e).1 = 1 := h1 y hyf
    have hs := hq.2.sub (hyr e).1
    have hl := atom (fun b => sub_nonneg.mpr
      (mul_le_of_le_one_right (hq.1 b) (link_bounds (b e)).1.2)) hs g
    rw [hy1, sub_self] at hl
    by_contra hlt
    have hge0 : g e = 0 := by omega
    simp only [hge0, link, if_true, mul_zero, sub_zero] at hl
    linarith
  · have hyu : (y e).2 = 0 := hu y hyf
    have hl := atom (fun b => mul_nonneg (hq.1 b)
      (sub_nonneg.mpr (link_bounds (b e)).2)) (excess hyr e) g
    rw [hyu] at hl
    by_contra hgt
    have hge2 : 2 ≤ g e := by omega
    have hlink : link (g e) = 1 := by simp [link, show g e ≠ 0 by omega]
    rw [hlink] at hl
    have hpos : (0 : ℝ) < (g e : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (g e : ℝ) := by exact_mod_cast hge2
      linarith
    linarith [mul_pos hg hpos]

private lemma cross_dual {w : Network m n} {θ : (Node m n → ℝ) × (Node m n → ℝ)}
    (hθ : θ ∈ dualDom w) {Q : Network m n → ℝ} (hq : law Q) (hm : matchesConstraints w Q) :
    HasSum (fun g => -Q g * log (sample (pParam w θ.1 θ.2) (rParam w θ.2) g))
      (-dualLogLik w θ) := by
  have hZpos : ∀ e, 0 < edgeZ w θ.1 θ.2 e := fun e => (param_props hθ e).2.2.1
  have hprodZ : 0 < ∏ e, edgeZ w θ.1 θ.2 e := prod_pos fun e _ => hZpos e
  have hv_sum : ∀ v : Node m n,
      HasSum (fun g => Q g * (θ.1 v * degree g v + θ.2 v * excessStrength g v))
        (θ.1 v * degree w v + θ.2 v * excessStrength w v) := by
    intro v
    have hdeg : HasSum (fun g => Q g * (θ.1 v * degree g v)) (θ.1 v * degree w v) :=
      ((hm v).1.mul_left (θ.1 v)).congr_fun fun g => by ring
    have hexc_raw : HasSum (fun g => Q g * excessStrength g v) (excessStrength w v) := by
      simpa only [excessStrength, mul_sub] using (hm v).2.sub (hm v).1
    have hexc : HasSum (fun g => Q g * (θ.2 v * excessStrength g v)) (θ.2 v * excessStrength w v) :=
      (hexc_raw.mul_left (θ.2 v)).congr_fun fun g => by ring
    exact (hdeg.add hexc).congr_fun fun g => by ring
  have h1 := hasSum_sum (s := univ) (fun v _ => hv_sum v)
  have h2 : HasSum (fun g => Q g * ∑ e, log (edgeZ w θ.1 θ.2 e))
      (1 * ∑ e, log (edgeZ w θ.1 θ.2 e)) :=
    hq.2.mul_right (∑ e, log (edgeZ w θ.1 θ.2 e))
  have htot := h1.add h2
  have hval : (∑ v, (θ.1 v * degree w v + θ.2 v * excessStrength w v)) +
      1 * ∑ e, log (edgeZ w θ.1 θ.2 e) = -dualLogLik w θ := by
    unfold dualLogLik; ring
  rw [hval] at htot
  refine htot.congr_fun fun g => ?_
  rcases (hq.1 g).eq_or_lt with hg0 | hgpos
  · simp [← hg0]
  · have hsup := validSupport_of_pos hq hm hgpos
    rw [gibbs_formula hθ g, if_pos hsup,
      log_div (exp_pos _).ne' hprodZ.ne', log_exp, log_prod (fun e _ => (hZpos e).ne')]
    rw [← mul_sum]
    ring

private lemma entropy_dual_bound {w : Network m n} {θ : (Node m n → ℝ) × (Node m n → ℝ)}
    (hθ : θ ∈ dualDom w) {Q : Network m n → ℝ} (hq : law Q) (hm : matchesConstraints w Q) :
    ∃ K : ℝ, HasSum (fun g => negMulLog (Q g)) K ∧
      K ≤ -dualLogLik w θ ∧
      (K = -dualLogLik w θ ↔ Q = sample (pParam w θ.1 θ.2) (rParam w θ.2)) := by
  let P := sample (pParam w θ.1 θ.2) (rParam w θ.2)
  have hp : law P := (sample_param_spec hθ).1
  have hZpos : 0 < ∏ e, edgeZ w θ.1 θ.2 e := prod_pos fun e _ => (param_props hθ e).2.2.1
  have hpos_imp : ∀ g, 0 < Q g → 0 < P g := by
    intro g hg
    have hsup := validSupport_of_pos hq hm hg
    change 0 < sample (pParam w θ.1 θ.2) (rParam w θ.2) g
    rw [gibbs_formula hθ g, if_pos hsup]
    exact div_pos (exp_pos _) hZpos
  have hcross := cross_dual hθ hq hm
  have hbound : HasSum (fun g => -Q g * log (P g) + (P g - Q g)) (-dualLogLik w θ) := by
    simpa only [sub_self, add_zero] using hcross.add (hp.2.sub hq.2)
  have hle_pt : ∀ g, negMulLog (Q g) ≤ -Q g * log (P g) + (P g - Q g) :=
    fun g => gibbs (hq.1 g) (hp.1 g) (hpos_imp g)
  have hsum : Summable (fun g => negMulLog (Q g)) :=
    Summable.of_nonneg_of_le
      (fun g => negMulLog_nonneg (hq.1 g) (atom hq.1 hq.2 g)) hle_pt hbound.summable
  refine ⟨_, hsum.hasSum, hasSum_le hle_pt hsum.hasSum hbound, ⟨fun heq => ?_, fun hQP => ?_⟩⟩
  · have hdiff := hbound.sub hsum.hasSum
    rw [heq, sub_self] at hdiff
    have hnn : ∀ g, 0 ≤ (-Q g * log (P g) + (P g - Q g)) - negMulLog (Q g) :=
      fun g => sub_nonneg.mpr (hle_pt g)
    ext g
    have h0 : (-Q g * log (P g) + (P g - Q g)) - negMulLog (Q g) = 0 :=
      le_antisymm (atom hnn hdiff g) (hnn g)
    exact ((gibbs_strict (hq.1 g) (hp.1 g) (hpos_imp g)).2).mp (by linarith)
  · subst hQP
    exact hsum.hasSum.unique (by
      simpa only [negMulLog_def] using hcross)

private lemma saddlePoint_iff_matches {w : Network m n} {θ : (Node m n → ℝ) × (Node m n → ℝ)}
    (hθ : θ ∈ dualDom w) :
    saddlePoint w θ.1 θ.2 ↔ matchesConstraints w (sample (pParam w θ.1 θ.2) (rParam w θ.2)) := by
  let P := sample (pParam w θ.1 θ.2) (rParam w θ.2)
  let x : Moments m n := fun e =>
    (pParam w θ.1 θ.2 e, pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e))
  have hspec := sample_param_spec hθ
  have hsum_eq : ∀ e : Edge m n, (x e).1 + (x e).2 = pParam w θ.1 θ.2 e / (1 - rParam w θ.2 e) := by
    intro e
    have h1r : 1 - rParam w θ.2 e ≠ 0 := (sub_pos.mpr (param_props hθ e).2.1.2).ne'
    simp only [x]
    field_simp [h1r]
    ring
  constructor
  · intro hs
    refine realizes_imp_matches (x := x) (fun v => ⟨(hs v).1, ?_⟩) hspec.2
    simp_rw [hsum_eq]
    exact (hs v).2
  · intro hm v
    have h1 := hasSum_sum (s := star v) (fun e _ => (hspec.2 e).1)
    have h1' : HasSum (fun g => P g * degree g v) (∑ e ∈ star v, (x e).1) :=
      h1.congr_fun fun g => by simp only [P, degree, mul_sum]
    have h2 := hasSum_sum (s := star v) (fun e _ => (hspec.2 e).2)
    have h2' : HasSum (fun g => P g * strength g v) (∑ e ∈ star v, ((x e).1 + (x e).2)) :=
      h2.congr_fun fun g => by simp only [P, strength, mul_sum]
    refine ⟨h1'.unique (hm v).1, ?_⟩
    simp_rw [← hsum_eq]
    exact h2'.unique (hm v).2

end OMA.P_mo_485351_c3

open OMA.P_mo_485351_c3

theorem OMA.solution : type_of% @OMA.S_mo_485351_c3.main := by
  intro m n w
  refine ⟨dualDom_isOpen w, dualDom_convex w, concaveOn_dualLogLik w,
    fun θ hθ v => ⟨hasDerivAt_dualLogLik_alpha w hθ v, hasDerivAt_dualLogLik_beta w hθ v⟩, ?_⟩
  obtain ⟨α, β, x, hdom, hfeas, hp_eq, hr_eq⟩ := exists_multipliers w
  let P := sample (pParam w α β) (rParam w β)
  let H := -dualLogLik w (α, β)
  have hspec := sample_param_spec hdom
  have hx_eq : ∀ e : Edge m n,
      pParam w α β e / (1 - rParam w β e) = (x e).1 + (x e).2 := by
    intro e
    rw [hp_eq e, hr_eq e]
    have h1r : 1 - ratio (x e).1 (x e).2 ≠ 0 := (sub_pos.mpr (ratio_props (hfeas.2 e)).1.2).ne'
    have heq := (ratio_props (hfeas.2 e)).2
    have : (x e).1 + (x e).1 * ratio (x e).1 (x e).2 / (1 - ratio (x e).1 (x e).2) =
        (x e).1 / (1 - ratio (x e).1 (x e).2) := by
      field_simp [h1r]; ring
    linarith
  have hsaddle : saddlePoint w α β := by
    intro v
    constructor
    · simp_rw [hp_eq]; exact (hfeas.1 v).1
    · simp_rw [hx_eq]; exact (hfeas.1 v).2
  have hmatches : matchesConstraints w P := (saddlePoint_iff_matches hdom).mp hsaddle
  have hP_ent : HasSum (fun g => negMulLog (P g)) H := by
    simpa only [negMulLog_def] using cross_dual hdom hspec.1 hmatches
  refine ⟨α, β, hdom, hsaddle,
    fun e => ⟨(param_props hdom e).1, (param_props hdom e).2.1⟩,
    fun g => gibbs_formula hdom g,
    hspec.1, hmatches, hP_ent, ?_, ?_, ?_⟩
  · intro Q hq hm
    obtain ⟨K, hK, hle, heq_iff⟩ := entropy_dual_bound hdom hq hm
    refine ⟨K, hK, hle, heq_iff, fun θ hθ => ?_⟩
    obtain ⟨K', hK', hle', _⟩ := entropy_dual_bound hθ hq hm
    rw [hK.unique hK']
    exact hle'
  · intro θ hθ
    constructor
    · constructor
      · intro hs_θ
        rw [isMaxOn_iff]
        intro θ' hθ'
        have hm_θ := (saddlePoint_iff_matches hθ).mp hs_θ
        have hspec_θ := sample_param_spec hθ
        obtain ⟨K1, hK1, _, heq1⟩ := entropy_dual_bound hθ hspec_θ.1 hm_θ
        have hK1_eq : K1 = -dualLogLik w θ := heq1.mpr rfl
        obtain ⟨K2, hK2, hle2, _⟩ := entropy_dual_bound hθ' hspec_θ.1 hm_θ
        rw [hK1.unique hK2] at hK1_eq
        linarith
      · intro hmax
        have hle1 : dualLogLik w (α, β) ≤ dualLogLik w θ := isMaxOn_iff.mp hmax (α, β) hdom
        obtain ⟨K, hK, hle2, heq2⟩ := entropy_dual_bound hθ hspec.1 hmatches
        have hKH : K = H := hK.unique hP_ent
        have heq_val : K = -dualLogLik w θ := le_antisymm hle2 (by linarith)
        have hPeq : P = sample (pParam w θ.1 θ.2) (rParam w θ.2) := heq2.mp heq_val
        exact (saddlePoint_iff_matches hθ).mpr (hPeq ▸ hmatches)
    · constructor
      · intro hs_θ
        have hm_θ := (saddlePoint_iff_matches hθ).mp hs_θ
        have hspec_θ := sample_param_spec hθ
        obtain ⟨K1, hK1, hle1, heq1⟩ := entropy_dual_bound hdom hspec_θ.1 hm_θ
        obtain ⟨K2, hK2, _, heq2⟩ := entropy_dual_bound hθ hspec_θ.1 hm_θ
        have hK12 : K1 = K2 := hK1.unique hK2
        have hK2_eq : K2 = -dualLogLik w θ := heq2.mpr rfl
        obtain ⟨K3, hK3, hle3, _⟩ := entropy_dual_bound hθ hspec.1 hmatches
        have hK3H : K3 = H := hK3.unique hP_ent
        exact heq1.mp (le_antisymm hle1 (by linarith))
      · intro hPeq
        exact (saddlePoint_iff_matches hθ).mpr (hPeq.symm ▸ hmatches)
  · intro hint
    obtain ⟨x₀, hm₀, hstrict₀⟩ := hint
    have hf₀ : feasibleMoment w x₀ :=
      ⟨hm₀, fun e => ⟨⟨(hstrict₀ e).1.1.le, (hstrict₀ e).1.2.le⟩, (hstrict₀ e).2.le,
        fun hp0 => by linarith [(hstrict₀ e).1.1]⟩⟩
    have hna : ∀ e, ¬ forcedAbsent w e := fun e h => by linarith [h x₀ hf₀, (hstrict₀ e).1.1]
    have hnp : ∀ e, ¬ forcedPresent w e := fun e h => by linarith [h x₀ hf₀, (hstrict₀ e).1.2]
    have hnu : ∀ e, ¬ forcedUnit w e := fun e h => by linarith [h x₀ hf₀, (hstrict₀ e).2]
    let xf : Fin m → ℝ := fun i => exp (-(α (.inl i) - β (.inl i)))
    let yf : Fin m → ℝ := fun i => exp (-β (.inl i))
    let uf : Fin n → ℝ := fun j => exp (-(α (.inr j) - β (.inr j)))
    let vf : Fin n → ℝ := fun j => exp (-β (.inr j))
    have hprod_y : ∀ i j, yf i * vf j = exp (-(β (.inl i) + β (.inr j))) := by
      intro i j; simp only [yf, vf, ← exp_add]; congr 1; ring
    have hprod_xy : ∀ i j, xf i * uf j * yf i * vf j = exp (-(α (.inl i) + α (.inr j))) := by
      intro i j; simp only [xf, uf, yf, vf, ← exp_add]; congr 1; ring
    have hr_int : ∀ i j, rParam w β (i, j) = yf i * vf j := by
      intro i j; simp [rParam, hnu (i, j), hprod_y i j]
    have hp_int : ∀ i j, pParam w α β (i, j) =
        (xf i * uf j * yf i * vf j) / (1 - yf i * vf j + xf i * uf j * yf i * vf j) := by
      intro i j
      simp only [pParam, hna (i, j), hnp (i, j), if_false, hr_int i j, hprod_xy i j]
    refine ⟨xf, yf, uf, vf,
      fun i => ⟨exp_pos _, exp_pos _⟩,
      fun j => ⟨exp_pos _, exp_pos _⟩,
      fun i j => by rw [hprod_y]; exact exp_lt_one_iff.mpr (neg_neg_of_pos (hdom (i, j) (hnu (i, j)))),
      fun i j => ⟨hr_int i j, hp_int i j⟩,
      fun i => ?_, fun j => ?_⟩
    · have hstar_inl : ∀ (F : Edge m n → ℝ), ∑ e ∈ star (.inl i), F e = ∑ j : Fin n, F (i, j) := by
        intro F
        refine sum_bij (fun e _ => e.2) (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro a ha b hb hab
          simp only [OMA.S_mo_485351_c3.star, mem_filter, mem_univ, true_and] at ha hb
          exact Prod.ext (ha.trans hb.symm) hab
        · intro j _; exact ⟨(i, j), by simp [OMA.S_mo_485351_c3.star], rfl⟩
        · intro e he
          simp only [OMA.S_mo_485351_c3.star, mem_filter, mem_univ, true_and] at he
          rw [← he]
      refine ⟨?_, ?_⟩
      · rw [← (hsaddle (.inl i)).1, hstar_inl]
        exact sum_congr rfl fun j _ => (hp_int i j).symm
      · rw [← (hsaddle (.inl i)).2, hstar_inl]
        refine sum_congr rfl fun j _ => ?_
        rw [hp_int i j, hr_int i j, div_div, mul_comm (1 - yf i * vf j + xf i * uf j * yf i * vf j)]
    · have hstar_inr : ∀ (F : Edge m n → ℝ), ∑ e ∈ star (.inr j), F e = ∑ i : Fin m, F (i, j) := by
        intro F
        refine sum_bij (fun e _ => e.1) (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro a ha b hb hab
          simp only [OMA.S_mo_485351_c3.star, mem_filter, mem_univ, true_and] at ha hb
          exact Prod.ext hab (ha.trans hb.symm)
        · intro i _; exact ⟨(i, j), by simp [OMA.S_mo_485351_c3.star], rfl⟩
        · intro e he
          simp only [OMA.S_mo_485351_c3.star, mem_filter, mem_univ, true_and] at he
          rw [← he]
      refine ⟨?_, ?_⟩
      · rw [← (hsaddle (.inr j)).1, hstar_inr]
        exact sum_congr rfl fun i _ => (hp_int i j).symm
      · rw [← (hsaddle (.inr j)).2, hstar_inr]
        refine sum_congr rfl fun i _ => ?_
        rw [hp_int i j, hr_int i j, div_div, mul_comm (1 - yf i * vf j + xf i * uf j * yf i * vf j)]

end
