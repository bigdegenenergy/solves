import OMAStatements.S_mo_164353_c3

/-!
The midpoint shift and separate comparison with each one-sided bound follow
mo-164353-c2. On [a, b], repeated applications of Rolle's theorem and the mean
value theorem to the Lagrange interpolation remainder yield the explicit
first-derivative bound `slope`, after which the explicit grid and finite
lattice search certify the shifted one-sided polynomial bounds.
-/

namespace OMA.P_mo_164353_c3

open Polynomial OMA.S_mo_164353_c3

private theorem node_mem {a b : ℝ} (hab : a ≤ b) {n i : ℕ} (hi : i ≤ n) :
    node a b n i ∈ Set.Icc a b := by
  have h0 : 0 ≤ (i : ℝ) / n := by positivity
  have h1 : (i : ℝ) / n ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr (by exact_mod_cast hi)
  refine ⟨le_add_of_nonneg_right (mul_nonneg h0 (sub_nonneg.mpr hab)), ?_⟩
  unfold node
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)]

private theorem anchor_strictMono {a b : ℝ} (hab : a < b) (d : ℕ) :
    StrictMono (anchor a b d) := by
  intro i j hij
  have hD : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hn : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  unfold anchor node
  have hlt : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  have hdiv : ((i : ℕ) : ℝ) / (d + 1 : ℕ) < ((j : ℕ) : ℝ) / (d + 1 : ℕ) :=
    div_lt_div_of_pos_right hlt hn
  linarith [mul_lt_mul_of_pos_right hdiv hD]

private theorem anchor_injective {a b : ℝ} (hab : a < b) (d : ℕ) :
    Function.Injective (anchor a b d) :=
  (anchor_strictMono hab d).injective

private theorem near_node {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ i : Fin (n + 1), |x - node a b n i| ≤ (b - a) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD := sub_pos.mpr hab
  let t := (x - a) / (b - a) * (n : ℝ)
  have ht : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hD.le) hn'.le
  have htt : t ≤ (n : ℝ) := by
    have h := (div_le_one hD).mpr (sub_le_sub_right hx.2 a)
    simpa [t] using mul_le_mul_of_nonneg_right h hn'.le
  let i : Fin (n + 1) := ⟨⌊t⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le htt)⟩
  have hlow : (i : ℕ) ≤ t := Nat.floor_le ht
  have hhigh : t < (i : ℕ) + (1 : ℝ) := Nat.lt_floor_add_one t
  have heq : x - node a b n i = (t - (i : ℕ)) * ((b - a) / n) := by
    dsimp [node, t]
    field_simp
    ring
  have hδ : 0 ≤ (b - a) / n := by positivity
  refine ⟨i, ?_⟩
  rw [heq, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hlow) hδ)]
  simpa using mul_le_mul_of_nonneg_right (show t - (i : ℕ) ≤ (1 : ℝ) by linarith) hδ

private theorem bound_nonneg {R : ℝ} (hR : 0 ≤ R) (p : ℝ[X]) :
    0 ≤ valueBound R p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR _)

private theorem eval_le_valueBound {R x : ℝ} (hx : |x| ≤ R) (p : ℝ[X]) :
    |p.eval x| ≤ valueBound R p := by
  rw [eval_eq_sum_range, valueBound]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)

private theorem abs_le_radius {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    |x| ≤ radius a b := by
  apply abs_le.mpr
  have ha : |a| ≤ radius a b := le_max_left _ _
  have hb : |b| ≤ radius a b := le_max_right _ _
  have h₁ := (abs_le.mp ha).1
  have h₂ := (abs_le.mp hb).2
  exact ⟨h₁.trans hx.1, hx.2.trans h₂⟩

private theorem radius_nonneg (a b : ℝ) : 0 ≤ radius a b :=
  (abs_nonneg a).trans (le_max_left _ _)

private theorem basisBound_nonneg (a b : ℝ) (d : ℕ) : 0 ≤ basisBound a b d :=
  Finset.sum_nonneg fun _ _ => bound_nonneg (radius_nonneg a b) _

private theorem derivativeBound_nonneg (a b : ℝ) (d : ℕ) : 0 ≤ derivativeBound a b d :=
  Finset.sum_nonneg fun _ _ => bound_nonneg (radius_nonneg a b) _

private theorem basis_lipschitz {a b x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    {d : ℕ} (i : Fin (d + 1)) :
    |(basis a b d i).eval y - (basis a b d i).eval x| ≤
      valueBound (radius a b) (basis a b d i).derivative * |y - x| := by
  let p := basis a b d i
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => p.differentiable z)
      (fun z hz => by
        rw [Real.norm_eq_abs, p.deriv]
        exact eval_le_valueBound (abs_le_radius hz) _) hx hy

private theorem poly_degree {a b : ℝ} (hab : a < b) (d : ℕ) (v : Fin (d + 1) → ℝ) :
    (poly a b d v).natDegree ≤ d := by
  apply natDegree_le_iff_degree_le.mpr
  simpa [poly] using
    Lagrange.degree_interpolate_le (s := Finset.univ) v (anchor_injective hab d).injOn

private theorem poly_rep {a b : ℝ} (hab : a < b) {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    p = poly a b d (fun i => p.eval (anchor a b d i)) := by
  apply Lagrange.eq_interpolate (anchor_injective hab d).injOn
  have h := natDegree_le_iff_degree_le.mp hp
  refine h.trans_lt ?_
  rw [Finset.card_univ, Fintype.card_fin]
  exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)

private theorem poly_eval (a b : ℝ) (d : ℕ) (v : Fin (d + 1) → ℝ) (x : ℝ) :
    (poly a b d v).eval x = ∑ i, v i * (basis a b d i).eval x := by
  simp [poly, basis, Lagrange.interpolate_apply, eval_finsetSum, eval_mul]

private theorem poly_lipschitz {a b x y A : ℝ} {d : ℕ} {v : Fin (d + 1) → ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hv : ∀ i, |v i| ≤ A) :
    |(poly a b d v).eval y - (poly a b d v).eval x| ≤
      (A * derivativeBound a b d) * |y - x| := by
  rw [poly_eval, poly_eval, ← Finset.sum_sub_distrib, derivativeBound, Finset.mul_sum,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  have h := basis_lipschitz hx hy i
  exact mul_le_mul (hv i) h (abs_nonneg _) ((abs_nonneg _).trans (hv i))

private theorem poly_close {a b x η : ℝ} {d : ℕ} {v w : Fin (d + 1) → ℝ}
    (hx : x ∈ Set.Icc a b) (hv : ∀ i, |v i - w i| ≤ η) :
    |(poly a b d v).eval x - (poly a b d w).eval x| ≤ η * basisBound a b d := by
  rw [poly_eval, poly_eval, ← Finset.sum_sub_distrib, basisBound, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul (hv i) (eval_le_valueBound (abs_le_radius hx) _)
    (abs_nonneg _) ((abs_nonneg _).trans (hv i))

private theorem poly_contDiff (P : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [eval_add] using hp.add hq
  | monomial m c => simpa [eval_monomial] using contDiff_const.mul (contDiff_id.pow m)

private theorem mvt_icc {h : ℝ → ℝ} {a b C : ℝ}
    (hd : DifferentiableOn ℝ h (Set.Icc a b))
    (hC : ∀ z ∈ Set.Icc a b, |derivWithin h (Set.Icc a b) z| ≤ C) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |h y - h x| ≤ C * |y - x| := by
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le hd
      (fun z hz => by simpa only [Real.norm_eq_abs] using hC z hz) hx hy

private theorem poly_iteratedDerivWithin {a b : ℝ} (hab : a < b) (m : ℕ) (P : ℝ[X]) :
    ∀ x ∈ Set.Icc a b,
      iteratedDerivWithin m (fun t => P.eval t) (Set.Icc a b) x =
        (Polynomial.derivative^[m] P).eval x := by
  induction m generalizing P with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    rw [iteratedDerivWithin_succ]
    have hcongr : Set.EqOn (iteratedDerivWithin m (fun t => P.eval t) (Set.Icc a b))
        (fun t => (Polynomial.derivative^[m] P).eval t) (Set.Icc a b) :=
      fun t ht => ih P t ht
    rw [derivWithin_congr hcongr (hcongr hx)]
    have hda : HasDerivWithinAt (fun t => (Polynomial.derivative^[m] P).eval t)
        ((Polynomial.derivative^[m] P).derivative.eval x) (Set.Icc a b) x :=
      (Polynomial.hasDerivAt _ x).hasDerivWithinAt
    rw [hda.derivWithin (uniqueDiffOn_Icc hab x hx), Function.iterate_succ_apply']

private theorem rolle_iterated {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} {k : ℕ}
    (hg : ContDiffOn ℝ (k + 1) g (Set.Icc a b))
    (z : Fin (k + 1) → ℝ) (hz_mem : ∀ i, z i ∈ Set.Icc a b)
    (hz_mono : StrictMono z) (hz_zero : ∀ i, g (z i) = 0) :
    ∀ r ≤ k, ∃ w : Fin (k + 1 - r) → ℝ,
      (∀ i, w i ∈ Set.Icc a b) ∧ StrictMono w ∧
      ∀ i, iteratedDerivWithin r g (Set.Icc a b) (w i) = 0 := by
  intro r hr
  induction r with
  | zero =>
    refine ⟨z, hz_mem, hz_mono, fun i => ?_⟩
    simpa using hz_zero i
  | succ r ih =>
    obtain ⟨w, hw_mem, hw_mono, hw_zero⟩ := ih (Nat.le_of_succ_le hr)
    let h := iteratedDerivWithin r g (Set.Icc a b)
    have hdiff : DifferentiableOn ℝ h (Set.Icc a b) :=
      hg.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast Nat.lt_succ_of_le (Nat.le_of_succ_le hr))
        (uniqueDiffOn_Icc hab)
    have hstep : ∀ i : Fin (k + 1 - (r + 1)),
        ∃ c ∈ Set.Ioo (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩),
          iteratedDerivWithin (r + 1) g (Set.Icc a b) c = 0 := by
      intro i
      let i0 : Fin (k + 1 - r) := ⟨i.1, by omega⟩
      let i1 : Fin (k + 1 - r) := ⟨i.1 + 1, by omega⟩
      have hlt : w i0 < w i1 := hw_mono (show i0 < i1 from Nat.lt_succ_self i.1)
      have hsub : Set.Icc (w i0) (w i1) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hw_mem i0).1 (hw_mem i1).2
      have hcont : ContinuousOn h (Set.Icc (w i0) (w i1)) :=
        hdiff.continuousOn.mono hsub
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hlt hcont
        (by dsimp only [h]; rw [hw_zero i0, hw_zero i1])
      have hcoo : c ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_lt (hw_mem i0).1 hc.1, lt_of_lt_of_le hc.2 (hw_mem i1).2⟩
      refine ⟨c, hc, ?_⟩
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hcoo.1 hcoo.2)]
      exact hderiv
    choose w' hw'_mem hw'_zero using hstep
    refine ⟨w', ?_, ?_, hw'_zero⟩
    · intro i
      have h1 := hw_mem ⟨i.1, by omega⟩
      have h2 := hw_mem ⟨i.1 + 1, by omega⟩
      exact ⟨le_trans h1.1 (le_of_lt (hw'_mem i).1), le_trans (le_of_lt (hw'_mem i).2) h2.2⟩
    · intro i j hij
      have h1 : w' i < w ⟨i.1 + 1, by omega⟩ := (hw'_mem i).2
      have h2 : w ⟨i.1 + 1, by omega⟩ ≤ w ⟨j.1, by omega⟩ :=
        hw_mono.monotone (show (⟨i.1 + 1, by omega⟩ : Fin (k + 1 - r)) ≤ ⟨j.1, by omega⟩ by
          change i.1 + 1 ≤ j.1; omega)
      have h3 : w ⟨j.1, by omega⟩ < w' j := (hw'_mem j).1
      linarith

private theorem slope_spec {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (k : ℕ)
    (hf : ContDiffOn ℝ (k + 1) f (Set.Icc a b)) (hM : 0 ≤ M)
    (hM' : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin (k + 1) f (Set.Icc a b) x| ≤ M) :
    0 ≤ slope f a b k M ∧
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f y - f x| ≤ slope f a b k M * |y - x| := by
  let P := poly a b k (fun i => f (anchor a b k i))
  let g : ℝ → ℝ := fun x => f x - P.eval x
  have hPdeg : P.natDegree ≤ k := poly_degree hab k _
  have hPcont : ContDiffOn ℝ (k + 1) (fun x => P.eval x) (Set.Icc a b) :=
    (poly_contDiff P (k + 1)).contDiffOn
  have hg : ContDiffOn ℝ (k + 1) g (Set.Icc a b) := hf.sub hPcont
  have hg_top : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin (k + 1) g (Set.Icc a b) x| ≤ M := by
    intro x hx
    have hsub := iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hab) (hf x hx) (hPcont x hx)
    have hP0 : iteratedDerivWithin (k + 1) (fun t => P.eval t) (Set.Icc a b) x = 0 := by
      rw [poly_iteratedDerivWithin hab (k + 1) P x hx,
        Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hPdeg), eval_zero]
    change |iteratedDerivWithin (k + 1) (f - fun t => P.eval t) (Set.Icc a b) x| ≤ M
    rw [hsub, hP0, sub_zero]
    exact hM' x hx
  have hzero : ∀ r ≤ k, ∃ ξ ∈ Set.Icc a b, iteratedDerivWithin r g (Set.Icc a b) ξ = 0 := by
    have hroots := rolle_iterated hab hg (anchor a b k)
      (fun i => node_mem hab.le (Nat.le_of_lt i.isLt))
      (anchor_strictMono hab k)
      (fun i => by
        change f (anchor a b k i) - P.eval (anchor a b k i) = 0
        dsimp only [P, poly]
        rw [Lagrange.eval_interpolate_at_node _ (anchor_injective hab k).injOn (Finset.mem_univ i),
          sub_self])
    intro r hr
    obtain ⟨w, hw_mem, _, hw_zero⟩ := hroots r hr
    let i0 : Fin (k + 1 - r) := ⟨0, by omega⟩
    exact ⟨w i0, hw_mem i0, hw_zero i0⟩
  have hdesc : ∀ j ≤ k, ∀ x ∈ Set.Icc a b,
      |iteratedDerivWithin (k + 1 - j) g (Set.Icc a b) x| ≤ (b - a) ^ j * M := by
    intro j hj
    induction j with
    | zero =>
      intro x hx
      simpa using hg_top x hx
    | succ j ih =>
      intro x hx
      let r := k + 1 - (j + 1)
      have hr : r ≤ k := by omega
      have hrs : r + 1 = k + 1 - j := by omega
      have hdiff : DifferentiableOn ℝ (iteratedDerivWithin r g (Set.Icc a b)) (Set.Icc a b) :=
        hg.differentiableOn_iteratedDerivWithin
          (by exact_mod_cast (show r < k + 1 by omega)) (uniqueDiffOn_Icc hab)
      have hbound_r : ∀ z ∈ Set.Icc a b,
          |derivWithin (iteratedDerivWithin r g (Set.Icc a b)) (Set.Icc a b) z| ≤
            (b - a) ^ j * M := by
        intro z hz
        rw [← iteratedDerivWithin_succ, hrs]
        exact ih (Nat.le_of_succ_le hj) z hz
      obtain ⟨ξ, hξ_mem, hξ_zero⟩ := hzero r hr
      have hmvt := mvt_icc hdiff hbound_r ξ hξ_mem x hx
      rw [hξ_zero, sub_zero] at hmvt
      have hdist : |x - ξ| ≤ b - a :=
        abs_le.mpr ⟨by linarith [hx.1, hξ_mem.2], by linarith [hx.2, hξ_mem.1]⟩
      have hC0 : 0 ≤ (b - a) ^ j * M := mul_nonneg (pow_nonneg (sub_nonneg.mpr hab.le) j) hM
      calc |iteratedDerivWithin r g (Set.Icc a b) x|
          ≤ ((b - a) ^ j * M) * |x - ξ| := hmvt
        _ ≤ ((b - a) ^ j * M) * (b - a) := mul_le_mul_of_nonneg_left hdist hC0
        _ = (b - a) ^ (j + 1) * M := by rw [pow_succ]; ring
  have hg1 : ∀ x ∈ Set.Icc a b, |derivWithin g (Set.Icc a b) x| ≤ (b - a) ^ k * M := by
    intro x hx
    have h := hdesc k le_rfl x hx
    have hsub : k + 1 - k = 1 := by omega
    rw [hsub, iteratedDerivWithin_one] at h
    exact h
  have hfdiff : DifferentiableOn ℝ f (Set.Icc a b) := by
    have h := hf.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast Nat.succ_pos k) (uniqueDiffOn_Icc hab)
    simpa [iteratedDerivWithin_zero] using h
  have hfderiv : ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| ≤ slope f a b k M := by
    intro x hx
    have hdg : derivWithin g (Set.Icc a b) x =
        derivWithin f (Set.Icc a b) x - P.derivative.eval x := by
      have hPda := (P.hasDerivAt x).hasDerivWithinAt (s := Set.Icc a b)
      change derivWithin (fun t => f t - P.eval t) (Set.Icc a b) x = _
      rw [derivWithin_fun_sub (hfdiff x hx) hPda.differentiableWithinAt,
        hPda.derivWithin (uniqueDiffOn_Icc hab x hx)]
    have hsum : derivWithin g (Set.Icc a b) x + P.derivative.eval x =
        derivWithin f (Set.Icc a b) x := by linarith [hdg]
    have htri := abs_add_le (derivWithin g (Set.Icc a b) x) (P.derivative.eval x)
    rw [hsum] at htri
    have hPb := eval_le_valueBound (abs_le_radius hx) P.derivative
    change |derivWithin f (Set.Icc a b) x| ≤
      valueBound (radius a b) P.derivative + (b - a) ^ k * M
    linarith [htri, hg1 x hx, hPb]
  refine ⟨add_nonneg (bound_nonneg (radius_nonneg a b) _)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr hab.le) k) hM), mvt_icc hfdiff hfderiv⟩

private theorem mem_tuples {m n : ℕ} (v : Fin n → Fin m) : v ∈ tuples m n := by
  induction n with
  | zero =>
    simpa [tuples] using (funext fun i => Fin.elim0 i : v = Fin.elim0)
  | succ n ih =>
    rw [tuples, List.mem_flatMap]
    refine ⟨v 0, by simp, List.mem_map.mpr ⟨Fin.tail v, ih _, ?_⟩⟩
    exact Fin.cons_self_tail v

private theorem pick_spec (cost : ℝ[X] → ℝ) (p₀ : ℝ[X]) (ps : List ℝ[X]) :
    pick cost p₀ ps ∈ p₀ :: ps ∧
    ∀ q ∈ p₀ :: ps, cost (pick cost p₀ ps) ≤ cost q := by
  induction ps with
  | nil => simp [pick]
  | cons p ps ih =>
    let q := pick cost p₀ ps
    obtain ⟨hq, hmin⟩ := ih
    rw [pick]
    by_cases h : cost p ≤ cost q
    · rw [if_pos h]
      refine ⟨by simp, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h.trans (hmin _ (by simp))
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_rfl
      · exact h.trans (hmin _ (List.mem_cons_of_mem _ hw))
    · rw [if_neg h]
      refine ⟨?_, fun w hw => ?_⟩
      · rcases List.mem_cons.mp hq with heq | hm
        · exact List.mem_cons.mpr (Or.inl heq)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hmin _ (by simp)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_of_not_ge h
      · exact hmin _ (List.mem_cons_of_mem _ hw)

private theorem score_at (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (p : ℝ[X]) (i : Fin (n + 1)) :
    |f (node a b n i) - p.eval (node a b n i)| ≤ score f a b n p :=
  Finset.le_sup' (fun j : Fin (n + 1) => |f (node a b n j) - p.eval (node a b n j)|)
    (Finset.mem_univ i)

private theorem score_le {f : ℝ → ℝ} {a b T : ℝ} {n : ℕ} {p : ℝ[X]}
    (h : ∀ i : Fin (n + 1), |f (node a b n i) - p.eval (node a b n i)| ≤ T) :
    score f a b n p ≤ T :=
  Finset.sup'_le _ _ fun i _ => h i

private theorem increment_pos {a b ε : ℝ} (d : ℕ) (hε : 0 < ε) :
    0 < increment a b d ε := by
  unfold increment
  have := basisBound_nonneg a b d
  positivity

private theorem increment_error {a b ε : ℝ} (d : ℕ) (hε : 0 < ε) :
    increment a b d ε * basisBound a b d ≤ ε / 16 := by
  let K := basisBound a b d
  have hK : 0 ≤ K := basisBound_nonneg a b d
  have hd : 0 < 16 * (1 + K) := by positivity
  change ε / (16 * (1 + K)) * K ≤ ε / 16
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).2
  nlinarith only [hε]

private theorem round_value {v B η : ℝ} (hη : 0 < η) (hv : |v| ≤ 2 * B) :
    ∃ j : Fin (⌈4 * B / η⌉₊ + 1), |(j : ℕ) * η - 2 * B - v| ≤ η := by
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  let t := (v + 2 * B) / η
  have ht : 0 ≤ t := div_nonneg (by linarith) hη.le
  have ht' : t ≤ 4 * B / η := div_le_div_of_nonneg_right (by linarith) hη.le
  let j : Fin (⌈4 * B / η⌉₊ + 1) :=
    ⟨⌊t⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (ht'.trans (Nat.le_ceil _)))⟩
  have hlo := mul_le_mul_of_nonneg_right (Nat.floor_le ht) hη.le
  have hhi := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) hη
  have heq : t * η = v + 2 * B := div_mul_cancel₀ _ hη.ne'
  rw [heq] at hlo hhi
  refine ⟨j, abs_le.mpr ⟨?_, ?_⟩⟩
  · change -η ≤ (⌊t⌋₊ : ℝ) * η - 2 * B - v
    nlinarith only [hhi]
  · change (⌊t⌋₊ : ℝ) * η - 2 * B - v ≤ η
    linarith

private theorem lattice_close {a b ε B : ℝ} {d : ℕ} (hab : a < b) (hε : 0 < ε)
    {q : ℝ[X]} (hq : q.natDegree ≤ d)
    (hB : ∀ x ∈ Set.Icc a b, |q.eval x| ≤ 2 * B) :
    ∃ p ∈ lattice a b d ε B, ∀ x ∈ Set.Icc a b, |p.eval x - q.eval x| ≤ ε / 16 := by
  let η := increment a b d ε
  have hη : 0 < η := increment_pos d hε
  have h (i : Fin (d + 1)) := round_value hη
    (hB (anchor a b d i) (node_mem hab.le (Nat.le_of_lt i.isLt)))
  choose v hv using h
  let w : Fin (d + 1) → ℝ := fun i => (v i : ℕ) * η - 2 * B
  refine ⟨poly a b d w, List.mem_map.mpr ⟨v, mem_tuples v, rfl⟩, fun x hx => ?_⟩
  have H := poly_close hx hv
  rw [← poly_rep hab hq] at H
  exact H.trans (increment_error d hε)

private theorem lattice_properties {a b ε B : ℝ} {d : ℕ} (hab : a < b)
    (hε : 0 < ε) (hB : 0 ≤ B) {p : ℝ[X]} (hp : p ∈ 0 :: lattice a b d ε B) :
    p.natDegree ≤ d ∧
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |p.eval y - p.eval x| ≤ ((2 * B + increment a b d ε) * derivativeBound a b d) * |y - x| := by
  let η := increment a b d ε
  have hη : 0 < η := increment_pos d hε
  rcases List.mem_cons.mp hp with rfl | hp
  · refine ⟨by simp, fun x _ y _ => ?_⟩
    simp only [eval_zero, sub_self, abs_zero]
    exact mul_nonneg
      (mul_nonneg (by linarith) (derivativeBound_nonneg a b d)) (abs_nonneg _)
  unfold lattice at hp
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
  refine ⟨poly_degree hab d _, fun x hx y hy => poly_lipschitz hx hy fun i => ?_⟩
  change |(v i : ℕ) * η - 2 * B| ≤ 2 * B + η
  have hlo := mul_nonneg (Nat.cast_nonneg (α := ℝ) (v i : ℕ)) hη.le
  have hi : ((v i : ℕ) : ℝ) ≤ ⌈4 * B / η⌉₊ := by
    exact_mod_cast Nat.le_of_lt_succ (v i).isLt
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 4 * B / η by positivity)
  have hmul := mul_lt_mul_of_pos_right (hi.trans_lt hceil) hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at hmul
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem residual_bound {f : ℝ → ℝ} {x y L K : ℝ} {p : ℝ[X]}
    (hf : |f x - f y| ≤ L * |x - y|) (hp : |p.eval x - p.eval y| ≤ K * |x - y|) :
    |f x - p.eval x| ≤ |f y - p.eval y| + (L + K) * |x - y| := by
  have h₁ := abs_sub (f x - f y) (p.eval x - p.eval y)
  have h₂ := abs_add_le (f y - p.eval y) ((f x - f y) - (p.eval x - p.eval y))
  have heq : f y - p.eval y + (f x - f y - (p.eval x - p.eval y)) = f x - p.eval x := by ring
  rw [heq] at h₂
  rw [add_mul]
  linarith only [hf, hp, h₁, h₂]

private theorem shift {f : ℝ → ℝ} {a b ε r : ℝ} {d : ℕ} {p : ℝ[X]}
    (hε : 0 < ε) (hd : p.natDegree ≤ d)
    (herr : ∀ x ∈ Set.Icc a b, |f x - p.eval x| ≤ r + ε / 8)
    (hbest : ∀ q : ℝ[X], q.natDegree ≤ d → ∀ T : ℝ, 0 ≤ T →
      (∀ x ∈ Set.Icc a b, |f x - q.eval x| ≤ T) → r ≤ T + ε / 16) :
    OptimalWithin f a b d ε (shifted p (r + ε / 4)).1 (shifted p (r + ε / 4)).2 := by
  change OptimalWithin f a b d ε (p - C (r + ε / 4)) (p + C (r + ε / 4))
  refine ⟨(natDegree_sub_le ..).trans (max_le hd (by simp)),
    (natDegree_add_le ..).trans (max_le hd (by simp)), ?_, ?_⟩
  · intro x hx
    obtain ⟨h₁, h₂⟩ := abs_le.mp (herr x hx)
    simp only [eval_sub, eval_add, eval_C]
    constructor <;> linarith
  intro q hq E hE
  constructor
  · intro hl x hx
    have hr := hbest (q + C (E / 2)) ((natDegree_add_le ..).trans (max_le hq (by simp)))
      (E / 2) (by positivity) (by
        intro y hy
        obtain ⟨h₁, h₂⟩ := hl y hy
        rw [eval_add, eval_C]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [eval_sub, eval_C]
    linarith [(abs_le.mp (herr x hx)).2]
  · intro hu x hx
    have hr := hbest (q - C (E / 2)) ((natDegree_sub_le ..).trans (max_le hq (by simp)))
      (E / 2) (by positivity) (by
        intro y hy
        obtain ⟨h₁, h₂⟩ := hu y hy
        rw [eval_sub, eval_C]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [eval_add, eval_C]
    linarith [(abs_le.mp (herr x hx)).1]

private theorem finite_search {f : ℝ → ℝ} {a b ε L B : ℝ} {d : ℕ}
    (hab : a < b) (hε : 0 < ε) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f y - f x| ≤ L * |y - x|)
    (hbound : ∀ x ∈ Set.Icc a b, |f x| ≤ B) :
    let n := count a b d ε L B
    let cost := score f a b n
    let p := pick cost 0 (lattice a b d ε B)
    OptimalWithin f a b d ε (shifted p (cost p + ε / 4)).1
      (shifted p (cost p + ε / 4)).2 := by
  dsimp only
  let n := count a b d ε L B
  let cost := score f a b n
  let p := pick cost 0 (lattice a b d ε B)
  let K := (2 * B + increment a b d ε) * derivativeBound a b d
  have hK : 0 ≤ K := mul_nonneg (by linarith [increment_pos d hε (a := a) (b := b)])
    (derivativeBound_nonneg a b d)
  have hn : 0 < n := by unfold n count; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmesh : (L + K) * ((b - a) / (n : ℝ)) ≤ ε / 8 := by
    have hc : 8 * (b - a) * (L + K) / ε ≤ (n : ℝ) := by
      unfold n count
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.le_ceil _).trans (by linarith)
    have hh := (div_le_iff₀ hε).mp hc
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn').2
    nlinarith only [hh]
  obtain ⟨hmem, hmin⟩ := pick_spec cost 0 (lattice a b d ε B)
  obtain ⟨hd, hp⟩ := lattice_properties hab hε hB hmem
  have hz : cost 0 ≤ B := score_le fun i => by
    simpa using hbound _ (node_mem hab.le (Nat.le_of_lt_succ i.isLt))
  have hrB : cost p ≤ B := (hmin 0 (by simp)).trans hz
  apply shift hε hd
  · intro x hx
    obtain ⟨i, hi⟩ := near_node hab hn hx
    let y := node a b n i
    have hy : y ∈ Set.Icc a b := node_mem hab.le (Nat.le_of_lt_succ i.isLt)
    have h₁ := residual_bound (hf y hy x hx) (hp y hy x hx)
    have h₂ := mul_le_mul_of_nonneg_left hi (add_nonneg hL hK)
    have h₃ := score_at f a b n p i
    linarith only [h₁, h₂, h₃, hmesh]
  · intro q hq T hT hqt
    by_cases ht : T ≤ B
    · have hqB : ∀ x ∈ Set.Icc a b, |q.eval x| ≤ 2 * B := by
        intro x hx
        have h₁ := abs_sub (f x) (f x - q.eval x)
        rw [sub_sub_cancel] at h₁
        linarith only [h₁, hbound x hx, hqt x hx, ht]
      obtain ⟨w, hw, hclose⟩ := lattice_close hab hε hq hqB
      refine (hmin w (List.mem_cons_of_mem _ hw)).trans (score_le fun i => ?_)
      let x := node a b n i
      have hx : x ∈ Set.Icc a b := node_mem hab.le (Nat.le_of_lt_succ i.isLt)
      have hh := abs_sub (f x - q.eval x) (w.eval x - q.eval x)
      rw [sub_sub_sub_cancel_right] at hh
      linarith only [hh, hqt x hx, hclose x hx]
    · linarith only [hrB, le_of_not_ge ht, hε]

private theorem singleton {f : ℝ → ℝ} {a ε : ℝ} {d : ℕ} (hε : 0 < ε) :
    OptimalWithin f a a d ε (shifted (C (f a)) (ε / 2)).1
      (shifted (C (f a)) (ε / 2)).2 := by
  simp only [shifted, OptimalWithin, ← C_sub, ← C_add, natDegree_C, zero_le,
    true_and, Set.Icc_self, Set.mem_singleton_iff, forall_eq, eval_C]
  refine ⟨⟨by linarith, by linarith⟩, fun q _ E hE => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  all_goals linarith

end OMA.P_mo_164353_c3

open OMA.S_mo_164353_c3 OMA.P_mo_164353_c3

theorem OMA.solution : type_of% @OMA.S_mo_164353_c3.main := by
  intro f a b hab k d hf M ε hM hε hb
  dsimp only
  by_cases h : a < b
  · rw [run, if_pos h]
    let L := slope f a b k M
    obtain ⟨hL, hLip⟩ := slope_spec h k hf hM hb
    let B := |f a| + (b - a) * L
    have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) hL)
    have hbound : ∀ x ∈ Set.Icc a b, |f x| ≤ B := by
      intro x hx
      have hh := hLip a (Set.left_mem_Icc.mpr hab) x hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hh
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) hL
      have ht := abs_add_le (f x - f a) (f a)
      rw [sub_add_cancel] at ht
      change |f x| ≤ |f a| + (b - a) * L
      change |f x - f a| ≤ L * (x - a) at hh
      nlinarith only [hmul, ht, hh]
    exact finite_search h hε hL hB hLip hbound
  · have heq : b = a := le_antisymm (le_of_not_gt h) hab
    subst b
    rw [run, if_neg h]
    simpa using (singleton (f := f) (a := a) (d := d) hε)
