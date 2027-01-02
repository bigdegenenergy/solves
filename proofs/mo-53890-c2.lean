import OMAStatements.S_mo_53890_c2

open MeasureTheory OMA.S_mo_53890_c2
open scoped BigOperators

private theorem normalized {E : Type} [MeasureSpace E] {F : E → ℝ}
    (hF : ∀ y, 0 ≤ F y) (hI : Integrable F) (hm : 0 < ∫ y, F y) :
    let m := ∫ y, F y
    let p := fun y => F y / m
    admissible F p ∧ score F p = Real.log m := by
  dsimp
  let m := ∫ y, F y
  change admissible F (fun y => F y / m) ∧ score F (fun y => F y / m) = Real.log m
  change 0 < m at hm
  have hp : Integrable (fun y => F y / m) := hI.div_const m
  have hp1 : (∫ y, F y / m) = 1 := by rw [integral_div]; exact div_self hm.ne'
  have he : (fun y => F y / m * Real.log (F y / (F y / m))) =
      fun y => F y / m * Real.log m := by
    funext y
    by_cases h : F y = 0
    · simp [h]
    · congr 2
      field_simp
  refine ⟨⟨⟨fun y => div_nonneg (hF y) hm.le, hp, hp1⟩,
    Filter.Eventually.of_forall (fun y hy => pos_of_mul_pos_left
      ((div_pos_iff.mp hy).elim (fun h => mul_pos h.1 h.2)
        (fun h => (not_lt_of_ge hm.le h.2).elim)) hm.le), ?_⟩, ?_⟩
  · rw [he]
    exact hp.mul_const _
  · unfold score
    rw [he, integral_mul_const, hp1, one_mul]

private theorem score_bound {E : Type} [MeasureSpace E] {F p : E → ℝ}
    (hF : ∀ y, 0 ≤ F y) (hI : Integrable F) (hp : admissible F p) :
    0 < (∫ y, F y) ∧ score F p ≤ Real.log (∫ y, F y) := by
  rcases hp with ⟨⟨hp0, hpI, hp1⟩, hs, hsI⟩
  let m := ∫ y, F y
  change 0 < m ∧ score F p ≤ Real.log m
  have hm : 0 < m := by
    have hnon : 0 ≤ m := integral_nonneg hF
    by_contra! h
    have hz : m = 0 := le_antisymm h hnon
    have hFz : F =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hF) hI).mp hz
    have hpz : p =ᵐ[volume] 0 := by
      filter_upwards [hs, hFz] with y hy hzy
      change F y = 0 at hzy
      change p y = 0
      exact le_antisymm (le_of_not_gt fun hpy => (ne_of_gt (hy hpy)) hzy) (hp0 y)
    have he := integral_congr_ae hpz
    simp [hp1] at he
  refine ⟨hm, ?_⟩
  have hu : ∀ᵐ y ∂volume, p y * Real.log (F y / p y) ≤
      p y * Real.log m + (F y / m - p y) := by
    filter_upwards [hs] with y hy
    by_cases hpy : 0 < p y
    · have hfy := hy hpy
      have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hfy hpy) hm)
      rw [Real.log_div (div_ne_zero hfy.ne' hpy.ne') hm.ne'] at hlog
      have hb := mul_le_mul_of_nonneg_left hlog hpy.le
      have he : p y * (F y / p y / m) = F y / m := by field_simp
      rw [mul_sub, mul_sub, he, mul_one] at hb
      linarith
    · have hz : p y = 0 := le_antisymm (le_of_not_gt hpy) (hp0 y)
      simpa [hz] using div_nonneg (hF y) hm.le
  have h := integral_mono_ae hsI ((hpI.mul_const _).add ((hI.div_const m).sub hpI)) hu
  rw [integral_add' (hpI.mul_const _) ((hI.div_const m).sub hpI),
    integral_sub' (hI.div_const m) hpI, integral_mul_const, integral_div, hp1] at h
  change score F p ≤ _ at h
  simpa [show (∫ y, F y) = m from rfl, hm.ne'] using h

private theorem concave_of_pair {g : ℝ → ℝ}
    (h : ∀ x y a b : ℝ, 0 < g x → 0 < g y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      0 < g (a * x + b * y) ∧
      a * Real.log (g x) + b * Real.log (g y) ≤ Real.log (g (a * x + b * y))) :
    logConcave g := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    exact (h x y a b hx hy ha hb hab).1
  · intro x hx y hy a b ha hb hab
    exact (h x y a b hx hy ha hb hab).2

theorem OMA.solution : type_of% @OMA.S_mo_53890_c2.main := by
  intro n f hf hI
  constructor
  · intro hc w hw k a t p ha ha1 hp
    let F := sectionValue f w
    let g := profile f w
    have hi i := score_bound (fun y => hf _) (hI w hw (t i)) (hp i)
    have ht : ∀ i ∈ Finset.univ, t i ∈ {x | 0 < g x} := fun i _ => (hi i).1
    have hcm : ConcaveOn ℝ {x | 0 < g x} (fun x => Real.log (g x)) := hc w hw
    have hj : (∑ i, a i * Real.log (g (t i))) ≤ Real.log (g (∑ i, a i * t i)) := by
      simpa only [smul_eq_mul] using hcm.le_map_sum (fun i _ => ha i) ha1 ht
    have hm : 0 < g (∑ i, a i * t i) := by
      have hmem := hcm.1.sum_mem (fun i _ => ha i) ha1 ht
      simpa only [Set.mem_setOf_eq, smul_eq_mul] using hmem
    have hle : (∑ i, a i * score (F (t i)) (p i)) ≤ Real.log (g (∑ i, a i * t i)) :=
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i).2 (ha i)).trans hj
    let u := ∑ i, a i * t i
    have hn := (normalized (F := F u) (fun y => hf _) (hI w hw u) hm).1.1
    refine ⟨fun y => F u y / g u, hn, fun y => ?_⟩
    change Real.exp _ * (F u y / g u) ≤ F u y
    have he := Real.exp_le_exp.mpr hle
    rw [Real.exp_log hm] at he
    calc
      _ ≤ g u * (F u y / g u) :=
        mul_le_mul_of_nonneg_right he (div_nonneg (hf _) hm.le)
      _ = F u y := by
        have hu : g u ≠ 0 := hm.ne'
        field_simp [hu]
  · intro hc w hw
    apply concave_of_pair
    intro x y a b hx hy ha hb hab
    let t : Fin 2 → ℝ := ![x, y]
    let c : Fin 2 → ℝ := ![a, b]
    let g := profile f w
    have ht : ∀ i, 0 < g (t i) := by
      intro i
      fin_cases i
      · exact hx
      · exact hy
    let p : Fin 2 → normalSpace w → ℝ := fun i z =>
      sectionValue f w (t i) z / g (t i)
    have hp i := normalized (F := sectionValue f w (t i)) (fun z => hf _)
      (hI w hw (t i)) (ht i)
    have hc0 : ∀ i, 0 ≤ c i := by
      intro i
      fin_cases i
      · exact ha
      · exact hb
    have hc1 : (∑ i, c i) = 1 := by simpa [Fin.sum_univ_two, c] using hab
    obtain ⟨q, ⟨_, hq, hq1⟩, hqle⟩ := hc w hw 2 c t p hc0 hc1 (fun i => (hp i).1)
    let u := ∑ i, c i * t i
    let v := ∑ i, c i * score (sectionValue f w (t i)) (p i)
    have hi := integral_mono (hq.const_mul (Real.exp v)) (hI w hw u) hqle
    rw [integral_const_mul, hq1, mul_one] at hi
    change Real.exp v ≤ g u at hi
    have hu : 0 < g u := (Real.exp_pos _).trans_le hi
    have hv : v ≤ Real.log (g u) := (Real.le_log_iff_exp_le hu).2 hi
    have hs : ∀ i, score (sectionValue f w (t i)) (p i) = Real.log (g (t i)) :=
      fun i => (hp i).2
    change (∑ i, c i * score (sectionValue f w (t i)) (p i)) ≤ Real.log (g u) at hv
    simp only [hs] at hv
    exact ⟨by simpa [u, Fin.sum_univ_two, c, t] using hu,
      by simpa [u, Fin.sum_univ_two, c, t] using hv⟩
