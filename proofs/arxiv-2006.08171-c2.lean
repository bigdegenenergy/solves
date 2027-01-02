import OMAStatements.S_arxiv_2006_08171_c2

open OMA.S_arxiv_2006_08171_c2
open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171_c2.main := by
  classical
  have habs (w : Bool) : |ε w| = 1 := by cases w <;> norm_num [ε]
  have hterm (n : ℕ) (w : Bool) : |X n w| = 1 := by
    simp [X, abs_mul, abs_pow, habs]
  let S (w : Bool) (N : ℕ) := ∑ n ∈ Finset.range N, X n w
  have hstep (w : Bool) (N : ℕ) : S w (N + 1) = S w N + X N w :=
    Finset.sum_range_succ _ _
  have hsum (w : Bool) (N : ℕ) :
      S w N = ((1 - (-1 : ℝ) ^ N) / 2) * ε w := by
    induction N with
    | zero => simp [S]
    | succ n ih =>
      rw [hstep, ih, X, pow_succ]
      ring
  refine ⟨?_, ?_, ?_⟩
  · have hpos : Measurable (fun w n => X n w) := Measurable.of_discrete
    have hneg : Measurable (fun w n => -X n w) := Measurable.of_discrete
    have h₁ : (fun n => X n false) = (fun n => -X n true) := by
      funext n
      simp [X, ε]
    have h₂ : (fun n => X n true) = (fun n => -X n false) := by
      funext n
      simp [X, ε]
    ext s hs
    rw [Measure.map_apply hpos hs, Measure.map_apply hneg hs]
    unfold μ
    rw [PMF.toMeasure_apply _ (hpos hs), PMF.toMeasure_apply _ (hneg hs)]
    simp only [tsum_fintype, Fintype.sum_bool]
    simp only [Set.indicator_apply,
      Set.mem_preimage, PMF.uniformOfFintype_apply]
    rw [h₁, h₂, add_comm]
  · intro w N
    change |S w N| ≤ 1
    rw [hsum, abs_mul, habs, mul_one, abs_div]
    have hp : |(-1 : ℝ) ^ N| = 1 := by simp [abs_pow]
    have h := abs_add_le (1 : ℝ) (-((-1 : ℝ) ^ N))
    rw [abs_neg, hp, abs_one, ← sub_eq_add_neg] at h
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · intro w
    rintro ⟨L, hL⟩
    change Tendsto (S w) atTop (nhds L) at hL
    have hs : Tendsto (fun n => S w (n + 1)) atTop (nhds L) :=
      hL.comp (tendsto_add_atTop_nat 1)
    have hd := hs.sub hL
    simp only [hstep, add_sub_cancel_left, sub_self] at hd
    have ha := hd.abs
    have h0 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 0) := by
      simpa only [hterm, abs_zero] using ha
    have he : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    norm_num at he
