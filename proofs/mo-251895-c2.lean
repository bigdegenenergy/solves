import OMAStatements.S_mo_251895_c2

open OMA.S_mo_251895_c2 MeasureTheory Set
open scoped ENNReal

noncomputable section

private def constantField {d : ℕ} (c : Fin d → ℝ) : Field d :=
  ⟨fun i _ => c i, fun _ _ _ => 0, fun i _ => c i, fun _ _ _ => 0⟩

private theorem constantInV {d : ℕ} (D : Domain d)
    [IsFiniteMeasure (bulk D)] [IsFiniteMeasure D.σ] (c : Fin d → ℝ) :
    InV D (constantField c) := by
  constructor
  · intro i
    exact memLp_const _
  · intro i j
    exact memLp_const _
  · intro i
    exact memLp_const _
  · intro i j
    exact memLp_const _
  · intro i ε hε
    refine ⟨fun _ => c i, fun _ => c i, contDiff_const, contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first | intro j | skip
      simpa [constantField, fderiv_const_apply] using hε

private def shiftField {d : ℕ} (u : Field d) : Field d :=
  { u with val := fun i x => u.val i x + 1, tr := fun i x => u.tr i x + 1 }

private theorem shiftInV {d : ℕ} (D : Domain d)
    [IsFiniteMeasure (bulk D)] [IsFiniteMeasure D.σ]
    {u : Field d} (hu : InV D u) : InV D (shiftField u) := by
  refine ⟨fun i => (hu.val i).add (memLp_const 1), hu.grad,
    fun i => (hu.tr i).add (memLp_const 1), hu.tang, ?_⟩
  intro i ε hε
  obtain ⟨f, g, hf, hg, hv, ht, hs, hd, hb⟩ := hu.approx i ε hε
  have cancel (a b : Space d → ℝ) :
      (fun x => a x + 1) - (fun x => b x + 1) = a - b := by
    funext x
    simp
  refine ⟨fun x => f x + 1, fun x => g x + 1,
    hf.add contDiff_const, hg.add contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [shiftField, cancel] using hv
  · simpa only [shiftField, cancel] using ht
  · simpa only [shiftField, cancel] using hs
  · intro j
    simpa only [shiftField, fderiv_add_const] using hd j
  · intro j
    simpa only [shiftField, fderiv_add_const] using hb j

private theorem normalBound {d : ℕ} (D : Domain d) (i : Fin d) :
    ∀ᵐ x ∂D.σ, ‖D.n x i‖ ≤ 1 := by
  filter_upwards [D.unit_n] with x hx
  have h := Finset.single_le_sum
    (f := fun j => D.n x j * D.n x j)
    (fun j _ => mul_self_nonneg (D.n x j)) (Finset.mem_univ i)
  rw [hx] at h
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (D.n x i), abs_nonneg (D.n x i)]

private theorem compatibility {d : ℕ} (D : Domain d)
    [IsFiniteMeasure (bulk D)] [IsFiniteMeasure D.σ]
    {φ : Space d → ℝ} {u : Field d} (hu : Solves D φ u) (i : Fin d) :
    (∫ x, φ x * D.n x i ∂D.σ) = 0 := by
  classical
  have h := hu.2 (constantField (fun j => if j = i then 1 else 0))
    (constantInV D _)
  simpa [constantField, energy, load, Finset.sum_ite_eq', Pi.zero_apply] using h

theorem OMA.solution : type_of% @OMA.S_mo_251895_c2.main := by
  classical
  intro d hd D
  refine ⟨?_, ?_, ?_⟩
  · intro F
    refine MemLp.ae_eq ?_ (MemLp.zero : MemLp (0 : Space d → ℝ) 2 (bulk D))
    apply ae_restrict_of_forall_mem D.opened.measurableSet
    intro x hx
    have hn : x ∉ frontier D.Ω := by
      rw [frontier, D.opened.interior_eq]
      exact fun h => h.2 hx
    simp [hn]
  · intro φ hφ u v hu hv
    have pair {μ : Measure (Space d)} (A B : Fin d → Fin d → Space d → ℝ)
        (hA : ∀ i j, MemLp (A i j) 2 μ) (hB : ∀ i j, MemLp (B i j) 2 μ) :
        Integrable (energy A B) μ := by
      apply integrable_finset_sum
      intro i _
      apply integrable_finset_sum
      intro j _
      exact (hA i j).integrable_mul (hB i j)
    refine ⟨pair _ _ hu.grad hv.grad, pair _ _ hu.tang hv.tang, ?_⟩
    apply integrable_finset_sum
    intro i _
    rw [show (fun x => φ x * D.n x i * v.tr i x) =
      (fun x => (φ x * v.tr i x) * D.n x i) by funext x; ring]
    exact ((hφ.integrable_mul (hv.tr i)).mul_bdd (D.measurable_n i) (normalBound D i))
  · intro hb hb0 hs hs0
    letI := hb
    letI := hs
    refine ⟨?_, ?_, ?_⟩
    · intro φ _ u hu
      refine ⟨compatibility D hu, shiftField u, ?_, ?_⟩
      · exact ⟨shiftInV D hu.1, hu.2⟩
      · intro h
        have i : Fin d := ⟨0, by omega⟩
        have hh : ∀ᵐ x ∂bulk D, False := by
          filter_upwards [h] with x hx
          have he := hx i
          change u.val i x + 1 = u.val i x at he
          linarith
        exact hb0.out (by simpa [ae_iff, Measure.measure_univ_eq_zero] using hh)
    · by_contra! hn
      have hm (i : Fin d) : MemLp (fun x => D.n x i) 2 D.σ :=
        MemLp.of_bound (D.measurable_n i) 1 (normalBound D i)
      have hi (i : Fin d) : (∫ x, D.n x i * D.n x i ∂D.σ) = 0 := by
        obtain ⟨u, hu⟩ := hn _ (hm i)
        exact compatibility D hu i
      have hz : (∫ x, ∑ i, D.n x i * D.n x i ∂D.σ) = 0 := by
        rw [integral_finset_sum]
        · simp [hi]
        · intro i _
          exact (hm i).integrable_mul (hm i)
      rw [integral_congr_ae D.unit_n, integral_const] at hz
      have hz' : D.σ Set.univ = 0 := (ENNReal.toReal_eq_zero_iff _).mp (by simpa [Measure.real] using hz) |>.resolve_right
        (measure_ne_top _ _)
      exact hs0.out (Measure.measure_univ_eq_zero.mp hz')
    · refine ⟨constantField (fun _ => 0), constantInV D _, ?_⟩
      intro v _
      simp [constantField, energy, load]
