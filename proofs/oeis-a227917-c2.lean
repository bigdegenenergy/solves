import OMAStatements.S_oeis_a227917_c2

open OMA.S_oeis_a227917_c2 hiding Tree
open MeasureTheory Set Finset
open scoped BigOperators

private noncomputable def mom (n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), rising x n / Real.exp (2*x)

private theorem rising_succ (x : ℝ) (n : ℕ) :
    rising x (n+1) = rising x n * (x+(n:ℝ)) := by
  unfold rising
  rw [Finset.prod_range_succ]

private noncomputable def treeFinite (n : ℕ) : Fintype (OMA.S_oeis_a227917_c2.Tree n) := by
  cases n with
  | zero =>
    rw [OMA.S_oeis_a227917_c2.Tree]
    infer_instance
  | succ n =>
    rw [OMA.S_oeis_a227917_c2.Tree]
    letI : Fintype (OMA.S_oeis_a227917_c2.Tree n) := treeFinite n
    letI (k : Fin (n+1)) : Fintype (OMA.S_oeis_a227917_c2.Tree k.val) := treeFinite k.val
    letI (k : Fin (n+1)) : Fintype (OMA.S_oeis_a227917_c2.Tree (n-k.val)) := treeFinite (n-k.val)
    infer_instance
termination_by n
decreasing_by all_goals omega

private theorem count_succ (n : ℕ) :
    Nat.card (OMA.S_oeis_a227917_c2.Tree (n+1)) = 2*n*Nat.card (OMA.S_oeis_a227917_c2.Tree n) +
      ∑ k : Fin (n+1), n.choose k.val * Nat.card (OMA.S_oeis_a227917_c2.Tree k.val) *
        Nat.card (OMA.S_oeis_a227917_c2.Tree (n-k.val)) := by
  letI (j : ℕ) : Fintype (OMA.S_oeis_a227917_c2.Tree j) := treeFinite j
  rw [OMA.S_oeis_a227917_c2.Tree]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_sigma]
  have h (k : ℕ) :
      Fintype.card {s : Finset (Fin n) // s.card = k} = n.choose k := by
    let e : {s : Finset (Fin n) // s.card = k} ≃
        ↥((univ : Finset (Fin n)).powersetCard k) :=
      Equiv.subtypeEquivRight fun s => mem_powersetCard_univ.symm
    rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  simp_rw [h]
  ring

private theorem mom_zero : mom 0 = 1/2 := by
  unfold mom rising
  simp only [Finset.range_zero, Finset.prod_empty, ← Real.exp_neg, one_div]
  simp only [← neg_mul]
  rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
  norm_num

private noncomputable def kernel (n : ℕ) (x : ℝ) : ℝ :=
  rising x n * Real.exp (-(2*x))

private theorem kernel_mom (n : ℕ) :
    (∫ x in Ioi (0:ℝ), kernel n x) = mom n := by
  simp [kernel, mom, Real.exp_neg, div_eq_mul_inv]

private theorem kernel_int (n m : ℕ) :
    IntegrableOn (fun x : ℝ => x^m * kernel n x) (Ioi 0) := by
  induction n generalizing m with
  | zero =>
    have h := Real.GammaIntegral_convergent (s := (m:ℝ)+1) (by positivity)
    rw [add_sub_cancel_right] at h
    simp_rw [Real.rpow_natCast] at h
    have h' := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x) * x^m) 0 (a := 2) (by norm_num)).2 (by simpa using h)
    apply (h'.const_mul ((2:ℝ)^m)⁻¹).congr
    filter_upwards with x
    simp [kernel, rising, mul_pow] <;> field_simp <;> ring
  | succ n ih =>
    apply ((ih (m+1)).add ((ih m).const_mul (n:ℝ))).congr
    filter_upwards with x
    simp only [Pi.add_apply, kernel, rising_succ, pow_succ]
    ring

private theorem rising_add (x y : ℝ) (n : ℕ) :
    rising (x+y) n = ∑ k : Fin (n+1), (n.choose k.val : ℝ) *
      rising x k.val * rising y (n-k.val) := by
  have h (z : ℝ) (m : ℕ) :
      (descPochhammer ℤ m).smeval (-z) = (-1:ℝ)^m * rising z m := by
    induction m with
    | zero => simp [rising]
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, rising_succ, pow_succ]
      simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
      <;> ring
  have e := Ring.descPochhammer_smeval_add n (Commute.all (-x) (-y))
  rw [← neg_add, h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range] at e
  simp_rw [h] at e
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1:ℝ) ≠ 0))
  rw [e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hp : (-1:ℝ)^n = (-1:ℝ)^k.val * (-1:ℝ)^(n-k.val) := by
    rw [← pow_add, show k.val + (n-k.val) = n by omega]
  rw [hp]
  ring

private theorem triangle (f : ℝ → ℝ) (hf : Measurable f)
    (hint : IntegrableOn (fun x => x * f x) (Ioi 0)) :
    (∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), f (x+y)) =
      ∫ z in Ioi (0:ℝ), z * f z := by
  let g (x z : ℝ) := (Ioi x).indicator f z
  have hx : ∀ᵐ x : ℝ ∂volume.restrict (Ioi (0:ℝ)), x ∈ Ioi (0:ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  have inner (z : ℝ) (hz : z ∈ Ioi (0:ℝ)) (v : ℝ) :
      (∫ x in Ioi (0:ℝ), (Iio z).indicator (fun _ => v) x) = z * v := by
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, setIntegral_const]
    simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (le_of_lt hz)]
  have gi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have hm : Measurable (Function.uncurry g) := by
      change Measurable ({p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => f p.2))
      exact (hf.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    constructor
    · filter_upwards [hx] with z hz
      change Integrable ((Iio z).indicator (fun _ => f z)) _
      rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
      exact integrableOn_const (by simp [Real.volume_Ioo])
    · apply hint.norm.congr
      filter_upwards [hx] with z hz
      change _ = ∫ x in Ioi (0:ℝ), ‖g x z‖
      rw [show (fun x => ‖g x z‖) = (Iio z).indicator (fun _ => ‖f z‖) by
        ext x
        by_cases h : x < z <;> simp [g, h]]
      rw [inner z hz, norm_mul, Real.norm_of_nonneg (le_of_lt hz)]
  calc
    _ = ∫ x in Ioi (0:ℝ), ∫ z in Ioi (0:ℝ), g x z := by
      apply integral_congr_ae
      filter_upwards [hx] with x hx
      rw [show (∫ z in Ioi (0:ℝ), g x z) = ∫ z in Ioi x, f z by
        rw [show g x = (Ioi x).indicator f by rfl, integral_indicator measurableSet_Ioi,
          Measure.restrict_restrict_of_subset (show Set.Ioi x ⊆ Set.Ioi (0:ℝ) from fun z hz => Set.mem_Ioi.mpr (lt_trans (Set.mem_Ioi.mp hx) (Set.mem_Ioi.mp hz)))]]
      have hs : (fun y : ℝ => y+x) '' Ioi 0 = Ioi x := by
        ext z
        simp only [Set.mem_image, Set.mem_Ioi]
        constructor
        · rintro ⟨y, hy, rfl⟩
          linarith
        · intro hz
          exact ⟨z-x, by linarith, by ring⟩
      have hi := integral_image_eq_integral_abs_deriv_smul (f := fun y : ℝ => y+x)
        (f' := fun _ => (1:ℝ)) (s := Set.Ioi (0:ℝ)) measurableSet_Ioi
        (fun y _ => ((hasDerivAt_id y).add_const x).hasDerivWithinAt)
        (fun y _ z _ h => add_right_cancel h) f
      rw [hs] at hi
      simpa [add_comm] using hi.symm
    _ = ∫ z in Ioi (0:ℝ), ∫ x in Ioi (0:ℝ), g x z := integral_integral_swap gi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hx] with z hz
      exact inner z hz (f z)

private theorem mom_rec (n : ℕ) :
    mom (n+1) = (n:ℝ) * mom n +
      ∑ k : Fin (n+1), (n.choose k.val : ℝ) * mom k.val * mom (n-k.val) := by
  have hi (m : ℕ) : IntegrableOn (kernel m) (Ioi 0) := by simpa using kernel_int m 0
  have hx : IntegrableOn (fun x => x * kernel n x) (Ioi 0) := by
    simpa using kernel_int n 1
  have hm : Measurable (kernel n) := by
    unfold kernel rising
    fun_prop
  have eqn (x y : ℝ) : kernel n (x+y) =
      ∑ k : Fin (n+1), ((n.choose k.val : ℝ) * kernel k.val x) * kernel (n-k.val) y := by
    unfold kernel
    rw [rising_add, Finset.sum_mul, show -(2*(x+y)) = -(2*x) + -(2*y) by ring, Real.exp_add]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have conv : (∫ x in Ioi (0:ℝ), x * kernel n x) =
      ∑ k : Fin (n+1), (n.choose k.val : ℝ) * mom k.val * mom (n-k.val) := by
    rw [← triangle (kernel n) hm hx]
    simp_rw [eqn, integral_finsetSum _ (fun k _ => (hi _).const_mul _),
      integral_const_mul, kernel_mom]
    rw [integral_finsetSum _ (fun k _ => ((hi _).const_mul _).mul_const _)]
    simp_rw [integral_mul_const, integral_const_mul, kernel_mom]
  rw [← kernel_mom, ← kernel_mom n, ← conv]
  have hh (x : ℝ) : kernel (n+1) x = (n:ℝ) * kernel n x + x * kernel n x := by
    simp only [kernel, rising_succ]
    ring
  simp_rw [hh]
  rw [integral_add ((hi n).const_mul _) hx, integral_const_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a227917_c2.main := by
  suffices h : ∀ n : ℕ, (Nat.card (OMA.S_oeis_a227917_c2.Tree n) : ℝ) = 2^(n+1) * mom n from
    fun n _ => h n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [OMA.S_oeis_a227917_c2.Tree, mom_zero]
    | succ n =>
      rw [count_succ, mom_rec]
      push_cast
      rw [ih n (by omega), mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro k hk
        have h : k.val ≤ n := by omega
        rw [ih k.val (by omega), ih (n-k.val) (by omega)]
        rw [show n+1+1 = (k.val+1)+(n-k.val+1) by omega, pow_add]
        ring
