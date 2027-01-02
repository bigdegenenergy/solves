import OMAStatements.S_mo_322484_c3
/-
Proof of OMA.S_mo_322484_c3.main.

Adapted from mo-322484-c2 for the coupling framework, strong law of large
numbers, inclusion-exclusion counting for the static ensemble, existence of a
stationary distribution, and linear system averaging.

To remove the one-edge path probability restriction that was present in
mo-322484-c2, we construct a deterministic one-step transition nextStep toward
a fixed acyclic orientation baseFin G using an arbitrary valid path rule: at the
first vertex with a backward incoming edge, reversing any simple directed path
into that vertex leaves all earlier vertices fixed and strictly decreases the
backward in-degree at that vertex, hence strictly decreases a base-(|V|+1)
potential. Iterating nextStep brings every orientation to baseFin G in uniformly
bounded steps, yielding both a positive-probability reset word for coupling and
harmonic constancy (via maximum and minimum principles) for invertibility of
I - P + J, uniqueness of the stationary distribution, and its exact inverse
matrix formula.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace OMA.P_mo_322484_c3

namespace TapeProof
section Words
variable {S A B : Type*}

def run (f : S → A → S) (x : ℕ → A) (s : S) : ℕ → S
  | 0 => s
  | n+1 => f (run f x s n) (x n)

theorem run_dep (f : S → A → S) {x y : ℕ → A} (s : S) (n : ℕ)
    (h : ∀ i < n, x i = y i) : run f x s n = run f y s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, run, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem run_shift (f : S → A → S) (x : ℕ → A) (s : S) (k n : ℕ) :
    run f x s (k+n) = run f (fun i => x (k+i)) (run f x s k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, run, run, ih]

noncomputable def fromWord [Nonempty A] {m : ℕ} (w : Fin m → A) (i : ℕ) : A :=
  if h : i < m then w ⟨i,h⟩ else Classical.choice inferInstance

def score (f : S → A → S) (g : S → A → ℝ) (x : ℕ → A) (s : S) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, g (run f x s i) (x i)

theorem score_shift (f : S → A → S) (g : S → A → ℝ) (x : ℕ → A) (s : S) (m n : ℕ) :
    score f g x s (m+n) = score f g x s m +
      score f g (fun i => x (m+i)) (run f x s m) n := by
  unfold score
  rw [Finset.sum_range_add]
  simp only [run_shift]

noncomputable def wordAvg [Nonempty A] (f : S → A → S) (g : S → A → ℝ) {m : ℕ} (s : S) (w : Fin m → A) : ℝ :=
  score f g (fromWord w) s m / (m : ℝ)

abbrev window {Ω : Type*} (X : ℕ → Ω → A) (k m : ℕ) (ω : Ω) : Fin m → A := fun i => X (k+i) ω

theorem fromWord_window {Ω : Type*} [Nonempty A] (X : ℕ → Ω → A) (k m : ℕ) (ω : Ω) (i : ℕ) (hi : i < m) :
    fromWord (window X k m ω) i = X (k+i) ω := dif_pos hi

theorem wordAvg_eq {Ω : Type*} [Nonempty A] {X : ℕ → Ω → A} (f : S → A → S)
    (g : S → A → ℝ) (s : S) (k m : ℕ) (ω : Ω) :
    wordAvg f g s (window X k m ω) = score f g (fun i => X (k+i) ω) s m / (m : ℝ) := by
  unfold wordAvg score
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have him := Finset.mem_range.mp hi
  rw [fromWord_window X k m ω i him]
  congr 1
  exact run_dep f s i (fun j hj => fromWord_window X k m ω j (lt_trans hj him))

theorem wordAvg_bound [Nonempty A] (f : S → A → S) (g : S → A → ℝ)
    (h : ∀ s a, 0 ≤ g s a ∧ g s a ≤ 1) {m : ℕ} (s : S) (w : Fin m → A) :
    0 ≤ wordAvg f g s w ∧ wordAvg f g s w ≤ 1 := by
  unfold wordAvg score
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (h _ _).1) (by positivity)
  · by_cases hm : m = 0
    · simp [hm]
    · apply (div_le_one (by positivity)).mpr
      simpa using Finset.sum_le_sum (s := Finset.range m) (fun i _ => (h (run f (fromWord w) s i) (fromWord w i)).2)
end Words

theorem interpolate (u : ℕ → ℝ) (h : ∀ n, 0 ≤ u n ∧ u n ≤ 1) (C : ℝ)
    (hm : ∀ ε > 0, ∃ m : ℕ, 0 < m ∧ ∀ᶠ k : ℕ in atTop,
      |(∑ i ∈ Finset.range (k*m), u i) / ((k*m : ℕ) : ℝ) - C| < ε) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, u i) / (n : ℝ)) atTop (𝓝 C) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m,hm0,he⟩ := hm (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp he
  have hlim : Tendsto (fun n : ℕ => (2 * (m : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * (m : ℝ))
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp hlim _ (half_pos hε)
  refine ⟨max J ((K+1)*m), fun n hn => ?_⟩
  have hnJ : J ≤ n := le_trans (le_max_left _ _) hn
  let k := n/m
  have hnK : K+1 ≤ k := (Nat.le_div_iff_mul_le hm0).mpr (le_trans (le_max_right _ _) hn)
  have hk : 0 < k := by omega
  have hkm : k*m ≤ n := Nat.div_mul_le_self _ _
  have hnlt : n - k*m < m := by
    have hmod := Nat.mod_add_div n m
    rw [mul_comm m] at hmod
    change n % m + k*m = n at hmod
    have hml := Nat.mod_lt n hm0
    omega
  let U (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, u i
  have hU (j : ℕ) : 0 ≤ U j ∧ U j ≤ j := by
    constructor
    · exact Finset.sum_nonneg fun i _ => (h i).1
    · simpa [U] using Finset.sum_le_sum (s := Finset.range j) (fun i _ => (h i).2)
  have hUn : U n = U (k*m) + ∑ i ∈ Finset.range (n-k*m), u (k*m+i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkm]
    exact Finset.sum_range_add _ _ _
  have hres : 0 ≤ U n - U (k*m) ∧ U n - U (k*m) ≤ (n-k*m : ℕ) := by
    rw [hUn, add_sub_cancel_left]
    exact ⟨Finset.sum_nonneg fun i _ => (h _).1, by simpa using Finset.sum_le_sum (s := Finset.range (n-k*m)) (fun i _ => (h _).2)⟩
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos hk hm0) hkm)
  have hkr : 0 < ((k*m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hm0
  have hg : |U n / (n : ℝ) - U (k*m) / ((k*m : ℕ) : ℝ)| ≤ 2 * (m : ℝ) / (n : ℝ) := by
    rw [show U n / (n : ℝ) - U (k*m) / ((k*m : ℕ) : ℝ) =
      ((U n - U (k*m)) - (U (k*m) / ((k*m : ℕ) : ℝ)) * ((n : ℝ) - ((k*m : ℕ) : ℝ))) / (n : ℝ) by
        field_simp; ring, abs_div, abs_of_pos hnr]
    apply div_le_div_of_nonneg_right _ hnr.le
    have h1 : 0 ≤ U (k*m) / ((k*m : ℕ) : ℝ) ∧ U (k*m) / ((k*m : ℕ) : ℝ) ≤ 1 :=
      ⟨div_nonneg (hU _).1 hkr.le, (div_le_one hkr).mpr (hU _).2⟩
    have h2 : 0 ≤ (n : ℝ) - ((k*m : ℕ) : ℝ) ∧ (n : ℝ) - ((k*m : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [← Nat.cast_sub hkm]
      exact ⟨by positivity, by exact_mod_cast hnlt.le⟩
    have hp := mul_le_mul h1.2 h2.2 h2.1 (zero_le_one : (0 : ℝ) ≤ 1)
    have hp' := mul_nonneg h1.1 h2.1
    have hr : (↑(n-k*m) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnlt.le
    exact abs_le.mpr ⟨by linarith [hres.1], by linarith [hres.2]⟩
  rw [Real.dist_eq]
  change |U n / (n : ℝ) - C| < ε
  have ht := abs_sub_le (U n / (n : ℝ)) (U (k*m) / ((k*m : ℕ) : ℝ)) C
  have hJ' := hJ n hnJ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hJ'
  have hb := hK k (by omega : K ≤ k)
  change |U (k*m) / ((k*m : ℕ) : ℝ) - C| < ε/2 at hb
  linarith

section Probability
variable {Ω A B S : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem finite_comp_int [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    [IsFiniteMeasure μ] {X : Ω → A} (hX : Measurable X) (F : A → ℝ) :
    Integrable (fun ω => F (X ω)) μ := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun a => ‖F a‖).bddAbove
  exact (integrable_const C).mono' ((Measurable.of_discrete (f := F)).comp hX).aestronglyMeasurable
    (.of_forall fun ω => hC ⟨X ω,rfl⟩)

theorem indicator_int {E : Set Ω} (hE : MeasurableSet E) :
    (∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂μ) = (μ E).toReal := by
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem bool_int {Y : Ω → Bool} (hY : Measurable Y) :
    (∫ ω, if Y ω = true then (1 : ℝ) else 0 ∂μ) = (μ {ω | Y ω = true}).toReal := by
  have hm : MeasurableSet {ω | Y ω = true} := hY (measurableSet_singleton true)
  rw [← indicator_int hm]
  congr 1
  funext ω
  simp [Set.indicator]

theorem coupling_prob [IsProbabilityMeasure μ] {D E : ℕ → Ω → Bool}
    (hD : ∀ n, Measurable (D n)) (hE : ∀ n, Measurable (E n))
    (hae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, D n ω = E n ω) :
    Tendsto (fun n => (μ {ω | D n ω = true}).toReal - (μ {ω | E n ω = true}).toReal) atTop (𝓝 0) := by
  let F (n : ℕ) (ω : Ω) : ℝ := (if D n ω = true then 1 else 0) - (if E n ω = true then 1 else 0)
  let f (b : Bool) : ℝ := if b = true then 1 else 0
  have hf : Measurable f := Measurable.of_discrete
  have hF (n : ℕ) : Measurable (F n) := (hf.comp (hD n)).sub (hf.comp (hE n))
  have hF' (n : ℕ) : (∫ ω, F n ω ∂μ) = (μ {ω | D n ω = true}).toReal - (μ {ω | E n ω = true}).toReal := by
    unfold F
    rw [integral_sub (finite_comp_int (μ := μ) (hD n) f) (finite_comp_int (μ := μ) (hE n) f), bool_int (hD n), bool_int (hE n)]
  simp_rw [← hF']
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => 0)
    (fun _ => (1 : ℝ)) (fun n => (hF n).aestronglyMeasurable) (integrable_const 1)
    (fun n => .of_forall fun ω => by unfold F; split_ifs <;> norm_num)
    (by filter_upwards [hae] with ω hω
        exact tendsto_const_nhds.congr' (hω.mono fun n hn => by simp [F, hn]))

variable [MeasurableSpace A]

theorem win_meas {X : ℕ → Ω → A} (hm : ∀ n, Measurable (X n)) (k m : ℕ) :
    Measurable (window X k m) := measurable_pi_lambda _ fun i => hm (k+i)

theorem win_map {X : ℕ → Ω → A} {ν : Measure A}
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) (hd : ∀ n, Measure.map (X n) μ = ν)
    (k m : ℕ) : Measure.map (window X k m) μ = Measure.pi (fun _ : Fin m => ν) := by
  have hi' : Function.Injective (fun i : Fin m => k + (i : ℕ)) := fun a b h => Fin.ext (Nat.add_left_cancel h)
  have hip : iIndepFun (fun i : Fin m => X (k+i)) μ := hi.precomp hi'
  have h := iIndepFun.map_fun_eq_pi_map (fun i : Fin m => (hm (k+i)).aemeasurable) hip
  simpa only [window, hd] using h

theorem win_indep {X : ℕ → Ω → A} (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    {k l m n : ℕ} (h : k + m ≤ l ∨ l + n ≤ k) : IndepFun (window X k m) (window X l n) μ := by
  let U : Finset ℕ := Finset.Ico k (k+m)
  let W : Finset ℕ := Finset.Ico l (l+n)
  have hd : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro i hu hw
    simp only [U, W, Finset.mem_Ico] at hu hw
    omega
  let u (i : Fin m) : U := ⟨k+i, by simp [U, Finset.mem_Ico, i.isLt]⟩
  let w (i : Fin n) : W := ⟨l+i, by simp [W, Finset.mem_Ico, i.isLt]⟩
  exact (hi.indepFun_finset U W hd hm).comp
    (measurable_pi_lambda _ (fun i => measurable_pi_apply (u i)))
    (measurable_pi_lambda _ (fun i => measurable_pi_apply (w i)))

variable [Finite A] [MeasurableSingletonClass A]

theorem win_sll [IsProbabilityMeasure μ] {X : ℕ → Ω → A} {ν : Measure A}
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) (hd : ∀ n, Measure.map (X n) μ = ν)
    {m : ℕ} (F : (Fin m → A) → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, F (window X (i*m) m ω)) / (n : ℝ))
      atTop (𝓝 (∫ ω, F (window X 0 m ω) ∂μ)) := by
  have hF : Measurable F := Measurable.of_discrete
  have hY (i : ℕ) : Measurable (fun ω => F (window X (i*m) m ω)) := hF.comp (win_meas hm _ _)
  have h := strong_law_ae_real (μ := μ) (fun i ω => F (window X (i*m) m ω))
    (finite_comp_int (win_meas hm (0*m) m) F) (by
      intro i j hij
      have hh : i*m + m ≤ j*m ∨ j*m + m ≤ i*m := by
        rcases lt_or_gt_of_ne hij with h | h
        · left
          simpa [Nat.add_mul] using Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
        · right
          simpa [Nat.add_mul] using Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
      exact (win_indep hm hi hh).comp hF hF) (by
      intro i
      refine ⟨(hY i).aemeasurable,(hY 0).aemeasurable,?_⟩
      change Measure.map (F ∘ window X (i*m) m) μ = Measure.map (F ∘ window X (0*m) m) μ
      simp only [← Measure.map_map hF (win_meas hm _ _), win_map hm hi hd])
  simpa only [zero_mul] using h

theorem reset_ae [Nonempty A] [IsProbabilityMeasure μ] {X : ℕ → Ω → A} {ν : Measure A}
    (f : S → A → S) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hd : ∀ n, Measure.map (X n) μ = ν) {m : ℕ} (w : Fin m → A) (a : S)
    (hw : ∀ s, run f (fromWord w) s m = a) (hp : 0 < μ (window X 0 m ⁻¹' {w})) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ s t : S, run f (fun i => X i ω) s k = run f (fun i => X i ω) t k := by
  classical
  let F : (Fin m → A) → ℝ := ({w} : Set (Fin m → A)).indicator (fun _ => 1)
  have hpos : 0 < (∫ ω, F (window X 0 m ω) ∂μ) := by
    change 0 < ∫ ω, (window X 0 m ⁻¹' {w}).indicator (fun _ => (1 : ℝ)) ω ∂μ
    rw [indicator_int (win_meas hm 0 m (measurableSet_singleton w))]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  filter_upwards [win_sll hm hi hd F] with ω hω
  have he : ∃ i : ℕ, window X (i*m) m ω = w := by
    by_contra! he
    have hz (i : ℕ) : F (window X (i*m) m ω) = 0 := by simp [F, he i]
    simp only [hz, Finset.sum_const_zero, zero_div] at hω
    exact hpos.ne' (tendsto_nhds_unique hω tendsto_const_nhds)
  obtain ⟨j,hj⟩ := he
  refine ⟨j*m+m, fun s t => ?_⟩
  have hr (z : S) : run f (fun i => X i ω) z (j*m+m) = a := by
    rw [run_shift, ← hw (run f (fun i => X i ω) z (j*m))]
    apply run_dep
    intro i hi'
    rw [← hj, fromWord_window X (j*m) m ω i hi']
  rw [hr, hr]

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

theorem split_prob {D : Ω → S} {Y : Ω → A} (hD : Measurable D) (hY : Measurable Y)
    (hi : IndepFun D Y μ) (f : S → A → B) (T : Set B) :
    μ {ω | f (D ω) (Y ω) ∈ T} = ∑ s, μ {ω | D ω = s} * μ {ω | f s (Y ω) ∈ T} := by
  classical
  let U (s : S) : Set Ω := D ⁻¹' {s} ∩ Y ⁻¹' (f s ⁻¹' T)
  have hU : {ω | f (D ω) (Y ω) ∈ T} = ⋃ s, U s := by
    ext ω
    simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨D ω,rfl,h⟩, by rintro ⟨s,rfl,h⟩; exact h⟩
  have hsm (s : S) : MeasurableSet (f s ⁻¹' T) := (f s ⁻¹' T).to_countable.measurableSet
  rw [hU, measure_iUnion]
  · simp only [tsum_fintype]
    exact Finset.sum_congr rfl fun s _ => hi.measure_inter_preimage_eq_mul {s} (f s ⁻¹' T)
      (measurableSet_singleton s) (hsm s)
  · intro s t hst
    change Disjoint (U s) (U t)
    rw [Set.disjoint_left]
    intro ω hs ht
    exact hst (hs.1.symm.trans ht.1)
  · intro s
    exact (hD (measurableSet_singleton s)).inter (hY (hsm s))

noncomputable def iterate (P : S → PMF S) (π : PMF S) : ℕ → PMF S
  | 0 => π
  | n+1 => (iterate P π n).bind P

theorem iterate_bind (P : S → PMF S) (π : PMF S) (n : ℕ) :
    π.bind (fun s => iterate P (PMF.pure s) n) = iterate P π n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp only [iterate, ← PMF.bind_bind, ih]

theorem iterate_stationary (P : S → PMF S) {π : PMF S} (hπ : π.bind P = π) (n : ℕ) :
    iterate P π n = π := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate, ih, hπ]

theorem marginals [Nonempty A] [IsProbabilityMeasure μ] {X : ℕ → Ω → A}
    (f : S → A → S) (b : S → A → Bool) (P : S → PMF S) (R : S → PMF Bool)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hP : ∀ n s t, μ {ω | f s (X n ω) = t} = P s t)
    (hR : ∀ n s, μ {ω | b s (X n ω) = true} = R s true) (s : S) :
    (∀ n, Measurable (fun ω => b (run f (fun i => X i ω) s n) (X n ω))) ∧
    ∀ n, μ {ω | b (run f (fun i => X i ω) s n) (X n ω) = true} =
      ((iterate P (PMF.pure s) n).bind R) true := by
  classical
  let D (n : ℕ) (ω : Ω) := run f (fun i => X i ω) s n
  have hde (n : ℕ) : D n = (fun w : Fin n → A => run f (fromWord w) s n) ∘ window X 0 n := by
    funext ω
    apply run_dep
    intro i hi'
    rw [fromWord_window X 0 n ω i hi', zero_add]
  have hd (n : ℕ) : Measurable (D n) := by
    rw [hde n]
    exact Measurable.of_discrete.comp (win_meas hm _ _)
  have hI (n : ℕ) : IndepFun (D n) (X n) μ := by
    rw [hde n]
    exact (win_indep hm hi (k := 0) (l := n) (m := n) (n := 1) (Or.inl (by omega))).comp
      Measurable.of_discrete (measurable_pi_apply (0 : Fin 1))
  have hstates (n : ℕ) (t : S) : μ {ω | D n ω = t} = iterate P (PMF.pure s) n t := by
    induction n generalizing t with
    | zero =>
      by_cases h : t = s
      · subst t; simp [D, run, iterate, PMF.pure_apply]
      · simp [D, run, iterate, PMF.pure_apply, h, Ne.symm h]
    | succ n ih =>
      change μ {ω | f (D n ω) (X n ω) = t} = _
      have he := split_prob (hd n) (hm n) (hI n) f {t}
      simp only [Set.mem_singleton_iff, ih, hP] at he
      rw [he, iterate, PMF.bind_apply, tsum_fintype]
  constructor
  · intro n
    exact (Measurable.of_discrete (f := fun sa : S × A => b sa.1 sa.2)).comp ((hd n).prodMk (hm n))
  · intro n
    change μ {ω | b (D n ω) (X n ω) = true} = _
    have he := split_prob (hd n) (hm n) (hI n) b {true}
    simp only [Set.mem_singleton_iff, hstates, hR] at he
    rw [he, PMF.bind_apply, tsum_fintype]

theorem mean_limit {D : S → ℕ → Ω → Bool} {P : S → PMF S} {R : S → PMF Bool}
    {π : PMF S} (hπ : π.bind P = π)
    (hM : ∀ s n, μ {ω | D s n ω = true} = ((iterate P (PMF.pure s) n).bind R) true)
    (hC : ∀ s t, Tendsto (fun n => (μ {ω | D s n ω = true}).toReal - (μ {ω | D t n ω = true}).toReal) atTop (𝓝 0))
    (s : S) : Tendsto (fun n => (μ {ω | D s n ω = true}).toReal) atTop
      (𝓝 (∑ t, (π t).toReal * (R t true).toReal)) := by
  classical
  let p (t : S) (n : ℕ) := (μ {ω | D t n ω = true}).toReal
  have hw : ∑ t, (π t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ => π.apply_ne_top t)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal π.tsum_coe
  have hmix (n : ℕ) : ∑ t, (π t).toReal * p t n = ∑ t, (π t).toReal * (R t true).toReal := by
    simp only [p, hM, ← ENNReal.toReal_mul]
    rw [← ENNReal.toReal_sum (fun t _ => ENNReal.mul_ne_top (π.apply_ne_top t) (PMF.apply_ne_top _ _)),
      ← ENNReal.toReal_sum (fun t _ => ENNReal.mul_ne_top (π.apply_ne_top t) ((R t).apply_ne_top _))]
    have he : (π.bind (fun s => (iterate P (PMF.pure s) n).bind R)) true = (π.bind R) true := by
      rw [← PMF.bind_bind, iterate_bind, iterate_stationary P hπ]
    simpa only [PMF.bind_apply, tsum_fintype] using congrArg ENNReal.toReal he
  have ht : Tendsto (fun n => ∑ t, (π t).toReal * (p s n - p t n)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun t _ => (hC s t).const_mul (π t).toReal)
  have hh (n : ℕ) : (∑ t, (π t).toReal * (p s n - p t n)) + (∑ t, (π t).toReal * (R t true).toReal) = p s n := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    rw [hmix]
    ring
  simpa only [hh, zero_add] using ht.add_const (∑ t, (π t).toReal * (R t true).toReal)
end Probability

theorem stationary_exists {S : Type*} [Fintype S] [Nonempty S] (P : S → PMF S) : ∃ π : PMF S, π.bind P = π := by
  classical
  let p (n : ℕ) := iterate P (PMF.pure (Classical.choice inferInstance)) n
  let f (n : ℕ) (s : S) : ℝ := (p n s).toReal
  have hsum (n : ℕ) : ∑ s, f n s = 1 := by
    rw [show (∑ s, f n s) = (∑ s, p n s).toReal from
      (ENNReal.toReal_sum (fun s _ => (p n).apply_ne_top s)).symm]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (p n).tsum_coe
  have hf (n : ℕ) (s : S) : f n s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (p n).coe_le_one s)⟩
  have hrec (n : ℕ) (s : S) : f (n+1) s = ∑ t, f n t * (P t s).toReal := by
    change ((p n).bind P s).toReal = _
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp [f, ENNReal.toReal_mul]
    · exact fun t _ => ENNReal.mul_ne_top ((p n).apply_ne_top t) ((P t).apply_ne_top s)
  let a (n : ℕ) (s : S) := (∑ k ∈ Finset.range (n+1), f k s) / ((n+1 : ℕ) : ℝ)
  have ha (n : ℕ) (s : S) : a n s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => (hf k s).1) (by positivity), ?_⟩
    apply (div_le_iff₀ (by positivity)).mpr
    simpa using (Finset.sum_le_sum (s := Finset.range (n+1)) (fun k _ => (hf k s).2))
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : S => isCompact_Icc (α := ℝ) (a := 0) (b := 1)).tendsto_subseq (x := a)
    (fun n => Set.mem_univ_pi.mpr (ha n))
  have hvn (s : S) : 0 ≤ v s := (Set.mem_univ_pi.mp hv s).1
  have hc (s : S) : Tendsto (fun n => a (φ n) s) atTop (𝓝 (v s)) := tendsto_pi_nhds.mp hlim s
  have hvsum : ∑ s, v s = 1 := by
    have hh (n : ℕ) : ∑ s, a n s = (1 : ℝ) := by
      simp only [a, ← Finset.sum_div]
      rw [Finset.sum_comm]
      simp [hsum, show (↑n + 1 : ℝ) ≠ 0 by positivity]
    have ht := tendsto_finsetSum Finset.univ (fun s _ => hc s)
    simp only [hh] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hstat (s : S) : ∑ t, v t * (P t s).toReal = v s := by
    have he (n : ℕ) : (∑ t, a n t * (P t s).toReal) - a n s =
        (f (n+1) s - f 0 s) / ((n+1 : ℕ) : ℝ) := by
      simp only [a, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, ← sub_div]
      rw [Finset.sum_comm]
      simp only [← hrec]
      rw [Finset.sum_range_succ (f := fun k => f (k+1) s), Finset.sum_range_succ' (f := fun k => f k s)]
      ring
    have hl : Tendsto (fun n => (∑ t, a (φ n) t * (P t s).toReal) - a (φ n) s) atTop
        (𝓝 ((∑ t, v t * (P t s).toReal) - v s)) :=
      (tendsto_finsetSum _ (fun t _ => (hc t).mul_const _)).sub (hc s)
    have hz : Tendsto (fun n => (f (n+1) s - f 0 s) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hi : Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (strictMono_nat_of_lt_succ (by omega : ∀ n : ℕ, n+1 < n+1+1)).tendsto_atTop)
      apply squeeze_zero_norm (fun n => ?_) hi
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ)), div_eq_mul_inv]
      simpa using mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hf (n+1) s).1,(hf 0 s).2], by linarith [(hf (n+1) s).2,(hf 0 s).1]⟩ : |f (n+1) s - f 0 s| ≤ 1) (by positivity : 0 ≤ (((n+1 : ℕ) : ℝ))⁻¹)
    exact sub_eq_zero.mp (tendsto_nhds_unique hl (by simpa only [Function.comp_def, he] using hz.comp hφ.tendsto_atTop))
  let π := PMF.ofFintype (fun s => ENNReal.ofReal (v s)) (by rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hvn s), hvsum, ENNReal.ofReal_one])
  refine ⟨π, PMF.ext fun s => ?_⟩
  have hp (s : S) : (π s).toReal = v s := ENNReal.toReal_ofReal (hvn s)
  apply (ENNReal.toReal_eq_toReal_iff' ((π.bind P).apply_ne_top s) (π.apply_ne_top s)).mp
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simpa only [ENNReal.toReal_mul, hp] using hstat s
  · exact fun t _ => ENNReal.mul_ne_top (π.apply_ne_top t) ((P t).apply_ne_top s)

section Blocks
variable {S A Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype S] [Nonempty A]

theorem block_error_ae {X : ℕ → Ω → A} (f : S → A → S) (g : S → A → ℝ) (s : S)
    (hae : ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ s t : S, run f (fun i => X i ω) s k = run f (fun i => X i ω) t k) :
    ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ t : S, |wordAvg f g t (window X 0 m ω) - wordAvg f g s (window X 0 m ω)|)
      atTop (𝓝 0) := by
  filter_upwards [hae] with ω hω
  obtain ⟨k,hk⟩ := hω
  have hterm (t : S) : Tendsto (fun m => |wordAvg f g t (window X 0 m ω) - wordAvg f g s (window X 0 m ω)|) atTop (𝓝 0) := by
    have he : (fun m => wordAvg f g t (window X 0 m ω) - wordAvg f g s (window X 0 m ω)) =ᶠ[atTop]
        (fun m => (score f g (fun i => X i ω) t k - score f g (fun i => X i ω) s k) / (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop k] with m hm
      simp only [wordAvg_eq, zero_add, ← sub_div]
      congr 1
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [score_shift, score_shift, hk t s]
      ring
    have hx : Tendsto (fun m : ℕ => (score f g (fun i => X i ω) t k - score f g (fun i => X i ω) s k) / (m : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (score f g (fun i => X i ω) t k - score f g (fun i => X i ω) s k)
    simpa using (hx.congr' he.symm).abs
  simpa using tendsto_finsetSum Finset.univ (fun t _ => hterm t)

theorem block_approx {X : ℕ → Ω → A} (f : S → A → S) (g : S → A → ℝ) (s : S)
    (m k : ℕ) (ω : Ω) :
    |score f g (fun i => X i ω) s (k*m) / (m : ℝ) - ∑ i ∈ Finset.range k, wordAvg f g s (window X (i*m) m ω)| ≤
      ∑ i ∈ Finset.range k, ∑ t : S, |wordAvg f g t (window X (i*m) m ω) - wordAvg f g s (window X (i*m) m ω)| := by
  classical
  have he : score f g (fun i => X i ω) s (k*m) / (m : ℝ) =
      ∑ i ∈ Finset.range k, wordAvg f g (run f (fun j => X j ω) s (i*m)) (window X (i*m) m ω) := by
    induction k with
    | zero => simp [score]
    | succ k ih => rw [Nat.succ_mul, score_shift, add_div, ih, Finset.sum_range_succ, wordAvg_eq]
  rw [he, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (f := fun t => |wordAvg f g t (window X (i*m) m ω) - wordAvg f g s (window X (i*m) m ω)|)
    (fun t _ => abs_nonneg _) (Finset.mem_univ (run f (fun j => X j ω) s (i*m)))

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A] [IsProbabilityMeasure μ]

theorem as_limit {X : ℕ → Ω → A} {ν : Measure A} (f : S → A → S) (g : S → A → ℝ)
    (h : ∀ s a, 0 ≤ g s a ∧ g s a ≤ 1) (s : S) (C : ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) (hd : ∀ n, Measure.map (X n) μ = ν)
    (hae : ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ s t : S, run f (fun i => X i ω) s k = run f (fun i => X i ω) t k)
    (hint : ∀ n, Integrable (fun ω => g (run f (fun i => X i ω) s n) (X n ω)) μ)
    (hmean : Tendsto (fun n => ∫ ω, g (run f (fun i => X i ω) s n) (X n ω) ∂μ) atTop (𝓝 C)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => score f g (fun i => X i ω) s n / (n : ℝ)) atTop (𝓝 C) := by
  classical
  let W (m : ℕ) (w : Fin m → A) := wordAvg f g s w
  let E (m : ℕ) (w : Fin m → A) := ∑ t : S, |wordAvg f g t w - W m w|
  have he : Tendsto (fun m => ∫ ω, E m (window X 0 m ω) ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
      (F := fun m ω => E m (window X 0 m ω)) (fun _ => (Fintype.card S : ℝ))
      (fun m => (Measurable.of_discrete (f := E m) |>.comp (win_meas hm 0 m)).aestronglyMeasurable) (integrable_const _)
      (fun m => .of_forall fun ω => by
        change ‖∑ t, |wordAvg f g t (window X 0 m ω) - W m (window X 0 m ω)|‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun t _ => abs_nonneg _)]
        have hb (t : S) : |wordAvg f g t (window X 0 m ω) - W m (window X 0 m ω)| ≤ (1 : ℝ) := by
          change |wordAvg f g t (window X 0 m ω) - wordAvg f g s (window X 0 m ω)| ≤ 1
          have ht := wordAvg_bound f g h t (window X 0 m ω)
          have hs := wordAvg_bound f g h s (window X 0 m ω)
          exact abs_le.mpr ⟨by linarith [ht.1,hs.2], by linarith [ht.2,hs.1]⟩
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun t _ => hb t)) (block_error_ae f g s hae)
  have hw : Tendsto (fun m => ∫ ω, W m (window X 0 m ω) ∂μ) atTop (𝓝 C) := by
    have hh (m : ℕ) : (∫ ω, W m (window X 0 m ω) ∂μ) =
        (↑m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, ∫ ω, g (run f (fun i => X i ω) s i) (X i ω) ∂μ := by
      simp only [W, wordAvg_eq, zero_add, score, div_eq_inv_mul, integral_const_mul]
      rw [integral_finsetSum _ (fun i _ => hint i)]
    simpa only [hh] using hmean.cesaro
  have hAll : ∀ᵐ ω ∂μ, ∀ m : ℕ,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, W m (window X (i*m) m ω)) / (n : ℝ))
        atTop (𝓝 (∫ ω, W m (window X 0 m ω) ∂μ)) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, E m (window X (i*m) m ω)) / (n : ℝ))
        atTop (𝓝 (∫ ω, E m (window X 0 m ω) ∂μ)) := by
    rw [ae_all_iff]
    intro m
    exact (win_sll hm hi hd (W m)).and (win_sll hm hi hd (E m))
  filter_upwards [hAll] with ω hω
  apply interpolate (fun n => g (run f (fun i => X i ω) s n) (X n ω)) (fun n => h _ _) C
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  have hw' := (Metric.tendsto_nhds.mp hw) _ hε'
  have he' := (Metric.tendsto_nhds.mp he) _ hε'
  obtain ⟨m,hm',hW,hE⟩ := (show ∀ᶠ m : ℕ in atTop, m ≥ 1 ∧ _ ∧ _ from (eventually_ge_atTop 1).and (hw'.and he')).exists
  refine ⟨m,hm',?_⟩
  have H := hω m
  filter_upwards [Metric.tendsto_nhds.mp H.1 _ hε', Metric.tendsto_nhds.mp H.2 _ hε', eventually_ge_atTop 1] with k hA hB hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let U := (∑ i ∈ Finset.range k, W m (window X (i*m) m ω)) / (k : ℝ)
  let D := (∑ i ∈ Finset.range k, E m (window X (i*m) m ω)) / (k : ℝ)
  let Z := score f g (fun i => X i ω) s (k*m) / ((k*m : ℕ) : ℝ)
  change |Z-C| < ε
  have hZ : |Z-U| ≤ D := by
    have hh := div_le_div_of_nonneg_right (block_approx (X := X) f g s m k ω) hk0.le
    rw [← abs_of_pos hk0, ← abs_div] at hh
    rw [sub_div, div_div, mul_comm (m : ℝ)] at hh
    simpa only [Z, U, D, E, W, Nat.cast_mul, abs_of_pos hk0] using hh
  have habs := abs_sub_le Z U C
  have htri := abs_sub_le U (∫ ω, W m (window X 0 m ω) ∂μ) C
  rw [Real.dist_eq] at hW hE hA hB
  simp only [sub_zero] at hE
  change |U - (∫ ω, W m (window X 0 m ω) ∂μ)| < ε/4 at hA
  change |D - (∫ ω, E m (window X 0 m ω) ∂μ)| < ε/4 at hB
  have h1 := le_abs_self (D - ∫ ω, E m (window X 0 m ω) ∂μ)
  have h2 := le_abs_self (∫ ω, E m (window X 0 m ω) ∂μ)
  linarith
end Blocks
end TapeProof

open OMA.S_mo_322484_c3

namespace OrientationProof
variable {V : Type} {G : SimpleGraph V}

theorem ext {d e : Orientation G} (h : ∀ u v, d.val.Adj u v ↔ e.val.Adj u v) : d = e := by
  refine Subtype.ext ?_
  have he : d.val.Adj = e.val.Adj := funext fun u => funext fun v => propext (h u v)
  cases d with
  | mk d hd =>
    cases e with
    | mk e h' =>
      cases d
      cases e
      cases he
      rfl

instance [Finite V] : Finite (Orientation G) :=
  Finite.of_injective (fun d : Orientation G => fun uv : V × V => d.val.Adj uv.1 uv.2)
    (fun _ _ h => ext fun u v => Iff.of_eq (congrFun h (u,v)))

noncomputable def base (G : SimpleGraph V) : Orientation G := by
  classical
  letI : LinearOrder V := Classical.choose (exists_wellFoundedLT V)
  exact ⟨⟨fun u v => G.Adj u v ∧ u < v⟩, fun u v => by
    constructor
    · constructor
      · intro h
        rcases lt_or_gt_of_ne h.ne with hlt | hlt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h.symm, hlt⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1.symm
    · exact fun h => lt_asymm h.1.2 h.2.2⟩

instance : Nonempty (Orientation G) := ⟨base G⟩

theorem static [Fintype V] (G : SimpleGraph V) :
    (({x : Orientation G × (V × V) | ∃ p, IsDirectedPath x.1 x.2 p}).ncard : ℝ) /
        (Nat.card (Orientation G × (V × V)) : ℝ) =
      (∑' d : Orientation G, reachRate d) / (Nat.card (Orientation G) : ℝ) := by
  classical
  let := Fintype.ofFinite (Orientation G)
  let E : Orientation G → Set (V × V) := fun d => {ab | ∃ p, IsDirectedPath d ab p}
  let e : {x : Orientation G × (V × V) // x.2 ∈ E x.1} ≃ (Σ d : Orientation G, E d) :=
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨(x.1,x.2.1),x.2.2⟩,
      fun ⟨⟨_,_⟩,_⟩ => rfl, fun ⟨_,⟨_,_⟩⟩ => rfl⟩
  have h : ({x : Orientation G × (V × V) | ∃ p, IsDirectedPath x.1 x.2 p}).ncard =
      ∑ d : Orientation G, (E d).ncard := by
    change Nat.card {x : Orientation G × (V × V) // x.2 ∈ E x.1} = _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Set.fintypeCard_eq_ncard]
  rw [h, Nat.card_prod, Nat.card_eq_fintype_card (α := V × V), tsum_fintype]
  simp only [Nat.cast_sum, Nat.cast_mul, reachRate, ← Finset.sum_div]
  ring

theorem diagonal {d : Orientation G} (v : V) : IsDirectedPath d (v,v) [v] := by
  simp [IsDirectedPath]

theorem diag_unique {d : Orientation G} {v : V} {p : List V}
    (h : IsDirectedPath d (v,v) p) : p = [v] := by
  cases p with
  | nil => simp [IsDirectedPath] at h
  | cons x xs =>
    have hx : x = v := by simpa using h.1
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      exfalso
      have he : (y :: ys).getLast? = some v := by simpa using h.2.1
      rcases List.getLast?_eq_some_iff.mp he with ⟨l,hl⟩
      exact (List.nodup_cons.mp h.2.2.1).1 (by rw [hl]; simp)

theorem reverse_single (d : Orientation G) (v : V) : reversePath d [v] = d := by
  apply ext
  intro u w
  simp [reversePath]

theorem reverse_pair (d : Orientation G) (a b u v : V) :
    (reversePath d [a,b]).val.Adj u v ↔
    @ite Prop ((u = a ∧ v = b) ∨ (v = a ∧ u = b)) (Classical.propDecidable _)
      (d.val.Adj v u) (d.val.Adj u v) := by
  classical
  simp [reversePath, Prod.mk.injEq]

section ReachBase
variable [Fintype V]

noncomputable def ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V

noncomputable def baseFin (G : SimpleGraph V) : Orientation G :=
  ⟨⟨fun u v => G.Adj u v ∧ ord u < ord v⟩, fun u v => by
    constructor
    · constructor
      · intro h
        rcases lt_or_gt_of_ne (ord.injective.ne h.ne) with hlt | hlt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h.symm, hlt⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1.symm
    · exact fun h => lt_asymm h.1.2 h.2.2⟩

noncomputable def wrongIn (d : Orientation G) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ord u < ord v ∧ d.val.Adj v u

theorem mem_wrongIn {d : Orientation G} {u v : V} :
    v ∈ wrongIn d u ↔ ord u < ord v ∧ d.val.Adj v u := by
  classical
  simp [wrongIn]

theorem eq_baseFin_iff (d : Orientation G) :
    d = baseFin G ↔ ∀ u : V, wrongIn d u = ∅ := by
  constructor
  · rintro rfl u
    ext v
    simp only [mem_wrongIn, Finset.notMem_empty, iff_false, not_and]
    intro hlt hadj
    exact lt_asymm hlt hadj.2
  · intro h
    apply ext
    intro u v
    change d.val.Adj u v ↔ G.Adj u v ∧ ord u < ord v
    constructor
    · intro huv
      have hg : G.Adj u v := (d.property u v).1.mpr (Or.inl huv)
      refine ⟨hg, ?_⟩
      rcases lt_or_gt_of_ne (ord.injective.ne hg.ne) with hlt | hlt
      · exact hlt
      · exfalso
        have hmem : u ∈ wrongIn d v := mem_wrongIn.mpr ⟨hlt, huv⟩
        rw [h v] at hmem
        exact Finset.notMem_empty u hmem
    · rintro ⟨hg, hlt⟩
      rcases (d.property u v).1.mp hg with huv | hvu
      · exact huv
      · exfalso
        have hmem : v ∈ wrongIn d u := mem_wrongIn.mpr ⟨hlt, hvu⟩
        rw [h u] at hmem
        exact Finset.notMem_empty v hmem

theorem chain_ge {d : Orientation G} {u₀ : V}
    (hmin : ∀ x : V, ord x < ord u₀ → wrongIn d x = ∅)
    {p : List V} (hchain : p.IsChain d.val.Adj) :
    ∀ {a : V}, p.head? = some a → ord u₀ ≤ ord a → ∀ w ∈ p, ord u₀ ≤ ord w := by
  induction p with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    intro a ha hle w hw
    have hxa : x = a := by simpa using ha
    subst hxa
    rcases List.mem_cons.mp hw with rfl | hwx
    · exact hle
    · cases xs with
      | nil => simp at hwx
      | cons y ys =>
        rw [List.isChain_cons_cons] at hchain
        have hy : ord u₀ ≤ ord y := by
          by_contra hlt
          push_neg at hlt
          have hmem : x ∈ wrongIn d y := mem_wrongIn.mpr ⟨lt_of_lt_of_le hlt hle, hchain.1⟩
          rw [hmin y hlt] at hmem
          exact Finset.notMem_empty x hmem
        exact ih hchain.2 rfl hy w hwx

theorem path_last_edge {R : V → V → Prop} {u₀ : V} {p : List V}
    (hlast : p.getLast? = some u₀) (hnodup : p.Nodup) (hchain : p.IsChain R)
    (hge : 2 ≤ p.length) :
    ∃ w : V, (w, u₀) ∈ p.zip p.tail ∧ R w u₀ ∧ w ∈ p ∧ w ≠ u₀ ∧
      ∀ a b : V, (a, b) ∈ p.zip p.tail → a ≠ u₀ ∧ (b = u₀ → a = w) := by
  induction p with
  | nil => simp at hge
  | cons a xs ih =>
    cases xs with
    | nil => simp at hge
    | cons b ys =>
      rw [List.isChain_cons_cons] at hchain
      cases ys with
      | nil =>
        have hb : b = u₀ := by simpa using hlast
        subst b
        have hab : a ≠ u₀ := by
          intro h
          subst h
          simp at hnodup
        refine ⟨a, by simp, hchain.1, by simp, hab, ?_⟩
        intro x y hxy
        simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
          List.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        exact ⟨hab, fun _ => rfl⟩
      | cons c zs =>
        have hlast' : (b :: c :: zs).getLast? = some u₀ := by simpa using hlast
        have hnodup' : (b :: c :: zs).Nodup := (List.nodup_cons.mp hnodup).2
        have hmem_u₀ : u₀ ∈ c :: zs := by
          have h1 : (c :: zs).getLast? = some u₀ := by simpa using hlast'
          rcases List.getLast?_eq_some_iff.mp h1 with ⟨l, hl⟩
          rw [hl]
          simp
        have ha_ne : a ≠ u₀ := fun h => (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_of_mem b hmem_u₀)
        have hb_ne : b ≠ u₀ := fun h => (List.nodup_cons.mp hnodup').1 (h ▸ hmem_u₀)
        obtain ⟨w, hw_zip, hw_R, hw_mem, hw_ne, hw_all⟩ :=
          ih hlast' hnodup' hchain.2 (by simp)
        refine ⟨w, ?_, hw_R, List.mem_cons_of_mem a hw_mem, hw_ne, ?_⟩
        · simp only [List.tail_cons, List.zip_cons_cons]
          exact List.mem_cons_of_mem (a, b) hw_zip
        · intro x y hxy
          simp only [List.tail_cons, List.zip_cons_cons] at hxy
          rcases List.mem_cons.mp hxy with h | h
          · simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨ha_ne, fun hb => (hb_ne hb).elim⟩
          · exact hw_all x y h

theorem mem_of_mem_zip_tail {p : List V} {a b : V} (h : (a, b) ∈ p.zip p.tail) :
    a ∈ p ∧ b ∈ p := by
  exact ⟨List.of_mem_zip h |>.1, List.mem_of_mem_tail (List.of_mem_zip h |>.2)⟩

noncomputable def pot (d : Orientation G) : ℕ :=
  let n := Fintype.card V
  let B := n + 1
  ∑ i : Fin n, (wrongIn d (ord.symm i)).card * B ^ (n - 1 - i.val)

theorem pot_baseFin : pot (baseFin G) = 0 := by
  unfold pot
  apply Finset.sum_eq_zero
  intro i _
  rw [(eq_baseFin_iff (baseFin G)).mp rfl]
  simp

theorem sum_base_bound (n m : ℕ) :
    ∑ j ∈ Finset.range m, n * (n + 1) ^ j < (n + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc
      (∑ j ∈ Finset.range m, n * (n + 1) ^ j) + n * (n + 1) ^ m
          < (n + 1) ^ m + n * (n + 1) ^ m := Nat.add_lt_add_right ih _
      _ = (n + 1) ^ m * (n + 1) := by ring

theorem pot_lt_of_lex {d d' : Orientation G} {u₀ : V}
    (hpre : ∀ x : V, ord x < ord u₀ → wrongIn d x = ∅ ∧ wrongIn d' x = ∅)
    (hdec : (wrongIn d' u₀).card < (wrongIn d u₀).card) :
    pot d' < pot d := by
  classical
  let n := Fintype.card V
  let B := n + 1
  let i₀ : Fin n := ord u₀
  let f (e : Orientation G) (i : Fin n) : ℕ := (wrongIn e (ord.symm i)).card * B ^ (n - 1 - i.val)
  change ∑ i : Fin n, f d' i < ∑ i : Fin n, f d i
  have hzero (e : Orientation G) (he : ∀ x : V, ord x < ord u₀ → wrongIn e x = ∅)
      (i : Fin n) (hi : i.val < i₀.val) : f e i = 0 := by
    have hord : ord (ord.symm i) < ord u₀ := by simpa [i₀] using hi
    simp [f, he (ord.symm i) hord]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i₀.val < i.val
  have hsplit (e : Orientation G) (he : ∀ x : V, ord x < ord u₀ → wrongIn e x = ∅) :
      ∑ i : Fin n, f e i = f e i₀ + ∑ i ∈ S, f e i := by
    have h1 : ∑ i : Fin n, f e i = ∑ i ∈ insert i₀ S, f e i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hne : i ≠ i₀ := fun h => hi (h ▸ Finset.mem_insert_self i₀ S)
      have hnotgt : ¬ (i₀.val < i.val) := fun h =>
        hi (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      have hlt : i.val < i₀.val := by
        have hval : i.val ≠ i₀.val := fun h => hne (Fin.ext h)
        omega
      exact hzero e he i hlt
    rw [h1, Finset.sum_insert]
    simp [S]
  rw [hsplit d' (fun x hx => (hpre x hx).2), hsplit d (fun x hx => (hpre x hx).1)]
  have htail : ∑ i ∈ S, f d' i < B ^ (n - 1 - i₀.val) := by
    have hle1 : ∑ i ∈ S, f d' i ≤ ∑ i ∈ S, n * B ^ (n - 1 - i.val) := by
      apply Finset.sum_le_sum
      intro i _
      apply Nat.mul_le_mul_right
      exact Finset.card_le_univ _
    have hle2 : ∑ i ∈ S, n * B ^ (n - 1 - i.val) ≤
        ∑ j ∈ Finset.range (n - 1 - i₀.val), n * B ^ j := by
      have hinj : Set.InjOn (fun i : Fin n => n - 1 - i.val) (S : Set (Fin n)) := by
        intro i₁ _ i₂ _ h
        dsimp only at h
        apply Fin.ext
        have h1 : i₁.val < n := i₁.isLt
        have h2 : i₂.val < n := i₂.isLt
        omega
      have hmap : S.image (fun i : Fin n => n - 1 - i.val) ⊆ Finset.range (n - 1 - i₀.val) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        have hgt : i₀.val < i.val := (Finset.mem_filter.mp hi).2
        have hlt : i.val < n := i.isLt
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_image (f := fun j => n * B ^ j) (fun i₁ hi₁ i₂ hi₂ h => hinj hi₁ hi₂ h)]
      exact Finset.sum_le_sum_of_subset hmap
    exact lt_of_le_of_lt (le_trans hle1 hle2) (sum_base_bound n (n - 1 - i₀.val))
  have hhead : f d' i₀ + B ^ (n - 1 - i₀.val) ≤ f d i₀ := by
    simp only [f, i₀, Equiv.symm_apply_apply]
    calc
      (wrongIn d' u₀).card * B ^ (n - 1 - (ord u₀).val) + B ^ (n - 1 - (ord u₀).val)
          = ((wrongIn d' u₀).card + 1) * B ^ (n - 1 - (ord u₀).val) := by ring
      _ ≤ (wrongIn d u₀).card * B ^ (n - 1 - (ord u₀).val) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hdec)
  omega

end ReachBase

variable [Fintype V] [Nonempty V]

theorem step_pos (q : PathRule G) {d : Orientation G}
    {ab : V × V} {p : List V} (h : 0 < q d ab (some p)) :
    0 < step q d (reversePath d p, true) := by
  classical
  rw [step, PMF.bind_apply]
  apply lt_of_lt_of_le _ (ENNReal.le_tsum ab)
  apply ENNReal.mul_pos
  · rw [PMF.uniformOfFintype_apply]
    exact (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
  · apply ne_of_gt
    rw [PMF.map_apply]
    apply lt_of_lt_of_le _ (ENNReal.le_tsum (some p))
    simpa using h

theorem self_pos (q : PathRule G) (hq : IsPathRule q) (d : Orientation G) : 0 < step q d (d,true) := by
  let v : V := Classical.choice inferInstance
  have h : q d (v,v) (some [v]) ≠ 0 := by
    obtain ⟨p,hp⟩ := (q d (v,v)).support_nonempty
    change q d (v,v) p ≠ 0 at hp
    have hp' := hq d (v,v) p hp
    cases p with
    | none => exact (hp' ⟨[v],diagonal v⟩).elim
    | some l =>
      have hl := diag_unique hp'
      subst l
      exact hp
  simpa only [reverse_single] using step_pos q (pos_iff_ne_zero.mpr h)

theorem exists_step (q : PathRule G) (hq : IsPathRule q) (d : Orientation G) :
    ∃ e : Orientation G, 0 < step q d (e, true) ∧
      (d = baseFin G → e = baseFin G) ∧
      (d ≠ baseFin G → pot e < pot d) := by
  classical
  by_cases hd : d = baseFin G
  · subst hd
    exact ⟨baseFin G, self_pos q hq (baseFin G), fun _ => rfl, fun h => (h rfl).elim⟩
  · have hne : ∃ u : V, (wrongIn d u).Nonempty := by
      by_contra h
      push_neg at h
      exact hd ((eq_baseFin_iff d).mpr h)
    let S : Finset V := Finset.univ.filter fun u : V => (wrongIn d u).Nonempty
    have hS : S.Nonempty := by
      obtain ⟨u, hu⟩ := hne
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    obtain ⟨u₀, hu₀S, hu₀min⟩ := Finset.exists_min_image S ord hS
    have hu₀ : (wrongIn d u₀).Nonempty := (Finset.mem_filter.mp hu₀S).2
    have hmin : ∀ x : V, ord x < ord u₀ → wrongIn d x = ∅ := by
      intro x hx
      by_contra hne'
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.nonempty_iff_ne_empty.mpr hne'⟩
      exact not_lt_of_ge (hu₀min x hxS) hx
    obtain ⟨v₀, hv₀⟩ := hu₀
    obtain ⟨hlt0, hadj0⟩ := mem_wrongIn.mp hv₀
    have hne0 : v₀ ≠ u₀ := fun h => lt_irrefl (ord u₀) (h ▸ hlt0)
    have hpair : IsDirectedPath d (v₀, u₀) [v₀, u₀] := by
      simp [IsDirectedPath, hne0, hadj0]
    obtain ⟨o, ho⟩ := (q d (v₀, u₀)).support_nonempty
    change q d (v₀, u₀) o ≠ 0 at ho
    have ho' := hq d (v₀, u₀) o ho
    cases o with
    | none => exact (ho' ⟨[v₀, u₀], hpair⟩).elim
    | some p =>
      have hp_pos : 0 < q d (v₀, u₀) (some p) := pos_iff_ne_zero.mpr ho
      have hp_dir : IsDirectedPath d (v₀, u₀) p := ho'
      obtain ⟨hhead, hlast, hnodup, hchain⟩ := hp_dir
      have hge_all : ∀ w ∈ p, ord u₀ ≤ ord w :=
        chain_ge hmin hchain hhead (le_of_lt hlt0)
      have hlen : 2 ≤ p.length := by
        cases p with
        | nil => simp at hhead
        | cons a xs =>
          cases xs with
          | nil =>
            have h1 : a = v₀ := by simpa using hhead
            have h2 : a = u₀ := by simpa using hlast
            exact (hne0 (h1.symm.trans h2)).elim
          | cons b ys => simp
      obtain ⟨w, hw_zip, hw_adj, hw_mem, hw_ne, hw_all⟩ :=
        path_last_edge hlast hnodup hchain hlen
      let d' := reversePath d p
      have hpre : ∀ x : V, ord x < ord u₀ → wrongIn d x = ∅ ∧ wrongIn d' x = ∅ := by
        intro x hx
        refine ⟨hmin x hx, ?_⟩
        ext y
        simp only [mem_wrongIn, Finset.notMem_empty, iff_false, not_and]
        intro hyx hadj'
        have hx_not_mem : x ∉ p := fun hxp => not_lt_of_ge (hge_all x hxp) hx
        have hnot_uses : ¬ ((y, x) ∈ p.zip p.tail ∨ (x, y) ∈ p.zip p.tail) := by
          rintro (h | h)
          · exact hx_not_mem (mem_of_mem_zip_tail h).2
          · exact hx_not_mem (mem_of_mem_zip_tail h).1
        have hadj : d.val.Adj y x := by
          simpa [d', reversePath, hnot_uses] using hadj'
        have hmem : y ∈ wrongIn d x := mem_wrongIn.mpr ⟨hyx, hadj⟩
        rw [hmin x hx] at hmem
        exact Finset.notMem_empty y hmem
      have hw_lt : ord u₀ < ord w := lt_of_le_of_ne (hge_all w hw_mem) (ord.injective.ne hw_ne.symm)
      have hw_in : w ∈ wrongIn d u₀ := mem_wrongIn.mpr ⟨hw_lt, hw_adj⟩
      have hsub : wrongIn d' u₀ ⊆ (wrongIn d u₀).erase w := by
        intro z hz
        obtain ⟨hzu, hadj'⟩ := mem_wrongIn.mp hz
        by_cases hzw : z = w
        · subst hzw
          exfalso
          have huses : (z, u₀) ∈ p.zip p.tail ∨ (u₀, z) ∈ p.zip p.tail := Or.inl hw_zip
          have hadj_rev : d.val.Adj u₀ z := by
            simpa [d', reversePath, huses] using hadj'
          exact (d.property z u₀).2 ⟨hw_adj, hadj_rev⟩
        · apply Finset.mem_erase.mpr
          refine ⟨hzw, mem_wrongIn.mpr ⟨hzu, ?_⟩⟩
          have hnot_uses : ¬ ((z, u₀) ∈ p.zip p.tail ∨ (u₀, z) ∈ p.zip p.tail) := by
            rintro (h | h)
            · exact hzw ((hw_all z u₀ h).2 rfl)
            · exact (hw_all u₀ z h).1 rfl
          simpa [d', reversePath, hnot_uses] using hadj'
      have hdec : (wrongIn d' u₀).card < (wrongIn d u₀).card :=
        lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hw_in)
      exact ⟨d', step_pos q hp_pos, fun h => (hd h).elim, fun _ => pot_lt_of_lex hpre hdec⟩

noncomputable def nextStep (q : PathRule G) (hq : IsPathRule q) (d : Orientation G) : Orientation G :=
  Classical.choose (exists_step q hq d)

theorem nextStep_pos (q : PathRule G) (hq : IsPathRule q) (d : Orientation G) :
    0 < step q d (nextStep q hq d, true) :=
  (Classical.choose_spec (exists_step q hq d)).1

theorem nextStep_base (q : PathRule G) (hq : IsPathRule q) :
    nextStep q hq (baseFin G) = baseFin G :=
  (Classical.choose_spec (exists_step q hq (baseFin G))).2.1 rfl

theorem nextStep_pot (q : PathRule G) (hq : IsPathRule q) (d : Orientation G)
    (hd : d ≠ baseFin G) : pot (nextStep q hq d) < pot d :=
  (Classical.choose_spec (exists_step q hq d)).2.2 hd

theorem nextStep_iter_le (q : PathRule G) (hq : IsPathRule q) :
    ∀ k : ℕ, ∀ d : Orientation G, pot d ≤ k → (nextStep q hq)^[k] d = baseFin G := by
  intro k
  induction k with
  | zero =>
    intro d hd
    by_contra hne
    have hlt := nextStep_pot q hq d hne
    omega
  | succ k ih =>
    intro d hd
    rw [Function.iterate_succ_apply]
    by_cases h : d = baseFin G
    · subst h
      rw [nextStep_base q hq]
      apply ih
      rw [pot_baseFin]
      exact Nat.zero_le k
    · have hlt := nextStep_pot q hq d h
      exact ih (nextStep q hq d) (by omega)

theorem bool_map (q : PathRule G) (hq : IsPathRule q) (d : Orientation G) (ab : V × V) :
    ((q d ab).map Option.isSome) true = @ite ℝ≥0∞ (∃ p, IsDirectedPath d ab p) (Classical.propDecidable _) 1 0 := by
  classical
  rw [PMF.map_apply]
  split_ifs with h
  · have hn : q d ab none = 0 := by
      by_contra hn
      exact hq d ab none hn h
    calc
      _ = ∑' p, q d ab p := tsum_congr fun p => by cases p <;> simp [hn]
      _ = 1 := (q d ab).tsum_coe
  · apply ENNReal.tsum_eq_zero.mpr
    intro p
    cases p with
    | none => simp
    | some l =>
      have hl : q d ab (some l) = 0 := by
        by_contra hl
        exact h ⟨l, hq d ab (some l) hl⟩
      simp [hl]

theorem step_reward (q : PathRule G) (hq : IsPathRule q) (d : Orientation G) :
    (((step q d).map Prod.snd) true).toReal = reachRate d := by
  classical
  unfold step
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
  have hh (ab : V × V) :
      PMF.map Prod.snd ((q d ab).map (fun | none => (d, false) | some p => (reversePath d p, true))) =
        (q d ab).map Option.isSome := by
    rw [PMF.map_comp]
    congr 1
    funext p
    cases p <;> rfl
  have hs : (∑ ab : V × V, (PMF.uniformOfFintype (V × V)) ab *
        (PMF.map Prod.snd (PMF.map (fun | none => (d, false) | some p => (reversePath d p, true)) (q d ab))) true) =
      ∑ ab : V × V, if ∃ p, IsDirectedPath d ab p then (↑(Fintype.card (V × V)) : ℝ≥0∞)⁻¹ else 0 := by
    apply Finset.sum_congr rfl
    intro ab _
    rw [hh, bool_map q hq, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
  erw [hs]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, reachRate, div_eq_mul_inv]
  congr 2
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext ab
  simp

instance : MeasurableSpace (Orientation G) := ⊤
instance : MeasurableSingletonClass (Orientation G) := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Orientation G × Bool) := ⊤
instance : MeasurableSingletonClass (Orientation G × Bool) := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Tape G) := tapeSpace G

abbrev Atom (G : SimpleGraph V) := Orientation G → Orientation G × Bool
abbrev samples (n : ℕ) (ω : Tape G) : Atom G := fun d => ω (n,d)

instance : Nonempty (Atom G) := ⟨fun d => (d,true)⟩
instance (q : PathRule G) : IsProbabilityMeasure (tapeLaw q) := by unfold tapeLaw; infer_instance

theorem samples_meas (n : ℕ) : Measurable (samples (G := G) n) :=
  measurable_pi_lambda _ fun d => measurable_pi_apply (n,d)

abbrev next (s : Orientation G) (a : Atom G) : Orientation G := (a s).1
abbrev good (s : Orientation G) (a : Atom G) : Bool := (a s).2

theorem state_run (s : Orientation G) (ω : Tape G) (n : ℕ) :
    TapeProof.run next (fun i => samples i ω) s n = state s ω n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [TapeProof.run, state, ih]

variable [Fintype (Orientation G)]

noncomputable def atomLaw (q : PathRule G) : Measure (Atom G) := Measure.pi (fun d => (step q d).toMeasure)
instance (q : PathRule G) : IsProbabilityMeasure (atomLaw q) := by unfold atomLaw; infer_instance

theorem samples_law (q : PathRule G) :
    Measure.map (fun ω : Tape G => fun n => samples n ω) (tapeLaw q) =
      Measure.infinitePi (fun _ : ℕ => atomLaw q) := by
  classical
  have h := Measure.infinitePi_map_curry (fun (_ : ℕ) (d : Orientation G) => (step q d).toMeasure)
  rw [MeasurableEquiv.coe_curry] at h
  change Measure.map (Function.curry : Tape G → ℕ → Atom G) (tapeLaw q) = _
  unfold tapeLaw atomLaw
  convert h using 2 <;> simp only [Measure.infinitePi_eq_pi]

theorem samples_iid (q : PathRule G) :
    iIndepFun (samples (G := G)) (tapeLaw q) ∧
      ∀ n, Measure.map (samples n) (tapeLaw q) = atomLaw q := by
  have hD (n : ℕ) : Measure.map (samples n) (tapeLaw q) = atomLaw q := by
    have hmeas : Measurable (fun ω : Tape G => fun n => samples n ω) :=
      measurable_pi_lambda _ samples_meas
    have h := Measure.infinitePi_map_eval (fun _ : ℕ => atomLaw q) n
    rwa [← samples_law q, Measure.map_map (measurable_pi_apply n) hmeas] at h
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map samples_meas).mpr ?_, hD⟩
  simp only [hD, samples_law]

theorem sample_eval (q : PathRule G) (n : ℕ) (s : Orientation G) :
    Measure.map (fun ω => samples n ω s) (tapeLaw q) = (step q s).toMeasure := by
  change Measure.map (Function.eval s ∘ samples n) (tapeLaw q) = _
  rw [← Measure.map_map (measurable_pi_apply s) (samples_meas n), (samples_iid q).2 n]
  exact (measurePreserving_eval (fun d => (step q d).toMeasure) s).map_eq

theorem one_marginal (q : PathRule G) {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    (f : Orientation G × Bool → B) (n : ℕ) (s : Orientation G) (b : B) :
    tapeLaw q {ω | f (samples n ω s) = b} = ((step q s).map f) b := by
  have hf : Measurable f := Measurable.of_discrete
  have he : Measurable (fun ω : Tape G => samples n ω s) := measurable_pi_apply (n,s)
  have h := congrArg (fun μ : Measure B => μ {b}) (PMF.toMeasure_map f (step q s) hf)
  change Measure.map f (step q s).toMeasure {b} = ((step q s).map f).toMeasure {b} at h
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), ← sample_eval q n s, Measure.map_map hf he,
    Measure.map_apply (hf.comp he) (measurableSet_singleton b)] at h
  exact h

theorem state_map (k : PMF (Orientation G × Bool)) (e : Orientation G) :
    (k.map Prod.fst) e = k (e,false) + k (e,true) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, ← eq_comm (b := e)]
  simp [add_comm]

theorem tapes_merge (q : PathRule G) (hq : IsPathRule q) :
    ∀ᵐ ω ∂(tapeLaw q), ∃ k : ℕ, ∀ s t : Orientation G,
      TapeProof.run next (fun i => samples i ω) s k = TapeProof.run next (fun i => samples i ω) t k := by
  classical
  let M : ℕ := (Finset.univ : Finset (Orientation G)).sup pot
  let a : Atom G := fun d => (nextStep q hq d, true)
  let w : Fin M → Atom G := fun _ => a
  have hRun (d : Orientation G) : TapeProof.run next (TapeProof.fromWord w) d M = baseFin G := by
    have hiter : ∀ k ≤ M, TapeProof.run next (TapeProof.fromWord w) d k = (nextStep q hq)^[k] d := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [TapeProof.run, ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply']
        have hlt : k < M := hk
        simp [TapeProof.fromWord, hlt, w, a, next]
    rw [hiter M le_rfl]
    exact nextStep_iter_le q hq M d (Finset.le_sup (Finset.mem_univ d))
  apply TapeProof.reset_ae next samples_meas (samples_iid q).1 (samples_iid q).2 w (baseFin G) hRun
  rw [← Measure.map_apply (TapeProof.win_meas samples_meas 0 M) (measurableSet_singleton w),
    TapeProof.win_map samples_meas (samples_iid q).1 (samples_iid q).2, Measure.pi_singleton]
  apply pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _
  unfold atomLaw
  rw [Measure.pi_singleton]
  apply Finset.prod_ne_zero_iff.mpr
  intro d _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact (nextStep_pos q hq d).ne'

set_option maxHeartbeats 1200000 in
theorem dynamic (q : PathRule G) (hq : IsPathRule q) :
    (∃ π : PMF (Orientation G), Stationary q π) ∧
    ∀ π : PMF (Orientation G), Stationary q π → ∀ d : Orientation G,
      let L : ℝ := ∑' e : Orientation G, (π e).toReal * reachRate e
      Tendsto (fun n : ℕ => ((tapeLaw q) {ω | success d ω n = true}).toReal) atTop (𝓝 L) ∧
      (∀ᵐ ω ∂(tapeLaw q), Tendsto (fun n : ℕ =>
        (∑ i ∈ Finset.range n, if success d ω i = true then (1 : ℝ) else 0) / (n : ℝ)) atTop (𝓝 L)) := by
  classical
  let P (s : Orientation G) := (step q s).map Prod.fst
  let R (s : Orientation G) := (step q s).map Prod.snd
  have hs (π : PMF (Orientation G)) : Stationary q π ↔ π.bind P = π := by
    unfold Stationary
    constructor
    · intro h
      apply PMF.ext
      intro e
      simp only [PMF.bind_apply, P, state_map]
      exact h e
    · intro h e
      have he := congrArg (fun p : PMF (Orientation G) => p e) h
      simpa only [PMF.bind_apply, P, state_map, transition] using he
  constructor
  · obtain ⟨π,hπ⟩ := TapeProof.stationary_exists P
    exact ⟨π,(hs π).mpr hπ⟩
  intro π hπ d
  dsimp only
  rw [tsum_fintype]
  let C := ∑ e, (π e).toReal * reachRate e
  have hC : ∑ e, (π e).toReal * (R e true).toReal = C := by
    simp only [C, R, step_reward q hq]
  let D (s : Orientation G) (n : ℕ) (ω : Tape G) := good (TapeProof.run next (fun i => samples i ω) s n) (samples n ω)
  have hD (s : Orientation G) := TapeProof.marginals next good P R samples_meas (samples_iid q).1
    (one_marginal q Prod.fst) (fun n s => one_marginal q Prod.snd n s true) s
  have hdEq (s : Orientation G) (n : ℕ) (ω : Tape G) : D s n ω = success s ω n := by
    simp only [D, state_run, success]
  have hae := tapes_merge q hq
  have hlim := TapeProof.mean_limit (D := D) ((hs π).mp hπ) (fun s => (hD s).2)
    (fun s t => TapeProof.coupling_prob (hD s).1 (hD t).1 (by
      filter_upwards [hae] with ω hω
      obtain ⟨k,hk⟩ := hω
      filter_upwards [eventually_ge_atTop k] with n hn
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
      simp only [D, TapeProof.run_shift, hk s t])) d
  rw [hC] at hlim
  constructor
  · simpa only [hdEq] using hlim
  · let g (s : Orientation G) (a : Atom G) : ℝ := if good s a = true then 1 else 0
    have hg (s : Orientation G) (a : Atom G) : 0 ≤ g s a ∧ g s a ≤ 1 := by unfold g; split_ifs <;> norm_num
    have hInt (n : ℕ) := TapeProof.finite_comp_int (μ := tapeLaw q) ((hD d).1 n) (fun b : Bool => if b = true then (1 : ℝ) else 0)
    have hMean (n : ℕ) : (∫ ω, g (TapeProof.run next (fun i => samples i ω) d n) (samples n ω) ∂(tapeLaw q)) =
        (tapeLaw q {ω | D d n ω = true}).toReal := TapeProof.bool_int ((hD d).1 n)
    have hfreq := TapeProof.as_limit next g hg d C samples_meas (samples_iid q).1 (samples_iid q).2 hae hInt
      (by simpa only [hMean] using hlim)
    filter_upwards [hfreq] with ω hω
    refine hω.congr' (.of_forall fun n => ?_)
    simp only [TapeProof.score, g, state_run, good, samples, success]
    congr 1
end OrientationProof

namespace OrientationProof
open Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V}

def fits (d : Orientation G) (s : Finset (V × V)) : Prop :=
  ∀ z ∈ s, d.val.Adj z.1 z.2

def mark (p : Prop) : ℝ := if p then 1 else 0

theorem chain (d : Orientation G) (p : List V) :
    fits d (p.zip p.tail).toFinset ↔ p.IsChain d.val.Adj := by
  induction p with
  | nil => simp [fits]
  | cons a p ih =>
    cases p with
    | nil => simp [fits]
    | cons b l =>
      simp [fits, List.isChain_cons_cons] at ih ⊢
      exact fun _ => ih

theorem paths [Fintype V] (d : Orientation G) (ab : V × V) :
    (∃ t ∈ pathSets ab, fits d t) ↔ ∃ p, IsDirectedPath d ab p := by
  simp only [pathSets, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_,⟨p,h,k,n,rfl⟩,f⟩
    exact ⟨p,h,k,n,(chain d p).mp f⟩
  · rintro ⟨p,h,k,n,f⟩
    exact ⟨_,⟨p,h,k,n,rfl⟩,(chain d p).mpr f⟩

variable [Fintype V] [Fintype (Orientation G)]

theorem count_valid (s : Finset (V × V))
    (h : ∀ z ∈ s, G.Adj z.1 z.2 ∧ z.swap ∉ s) :
    (∑ d : Orientation G, mark (fits d s)) =
      (Fintype.card (Orientation G) : ℝ) * (1/2 : ℝ)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [fits, mark]
  | @insert z s hz ih =>
    obtain ⟨a,b⟩ := z
    have hab : G.Adj a b := (h (a,b) (by simp)).1
    have hba : (b,a) ∉ s := fun k => (h (a,b) (by simp)).2 (Finset.mem_insert_of_mem k)
    specialize ih (fun y hy => by
      obtain ⟨k,l⟩ := h y (Finset.mem_insert_of_mem hy)
      exact ⟨k,fun m => l (Finset.mem_insert_of_mem m)⟩)
    let f (d : Orientation G) := reversePath d [a,b]
    have inv : Function.Involutive f := by
      intro d
      apply ext
      intro u v
      simp only [f, reverse_pair]
      split_ifs <;> tauto
    let F (d : Orientation G) := mark (fits d (insert (a,b) s))
    have pair (d : Orientation G) : F d + F (f d) = mark (fits d s) := by
      have keep : fits (f d) s ↔ fits d s := by
        unfold fits
        apply forall_congr'
        rintro ⟨u,v⟩
        apply forall_congr'
        intro huv
        have hn : ¬ ((u = a ∧ v = b) ∨ (v = a ∧ u = b)) := by
          rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> contradiction
        simp [f, reverse_pair, hn]
      have ins (e : Orientation G) :
          fits e (insert (a,b) s) ↔ e.val.Adj a b ∧ fits e s := by simp [fits]
      have flip : (f d).val.Adj a b ↔ d.val.Adj b a := by simp [f, reverse_pair]
      have ho := (d.property a b).1.mp hab
      have hn := (d.property a b).2
      simp only [F, ins, keep, flip, mark]
      split_ifs <;> first | norm_num; done | tauto
    have he := Equiv.sum_comp (inv.toPerm f) F
    change (∑ d, F (f d)) = ∑ d, F d at he
    have hp := Finset.sum_congr (rfl : (Finset.univ : Finset (Orientation G)) = _) (fun d _ => pair d)
    rw [Finset.sum_add_distrib, he, ih] at hp
    rw [Finset.card_insert_of_notMem hz, pow_succ]
    change (∑ d, F d) = _
    linarith

theorem count (s : Finset (V × V)) :
    (∑ d : Orientation G, mark (fits d s)) =
      (Fintype.card (Orientation G) : ℝ) * weight G s := by
  unfold weight
  split
  · exact count_valid s ‹_›
  · rename_i h
    have no (d : Orientation G) : ¬ fits d s := by
      intro f
      apply h
      rintro ⟨a,b⟩ k
      exact ⟨(d.property a b).1.mpr (.inl (f _ k)), fun l =>
        (d.property a b).2 ⟨f _ k, f (b,a) l⟩⟩
    simp [mark, no]

theorem unions (s : Finset (V × V)) (ts : List (Finset (V × V))) :
    (∑ d : Orientation G, mark (fits d s ∧ ∃ t ∈ ts, fits d t)) =
      (Fintype.card (Orientation G) : ℝ) * unionProb G s ts := by
  induction ts generalizing s with
  | nil => simp [mark, unionProb]
  | cons t ts ih =>
    rw [unionProb, mul_sub, mul_add, ← count, ← ih, ← ih,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have hu : fits d (s ∪ t) ↔ fits d s ∧ fits d t := by simp [fits, or_imp, forall_and]
    simp only [hu, List.mem_cons, exists_eq_or_imp]
    have iden (A B C : Prop) :
        mark (A ∧ (B ∨ C)) = mark (A ∧ B) + mark (A ∧ C) - mark ((A ∧ B) ∧ C) := by
      by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> norm_num [mark,a,b,c]
    exact iden (fits d s) (fits d t) (∃ a ∈ ts, fits d a)

theorem rates (d : Orientation G) :
    reachRate d = (∑ ab : V × V, mark (∃ t ∈ pathSets ab, fits d t)) /
      (Fintype.card (V × V) : ℝ) := by
  unfold reachRate
  congr 1
  simp only [paths, mark, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Set.ncard_coe_finset]
  congr 2
  ext
  simp

end
end OrientationProof

namespace OrientationProof
open Classical
variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
  [Fintype (Orientation G)] (q : PathRule G)

theorem row (d : Orientation G) :
    ∑ e, (transition q d e).toReal = 1 := by
  let p := (step q d).map Prod.fst
  have he (e : Orientation G) : transition q d e = p e := (state_map _ _).symm
  simp only [he]
  rw [← ENNReal.toReal_sum (fun e _ => p.apply_ne_top e)]
  simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal p.tsum_coe

theorem evalSys (x : Orientation G → ℝ) (d : Orientation G) :
    (system q).mulVec x d =
      x d - (∑ e, (transition q d e).toReal * x e) + ∑ e, x e := by
  simp [Matrix.mulVec, dotProduct, system, add_mul, sub_mul, ite_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem average (π : PMF (Orientation G)) (hp : Stationary q π)
    (x : Orientation G → ℝ) :
    (∑ d, (π d).toReal * (system q).mulVec x d) = ∑ e, x e := by
  have hn : ∑ d, (π d).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun d _ => π.apply_ne_top d)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal π.tsum_coe
  have hs (e : Orientation G) :
      ∑ d, (π d).toReal * (transition q d e).toReal = (π e).toReal := by
    have h := congrArg ENNReal.toReal (hp e)
    rw [tsum_fintype, ENNReal.toReal_sum] at h
    · simpa only [ENNReal.toReal_mul] using h
    · intro d _
      apply ENNReal.mul_ne_top (π.apply_ne_top d)
      rw [show transition q d e = ((step q d).map Prod.fst) e from (state_map _ _).symm]
      exact PMF.apply_ne_top _ _
  have he : (∑ d, (π d).toReal * (∑ e, (transition q d e).toReal * x e)) =
      ∑ e, (π e).toReal * x e := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hs]
  simp only [evalSys, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [he, sub_self, zero_add, ← Finset.sum_mul, hn, one_mul]

theorem invertibleSys (hq : IsPathRule q) (π : PMF (Orientation G)) (hp : Stationary q π) :
    IsUnit (system q).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let x := u - v
  have hx : (system q).mulVec x = 0 := by
    rw [show x = u - v from rfl, Matrix.mulVec_sub, huv, sub_self]
  have hz := average q π hp x
  simp only [hx, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hz
  have harmonic (d : Orientation G) :
      ∑ e, (transition q d e).toReal * x e = x d := by
    have h := evalSys q x d
    rw [hx, Pi.zero_apply, ← hz, add_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  have ht (d : Orientation G) : 0 < (transition q d (nextStep q hq d)).toReal := by
    apply ENNReal.toReal_pos
    · exact (lt_of_lt_of_le (nextStep_pos q hq d) le_add_self).ne'
    · unfold transition
      rw [← state_map]
      exact PMF.apply_ne_top _ _
  obtain ⟨dmax, _, hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  obtain ⟨dmin, _, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have upper (d : Orientation G) := hmax d (Finset.mem_univ d)
  have lower (d : Orientation G) := hmin d (Finset.mem_univ d)
  have move_max (d : Orientation G) (hd : x d = x dmax) :
      x (nextStep q hq d) = x dmax := by
    by_contra h
    have hlt : (∑ t, (transition q d t).toReal * x t) <
        ∑ t, (transition q d t).toReal * x dmax :=
      Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (upper t) ENNReal.toReal_nonneg)
        ⟨_, Finset.mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (upper _) h) (ht d)⟩
    rw [harmonic, ← Finset.sum_mul, row, one_mul, hd] at hlt
    exact lt_irrefl _ hlt
  have move_min (d : Orientation G) (hd : x d = x dmin) :
      x (nextStep q hq d) = x dmin := by
    by_contra h
    have hlt : (∑ t, (transition q d t).toReal * x dmin) <
        ∑ t, (transition q d t).toReal * x t :=
      Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (lower t) ENNReal.toReal_nonneg)
        ⟨_, Finset.mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (lower _) (Ne.symm h)) (ht d)⟩
    rw [harmonic, ← Finset.sum_mul, row, one_mul, hd] at hlt
    exact lt_irrefl _ hlt
  have iter_max (k : ℕ) : x ((nextStep q hq)^[k] dmax) = x dmax := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact move_max _ ih
  have iter_min (k : ℕ) : x ((nextStep q hq)^[k] dmin) = x dmin := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact move_min _ ih
  let M : ℕ := (Finset.univ : Finset (Orientation G)).sup pot
  have hbase_max : x (baseFin G) = x dmax := by
    rw [← nextStep_iter_le q hq M dmax (Finset.le_sup (Finset.mem_univ dmax))]
    exact iter_max M
  have hbase_min : x (baseFin G) = x dmin := by
    rw [← nextStep_iter_le q hq M dmin (Finset.le_sup (Finset.mem_univ dmin))]
    exact iter_min M
  have constant (d : Orientation G) : x d = x (baseFin G) :=
    le_antisymm (hbase_max ▸ upper d) (hbase_min ▸ lower d)
  have hm0 : x (baseFin G) = 0 := by
    simp only [constant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (by positivity)
  exact sub_eq_zero.mp (show x = 0 from funext fun d => (constant d).trans hm0)

theorem stationary_formula (hi : IsUnit (system q).det)
    (π : PMF (Orientation G)) (hp : Stationary q π) (e : Orientation G) :
    (π e).toReal = ∑ d : Orientation G, (system q)⁻¹ d e := by
  let δ : Orientation G → ℝ := fun d => if d = e then 1 else 0
  have h := average q π hp ((system q)⁻¹.mulVec δ)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hi, Matrix.one_mulVec] at h
  have hlhs : (∑ d, (π d).toReal * δ d) = (π e).toReal := by
    simp [δ]
  have hrhs : (∑ d, ((system q)⁻¹.mulVec δ) d) = ∑ d, (system q)⁻¹ d e := by
    apply Finset.sum_congr rfl
    intro d _
    simp [Matrix.mulVec, dotProduct, δ]
  rw [hlhs, hrhs] at h
  exact h

end OrientationProof

end OMA.P_mo_322484_c3

open OMA.S_mo_322484_c3 OMA.P_mo_322484_c3.OrientationProof in
theorem OMA.solution : type_of% @OMA.S_mo_322484_c3.main := by
  intro V _ _ G
  classical
  constructor
  · letI := Fintype.ofFinite (Orientation G)
    rw [static G, tsum_fintype, Nat.card_eq_fintype_card]
    have hu (ab : V × V) :
        (∑ d : Orientation G, mark (∃ t ∈ pathSets ab, fits d t)) =
        (Fintype.card (Orientation G) : ℝ) * unionProb G ∅ (pathSets ab) := by
      simpa only [show ∀ d : Orientation G, fits d ∅ from fun d => by simp [fits], true_and]
        using unions (G := G) ∅ (pathSets ab)
    simp only [rates, ← Finset.sum_div]
    rw [Finset.sum_comm, show (∑ ab : V × V, ∑ d : Orientation G,
        mark (∃ t ∈ pathSets ab, fits d t)) = _ from Finset.sum_congr rfl (fun ab _ => hu ab),
        ← Finset.mul_sum]
    have hn : (Fintype.card (Orientation G) : ℝ) ≠ 0 := by positivity
    field_simp
  · intro _ q hq
    obtain ⟨⟨π, hp⟩, h⟩ := dynamic q hq
    have hi := invertibleSys q hq π hp
    refine ⟨hi, ⟨π, hp, fun π' hp' => ?_⟩, fun π' hp' e => stationary_formula q hi π' hp' e, fun d => ?_⟩
    · apply PMF.ext
      intro e
      apply (ENNReal.toReal_eq_toReal_iff' (π'.apply_ne_top e) (π.apply_ne_top e)).mp
      rw [stationary_formula q hi π' hp' e, stationary_formula q hi π hp e]
    · have hl : limitRate q = ∑' e, (π e).toReal * reachRate e := by
        rw [tsum_fintype]
        unfold limitRate
        rw [← average q π hp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hi, Matrix.one_mulVec]
      rw [hl]
      exact h π hp d
