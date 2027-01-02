import OMAStatements.S_mo_336543_c3

/-!
Opposite rays produce a two-term profile in one variable. Differences that preserve the
argument on each other line eliminate its contribution. Conversely, a vanishing forward
difference gives a relation on points whose slopes are consecutive integers.

The six-point witnesses for the three test cases use the relations from mo-336543-c2.
-/

namespace OMA.P_mo_336543_c3
open OMA.S_mo_336543_c3
open Finset Function fwdDiff

private lemma pairing_add {d : ℕ} (w v x : Fin d → ℝ) :
    pairing (w + v) x = pairing w x + pairing v x := by
  simp [pairing, Pi.add_apply, add_mul, sum_add_distrib]

private lemma pairing_smul_left {d : ℕ} (a : ℝ) (w x : Fin d → ℝ) :
    pairing (a • w) x = a * pairing w x := by
  simp [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

private lemma pairing_smul_right {d : ℕ} (a : ℝ) (w x : Fin d → ℝ) :
    pairing w (a • x) = a * pairing w x := by
  simp [pairing, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_sum]

private lemma pairing_single {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    pairing (Pi.single i 1) x = x i := by
  classical
  rw [pairing, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private lemma separates {d : ℕ} {x y : Fin d → ℝ} (hx : ∀ a : ℝ, x ≠ a • y) :
    ∃ v, pairing v y = 0 ∧ pairing v x = 1 := by
  by_contra! hn
  have hz (v : Fin d → ℝ) (hv : pairing v y = 0) : pairing v x = 0 := by
    by_contra h
    have he := hn ((pairing v x)⁻¹ • v) (by simp [pairing_smul_left, hv])
    exact he (by simp [pairing_smul_left, h])
  by_cases hy : y = 0
  · apply hx 0
    ext i
    simpa only [pairing_single, zero_smul, Pi.zero_apply] using
      hz (Pi.single i 1) (by simp [hy, pairing])
  · obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra! hn'
      exact hy (funext hn')
    apply hx (x j / y j)
    ext i
    have hzero : pairing (Pi.single i 1 + (-(y i / y j)) • Pi.single j 1) y = 0 := by
      simp only [pairing_add, pairing_smul_left, pairing_single]
      field_simp
      ring
    have he := hz _ hzero
    simp only [pairing_add, pairing_smul_left, pairing_single] at he
    change x i = x j / y j * y i
    field_simp at he ⊢
    linarith only [he]

private lemma pairing_surjective {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    Surjective (fun w => pairing w x) := by
  have h : ∀ a : ℝ, x ≠ a • (0 : Fin d → ℝ) := by simpa using hx
  obtain ⟨v, _, hv⟩ := separates h
  intro t
  exact ⟨t • v, by simp [pairing_smul_left, hv]⟩

private lemma isolate {ι : Type*} {d : ℕ} {x : Fin d → ℝ}
    (hx : x ≠ 0) (y : ι → Fin d → ℝ) (s : Finset ι)
    (hsep : ∀ i ∈ s, ∀ a : ℝ, x ≠ a • y i)
    (f : ℝ → ℝ) (g : ι → ℝ → ℝ)
    (hsum : ∀ w, f (pairing w x) + ∑ i ∈ s, g i (pairing w (y i)) = 0) :
    FiniteDifferencePolynomial f := by
  classical
  refine ⟨s.card, fun h => ?_⟩
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    funext t
    obtain ⟨w, rfl⟩ := pairing_surjective hx t
    simpa using hsum w
  | insert j s hj ih =>
    obtain ⟨v, hv, hxv⟩ := separates (hsep j (mem_insert_self j s))
    rw [card_insert_of_notMem hj, iterate_succ_apply]
    apply ih (fun i hi => hsep i (mem_insert_of_mem hi)) (fwdDiff h f)
      (fun i => fwdDiff (h * pairing v (y i)) (g i))
    intro w
    have ha := hsum (w + h • v)
    have hb := hsum w
    rw [sum_insert hj] at ha hb
    simp only [pairing_add, pairing_smul_left, hv, hxv, mul_one, mul_zero, add_zero] at ha
    simp only [fwdDiff, sum_sub_distrib]
    linarith only [ha, hb]

private lemma relation {ι : Type*} [Fintype ι] {d : ℕ} (φ : ℝ → ℝ)
    (x : ι → Fin d → ℝ) :
    LinearIndependent ℝ (ridge φ x) ↔
      ∀ c : ι → ℝ, (∀ w, ∑ i, c i * φ (pairing w (x i)) = 0) → ∀ i, c i = 0 := by
  rw [Fintype.linearIndependent_iff]
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ridge]

private lemma single_profile {ι : Type*} [Fintype ι] {d : ℕ}
    (φ : ℝ → ℝ) (x : ι → Fin d → ℝ) (c : ι → ℝ) (k : ι)
    (hk : x k ≠ 0) (hsep : ∀ i, i ≠ k → ∀ a : ℝ, x k ≠ a • x i)
    (hsum : ∀ w, ∑ i, c i * φ (pairing w (x i)) = 0) :
    FiniteDifferencePolynomial (fun z => c k * φ z) := by
  classical
  apply isolate hk x (univ.erase k) (fun i hi => hsep i (mem_erase.1 hi).1) _
    (fun i z => c i * φ z)
  intro w
  rw [add_comm, sum_erase_add _ _ (mem_univ k)]
  exact hsum w

private lemma negative_partner {ι : Type*} {d : ℕ} {x : ι → Fin d → ℝ}
    (hx : NoPositiveMultiple x) {k i : ι} (hi : i ≠ k) (hk : x k ≠ 0)
    {a : ℝ} (ha : x k = a • x i) :
    ∃ r : ℝ, 0 < r ∧ x i = (-r) • x k := by
  have han : a < 0 := by
    rcases lt_trichotomy a 0 with h | rfl | h
    · exact h
    · exact (hk (by simpa using ha)).elim
    · exact (hx k i hi.symm a h ha).elim
  refine ⟨-a⁻¹, neg_pos.mpr (inv_lt_zero.mpr han), ?_⟩
  rw [neg_neg, ha, smul_smul, inv_mul_cancel₀ han.ne, one_smul]

private lemma ray_coefficients {ι : Type*} [Fintype ι] {d : ℕ} {φ : ℝ → ℝ}
    (hφ : OppositeRayCriterion φ) (x : ι → Fin d → ℝ) (hx : NoPositiveMultiple x)
    (c : ι → ℝ) (hsum : ∀ w, ∑ i, c i * φ (pairing w (x i)) = 0)
    (k : ι) (hk : x k ≠ 0) : c k = 0 := by
  classical
  by_contra hc
  by_cases hp : ∃ j, j ≠ k ∧ ∃ r : ℝ, 0 < r ∧ x j = (-r) • x k
  · obtain ⟨j, hj, r, hr, he⟩ := hp
    have hsep : ∀ i ∈ (univ.erase k).erase j, ∀ a : ℝ, x k ≠ a • x i := by
      intro i hi a ha
      obtain ⟨t, ht, hti⟩ := negative_partner hx (mem_erase.1 (mem_erase.1 hi).2).1 hk ha
      apply hx j i (mem_erase.1 hi).1.symm (r / t) (div_pos hr ht)
      rw [he, hti, smul_smul]
      congr 1
      field_simp
    apply hφ r hr (c k) (c j) (Or.inl hc)
    apply isolate hk x ((univ.erase k).erase j) hsep _ (fun i z => c i * φ z)
    intro w
    let f : ι → ℝ := fun i => c i * φ (pairing w (x i))
    have hf : ∑ i ∈ (univ.erase k).erase j, f i + f j + f k = 0 := by
      rw [sum_erase_add _ _ (mem_erase.2 ⟨hj, mem_univ j⟩),
        sum_erase_add _ _ (mem_univ k)]
      exact hsum w
    have hej : f j = c j * φ (-r * pairing w (x k)) := by
      simp only [f]
      rw [he, pairing_smul_right]
    rw [hej] at hf
    change f k + c j * φ (-r * pairing w (x k)) + _ = 0
    linarith only [hf]
  · have hsep : ∀ i, i ≠ k → ∀ a : ℝ, x k ≠ a • x i := by
      intro i hi a ha
      exact hp ⟨i, hi, negative_partner hx hi hk ha⟩
    exact hφ 1 zero_lt_one (c k) 0 (Or.inl hc)
      (by simpa using single_profile φ x c k hk hsep hsum)

private lemma on_rays {φ : ℝ → ℝ} (hφ : OppositeRayCriterion φ) :
    IndependentOnRays φ :=
  fun _ _ x hn hx => (relation φ x).2 fun c hsum k =>
    ray_coefficients hφ x hx c hsum k (hn k)

private lemma including_zero {φ : ℝ → ℝ} (h0 : φ 0 ≠ 0) (hφ : OppositeRayCriterion φ) :
    IndependentIncludingZero φ := by
  intro n d x hx
  apply (relation φ x).2
  intro c hsum k
  by_cases hk : x k = 0
  · have ho : ∀ i ∈ univ.erase k, c i * φ (pairing (0 : Fin d → ℝ) (x i)) = 0 := by
      intro i hi
      have hxi : x i ≠ 0 := by
        intro he
        exact hx i k (mem_erase.1 hi).1 1 zero_lt_one (by simp [he, hk])
      simp [ray_coefficients hφ x hx c hsum i hxi]
    have h := hsum 0
    rw [← sum_erase_add _ _ (mem_univ k), sum_eq_zero ho, zero_add] at h
    exact (mul_eq_zero.mp (by simpa [pairing] using h)).resolve_right h0
  · exact ray_coefficients hφ x hx c hsum k hk

private lemma value_at_zero {φ : ℝ → ℝ} (h : IndependentIncludingZero φ) : φ 0 ≠ 0 := by
  intro h0
  have hi := h 1 0 (fun _ => 0) (by
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim)
  have he := (relation φ (fun _ : Fin 1 => (0 : Fin 0 → ℝ))).1 hi (fun _ => 1)
    (by intro w; simp [pairing, h0]) 0
  exact one_ne_zero he

private lemma on_lines {φ : ℝ → ℝ} (hφ : ¬ FiniteDifferencePolynomial φ) :
    IndependentOnLines φ := by
  intro n d x hn hx
  apply (relation φ x).2
  intro c hsum k
  by_contra hc
  obtain ⟨m, hm⟩ := single_profile φ x c k (hn k) (fun i hi => hx k i hi.symm) hsum
  apply hφ
  refine ⟨m, fun h => ?_⟩
  have he := hm h
  change (fwdDiff h)^[m] (c k • φ) = 0 at he
  rw [fwdDiff_iter_const_smul] at he
  exact (smul_eq_zero.mp he).resolve_left hc

private def slope (i : ℕ) : Fin 2 → ℝ := ![1, (i : ℝ)]

private lemma scaled_slope_nonzero {i : ℕ} {s : ℝ} (hs : s ≠ 0) : s • slope i ≠ 0 := by
  intro h
  exact hs (by simpa [slope] using congrFun h 0)

private lemma scaled_slope_eq {i j : ℕ} {s t : ℝ} (hs : s ≠ 0)
    (h : s • slope i = t • slope j) : s = t ∧ i = j := by
  have h0 : s = t := by simpa [slope] using congrFun h 0
  have h1 : s * (i : ℝ) = s * (j : ℝ) := by
    simpa [slope, ← h0] using congrFun h 1
  exact ⟨h0, Nat.cast_injective (mul_left_cancel₀ hs h1)⟩

private lemma pairing_slope (w : Fin 2 → ℝ) (i : ℕ) :
    pairing w (slope i) = w 0 + (i : ℝ) * w 1 := by
  simp [pairing, slope, Fin.sum_univ_two, mul_comm]

private noncomputable def diffWeight (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  ((-1 : ℤ) ^ (m - i) * m.choose i : ℤ)

private lemma diffWeight_last (m : ℕ) : diffWeight m (Fin.last m) = 1 := by
  simp [diffWeight]

private lemma difference_relation (f : ℝ → ℝ) (m : ℕ)
    (hf : ∀ h : ℝ, (fwdDiff h)^[m] f = 0) (w : Fin 2 → ℝ) :
    ∑ i : Fin (m + 1), diffWeight m i * f (pairing w (slope i)) = 0 := by
  have he := congrFun (hf (w 1)) (w 0)
  rw [fwdDiff_iter_eq_sum_shift, ← Fin.sum_univ_eq_sum_range] at he
  simpa [diffWeight, pairing_slope, zsmul_eq_mul, nsmul_eq_mul] using he

private lemma necessity_lines {φ : ℝ → ℝ} (hφ : IndependentOnLines φ) :
    ¬ FiniteDifferencePolynomial φ := by
  rintro ⟨m, hm⟩
  let x : Fin (m + 1) → Fin 2 → ℝ := fun i => slope i
  have hn (i : Fin (m + 1)) : x i ≠ 0 := by
    simpa [x] using scaled_slope_nonzero (i := i.val) one_ne_zero
  have hx : NonProportional x := by
    intro i j hij a ha
    exact hij (Fin.ext (scaled_slope_eq one_ne_zero (by simpa [x] using ha)).2)
  have he := (relation φ x).1 (hφ _ _ x hn hx) (diffWeight m)
    (difference_relation φ m hm) (Fin.last m)
  simp [diffWeight_last] at he

private def rayScale (r : ℝ) : Bool → ℝ
  | false => 1
  | true => -r

private lemma rayScale_ne {r : ℝ} (hr : 0 < r) (b : Bool) : rayScale r b ≠ 0 := by
  cases b <;> simp [rayScale, hr.ne']

private lemma pair_directions {r : ℝ} (hr : 0 < r) (m : ℕ) :
    NoPositiveMultiple (fun p : Bool × Fin (m + 1) => rayScale r p.1 • slope p.2) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ hij a ha he
  have hs : rayScale r b = a * rayScale r c ∧ i.val = j.val :=
    scaled_slope_eq (rayScale_ne hr b) (by simpa only [smul_smul] using he)
  have hb : b = c := by
    cases b <;> cases c <;> try rfl
    · exfalso
      have hn : a * -r < 0 := mul_neg_of_pos_of_neg ha (neg_neg_of_pos hr)
      simp only [rayScale] at hs
      linarith only [hs.1, hn]
    · simp only [rayScale, mul_one] at hs
      linarith only [hs.1, ha, hr]
  exact hij (Prod.ext hb (Fin.ext hs.2))

private lemma reindex_rays {ι : Type} [Fintype ι] {d : ℕ} {φ : ℝ → ℝ}
    (h : IndependentOnRays φ) (x : ι → Fin d → ℝ)
    (hn : ∀ i, x i ≠ 0) (hx : NoPositiveMultiple x) :
    LinearIndependent ℝ (ridge φ x) := by
  let e := (Fintype.equivFin ι).symm
  apply (linearIndependent_equiv e).1
  exact h _ _ (x ∘ e) (fun i => hn (e i))
    (fun i j hij => hx (e i) (e j) (fun he => hij (e.injective he)))

private lemma necessity_rays {φ : ℝ → ℝ} (hφ : IndependentOnRays φ) :
    OppositeRayCriterion φ := by
  intro r hr a b hab
  rintro ⟨m, hm⟩
  let x : Bool × Fin (m + 1) → Fin 2 → ℝ :=
    fun p => rayScale r p.1 • slope p.2
  let c : Bool × Fin (m + 1) → ℝ :=
    fun p => diffWeight m p.2 * (if p.1 then b else a)
  have hn (p : Bool × Fin (m + 1)) : x p ≠ 0 :=
    scaled_slope_nonzero (rayScale_ne hr p.1)
  have hli := reindex_rays hφ x hn (pair_directions hr m)
  have hsum : ∀ w, ∑ p, c p * φ (pairing w (x p)) = 0 := by
    intro w
    rw [Fintype.sum_prod_type_right]
    simp only [c, x, Fintype.sum_bool, rayScale, Bool.false_eq_true, if_false, if_true,
      pairing_smul_right, one_mul]
    simpa only [mul_add, mul_assoc, add_comm] using difference_relation _ m hm w
  have he := (relation φ x).1 hli c hsum
  have ha : a = 0 := by simpa [c, diffWeight_last] using he (false, Fin.last m)
  have hb : b = 0 := by simpa [c, diffWeight_last] using he (true, Fin.last m)
  exact hab.elim (fun h => h ha) (fun h => h hb)

/-- The six points on opposite rays used for the test cases in mo-336543-c2. -/
private def pts6 : Fin 6 → Fin 2 → ℝ :=
  ![![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1]]

private lemma fails (φ : ℝ → ℝ) (c : Fin 6 → ℝ) (hc : c 0 ≠ 0)
    (h : ∀ w : Fin 2 → ℝ, ∑ i, c i * φ (pairing w (pts6 i)) = 0) :
    FailsOnNonzeroRays φ := by
  refine ⟨6, 2, pts6, fun i => by fin_cases i <;> simp [pts6],
    fun i j hij α hα h' => ?_, fun hli => hc ((relation φ pts6).1 hli c h 0)⟩
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  fin_cases i <;> fin_cases j <;> simp [pts6] at hij h0 h1 <;> linarith

private lemma fails_of_odd_part (φ : ℝ → ℝ) (hφ : ∀ z, φ z - φ (-z) = z) :
    FailsOnNonzeroRays φ :=
  fails φ ![1, -1, 1, -1, -1, 1] one_ne_zero fun w => by
    have e := hφ (w 0 + w 1)
    rw [neg_add] at e
    simp [pairing, Fin.sum_univ_succ, pts6]
    linarith only [hφ (w 0), hφ (w 1), e]

private lemma fails_of_even_part (φ : ℝ → ℝ) (hφ : ∀ z, φ z + φ (-z) = 1) :
    FailsOnNonzeroRays φ :=
  fails φ ![1, 1, -1, -1, 0, 0] one_ne_zero fun w => by
    simp [pairing, Fin.sum_univ_succ, pts6]
    linarith only [hφ (w 0), hφ (w 1)]

theorem complete : type_of% @OMA.S_mo_336543_c3.main :=
  ⟨fun _ => ⟨necessity_rays, on_rays⟩,
    fun _ => ⟨fun h => ⟨value_at_zero h, necessity_rays (fun n d x _ hx => h n d x hx)⟩,
      fun h => including_zero h.1 h.2⟩,
    fun _ => ⟨necessity_lines, on_lines⟩,
    fails_of_odd_part _ fun z => by
      rw [show 1 + Real.exp z = Real.exp z * (1 + Real.exp (-z)) by
          rw [mul_add, ← Real.exp_add]; simp [add_comm],
        Real.log_mul (by positivity) (by positivity), Real.log_exp, add_sub_cancel_right],
    fails_of_odd_part _ fun z => by rw [max_comm, max_comm 0]; exact max_zero_sub_eq_self z,
    fails_of_even_part _ fun z => by
      simp only [one_div, ← Real.sigmoid_def, Real.sigmoid_neg, add_sub_cancel]⟩

end OMA.P_mo_336543_c3

theorem OMA.solution : type_of% @OMA.S_mo_336543_c3.main := OMA.P_mo_336543_c3.complete
