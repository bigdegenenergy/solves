import OMAStatements.S_mo_179991_c3

/-!
Proof of `OMA.S_mo_179991_c3.main`.

The binary functional-equation uniqueness argument for `tsallis` and `renyi`
reuses the structure from `mo-179991-c2`. The remaining sections prove the
event-information characterization, q-exponential identities, derivation of
q-branching and the q-deformed FEI from event information, n-ary entropy
characterizations, and the q → 1 limits to classical FEI and Shannon entropy.
-/

open OMA.S_mo_179991_c3 Real Filter

namespace OMA.P_mo_179991_c3

variable {q : ℝ}

private theorem qInfo_mul (hq : q ≠ 1) (p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    qInformation q (p * r) = qInformation q p + qInformation q r +
      (1 - q) * qInformation q p * qInformation q r := by
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  unfold qInformation
  rw [Real.mul_rpow hp.le hr.le]
  field_simp
  ring

private theorem qInfo_eq_qLog (p : ℝ) (hp : 0 < p) :
    qInformation q p = qLog q (1 / p) := by
  unfold qInformation qLog
  rw [one_div, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, neg_sub]

private theorem qExp_zero : qExp q 0 = 1 := by
  unfold qExp
  simp

private theorem qExp_hasDerivAt (hq : q ≠ 1) (u : ℝ) (hu : 0 < 1 + (1 - q) * u) :
    HasDerivAt (qExp q) ((qExp q u) ^ q) u := by
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have h1 : HasDerivAt (fun t : ℝ => 1 + (1 - q) * t) (1 - q) u := by
    simpa using ((hasDerivAt_id u).const_mul (1 - q)).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => y ^ (1 / (1 - q)))
      ((1 / (1 - q)) * (1 + (1 - q) * u) ^ (1 / (1 - q) - 1)) (1 + (1 - q) * u) :=
    Real.hasDerivAt_rpow_const (p := 1 / (1 - q)) (Or.inl hu.ne')
  have h3 := h2.comp u h1
  have hval : (1 / (1 - q)) * (1 + (1 - q) * u) ^ (1 / (1 - q) - 1) * (1 - q) = (qExp q u) ^ q := by
    unfold qExp
    rw [← Real.rpow_mul hu.le]
    have hexp : 1 / (1 - q) * q = 1 / (1 - q) - 1 := by
      field_simp
      ring
    rw [hexp]
    field_simp
  rw [← hval]
  exact h3

private theorem qLog_qExp (hq : q ≠ 1) (u : ℝ) (hu : 0 < 1 + (1 - q) * u) :
    qLog q (qExp q u) = u := by
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  unfold qLog qExp
  rw [← Real.rpow_mul hu.le, one_div_mul_cancel hn, Real.rpow_one]
  field_simp
  ring

private theorem qExp_qLog (hq : q ≠ 1) (x : ℝ) (hx : 0 < x) :
    qExp q (qLog q x) = x := by
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  unfold qExp qLog
  rw [mul_div_cancel₀ _ hn, add_sub_cancel, ← Real.rpow_mul hx.le,
    mul_one_div_cancel hn, Real.rpow_one]

private theorem mean (hq : q ≠ 1) (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    tsallis q x = x * qInformation q x + (1 - x) * qInformation q (1 - x) := by
  have hp : 0 < 1 - x := by linarith
  unfold tsallis powerSum qInformation
  rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hp.ne']
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  field_simp
  ring

private theorem powerSum_pos (x : ℝ) (hx : binary q x) : 0 < powerSum q x := by
  unfold powerSum
  rcases hx.1.1.eq_or_lt with e | h
  · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg hx.1.1 _)
      (Real.rpow_pos_of_pos (by linarith) _)
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h _)
      (Real.rpow_nonneg hx.2.1 _)

private theorem sum_rpow_pos {n : ℕ} (p : Fin n → ℝ) (hp : probDist q p) :
    0 < ∑ i, p i ^ q := by
  have hex : ∃ k : Fin n, 0 < p k := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have hz : ∀ i : Fin n, p i = 0 := fun i => le_antisymm (h i) (hp.1 i).1
    have hs : ∑ i, p i = 0 := Finset.sum_eq_zero (fun i _ => hz i)
    linarith [hp.2]
  rcases hex with ⟨k, hk⟩
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hk q)
    (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp.1 i).1 q) (Finset.mem_univ k))

private theorem renyi_eq_log_qExp (hq : q ≠ 1) (x : ℝ) (hx : binary q x) :
    renyi q x = Real.log (qExp q (tsallis q x)) := by
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  unfold renyi qExp tsallis
  rw [mul_div_cancel₀ _ hn, add_sub_cancel, Real.log_rpow (powerSum_pos x hx)]
  ring

private theorem renyiN_eq_log_qExp (hq : q ≠ 1) {n : ℕ} (p : Fin n → ℝ) (hp : probDist q p) :
    renyiN q p = Real.log (qExp q (tsallisN q p)) := by
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  unfold renyiN qExp tsallisN
  rw [mul_div_cancel₀ _ hn, add_sub_cancel, Real.log_rpow (sum_rpow_pos p hp)]
  ring

private theorem splitPower (q a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (h : b ≤ a) :
    a ^ q * powerSum q (b / a) = b ^ q + (a - b) ^ q := by
  unfold powerSum
  rw [mul_add, ← Real.mul_rpow ha.le (div_nonneg hb ha.le),
    ← Real.mul_rpow ha.le (sub_nonneg.mpr ((div_le_one ha).mpr h)),
    mul_sub, mul_one, mul_div_cancel₀ _ ha.ne']

private theorem satisfies (hq : q ≠ 1) (f : ℝ → ℝ)
    (hf : ∀ x, binary q x → f x = tsallis q x) : informationFunction q f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hy : binary q (1 - x) := ⟨hx.2, by rw [sub_sub_cancel]; exact hx.1⟩
    rw [hf x hx, hf _ hy]
    unfold tsallis powerSum
    rw [sub_sub_cancel, add_comm (x ^ q)]
  · rw [hf _ (by unfold binary cell; norm_num), mean hq _ (by norm_num) (by norm_num),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    ring
  intro x y hx hy hxu hyu hz
  have pos : ∀ a : ℝ, 0 < a → cell q a := fun _ h => ⟨h.le, Or.inr h⟩
  have cond : ∀ a b : ℝ, 0 < a → cell q b → cell q (a - b) → binary q (b / a) := by
    intro a b ha hb hc
    rw [binary, show 1 - b / a = (a - b) / a by field_simp]
    have divCell : ∀ t, cell q t → cell q (t / a) :=
      fun _ ht => ⟨div_nonneg ht.1 ha.le, ht.2.imp_right (fun h => div_pos h ha)⟩
    exact ⟨divCell _ hb, divCell _ hc⟩
  have hz' : cell q (1 - y - x) := by rw [sub_right_comm]; exact hz
  have ax := sub_pos.mpr hxu
  have ay := sub_pos.mpr hyu
  rw [hf x ⟨hx, pos _ ax⟩, hf y ⟨hy, pos _ ay⟩, hf _ (cond _ _ ax hy hz),
    hf _ (cond _ _ ay hx hz')]
  have e := splitPower q _ _ ax hy.1 (sub_nonneg.mp hz.1)
  have d := splitPower q _ _ ay hx.1 (sub_nonneg.mp hz'.1)
  rw [sub_right_comm (1 : ℝ) y x] at d
  unfold tsallis
  rw [← mul_div_assoc, ← mul_div_assoc, mul_sub, mul_sub, e, d]
  unfold powerSum
  ring

private theorem uniqueInterior (hq : q ≠ 1) (g : ℝ → ℝ)
    (sym : ∀ x, binary q x → g x = g (1 - x))
    (half : g (1 / 2) = 0)
    (eqn : fei q g)
    (x : ℝ) (hx : 0 < x) (hu : x < 1) : g x = 0 := by
  let H := fun s a : ℝ => s ^ q * g (a / s)
  have pos : ∀ a : ℝ, 0 < a → cell q a := fun _ h => ⟨h.le, Or.inr h⟩
  have flip (s a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a + b = s) :
      H s a = H s b := by
    have hp : 0 < s := by linarith
    have e : 1 - a / s = b / s := by field_simp; linarith
    unfold H
    rw [sym _ ⟨pos _ (div_pos ha hp), by rw [e]; exact pos _ (div_pos hb hp)⟩, e]
  have diag (s a : ℝ) (ha : 0 < a) (hs : a + a = s) : H s a = 0 := by
    have hp : 0 < s := by linarith
    unfold H
    rw [show a / s = 1 / 2 by field_simp; linarith, half, mul_zero]
  have swap (s a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + b < s) :
      H s a + H (s - a) b = H s b + H (s - b) a := by
    have hp : 0 < s := by linarith
    have aux (u v : ℝ) (hu : u < s) :
        s ^ q * ((1 - u / s) ^ q * g (v / s / (1 - u / s))) = H (s - u) v := by
      have he : 0 < 1 - u / s := sub_pos.mpr ((div_lt_one hp).mpr hu)
      rw [← mul_assoc, ← Real.mul_rpow hp.le he.le, div_div, mul_sub, mul_one,
        mul_div_cancel₀ _ hp.ne']
    have e := eqn (a / s) (b / s) (pos _ (div_pos ha hp)) (pos _ (div_pos hb hp))
      ((div_lt_one hp).mpr (by linarith)) ((div_lt_one hp).mpr (by linarith))
      (pos _ (by rw [sub_sub, ← add_div]; exact sub_pos.mpr ((div_lt_one hp).mpr h)))
    have d := congrArg (fun t => s ^ q * t) e
    rw [mul_add, mul_add, aux a b (by linarith), aux b a (by linarith)] at d
    exact d
  have A := swap 2 x 1 hx (by norm_num) (by linarith)
  have B := swap (2 - x) (1 - x) x (by linarith) hx (by linarith)
  have C := swap 2 x (2 - 2 * x) hx (by linarith) (by linarith)
  rw [diag 2 1 (by norm_num) (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num,
    flip (2 - x) 1 (1 - x) (by norm_num) (by linarith) (by ring)] at A
  rw [show 2 - x - (1 - x) = 1 by ring, diag (2 - x - x) (1 - x) (by linarith) (by ring)] at B
  rw [flip (2 - x) (2 - 2 * x) x (by linarith) hx (by ring),
    flip 2 (2 - 2 * x) (2 * x) (by linarith) (by linarith) (by ring),
    diag (2 - (2 - 2 * x)) x hx (by ring)] at C
  have D : H 2 (2 * x) = 2 * H 1 x := by linarith only [A, B, C]
  unfold H at D
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), one_rpow, div_one, one_mul] at D
  have hinj : StrictMono (fun t : ℝ => (2 : ℝ) ^ t) :=
    fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  have hn : (2 : ℝ) ^ q ≠ 2 := fun h => hq (hinj.injective (h.trans (Real.rpow_one _).symm))
  exact (mul_eq_zero.mp (show ((2 : ℝ) ^ q - 2) * g x = 0 by rw [sub_mul, D, sub_self])).resolve_left
    (sub_ne_zero.mpr hn)

private theorem characterize (hq : q ≠ 1) (f : ℝ → ℝ) :
    informationFunction q f ↔ ∀ x, binary q x → f x = tsallis q x := by
  refine ⟨fun hf => ?_, satisfies hq f⟩
  have ht := satisfies hq (tsallis q) (fun _ _ => rfl)
  let g := fun x => f x - tsallis q x
  have sym : ∀ x, binary q x → g x = g (1 - x) := by
    intro x hx
    unfold g
    rw [hf.1 x hx, ht.1 x hx]
  have half : g (1 / 2) = 0 := by unfold g; rw [hf.2.1, ht.2.1, sub_self]
  have eqn : fei q g := by
    intro x y a b c d e
    unfold g
    linear_combination hf.2.2 x y a b c d e - ht.2.2 x y a b c d e
  have zero (hp : 0 < q) : g 0 = 0 := by
    have e := eqn 0 (1 / 2) ⟨le_rfl, Or.inl hp⟩ (by unfold cell; norm_num)
      (by norm_num) (by norm_num) (by unfold cell; norm_num)
    rw [sub_zero, div_one, half, mul_zero, add_zero, zero_div, zero_add] at e
    have h : (1 - (1 : ℝ) / 2) ^ q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
    exact (mul_eq_zero.mp (show (1 - (1 - (1 : ℝ) / 2) ^ q) * g 0 = 0 by
      rw [sub_mul, one_mul, sub_eq_zero]; exact e)).resolve_left (sub_ne_zero.mpr h.ne')
  intro x hx
  apply sub_eq_zero.mp
  change g x = 0
  rcases hx.1.1.eq_or_lt with e | a
  · rw [← e]
    exact zero (hx.1.2.resolve_right (not_lt.mpr e.ge))
  rcases hx.2.1.eq_or_lt with e | b
  · rw [sym x hx, ← e]
    exact zero (hx.2.2.resolve_right (not_lt.mpr e.ge))
  exact uniqueInterior hq g sym half eqn x a (sub_pos.mp b)

private theorem convertEntropy (hq : q ≠ 1) (f : ℝ → ℝ) (x : ℝ) (hx : binary q x) :
    transform q f x = tsallis q x ↔ f x = renyi q x := by
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hp : 0 < powerSum q x := powerSum_pos x hx
  unfold transform qTransform tsallis renyi
  rw [div_left_inj' hn, sub_left_inj, eq_div_iff hn, mul_comm (f x)]
  constructor
  · intro h
    rw [← h, Real.log_exp]
  · intro h
    rw [h, Real.exp_log hp]

private theorem convertEntropyN (hq : q ≠ 1) {n : ℕ} (p : Fin n → ℝ) (hp : probDist q p) (y : ℝ) :
    qTransform q y = tsallisN q p ↔ y = renyiN q p := by
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hpos : 0 < ∑ i, p i ^ q := sum_rpow_pos p hp
  unfold qTransform tsallisN renyiN
  rw [div_left_inj' hn, sub_left_inj, eq_div_iff hn, mul_comm y]
  constructor
  · intro h
    rw [← h, Real.log_exp]
  · intro h
    rw [h, Real.exp_log hpos]

private theorem nhdsWithin_Ioo_one :
    nhdsWithin (1 : ℝ) (Set.Ioc 0 1 \ {1}) = nhdsWithin 1 (Set.Iio 1) := by
  have h1 : Set.Ioc (0 : ℝ) 1 \ {1} = Set.Ioo 0 1 := by
    ext t
    simp [Set.mem_Ioo, lt_iff_le_and_ne]
  rw [h1]
  have h2 : Set.Ioo (0 : ℝ) 1 = Set.Ioi 0 ∩ Set.Iio 1 := rfl
  rw [h2, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one))]

private theorem tendsto_div_left (x : ℝ) (hx : 0 < x) :
    Tendsto (fun y : ℝ => y / x) (nhdsWithin x (Set.Iio x)) (nhdsWithin 1 (Set.Iio 1)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun y : ℝ => y / x) (nhdsWithin x (Set.Iio x)) (nhds (x / x)) :=
      ((continuous_id.div_const x).tendsto x).mono_left nhdsWithin_le_nhds
    simpa [div_self hx.ne'] using h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (div_lt_one hx).mpr hy

private theorem tendsto_div_right (x : ℝ) (hx : 0 < x) :
    Tendsto (fun y : ℝ => x / y) (nhdsWithin x (Set.Ioi x)) (nhdsWithin 1 (Set.Iio 1)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun y : ℝ => x / y) (nhdsWithin x (Set.Ioi x)) (nhds (x / x)) :=
      (continuousAt_const.div continuousAt_id hx.ne').tendsto.mono_left nhdsWithin_le_nhds
    simpa [div_self hx.ne'] using h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (div_lt_one (lt_trans hx hy)).mpr hy

private theorem characterizeEventInfo (hq : q ≠ 1) (I : ℝ → ℝ) :
    isQEventInformation q I ↔ ∀ p, 0 < p → p ≤ 1 → I p = qInformation q p := by
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  constructor
  · intro hI
    let g : ℝ → ℝ := fun p => 1 + (1 - q) * I p
    have hg_mul : ∀ p r, 0 < p → p ≤ 1 → 0 < r → r ≤ 1 → g (p * r) = g p * g r := by
      intro p r hp hp1 hr hr1
      dsimp only [g]
      rw [hI.1 p r hp hp1 hr hr1]
      ring
    have hg_deriv1 : HasDerivWithinAt g (q - 1) (Set.Ioc 0 1) 1 := by
      have h := (hI.2.const_mul (1 - q)).const_add (1 : ℝ)
      rw [show (1 - q) * (-1) = q - 1 by ring] at h
      exact h
    have hg1 : g 1 = 1 := by
      have hsq : g 1 = g 1 * g 1 := by simpa using hg_mul 1 1 one_pos le_rfl one_pos le_rfl
      have hzero_or_one : g 1 = 0 ∨ g 1 = 1 := by
        have hfac : g 1 * (g 1 - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases hzero_or_one with h0 | h1
      · exfalso
        have hconst : ∀ p ∈ Set.Ioc (0 : ℝ) 1, g p = 0 := by
          intro p hp
          have hm := hg_mul p 1 hp.1 hp.2 one_pos le_rfl
          rw [mul_one, h0, mul_zero] at hm
          exact hm
        have hd0 : HasDerivWithinAt g 0 (Set.Ioc 0 1) 1 :=
          (hasDerivWithinAt_const (1 : ℝ) (Set.Ioc 0 1) (0 : ℝ)).congr hconst h0
        have hu : UniqueDiffWithinAt ℝ (Set.Ioc (0 : ℝ) 1) 1 :=
          uniqueDiffOn_Ioc (0 : ℝ) 1 1 ⟨zero_lt_one, le_rfl⟩
        have heq : q - 1 = 0 := hu.eq_deriv _ hg_deriv1 hd0
        exact hq (sub_eq_zero.mp heq)
      · exact h1
    have hg_slope1 : Tendsto (slope g 1) (nhdsWithin 1 (Set.Iio 1)) (nhds (q - 1)) := by
      rw [← nhdsWithin_Ioo_one]
      exact hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv1
    have hg_cont1 : Tendsto g (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      have hc := hg_deriv1.continuousWithinAt.tendsto
      rw [hg1] at hc
      have hle : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ nhdsWithin 1 (Set.Ioc 0 1) := by
        rw [← nhdsWithin_Ioo_one]
        exact nhdsWithin_mono 1 Set.sdiff_subset
      exact hc.mono_left hle
    have hg_deriv : ∀ x, 0 < x → x < 1 → HasDerivAt g ((q - 1) * g x / x) x := by
      intro x hx hx1
      rw [hasDerivAt_iff_tendsto_slope]
      have hsplit : nhdsWithin x ({x}ᶜ : Set ℝ) =
          nhdsWithin x (Set.Iio x) ⊔ nhdsWithin x (Set.Ioi x) := by
        rw [← nhdsWithin_union, Set.Iio_union_Ioi]
      rw [hsplit, tendsto_sup]
      constructor
      · have hlim : Tendsto (fun y : ℝ => (g x / x) * slope g 1 (y / x))
            (nhdsWithin x (Set.Iio x)) (nhds ((g x / x) * (q - 1))) :=
          (hg_slope1.comp (tendsto_div_left x hx)).const_mul (g x / x)
        have hlim' : Tendsto (fun y : ℝ => (g x / x) * slope g 1 (y / x))
            (nhdsWithin x (Set.Iio x)) (nhds ((q - 1) * g x / x)) := by
          rw [show g x / x * (q - 1) = (q - 1) * g x / x by ring] at hlim
          exact hlim
        refine hlim'.congr' ?_
        have hmem : Set.Ioo (0 : ℝ) x ∈ nhdsWithin x (Set.Iio x) := by
          rw [show Set.Ioo (0 : ℝ) x = Set.Iio x ∩ Set.Ioi 0 by ext t; simp [and_comm]]
          exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx))
        filter_upwards [hmem] with y hy
        have hyx : y / x < 1 := (div_lt_one hx).mpr hy.2
        have hmul := hg_mul x (y / x) hx hx1.le (div_pos hy.1 hx) hyx.le
        rw [mul_div_cancel₀ _ hx.ne'] at hmul
        simp only [slope_def_field, hg1]
        rw [hmul]
        have hyne : y - x ≠ 0 := sub_ne_zero.mpr hy.2.ne
        have hyxne : y / x - 1 ≠ 0 := sub_ne_zero.mpr hyx.ne
        field_simp [hx.ne', hyne, hyxne]
      · have hgx_lim : Tendsto (fun y : ℝ => g (x / y))
            (nhdsWithin x (Set.Ioi x)) (nhds 1) :=
          hg_cont1.comp (tendsto_div_right x hx)
        have hcoef : Tendsto (fun y : ℝ => g x / (y * g (x / y)))
            (nhdsWithin x (Set.Ioi x)) (nhds (g x / (x * 1))) :=
          tendsto_const_nhds.div
            ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hgx_lim)
            (by simp [hx.ne'])
        have hprod := hcoef.mul (hg_slope1.comp (tendsto_div_right x hx))
        have hprod' : Tendsto (fun y : ℝ => g x / (y * g (x / y)) * slope g 1 (x / y))
            (nhdsWithin x (Set.Ioi x)) (nhds ((q - 1) * g x / x)) := by
          rw [show g x / (x * 1) * (q - 1) = (q - 1) * g x / x by ring] at hprod
          exact hprod
        refine hprod'.congr' ?_
        have hmem1 : Set.Ioo x (1 : ℝ) ∈ nhdsWithin x (Set.Ioi x) := by
          rw [show Set.Ioo x (1 : ℝ) = Set.Ioi x ∩ Set.Iio 1 by ext t; simp]
          exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx1))
        have hmem2 : ∀ᶠ y in nhdsWithin x (Set.Ioi x), g (x / y) ≠ 0 :=
          hgx_lim.eventually (isOpen_ne.mem_nhds one_ne_zero)
        filter_upwards [hmem1, hmem2] with y hy hgne
        have hypos : 0 < y := lt_trans hx hy.1
        have hxy : x / y < 1 := (div_lt_one hypos).mpr hy.1
        have hmul := hg_mul y (x / y) hypos hy.2.le (div_pos hx hypos) hxy.le
        rw [mul_div_cancel₀ _ hypos.ne'] at hmul
        have hgy : g y = g x / g (x / y) := by
          rw [eq_div_iff hgne]; exact hmul.symm
        simp only [slope_def_field, hg1]
        rw [hgy]
        have hyne : y - x ≠ 0 := sub_ne_zero.mpr hy.1.ne'
        have hxne : x - y ≠ 0 := sub_ne_zero.mpr hy.1.ne
        have hxyne : x / y - 1 ≠ 0 := sub_ne_zero.mpr hxy.ne
        field_simp [hypos.ne', hgne, hyne, hxne, hxyne]
        ring
    let h : ℝ → ℝ := fun t => t ^ (1 - q) * g t
    have hh_deriv : ∀ t, 0 < t → t < 1 → HasDerivAt h 0 t := by
      intro t ht ht1
      have hd1 : HasDerivAt (fun s : ℝ => s ^ (1 - q)) ((1 - q) * t ^ (1 - q - 1)) t :=
        Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl ht.ne')
      have hd2 := hd1.mul (hg_deriv t ht ht1)
      have hzero : (1 - q) * t ^ (1 - q - 1) * g t + t ^ (1 - q) * ((q - 1) * g t / t) = 0 := by
        rw [Real.rpow_sub_one ht.ne']
        field_simp [ht.ne']
        ring
      rw [← hzero]
      exact hd2
    have hg_eq : ∀ p, 0 < p → p ≤ 1 → g p = p ^ (q - 1) := by
      intro p hp hp1
      rcases hp1.eq_or_lt with rfl | hplt
      · simp [hg1]
      · have hcont : ContinuousOn h (Set.Icc p 1) := by
          intro t ht
          rcases ht.2.eq_or_lt with rfl | ht1
          · have h1 : ContinuousWithinAt (fun s : ℝ => s ^ (1 - q)) (Set.Ioc 0 1) 1 :=
              (Real.continuousAt_rpow_const 1 (1 - q) (Or.inl one_ne_zero)).continuousWithinAt
            have h2 := (h1.mul hg_deriv1.continuousWithinAt)
            exact h2.mono (fun s hs => ⟨lt_of_lt_of_le hp hs.1, hs.2⟩)
          · exact (hh_deriv t (lt_of_lt_of_le hp ht.1) ht1).continuousAt.continuousWithinAt
        have hd : ∀ t ∈ Set.Ioo p 1, HasDerivAt h 0 t :=
          fun t ht => hh_deriv t (lt_trans hp ht.1) ht.2
        rcases exists_hasDerivAt_eq_slope h (fun _ => 0) hplt hcont hd with ⟨c, _, hc⟩
        have hh1 : h 1 = 1 := by simp [h, hg1]
        have hhp : h p = 1 := by
          have : h 1 - h p = 0 := by
            have := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hplt.ne')
            exact this
          linarith
        have hpow : p ^ (1 - q) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
        have hgp : g p = (p ^ (1 - q))⁻¹ := by
          apply mul_left_cancel₀ hpow
          rw [mul_inv_cancel₀ hpow]
          exact hhp
        rw [hgp, ← Real.rpow_neg hp.le, neg_sub]
    intro p hp hp1
    have hgp := hg_eq p hp hp1
    dsimp only [g] at hgp
    unfold qInformation
    rw [eq_div_iff hn]
    linarith
  · intro hI
    refine ⟨?_, ?_⟩
    · intro p r hp hp1 hr hr1
      have hpr1 : p * r ≤ 1 := by nlinarith
      rw [hI (p * r) (mul_pos hp hr) hpr1, hI p hp hp1, hI r hr hr1]
      exact qInfo_mul hq p r hp hr
    · have hd1 : HasDerivAt (fun p : ℝ => p ^ (q - 1)) ((q - 1) * (1 : ℝ) ^ (q - 1 - 1)) 1 :=
        Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl one_ne_zero)
      have hd2 : HasDerivAt (qInformation q) (-1) 1 := by
        have h := (hd1.sub_const 1).div_const (1 - q)
        have hval : (q - 1) * (1 : ℝ) ^ (q - 1 - 1) / (1 - q) = -1 := by
          rw [Real.one_rpow, mul_one]
          field_simp
          ring
        rw [← hval]
        exact h
      exact hd2.hasDerivWithinAt.congr (fun p hp => hI p hp.1 hp.2) (hI 1 one_pos le_rfl)

private theorem characterizeEventInfoOne (I : ℝ → ℝ) :
    isQEventInformation 1 I ↔ ∀ p, 0 < p → p ≤ 1 → I p = Real.log (1 / p) := by
  constructor
  · intro hI
    have hI_mul : ∀ p r, 0 < p → p ≤ 1 → 0 < r → r ≤ 1 → I (p * r) = I p + I r := by
      intro p r hp hp1 hr hr1
      have h := hI.1 p r hp hp1 hr hr1
      simp only [sub_self, zero_mul, add_zero] at h
      exact h
    have hI1 : I 1 = 0 := by
      have h := hI_mul 1 1 one_pos le_rfl one_pos le_rfl
      rw [mul_one] at h
      linarith
    have hI_slope1 : Tendsto (slope I 1) (nhdsWithin 1 (Set.Iio 1)) (nhds (-1)) := by
      rw [← nhdsWithin_Ioo_one]
      exact hasDerivWithinAt_iff_tendsto_slope.mp hI.2
    have hI_deriv : ∀ x, 0 < x → x < 1 → HasDerivAt I (-1 / x) x := by
      intro x hx hx1
      rw [hasDerivAt_iff_tendsto_slope]
      have hsplit : nhdsWithin x ({x}ᶜ : Set ℝ) =
          nhdsWithin x (Set.Iio x) ⊔ nhdsWithin x (Set.Ioi x) := by
        rw [← nhdsWithin_union, Set.Iio_union_Ioi]
      rw [hsplit, tendsto_sup]
      constructor
      · have hlim : Tendsto (fun y : ℝ => (1 / x) * slope I 1 (y / x))
            (nhdsWithin x (Set.Iio x)) (nhds ((1 / x) * (-1))) :=
          (hI_slope1.comp (tendsto_div_left x hx)).const_mul (1 / x)
        have hlim' : Tendsto (fun y : ℝ => (1 / x) * slope I 1 (y / x))
            (nhdsWithin x (Set.Iio x)) (nhds (-1 / x)) := by
          rw [show (1 / x) * (-1) = -1 / x by ring] at hlim
          exact hlim
        refine hlim'.congr' ?_
        have hmem : Set.Ioo (0 : ℝ) x ∈ nhdsWithin x (Set.Iio x) := by
          rw [show Set.Ioo (0 : ℝ) x = Set.Iio x ∩ Set.Ioi 0 by ext t; simp [and_comm]]
          exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx))
        filter_upwards [hmem] with y hy
        have hyx : y / x < 1 := (div_lt_one hx).mpr hy.2
        have hmul := hI_mul x (y / x) hx hx1.le (div_pos hy.1 hx) hyx.le
        rw [mul_div_cancel₀ _ hx.ne'] at hmul
        simp only [slope_def_field, hI1, sub_zero]
        rw [hmul]
        have hyne : y - x ≠ 0 := sub_ne_zero.mpr hy.2.ne
        have hyxne : y / x - 1 ≠ 0 := sub_ne_zero.mpr hyx.ne
        field_simp [hx.ne', hyne, hyxne]
        ring
      · have hcoef : Tendsto (fun y : ℝ => (1 : ℝ) / y)
            (nhdsWithin x (Set.Ioi x)) (nhds (1 / x)) :=
          (continuousAt_const.div continuousAt_id hx.ne').tendsto.mono_left nhdsWithin_le_nhds
        have hprod := hcoef.mul (hI_slope1.comp (tendsto_div_right x hx))
        have hprod' : Tendsto (fun y : ℝ => (1 / y) * slope I 1 (x / y))
            (nhdsWithin x (Set.Ioi x)) (nhds (-1 / x)) := by
          rw [show (1 / x) * (-1) = -1 / x by ring] at hprod
          exact hprod
        refine hprod'.congr' ?_
        have hmem : Set.Ioo x (1 : ℝ) ∈ nhdsWithin x (Set.Ioi x) := by
          rw [show Set.Ioo x (1 : ℝ) = Set.Ioi x ∩ Set.Iio 1 by ext t; simp]
          exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx1))
        filter_upwards [hmem] with y hy
        have hypos : 0 < y := lt_trans hx hy.1
        have hxy : x / y < 1 := (div_lt_one hypos).mpr hy.1
        have hmul := hI_mul y (x / y) hypos hy.2.le (div_pos hx hypos) hxy.le
        rw [mul_div_cancel₀ _ hypos.ne'] at hmul
        simp only [slope_def_field, hI1, sub_zero]
        have hdiff : I y - I x = -I (x / y) := by linarith
        rw [hdiff]
        have hyne : y - x ≠ 0 := sub_ne_zero.mpr hy.1.ne'
        have hxne : x - y ≠ 0 := sub_ne_zero.mpr hy.1.ne
        have hxyne : x / y - 1 ≠ 0 := sub_ne_zero.mpr hxy.ne
        field_simp [hypos.ne', hyne, hxne, hxyne]
        ring
    let h : ℝ → ℝ := fun t => I t + Real.log t
    have hh_deriv : ∀ t, 0 < t → t < 1 → HasDerivAt h 0 t := by
      intro t ht ht1
      have hd := (hI_deriv t ht ht1).add (Real.hasDerivAt_log ht.ne')
      have hzero : -1 / t + t⁻¹ = 0 := by
        field_simp [ht.ne']
        ring
      rw [← hzero]
      exact hd
    intro p hp hp1
    rw [one_div, Real.log_inv]
    rcases hp1.eq_or_lt with rfl | hplt
    · simp [hI1]
    · have hcont : ContinuousOn h (Set.Icc p 1) := by
        intro t ht
        rcases ht.2.eq_or_lt with rfl | ht1
        · have h1 := hI.2.continuousWithinAt.add
            (Real.continuousAt_log one_ne_zero).continuousWithinAt
          exact h1.mono (fun s hs => ⟨lt_of_lt_of_le hp hs.1, hs.2⟩)
        · exact (hh_deriv t (lt_of_lt_of_le hp ht.1) ht1).continuousAt.continuousWithinAt
      have hd : ∀ t ∈ Set.Ioo p 1, HasDerivAt h 0 t :=
        fun t ht => hh_deriv t (lt_trans hp ht.1) ht.2
      rcases exists_hasDerivAt_eq_slope h (fun _ => 0) hplt hcont hd with ⟨c, _, hc⟩
      have hh1 : h 1 = 0 := by simp [h, hI1]
      have hhp : h p = 0 := by
        have := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hplt.ne')
        linarith
      linarith [show I p + Real.log p = 0 from hhp]
  · intro hI
    refine ⟨?_, ?_⟩
    · intro p r hp hp1 hr hr1
      have hpr1 : p * r ≤ 1 := by nlinarith
      rw [hI (p * r) (mul_pos hp hr) hpr1, hI p hp hp1, hI r hr hr1]
      simp only [sub_self, zero_mul, add_zero, one_div, Real.log_inv, Real.log_mul hp.ne' hr.ne']
      ring
    · have hd : HasDerivAt (fun p : ℝ => -Real.log p) (-1) 1 := by
        have h := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).neg
        rw [inv_one] at h
        exact h
      refine hd.hasDerivWithinAt.congr (fun p hp => ?_) ?_
      · rw [hI p hp.1 hp.2, one_div, Real.log_inv]
      · rw [hI 1 one_pos le_rfl, one_div, Real.log_inv]

private theorem probDist_perm {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hp : probDist q p) : probDist q (p ∘ σ) :=
  ⟨fun i => hp.1 (σ i), by rw [Function.comp_def, Equiv.sum_comp σ p, hp.2]⟩

private theorem probDist_mergeFirst {n : ℕ} (p : Fin (n + 2) → ℝ)
    (hp : probDist q p) (hs : 0 < p 0 + p 1) : probDist q (mergeFirst p) := by
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact ⟨hs.le, Or.inr hs⟩
    · intro j
      exact hp.1 j.succ.succ
  · rw [Fin.sum_univ_succ]
    simp only [mergeFirst, Fin.cons_zero, Fin.cons_succ]
    have hsum := hp.2
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.succ_zero_eq_one] at hsum
    linarith

private theorem probDist_pair_div {n : ℕ} (p : Fin (n + 2) → ℝ)
    (hp : probDist q p) (hs : 0 < p 0 + p 1) :
    probDist q ![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)] := by
  have divCell : ∀ t, cell q t → cell q (t / (p 0 + p 1)) :=
    fun _ ht => ⟨div_nonneg ht.1 hs.le, ht.2.imp_right (fun h => div_pos h hs)⟩
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact divCell _ (hp.1 0)
    · exact divCell _ (hp.1 1)
  · simp [Fin.sum_univ_two]
    rw [← add_div, div_self hs.ne']

private theorem tsallisN_branching (hq : q ≠ 1) : isQBranching q (tsallisN q) := by
  refine ⟨?_, ?_⟩
  · intro n p σ _
    dsimp only
    unfold tsallisN
    rw [Function.comp_def, Equiv.sum_comp σ (fun i => p i ^ q)]
  · intro n p hp hs
    dsimp only
    unfold tsallisN
    have h0 : 0 ≤ p 0 := (hp.1 0).1
    have h1 : 0 ≤ p 1 := (hp.1 1).1
    have hsum1 : ∑ i : Fin (n + 2), p i ^ q =
        p 0 ^ q + p 1 ^ q + ∑ i : Fin n, p i.succ.succ ^ q := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.succ_zero_eq_one]
      ring
    have hsum2 : ∑ i : Fin (n + 1), mergeFirst p i ^ q =
        (p 0 + p 1) ^ q + ∑ i : Fin n, p i.succ.succ ^ q := by
      rw [Fin.sum_univ_succ]
      simp [mergeFirst]
    have hsum3 : ∑ i : Fin 2, (![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)] : Fin 2 → ℝ) i ^ q =
        (p 0 / (p 0 + p 1)) ^ q + (p 1 / (p 0 + p 1)) ^ q := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsum1, hsum2, hsum3]
    have hm0 : (p 0 + p 1) ^ q * (p 0 / (p 0 + p 1)) ^ q = p 0 ^ q := by
      rw [← Real.mul_rpow hs.le (div_nonneg h0 hs.le), mul_div_cancel₀ _ hs.ne']
    have hm1 : (p 0 + p 1) ^ q * (p 1 / (p 0 + p 1)) ^ q = p 1 ^ q := by
      rw [← Real.mul_rpow hs.le (div_nonneg h1 hs.le), mul_div_cancel₀ _ hs.ne']
    rw [← mul_div_assoc, mul_sub, mul_add, mul_one, hm0, hm1]
    have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
    field_simp
    ring

private theorem tsallisN_isQEntropy (hq : q ≠ 1) : isQEntropy q (tsallisN q) := by
  refine ⟨tsallisN_branching hq, ?_⟩
  dsimp only
  have hts : tsallisN q ![1 / 2, 1 / 2] = tsallis q (1 / 2) := by
    unfold tsallisN tsallis powerSum
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hts, mean hq _ (by norm_num) (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  ring

private theorem shannonN_branching : isQBranching 1 shannonN := by
  refine ⟨?_, ?_⟩
  · intro n p σ _
    dsimp only
    unfold shannonN
    rw [Function.comp_def, Equiv.sum_comp σ (fun i => p i * Real.log (1 / p i))]
  · intro n p hp hs
    dsimp only
    unfold shannonN
    have h0 : 0 ≤ p 0 := (hp.1 0).1
    have h1 : 0 ≤ p 1 := (hp.1 1).1
    have hsum1 : ∑ i : Fin (n + 2), p i * Real.log (1 / p i) =
        p 0 * Real.log (1 / p 0) + p 1 * Real.log (1 / p 1) +
          ∑ i : Fin n, p i.succ.succ * Real.log (1 / p i.succ.succ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.succ_zero_eq_one]
      ring
    have hsum2 : ∑ i : Fin (n + 1), mergeFirst p i * Real.log (1 / mergeFirst p i) =
        (p 0 + p 1) * Real.log (1 / (p 0 + p 1)) +
          ∑ i : Fin n, p i.succ.succ * Real.log (1 / p i.succ.succ) := by
      rw [Fin.sum_univ_succ]
      simp [mergeFirst]
    have hsum3 : ∑ i : Fin 2,
        (![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)] : Fin 2 → ℝ) i *
          Real.log (1 / (![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)] : Fin 2 → ℝ) i) =
        (p 0 / (p 0 + p 1)) * Real.log (1 / (p 0 / (p 0 + p 1))) +
          (p 1 / (p 0 + p 1)) * Real.log (1 / (p 1 / (p 0 + p 1))) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsum1, hsum2, hsum3, Real.rpow_one]
    have hterm : ∀ a : ℝ, 0 ≤ a →
        a * Real.log (1 / a) = a * Real.log (1 / (p 0 + p 1)) +
          (p 0 + p 1) * ((a / (p 0 + p 1)) * Real.log (1 / (a / (p 0 + p 1)))) := by
      intro a ha
      rcases ha.eq_or_lt with rfl | hapos
      · simp
      · rw [one_div, Real.log_inv, one_div, Real.log_inv, one_div, Real.log_inv,
          Real.log_div hapos.ne' hs.ne']
        field_simp [hs.ne']
        ring
    have ht0 := hterm (p 0) h0
    have ht1 := hterm (p 1) h1
    linarith

private theorem probDist_le_one {n : ℕ} (p : Fin n → ℝ) (hp : probDist q p) (i : Fin n) :
    p i ≤ 1 := by
  calc p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ => (hp.1 j).1) (Finset.mem_univ i)
    _ = 1 := hp.2

private theorem expectedInfo_eq_tsallisN (hq : q ≠ 1) (I : ℝ → ℝ)
    (hI : isQEventInformation q I) {n : ℕ} (p : Fin n → ℝ) (hp : probDist q p) :
    expectedInfo I p = tsallisN q p := by
  have hIeq := (characterizeEventInfo hq I).mp hI
  unfold expectedInfo tsallisN
  have hterm : ∀ i : Fin n,
      (if p i = 0 then 0 else p i * I (p i)) = (p i ^ q - p i) / (1 - q) := by
    intro i
    by_cases hz : p i = 0
    · simp only [hz, ↓reduceIte, sub_zero]
      have hqp : 0 < q := (hp.1 i).2.resolve_right (by rw [hz]; exact lt_irrefl 0)
      rw [Real.zero_rpow hqp.ne', zero_div]
    · simp only [hz, ↓reduceIte]
      have hpos : 0 < p i := lt_of_le_of_ne (hp.1 i).1 (Ne.symm hz)
      rw [hIeq (p i) hpos (probDist_le_one p hp i)]
      unfold qInformation
      rw [Real.rpow_sub_one hpos.ne']
      have hn : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
      field_simp [hpos.ne', hn]
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hp.2]

private theorem expectedInfo_eq_shannonN (I : ℝ → ℝ)
    (hI : isQEventInformation 1 I) {n : ℕ} (p : Fin n → ℝ) (hp : probDist 1 p) :
    expectedInfo I p = shannonN p := by
  have hIeq := (characterizeEventInfoOne I).mp hI
  unfold expectedInfo shannonN
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hz : p i = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < p i := lt_of_le_of_ne (hp.1 i).1 (Ne.symm hz)
    rw [hIeq (p i) hpos (probDist_le_one p hp i)]

private theorem expectedInfo_branching (q : ℝ) (I : ℝ → ℝ) (hI : isQEventInformation q I) :
    isQBranching q (expectedInfo I) := by
  by_cases hq : q = 1
  · subst hq
    refine ⟨?_, ?_⟩
    · intro n p σ hp
      dsimp only
      rw [expectedInfo_eq_shannonN I hI _ (probDist_perm p σ hp),
        expectedInfo_eq_shannonN I hI p hp]
      exact shannonN_branching.1 p σ hp
    · intro n p hp hs
      dsimp only
      rw [expectedInfo_eq_shannonN I hI p hp,
        expectedInfo_eq_shannonN I hI _ (probDist_mergeFirst p hp hs),
        expectedInfo_eq_shannonN I hI _ (probDist_pair_div p hp hs)]
      exact shannonN_branching.2 p hp hs
  · refine ⟨?_, ?_⟩
    · intro n p σ hp
      dsimp only
      rw [expectedInfo_eq_tsallisN hq I hI _ (probDist_perm p σ hp),
        expectedInfo_eq_tsallisN hq I hI p hp]
      exact (tsallisN_branching hq).1 p σ hp
    · intro n p hp hs
      dsimp only
      rw [expectedInfo_eq_tsallisN hq I hI p hp,
        expectedInfo_eq_tsallisN hq I hI _ (probDist_mergeFirst p hp hs),
        expectedInfo_eq_tsallisN hq I hI _ (probDist_pair_div p hp hs)]
      exact (tsallisN_branching hq).2 p hp hs

private theorem probDist_binary (x : ℝ) (hx : binary q x) :
    probDist q ![x, 1 - x] := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact hx.1
    · exact hx.2
  · simp [Fin.sum_univ_two]

private theorem branching_implies_fei (q : ℝ) (H : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ)
    (hH : isQBranching q H) :
    (∀ x, binary q x → H ![x, 1 - x] = H ![1 - x, x]) ∧
    fei q (fun x => H ![x, 1 - x]) := by
  have hsym : ∀ x, binary q x → H ![x, 1 - x] = H ![1 - x, x] := by
    intro x hx
    have hcomp : (![x, 1 - x] : Fin 2 → ℝ) ∘ Equiv.swap (0 : Fin 2) 1 = ![1 - x, x] := by
      funext i; fin_cases i <;> rfl
    have h := hH.1 ![x, 1 - x] (Equiv.swap 0 1) (probDist_binary x hx)
    rw [hcomp] at h
    exact h.symm
  refine ⟨hsym, ?_⟩
  intro x y hx hy hxu hyu hz
  let p : Fin 3 → ℝ := ![y, 1 - x - y, x]
  let p' : Fin 3 → ℝ := ![x, 1 - x - y, y]
  have hp : probDist q p := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact hy
      · exact hz
      · exact hx
    · rw [Fin.sum_univ_three]
      change y + (1 - x - y) + x = 1
      ring
  have hp' : probDist q p' := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hz
      · exact hy
    · rw [Fin.sum_univ_three]
      change x + (1 - x - y) + y = 1
      ring
  have hswap : p' = p ∘ Equiv.swap (0 : Fin 3) 2 := by
    funext i; fin_cases i <;> rfl
  have heq : H p = H p' := by
    rw [hswap]
    exact (hH.1 p (Equiv.swap 0 2) hp).symm
  have hs1 : 0 < p 0 + p 1 := by
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hs2 : 0 < p' 0 + p' 1 := by
    simp only [p', Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hb1 := hH.2 p hp hs1
  have hb2 := hH.2 p' hp' hs2
  dsimp only at hb1 hb2
  have hm1 : mergeFirst p = ![1 - x, x] := by
    funext i; fin_cases i
    · change y + (1 - x - y) = 1 - x; ring
    · rfl
  have hm2 : mergeFirst p' = ![1 - y, y] := by
    funext i; fin_cases i
    · change x + (1 - x - y) = 1 - y; ring
    · rfl
  have hadd1 : p 0 + p 1 = 1 - x := by
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hadd2 : p' 0 + p' 1 = 1 - y := by
    simp only [p', Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hpair1 : ![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)] = ![y / (1 - x), 1 - y / (1 - x)] := by
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hxu.ne'
    rw [hadd1]
    funext i; fin_cases i
    · rfl
    · simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [sub_div, div_self hne]
  have hpair2 : ![p' 0 / (p' 0 + p' 1), p' 1 / (p' 0 + p' 1)] = ![x / (1 - y), 1 - x / (1 - y)] := by
    have hne : 1 - y ≠ 0 := sub_ne_zero.mpr hyu.ne'
    rw [hadd2]
    funext i; fin_cases i
    · rfl
    · simp only [p', Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [sub_right_comm, sub_div, div_self hne]
  rw [hm1, hpair1, hadd1] at hb1
  rw [hm2, hpair2, hadd2] at hb2
  have hbx : binary q x := ⟨hx, ⟨(sub_pos.mpr hxu).le, Or.inr (sub_pos.mpr hxu)⟩⟩
  have hby : binary q y := ⟨hy, ⟨(sub_pos.mpr hyu).le, Or.inr (sub_pos.mpr hyu)⟩⟩
  rw [← hsym x hbx] at hb1
  rw [← hsym y hby] at hb2
  dsimp only
  linarith

private theorem characterizeN (hq : q ≠ 1) (H : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) :
    isQEntropy q H ↔ ∀ {n : ℕ} (p : Fin n → ℝ), probDist q p → H p = tsallisN q p := by
  constructor
  · intro hH
    have hbin_info : informationFunction q (fun x => H ![x, 1 - x]) := by
      have hbf := branching_implies_fei q H hH.1
      refine ⟨fun x hx => ?_, ?_, hbf.2⟩
      · dsimp only
        rw [sub_sub_cancel]
        exact hbf.1 x hx
      · dsimp only
        have hhalf : (![(1 : ℝ) / 2, 1 - 1 / 2] : Fin 2 → ℝ) = ![1 / 2, 1 / 2] := by
          funext i; fin_cases i <;> norm_num
        rw [hhalf]
        exact hH.2
    have hbin : ∀ x, binary q x → H ![x, 1 - x] = tsallis q x :=
      (characterize hq _).mp hbin_info
    have hbinN : ∀ (p : Fin 2 → ℝ), probDist q p → H p = tsallisN q p := by
      intro p hp
      have hp1 : p 1 = 1 - p 0 := by
        have hs := hp.2
        rw [Fin.sum_univ_two] at hs
        linarith
      have hpeq : p = ![p 0, 1 - p 0] := by
        funext i; fin_cases i
        · rfl
        · exact hp1
      have hbx : binary q (p 0) := ⟨hp.1 0, by rw [← hp1]; exact hp.1 1⟩
      rw [hpeq, hbin (p 0) hbx]
      unfold tsallis tsallisN powerSum
      simp [Fin.sum_univ_two]
    have hone : H ![1] = 0 := by
      have hp2 : probDist q ![(1 : ℝ) / 2, 1 / 2] := by
        refine ⟨?_, ?_⟩
        · intro i; fin_cases i <;> exact ⟨by norm_num, Or.inr (by norm_num)⟩
        · simp [Fin.sum_univ_two]; norm_num
      have hs : 0 < (![(1 : ℝ) / 2, 1 / 2] : Fin 2 → ℝ) 0 + (![(1 : ℝ) / 2, 1 / 2] : Fin 2 → ℝ) 1 := by
        norm_num
      have hb := hH.1.2 ![(1 : ℝ) / 2, 1 / 2] hp2 hs
      dsimp only at hb
      have hm : mergeFirst ![(1 : ℝ) / 2, 1 / 2] = ![1] := by
        funext i; fin_cases i; simp [mergeFirst]; norm_num
      have hpair : ![((1 : ℝ) / 2) / ((1 : ℝ) / 2 + 1 / 2), ((1 : ℝ) / 2) / ((1 : ℝ) / 2 + 1 / 2)] =
          ![1 / 2, 1 / 2] := by
        funext i; fin_cases i <;> norm_num
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb
      rw [hm, hpair] at hb
      norm_num at hb
      linarith
    intro n
    induction n with
    | zero =>
      intro p hp
      exfalso
      have hs := hp.2
      simp at hs
    | succ m ih =>
      cases m with
      | zero =>
        intro p hp
        have hp0 : p 0 = 1 := by simpa using hp.2
        have hpeq : p = ![1] := by funext i; fin_cases i; exact hp0
        rw [hpeq, hone]
        unfold tsallisN
        simp
      | succ k =>
        cases k with
        | zero => exact hbinN
        | succ r =>
          intro p hp
          have hex : ∃ idx : Fin (r + 3), 0 < p idx := by
            by_contra h
            simp only [not_exists, not_lt] at h
            have hz : ∀ i, p i = 0 := fun i => le_antisymm (h i) (hp.1 i).1
            have hs : ∑ i, p i = 0 := Finset.sum_eq_zero (fun i _ => hz i)
            linarith [hp.2]
          rcases hex with ⟨idx, hidx⟩
          let σ : Equiv.Perm (Fin (r + 3)) := Equiv.swap 0 idx
          let p' := p ∘ σ
          have hp' : probDist q p' := probDist_perm p σ hp
          have hs' : 0 < p' 0 + p' 1 := by
            have h0 : 0 < p' 0 := by simp [p', σ, hidx]
            have h1 : 0 ≤ p' 1 := (hp'.1 1).1
            linarith
          have hsym1 : H p = H p' := (hH.1.1 p σ hp).symm
          have hsym2 : tsallisN q p = tsallisN q p' := ((tsallisN_branching hq).1 p σ hp).symm
          have hstep1 := hH.1.2 p' hp' hs'
          dsimp only at hstep1
          have hstep2 := (tsallisN_branching hq).2 p' hp' hs'
          dsimp only at hstep2
          rw [hsym1, hsym2, hstep1, hstep2,
            ih (mergeFirst p') (probDist_mergeFirst p' hp' hs'),
            hbinN _ (probDist_pair_div p' hp' hs')]
  · intro hH
    have hts := tsallisN_isQEntropy hq
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro n p σ hp
      dsimp only
      rw [hH _ (probDist_perm p σ hp), hH p hp]
      exact hts.1.1 p σ hp
    · intro n p hp hs
      dsimp only
      rw [hH p hp, hH _ (probDist_mergeFirst p hp hs), hH _ (probDist_pair_div p hp hs)]
      exact hts.1.2 p hp hs
    · dsimp only
      have hp2 : probDist q ![(1 : ℝ) / 2, 1 / 2] := by
        refine ⟨?_, ?_⟩
        · intro i; fin_cases i <;> exact ⟨by norm_num, Or.inr (by norm_num)⟩
        · simp [Fin.sum_univ_two]; norm_num
      rw [hH _ hp2]
      exact hts.2

private theorem characterizeRenyiN (hq : q ≠ 1) (H : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) :
    isQEntropy q (fun {_} p => qTransform q (H p)) ↔
      ∀ {n : ℕ} (p : Fin n → ℝ), probDist q p → H p = renyiN q p := by
  rw [characterizeN hq]
  exact forall_congr' fun n => forall_congr' fun p => forall_congr' fun hp =>
    convertEntropyN hq p hp (H p)

private theorem tendsto_qLog (x : ℝ) (hx : 0 < x) :
    Tendsto (fun q : ℝ => qLog q x) (nhdsWithin 1 {1}ᶜ) (nhds (Real.log x)) := by
  have hd : HasDerivAt (fun q : ℝ => x ^ (1 - q)) (-Real.log x) 1 := by
    have h1 : HasDerivAt (fun q : ℝ => (1 : ℝ) - q) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)
    have h2 := h1.const_rpow hx
    convert h2 using 1
    simp
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd
  have hneg := hsl.neg
  simp only [neg_neg] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : q ≠ 1 := hq
  simp only [slope_def_field, sub_self, Real.rpow_zero]
  unfold qLog
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq'
  have h2 : 1 - q ≠ 0 := sub_ne_zero.mpr hq'.symm
  field_simp [h1, h2]
  ring

private theorem tendsto_qInfo (x : ℝ) (hx : 0 < x) :
    Tendsto (fun q : ℝ => qInformation q x) (nhdsWithin 1 {1}ᶜ) (nhds (Real.log (1 / x))) := by
  have h := tendsto_qLog (1 / x) (one_div_pos.mpr hx)
  refine h.congr (fun q => (qInfo_eq_qLog x hx).symm)

private theorem hasDerivAt_term_rpow (a : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (fun q : ℝ => a ^ q) (-(a * Real.log (1 / a))) 1 := by
  rcases ha.eq_or_lt with rfl | hapos
  · have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 1 := hasDerivAt_const 1 0
    have hev : (fun q : ℝ => (0 : ℝ) ^ q) =ᶠ[nhds (1 : ℝ)] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with q hq
      exact Real.zero_rpow hq.ne'
    have h := hconst.congr_of_eventuallyEq hev
    simpa using h
  · have h : HasDerivAt (fun q : ℝ => a ^ q) (Real.log a * 1 * a ^ (1 : ℝ)) 1 :=
      (hasDerivAt_id (1 : ℝ)).const_rpow hapos
    convert h using 1
    rw [Real.rpow_one, mul_one, one_div, Real.log_inv]
    ring

private theorem hasDerivAt_sum_rpow {n : ℕ} (p : Fin n → ℝ) (hp : probDist 1 p) :
    HasDerivAt (fun q : ℝ => ∑ i, p i ^ q) (-shannonN p) 1 := by
  have h : HasDerivAt (fun q : ℝ => ∑ i, p i ^ q)
      (∑ i, -(p i * Real.log (1 / p i))) 1 :=
    HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => hasDerivAt_term_rpow (p i) (hp.1 i).1)
  rw [Finset.sum_neg_distrib] at h
  exact h

private theorem tendsto_tsallisN {n : ℕ} (p : Fin n → ℝ) (hp : probDist 1 p) :
    Tendsto (fun q : ℝ => tsallisN q p) (nhdsWithin 1 {1}ᶜ) (nhds (shannonN p)) := by
  have hd := hasDerivAt_sum_rpow p hp
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).neg
  simp only [neg_neg] at hsl
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : q ≠ 1 := hq
  simp only [slope_def_field, Real.rpow_one, hp.2]
  unfold tsallisN
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq'
  have h2 : 1 - q ≠ 0 := sub_ne_zero.mpr hq'.symm
  field_simp [h1, h2]
  ring

private theorem tendsto_renyiN {n : ℕ} (p : Fin n → ℝ) (hp : probDist 1 p) :
    Tendsto (fun q : ℝ => renyiN q p) (nhdsWithin 1 {1}ᶜ) (nhds (shannonN p)) := by
  have hd1 := hasDerivAt_sum_rpow p hp
  have hval : (∑ i : Fin n, p i ^ (1 : ℝ)) = 1 := by simp [hp.2]
  have hd2 : HasDerivAt (fun q : ℝ => Real.log (∑ i, p i ^ q)) (-shannonN p) 1 := by
    have h := hd1.log (by rw [hval]; exact one_ne_zero)
    convert h using 1
    rw [hval, div_one]
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd2).neg
  simp only [neg_neg] at hsl
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : q ≠ 1 := hq
  simp only [slope_def_field, hval, Real.log_one, sub_zero]
  unfold renyiN
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq'
  have h2 : 1 - q ≠ 0 := sub_ne_zero.mpr hq'.symm
  field_simp [h1, h2]
  ring

private theorem tendsto_tsallis (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun q : ℝ => tsallis q x) (nhdsWithin 1 {1}ᶜ) (nhds (shannon x)) := by
  have hp : probDist 1 ![x, 1 - x] :=
    probDist_binary x ⟨⟨hx0, Or.inl zero_lt_one⟩, ⟨sub_nonneg.mpr hx1, Or.inl zero_lt_one⟩⟩
  have h := tendsto_tsallisN ![x, 1 - x] hp
  have heq1 : ∀ q : ℝ, tsallisN q ![x, 1 - x] = tsallis q x := fun q => by
    unfold tsallisN tsallis powerSum; simp [Fin.sum_univ_two]
  have heq2 : shannonN ![x, 1 - x] = shannon x := by
    unfold shannonN shannon; simp [Fin.sum_univ_two]; ring
  simpa [heq1, heq2] using h

private theorem tendsto_renyi (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun q : ℝ => renyi q x) (nhdsWithin 1 {1}ᶜ) (nhds (shannon x)) := by
  have hp : probDist 1 ![x, 1 - x] :=
    probDist_binary x ⟨⟨hx0, Or.inl zero_lt_one⟩, ⟨sub_nonneg.mpr hx1, Or.inl zero_lt_one⟩⟩
  have h := tendsto_renyiN ![x, 1 - x] hp
  have heq1 : ∀ q : ℝ, renyiN q ![x, 1 - x] = renyi q x := fun q => by
    unfold renyiN renyi powerSum; simp [Fin.sum_univ_two]
  have heq2 : shannonN ![x, 1 - x] = shannon x := by
    unfold shannonN shannon; simp [Fin.sum_univ_two]; ring
  simpa [heq1, heq2] using h

private theorem tendsto_qTransform {f : ℝ → ℝ} {y : ℝ}
    (hf : Tendsto f (nhdsWithin 1 {1}ᶜ) (nhds y)) :
    Tendsto (fun q : ℝ => qTransform q (f q)) (nhdsWithin 1 {1}ᶜ) (nhds y) := by
  let g : ℝ → ℝ := fun u => if u = 0 then 1 else (Real.exp u - 1) / u
  have hg_cont : ContinuousAt g 0 := by
    have hnhds : nhds (0 : ℝ) = nhdsWithin 0 ({0}ᶜ : Set ℝ) ⊔ pure 0 := by
      rw [← nhdsWithin_univ, ← Set.compl_union_self ({0} : Set ℝ),
        nhdsWithin_union, nhdsWithin_singleton]
    rw [ContinuousAt, hnhds, tendsto_sup]
    refine ⟨?_, tendsto_pure_nhds g 0⟩
    rw [show g 0 = 1 by simp [g]]
    have hsl := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
    rw [Real.exp_zero] at hsl
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    simp [g, slope_def_field, hu']
  have harg : Tendsto (fun q : ℝ => (1 - q) * f q) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
    have h1 : Tendsto (fun q : ℝ => 1 - q) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := {1}ᶜ)))
      rw [sub_self] at h
      exact h
    simpa using h1.mul hf
  have hprod : Tendsto (fun q : ℝ => g ((1 - q) * f q) * f q) (nhdsWithin 1 {1}ᶜ) (nhds y) := by
    have := (hg_cont.tendsto.comp harg).mul hf
    simpa [g] using this
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  unfold qTransform
  by_cases hfq : f q = 0
  · simp [g, hfq]
  · have hne : (1 - q) * f q ≠ 0 := mul_ne_zero hn hfq
    simp only [g, hne, ↓reduceIte]
    field_simp [hn, hfq]

private theorem fei_limit (f : ℝ → ℝ → ℝ) (f₁ : ℝ → ℝ)
    (hlim : ∀ x, 0 ≤ x → x ≤ 1 → Tendsto (fun q => f q x) (nhdsWithin 1 {1}ᶜ) (nhds (f₁ x)))
    (hfei : ∀ᶠ q in nhdsWithin 1 {1}ᶜ, fei q (f q)) :
    fei 1 f₁ := by
  intro x y hx hy hxu hyu hz
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := hy.1
  have hxy : x + y ≤ 1 := by linarith [hz.1]
  have h1x : 0 < 1 - x := sub_pos.mpr hxu
  have h1y : 0 < 1 - y := sub_pos.mpr hyu
  have hyx0 : 0 ≤ y / (1 - x) := div_nonneg hy0 h1x.le
  have hyx1 : y / (1 - x) ≤ 1 := (div_le_one h1x).mpr (by linarith)
  have hxy0 : 0 ≤ x / (1 - y) := div_nonneg hx0 h1y.le
  have hxy1 : x / (1 - y) ≤ 1 := (div_le_one h1y).mpr (by linarith)
  have hp1 : Tendsto (fun q : ℝ => (1 - x) ^ q) (nhdsWithin 1 {1}ᶜ) (nhds ((1 - x) ^ (1 : ℝ))) :=
    (Real.continuousAt_const_rpow h1x.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hp2 : Tendsto (fun q : ℝ => (1 - y) ^ q) (nhdsWithin 1 {1}ᶜ) (nhds ((1 - y) ^ (1 : ℝ))) :=
    (Real.continuousAt_const_rpow h1y.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hlhs := (hlim x hx0 hxu.le).add (hp1.mul (hlim (y / (1 - x)) hyx0 hyx1))
  have hrhs := (hlim y hy0 hyu.le).add (hp2.mul (hlim (x / (1 - y)) hxy0 hxy1))
  have heq : (fun q => f q x + (1 - x) ^ q * f q (y / (1 - x))) =ᶠ[nhdsWithin 1 {1}ᶜ]
      (fun q => f q y + (1 - y) ^ q * f q (x / (1 - y))) := by
    have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 {1}ᶜ, 0 < q :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hfei, hpos] with q hfq hqp
    exact hfq x y ⟨hx0, Or.inl hqp⟩ ⟨hy0, Or.inl hqp⟩ hxu hyu ⟨hz.1, Or.inl hqp⟩
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs

private theorem fei_limit_transform (f : ℝ → ℝ → ℝ) (f₁ : ℝ → ℝ)
    (hlim : ∀ x, 0 ≤ x → x ≤ 1 → Tendsto (fun q => f q x) (nhdsWithin 1 {1}ᶜ) (nhds (f₁ x)))
    (hfei : ∀ᶠ q in nhdsWithin 1 {1}ᶜ, fei q (transform q (f q))) :
    fei 1 f₁ :=
  fei_limit (fun q x => transform q (f q) x) f₁
    (fun x hx0 hx1 => tendsto_qTransform (hlim x hx0 hx1)) hfei

private theorem shannon_props :
    fei 1 shannon ∧
      (∀ x, 0 ≤ x → x ≤ 1 → shannon x = shannon (1 - x)) ∧
      shannon 0 = 0 ∧ shannon 1 = 0 ∧ shannon (1 / 2) = Real.log 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine fei_limit tsallis shannon tendsto_tsallis ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (satisfies hq (tsallis q) (fun _ _ => rfl)).2.2
  · intro x _ _
    unfold shannon
    rw [sub_sub_cancel, add_comm]
  · unfold shannon
    simp
  · unfold shannon
    simp
  · unfold shannon
    norm_num
    ring

end OMA.P_mo_179991_c3

open OMA.P_mo_179991_c3

theorem OMA.solution : type_of% @OMA.S_mo_179991_c3.main := by
  refine ⟨?_, characterizeEventInfoOne, expectedInfo_branching, branching_implies_fei,
    ?_, ?_, ?_, ?_, shannon_props⟩
  · intro q hq
    refine ⟨qInfo_mul hq, fun p hp => qInfo_eq_qLog p hp,
      ⟨qExp_zero, fun u hu => ⟨qExp_hasDerivAt hq u hu, qLog_qExp hq u hu⟩,
        fun x hx => qExp_qLog hq x hx⟩,
      characterizeEventInfo hq, mean hq, renyi_eq_log_qExp hq,
      fun p hp => renyiN_eq_log_qExp hq p hp,
      characterize hq, ?_, characterizeN hq, characterizeRenyiN hq⟩
    intro f
    rw [characterize hq]
    exact forall_congr' fun x => forall_congr' fun hx => convertEntropy hq f x hx
  · intro x hx
    exact ⟨tendsto_qLog x hx, tendsto_qInfo x hx⟩
  · intro x hx0 hx1
    exact ⟨tendsto_tsallis x hx0 hx1, tendsto_renyi x hx0 hx1⟩
  · intro n p hp
    exact ⟨tendsto_tsallisN p hp, tendsto_renyiN p hp⟩
  · intro f f₁ hlim
    exact ⟨fei_limit f f₁ hlim, fei_limit_transform f f₁ hlim⟩
