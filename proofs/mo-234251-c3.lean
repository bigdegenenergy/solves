import OMAStatements.S_mo_234251_c3

/-!
Proof of `OMA.S_mo_234251_c3.main`.

The horizontal-row site construction on the unit square for Candidate 3 is adapted from
`mo-234251-c2`.
-/

open scoped ENNReal
open OMA.S_mo_234251_c3

namespace OMA.P_mo_234251_c3

/-- A point in `EuclideanSpace ℝ (Fin 2)` with coordinates `(x, y)`. -/
noncomputable def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

lemma mkPt_apply_zero (x y : ℝ) : mkPt x y 0 = x := rfl
lemma mkPt_apply_one (x y : ℝ) : mkPt x y 1 = y := rfl

lemma mkPt_mem_unitSquare {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : mkPt x y ∈ unitSquare :=
  ⟨hx, hy⟩

lemma euclid_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma eq_top_of_forall_nat_le {x : ℝ≥0∞} (h : ∀ n : ℕ, (n : ℝ≥0∞) ≤ x) : x = ⊤ := by
  by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_gt x.toReal
  have hle : (N : ℝ≥0∞) ≤ x := h N
  have hleR : (N : ℝ) ≤ x.toReal := by
    have := ENNReal.toReal_mono hne hle
    simpa using this
  linarith

lemma edist_le_eVariationOn_of_mem {f : ℝ → ℝ} {s : Set ℝ} {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) : edist (f x) (f y) ≤ eVariationOn f s := by
  rcases le_total x y with hxy | hyx
  · let u : ℕ → ℝ := fun k => if k = 0 then x else y
    have hmono : MonotoneOn u (Set.Iic 1) := by
      intro i hi j hj hij
      simp only [Set.mem_Iic] at hi hj
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · exact le_rfl
      · exact hxy
      · omega
      · exact le_rfl
    have hmem : ∀ i ≤ 1, u i ∈ s := by
      intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> simpa [u]
    have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (n := 1) hmono hmem
    simpa [u, edist_comm] using hsum
  · let u : ℕ → ℝ := fun k => if k = 0 then y else x
    have hmono : MonotoneOn u (Set.Iic 1) := by
      intro i hi j hj hij
      simp only [Set.mem_Iic] at hi hj
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · exact le_rfl
      · exact hyx
      · omega
      · exact le_rfl
    have hmem : ∀ i ≤ 1, u i ∈ s := by
      intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> simpa [u]
    have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (n := 1) hmono hmem
    simpa [u] using hsum

lemma ediam_image_le_eVariationOn (f : ℝ → ℝ) (s : Set ℝ) :
    Metric.ediam (f '' s) ≤ eVariationOn f s := by
  rw [Metric.ediam_le_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact edist_le_eVariationOn_of_mem hx hy

lemma exists_voronoi_of_injective {X : Type*} [MetricSpace X] {n : ℕ}
    (hn : 0 < n) {s : Fin n → X} (hs : Function.Injective s) :
    ∃ c : X → Fin n, IsVoronoiPartition s c := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmin : ∀ x : X, ∃ i : Fin n, ∀ j : Fin n, dist x (s i) ≤ dist x (s j) := by
    intro x
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin n => dist x (s j)) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose c hc using hmin
  refine ⟨c, hs, ?_, hc⟩
  intro i
  refine ⟨s i, ?_⟩
  have h0 : dist (s i) (s (c (s i))) ≤ 0 := by
    simpa using hc (s i) i
  have heq : s i = s (c (s i)) := dist_le_zero.mp h0
  exact (hs heq).symm

/-! Part 1 and Part 2: Candidate 2 (and Candidate 1) on `[0, 1]` -/

lemma bv_id_unitInterval : BoundedVariationOn (fun x : ℝ => x) (Set.Icc 0 1) := by
  change eVariationOn id (Set.Icc 0 1) ≠ ⊤
  rw [eVariationOn_id_Icc]
  exact ENNReal.ofReal_ne_top

lemma diameterVariation_id_eq_top {ε : ℝ} (hε : 0 < ε) :
    diameterVariation (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ε = ⊤ := by
  apply eq_top_of_forall_nat_le
  intro M
  let r : ℝ := min ε 1
  have hr_pos : 0 < r := lt_min hε zero_lt_one
  have hr_le_ε : r ≤ ε := min_le_left _ _
  have hr_le_one : r ≤ 1 := min_le_right _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 : ℝ) (2 * (M : ℝ) / r))
  have hm_pos : 0 < m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    exact_mod_cast lt_trans zero_lt_one this
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hM_lt : (M : ℝ) < (m : ℝ) * (r / 2) := by
    have h1 : 2 * (M : ℝ) / r < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
    have h2 : 2 * (M : ℝ) < (m : ℝ) * r := (div_lt_iff₀ hr_pos).mp h1
    linarith
  let a : Fin m → ℝ := fun i => r * ((i.1 : ℝ) + 1) / (4 * (m : ℝ))
  let b : Fin m → ℝ := fun i => r - a i
  have ha_pos : ∀ i : Fin m, 0 < a i := by
    intro i
    dsimp [a]
    positivity
  have ha_le : ∀ i : Fin m, a i ≤ r / 4 := by
    intro i
    dsimp [a]
    have hi : (i.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ha_inj : Function.Injective a := by
    intro i j hij
    dsimp [a] at hij
    have h1 : r * ((i.1 : ℝ) + 1) = r * ((j.1 : ℝ) + 1) := by
      have hden : (4 * (m : ℝ)) ≠ 0 := by positivity
      exact (div_left_inj' hden).mp hij
    have h2 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := mul_left_cancel₀ hr_pos.ne' h1
    have h3 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h3)
  have hb_inj : Function.Injective b := by
    intro i j hij
    dsimp [b] at hij
    exact ha_inj (by linarith)
  have hab_ne : ∀ i j : Fin m, a i ≠ b j := by
    intro i j
    dsimp [b]
    linarith [ha_le i, ha_le j, hr_pos]
  let cLeft : ℝ → Fin m := fun x =>
    if h : ∃ i : Fin m, x = a i ∨ x = b i then Classical.choose h else ⟨0, hm_pos⟩
  have hcLeft_a : ∀ i : Fin m, cLeft (a i) = i := by
    intro i
    have hex : ∃ j : Fin m, a i = a j ∨ a i = b j := ⟨i, Or.inl rfl⟩
    dsimp [cLeft]
    rw [dif_pos hex]
    rcases Classical.choose_spec hex with h | h
    · exact (ha_inj h).symm
    · exact absurd h (hab_ne i _)
  have hcLeft_b : ∀ i : Fin m, cLeft (b i) = i := by
    intro i
    have hex : ∃ j : Fin m, b i = a j ∨ b i = b j := ⟨i, Or.inr rfl⟩
    dsimp [cLeft]
    rw [dif_pos hex]
    rcases Classical.choose_spec hex with h | h
    · exact absurd h.symm (hab_ne _ i)
    · exact (hb_inj h).symm
  have ha_mem : ∀ i : Fin m, a i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    exact ⟨(ha_pos i).le, by linarith [ha_le i, hr_le_one, hr_pos]⟩
  have hb_mem : ∀ i : Fin m, b i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    dsimp [b]
    exact ⟨by linarith [ha_le i, hr_pos], by linarith [ha_pos i, hr_le_one]⟩
  by_cases h1 : r = 1
  · let c : Set.Icc (0 : ℝ) 1 → Fin m := fun x => cLeft x.1
    have hpart : IsDiameterPartition c ε := by
      refine ⟨fun i => ⟨⟨a i, ha_mem i⟩, hcLeft_a i⟩, ?_⟩
      intro x y _
      change dist x.1 y.1 ≤ ε
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2, h1, hr_le_ε]
    refine le_trans ?_ (le_iSup_of_le m (le_iSup_of_le hm_pos
      (le_iSup_of_le c (le_iSup_of_le hpart le_rfl))))
    have hterm : ∀ i : Fin m, ENNReal.ofReal (r / 2) ≤
        Metric.ediam ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | c x = i}) := by
      intro i
      have hba : r / 2 ≤ b i - a i := by dsimp [b]; linarith [ha_le i]
      calc ENNReal.ofReal (r / 2)
          ≤ ENNReal.ofReal (b i - a i) := ENNReal.ofReal_le_ofReal hba
        _ = edist (b i) (a i) := by
            rw [edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
        _ ≤ Metric.ediam ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | c x = i}) := by
            apply Metric.edist_le_ediam_of_mem
            · exact ⟨⟨b i, hb_mem i⟩, hcLeft_b i, rfl⟩
            · exact ⟨⟨a i, ha_mem i⟩, hcLeft_a i, rfl⟩
    calc (M : ℝ≥0∞)
        = ENNReal.ofReal (M : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((m : ℝ) * (r / 2)) := ENNReal.ofReal_le_ofReal hM_lt.le
      _ = ∑ _i : Fin m, ENNReal.ofReal (r / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
      _ ≤ partitionOsc (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) c :=
          Finset.sum_le_sum (fun i _ => hterm i)
  · have hr_lt_one : r < 1 := lt_of_le_of_ne hr_le_one h1
    obtain ⟨q, hq⟩ := exists_nat_gt (max (1 : ℝ) ((1 - r) / r))
    have hq_pos : 0 < q := by
      have : (1 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq
      exact_mod_cast lt_trans zero_lt_one this
    have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    let step : ℝ := (1 - r) / (q : ℝ)
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr hr_lt_one) hq_real_pos
    have hstep_le_r : step ≤ r := by
      dsimp [step]
      have hdiv : (1 - r) / r < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq
      have hmul : 1 - r < (q : ℝ) * r := (div_lt_iff₀ hr_pos).mp hdiv
      exact (div_le_iff₀ hq_real_pos).mpr (by linarith)
    let cRight : ℝ → Fin q := fun x =>
      ⟨min (q - 1) (Nat.ceil ((x - r) / step) - 1), by omega⟩
    have hcRight_bounds : ∀ {x : ℝ}, r < x → x ≤ 1 →
        r + ((cRight x).1 : ℝ) * step < x ∧ x ≤ r + (((cRight x).1 : ℝ) + 1) * step := by
      intro x hx1 hx2
      set u : ℕ := Nat.ceil ((x - r) / step)
      have hpos_val : 0 < (x - r) / step := div_pos (sub_pos.mpr hx1) hstep_pos
      have hle_q : (x - r) / step ≤ (q : ℝ) := by
        rw [div_le_iff₀ hstep_pos]
        dsimp [step]
        have : (q : ℝ) * ((1 - r) / (q : ℝ)) = 1 - r := mul_div_cancel₀ _ hq_real_pos.ne'
        linarith
      have hu_pos : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by
        intro hu0
        have : (x - r) / step ≤ 0 := by
          have := Nat.le_ceil ((x - r) / step)
          simpa [u, hu0] using this
        linarith)
      have hu_le : u ≤ q := Nat.ceil_le.mpr hle_q
      have hidx : (cRight x).1 = u - 1 := by
        dsimp [cRight]
        exact min_eq_right (by omega)
      rw [hidx]
      have hu_cast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
        rw [Nat.cast_sub hu_pos, Nat.cast_one]
      rw [hu_cast]
      have hlt : (u : ℝ) - 1 < (x - r) / step := by
        have hlt' : ((u - 1 : ℕ) : ℝ) < (x - r) / step := by
          by_contra hge
          push Not at hge
          have hle1 : u ≤ u - 1 := Nat.ceil_le.mpr hge
          omega
        rwa [hu_cast] at hlt'
      have hle : (x - r) / step ≤ (u : ℝ) := Nat.le_ceil _
      constructor
      · have := (lt_div_iff₀ hstep_pos).mp hlt
        linarith
      · have := (div_le_iff₀ hstep_pos).mp hle
        linarith
    have hcRight_hit : ∀ j : Fin q,
        cRight (r + ((j.1 : ℝ) + 1) * step) = j := by
      intro j
      apply Fin.ext
      dsimp [cRight]
      have hval : (r + ((j.1 : ℝ) + 1) * step - r) / step = ((j.1 + 1 : ℕ) : ℝ) := by
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hstep_pos.ne']
        push_cast
        rfl
      rw [hval, Nat.ceil_natCast]
      have : j.1 + 1 - 1 = j.1 := Nat.add_sub_cancel j.1 1
      rw [this]
      exact min_eq_right (by omega)
    let c : Set.Icc (0 : ℝ) 1 → Fin (m + q) := fun x =>
      if x.1 ≤ r then Fin.castAdd q (cLeft x.1)
      else Fin.natAdd m (cRight x.1)
    have hpart : IsDiameterPartition c ε := by
      constructor
      · intro k
        by_cases hk : k.1 < m
        · let i : Fin m := ⟨k.1, hk⟩
          refine ⟨⟨a i, ha_mem i⟩, ?_⟩
          have ha_le_r : a i ≤ r := by linarith [ha_le i, hr_pos]
          dsimp [c]
          rw [if_pos ha_le_r, hcLeft_a i]
          exact Fin.ext rfl
        · let j : Fin q := ⟨k.1 - m, by omega⟩
          let xj : ℝ := r + ((j.1 : ℝ) + 1) * step
          have hxj_gt : r < xj := by
            dsimp [xj]
            have : (0 : ℝ) < ((j.1 : ℝ) + 1) * step := by positivity
            linarith
          have hxj_le : xj ≤ 1 := by
            dsimp [xj, step]
            have hjle : (j.1 : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
            have h1' : ((j.1 : ℝ) + 1) * ((1 - r) / (q : ℝ)) ≤ (q : ℝ) * ((1 - r) / (q : ℝ)) :=
              mul_le_mul_of_nonneg_right hjle (by positivity)
            have h2' : (q : ℝ) * ((1 - r) / (q : ℝ)) = 1 - r :=
              mul_div_cancel₀ _ hq_real_pos.ne'
            linarith
          refine ⟨⟨xj, by linarith [hr_pos], hxj_le⟩, ?_⟩
          dsimp [c]
          rw [if_neg (not_le.mpr hxj_gt), hcRight_hit j]
          exact Fin.ext (by dsimp [j]; omega)
      · intro x y hxy
        change dist x.1 y.1 ≤ ε
        rw [Real.dist_eq, abs_le]
        by_cases hx : x.1 ≤ r <;> by_cases hy : y.1 ≤ r
        · constructor <;> linarith [x.2.1, y.2.1, hr_le_ε]
        · dsimp [c] at hxy
          rw [if_pos hx, if_neg hy] at hxy
          have h1' := congrArg Fin.val hxy
          simp only [Fin.val_castAdd, Fin.val_natAdd] at h1'
          omega
        · dsimp [c] at hxy
          rw [if_neg hx, if_pos hy] at hxy
          have h1' := congrArg Fin.val hxy
          simp only [Fin.val_castAdd, Fin.val_natAdd] at h1'
          omega
        · dsimp [c] at hxy
          rw [if_neg hx, if_neg hy] at hxy
          have hcr : cRight x.1 = cRight y.1 := by
            apply Fin.ext
            have h1' := congrArg Fin.val hxy
            simp only [Fin.val_natAdd] at h1'
            omega
          have hbx := hcRight_bounds (not_le.mp hx) x.2.2
          have hby := hcRight_bounds (not_le.mp hy) y.2.2
          rw [hcr] at hbx
          constructor <;> linarith [hbx.1, hbx.2, hby.1, hby.2, hstep_le_r, hr_le_ε]
    refine le_trans ?_ (le_iSup_of_le (m + q) (le_iSup_of_le (by omega)
      (le_iSup_of_le c (le_iSup_of_le hpart le_rfl))))
    have hsum_split :
        ∑ i : Fin m, Metric.ediam
            ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | c x = Fin.castAdd q i}) ≤
          partitionOsc (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) c := by
      unfold partitionOsc
      rw [Fin.sum_univ_add]
      exact le_self_add
    have hterm : ∀ i : Fin m, ENNReal.ofReal (r / 2) ≤
        Metric.ediam ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | c x = Fin.castAdd q i}) := by
      intro i
      have ha_le_r : a i ≤ r := by linarith [ha_le i, hr_pos]
      have hb_le_r : b i ≤ r := by dsimp [b]; linarith [ha_pos i]
      have hba : r / 2 ≤ b i - a i := by dsimp [b]; linarith [ha_le i]
      calc ENNReal.ofReal (r / 2)
          ≤ ENNReal.ofReal (b i - a i) := ENNReal.ofReal_le_ofReal hba
        _ = edist (b i) (a i) := by
            rw [edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
        _ ≤ Metric.ediam
              ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | c x = Fin.castAdd q i}) := by
            apply Metric.edist_le_ediam_of_mem
            · refine ⟨⟨b i, hb_mem i⟩, ?_, rfl⟩
              dsimp [c]
              rw [if_pos hb_le_r, hcLeft_b i]
            · refine ⟨⟨a i, ha_mem i⟩, ?_, rfl⟩
              dsimp [c]
              rw [if_pos ha_le_r, hcLeft_a i]
    calc (M : ℝ≥0∞)
        = ENNReal.ofReal (M : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((m : ℝ) * (r / 2)) := ENNReal.ofReal_le_ofReal hM_lt.le
      _ = ∑ _i : Fin m, ENNReal.ofReal (r / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
      _ ≤ ∑ i : Fin m, Metric.ediam
            ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x | c x = Fin.castAdd q i}) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ ≤ partitionOsc (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) c := hsum_split

/-! Part 3: Voronoi variation vs classical variation on `[a, b]` -/

lemma voronoi_interval_le_of_lt {s₁ s₂ x : ℝ} (hs : s₁ < s₂)
    (h : |x - s₁| ≤ |x - s₂|) : x ≤ (s₁ + s₂) / 2 := by
  by_contra hgt
  push Not at hgt
  have h1 : 0 < x - s₁ := by linarith
  rw [abs_of_pos h1] at h
  rcases le_total s₂ x with h2 | h2
  · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at h
    linarith

lemma voronoi_interval_ge_of_lt {s₁ s₂ y : ℝ} (hs : s₁ < s₂)
    (h : |y - s₂| ≤ |y - s₁|) : (s₁ + s₂) / 2 ≤ y := by
  by_contra hlt
  push Not at hlt
  have h1 : y - s₂ < 0 := by linarith
  rw [abs_of_neg h1] at h
  rcases le_total s₁ y with h2 | h2
  · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at h
    linarith

lemma voronoiVariation_le_eVariationOn (a b : ℝ) (f : ℝ → ℝ) :
    voronoiVariation (fun x : Set.Icc a b => f x) ≤ eVariationOn f (Set.Icc a b) := by
  unfold voronoiVariation
  refine iSup_le fun n => iSup_le fun _hn => iSup_le fun s => iSup_le fun c => iSup_le fun hc => ?_
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => (s i : ℝ))
  let s' : Fin n → Set.Icc a b := s ∘ σ
  let c' : Set.Icc a b → Fin n := σ.symm ∘ c
  have hs'_strict : StrictMono (fun i => (s' i : ℝ)) := by
    have hmono : Monotone (fun i => (s' i : ℝ)) := Tuple.monotone_sort (fun i => (s i : ℝ))
    have hinj : Function.Injective (fun i => (s' i : ℝ)) :=
      Subtype.val_injective.comp (hc.1.comp σ.injective)
    exact hmono.strictMono_of_injective hinj
  have hc'_vor : ∀ (x : Set.Icc a b) (j : Fin n), dist x (s' (c' x)) ≤ dist x (s' j) := by
    intro x j
    simpa [s', c'] using hc.2.2 x (σ j)
  have hosc_eq : partitionOsc (fun x : Set.Icc a b => f x) c =
      partitionOsc (fun x : Set.Icc a b => f x) c' := by
    unfold partitionOsc
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_setOf_eq, c', Function.comp_apply,
      Equiv.symm_apply_eq]
  rw [hosc_eq]
  let A : ℕ → Set ℝ := fun k =>
    if hk : k < n then Subtype.val '' {x : Set.Icc a b | c' x = ⟨k, hk⟩} else ∅
  have hA_ord : ∀ {i j : ℕ}, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x ≤ y := by
    intro i j hij x hx y hy
    by_cases hj : j < n
    · have hi : i < n := lt_trans hij hj
      simp only [A, dif_pos hi, dif_pos hj, Set.mem_image, Set.mem_setOf_eq] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      have hslt : (s' ⟨i, hi⟩ : ℝ) < (s' ⟨j, hj⟩ : ℝ) := hs'_strict (Fin.mk_lt_mk.mpr hij)
      have hxdist : |x'.1 - (s' ⟨i, hi⟩ : ℝ)| ≤ |x'.1 - (s' ⟨j, hj⟩ : ℝ)| := by
        have := hc'_vor x' ⟨j, hj⟩
        rw [hx'] at this
        simpa [Subtype.dist_eq, Real.dist_eq] using this
      have hydist : |y'.1 - (s' ⟨j, hj⟩ : ℝ)| ≤ |y'.1 - (s' ⟨i, hi⟩ : ℝ)| := by
        have := hc'_vor y' ⟨i, hi⟩
        rw [hy'] at this
        simpa [Subtype.dist_eq, Real.dist_eq] using this
      exact le_trans (voronoi_interval_le_of_lt hslt hxdist)
        (voronoi_interval_ge_of_lt hslt hydist)
    · simp [A, dif_neg hj] at hy
  have hsum_union : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, eVariationOn f (A i) ≤
        eVariationOn f (⋃ i ∈ Finset.range k, A i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hunion : (⋃ i ∈ Finset.range (k + 1), A i) =
          (⋃ i ∈ Finset.range k, A i) ∪ A k := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
        constructor
        · rintro ⟨i, hi, hxi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact Or.inl ⟨i, hlt, hxi⟩
          · exact Or.inr hxi
        · rintro (⟨i, hi, hxi⟩ | hxk)
          · exact ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
          · exact ⟨k, Nat.lt_succ_self k, hxk⟩
      rw [hunion]
      refine le_trans (add_le_add_left ih _) ?_
      apply eVariationOn.add_le_union
      intro x hx y hy
      simp only [Set.mem_iUnion, Finset.mem_range] at hx
      rcases hx with ⟨i, hi, hxi⟩
      exact hA_ord hi x hxi y hy
  have hsub : (⋃ i ∈ Finset.range n, A i) ⊆ Set.Icc a b := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range] at hx
    rcases hx with ⟨i, hi, hxi⟩
    simp only [A, dif_pos hi, Set.mem_image, Set.mem_setOf_eq] at hxi
    rcases hxi with ⟨x', _, rfl⟩
    exact x'.2
  calc partitionOsc (fun x : Set.Icc a b => f x) c'
      = ∑ i : Fin n, Metric.ediam (f '' A i.1) := by
        unfold partitionOsc
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [A, dif_pos i.2, Set.image_image]
    _ ≤ ∑ i : Fin n, eVariationOn f (A i.1) :=
        Finset.sum_le_sum fun i _ => ediam_image_le_eVariationOn f (A i.1)
    _ = ∑ i ∈ Finset.range n, eVariationOn f (A i) :=
        Fin.sum_univ_eq_sum_range (fun i => eVariationOn f (A i)) n
    _ ≤ eVariationOn f (⋃ i ∈ Finset.range n, A i) := hsum_union n
    _ ≤ eVariationOn f (Set.Icc a b) := eVariationOn.mono f hsub

lemma edist_triangle_chain {E : Type*} [PseudoEMetricSpace E] (p : ℕ → E) :
    ∀ L : ℕ, edist (p 0) (p L) ≤ ∑ t ∈ Finset.range L, edist (p t) (p (t + 1)) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    exact le_trans (edist_triangle (p 0) (p L) (p (L + 1))) (add_le_add_left ih _)

lemma sum_Icc_chain (C : ℕ → ℝ≥0∞) (j : ℕ → ℕ) :
    ∀ m : ℕ, (∀ k < m, j k + 1 ≤ j (k + 1)) →
      ∑ k ∈ Finset.range m, ∑ i ∈ Finset.Icc (j k + 1) (j (k + 1)), C i =
        ∑ i ∈ Finset.Icc (j 0 + 1) (j m), C i := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty]
    have hempty : Finset.Icc (j 0 + 1) (j 0) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
  | succ m ih =>
    intro hstep
    rw [Finset.sum_range_succ, ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))]
    have hjm : j 0 ≤ j m := by
      have hmono : ∀ r ≤ m, j 0 ≤ j r := by
        intro r
        induction r with
        | zero => intro _; exact le_rfl
        | succ r' ihr =>
          intro hr
          have h1 := ihr (Nat.le_of_succ_le hr)
          have h2 := hstep r' (by omega)
          omega
      exact hmono m le_rfl
    have hlast : j m + 1 ≤ j (m + 1) := hstep m (Nat.lt_succ_self m)
    have hunion : Finset.Icc (j 0 + 1) (j (m + 1)) =
        Finset.Icc (j 0 + 1) (j m) ∪ Finset.Icc (j m + 1) (j (m + 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc (j 0 + 1) (j m)) (Finset.Icc (j m + 1) (j (m + 1))) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_Icc] at hi1 hi2
      omega
    rw [hunion, Finset.sum_union hdisj]

lemma exists_gridP {a b : ℝ} (hab : a < b) {N : ℕ} (hN_pos : 0 < N) :
    let δ : ℝ := (b - a) / (2 * (N : ℝ))
    let g : ℕ → ℝ := fun i => a + (i : ℝ) * δ
    ∃ (sP : Fin N → Set.Icc a b) (cP : Set.Icc a b → Fin N),
      IsVoronoiPartition sP cP ∧
      ∀ {r : ℕ} (hr : r < N) (x : Set.Icc a b),
        (r = 0 → x.1 ≤ g 2) → (1 ≤ r → g (2 * r) < x.1 ∧ x.1 ≤ g (2 * r + 2)) →
        cP x = ⟨r, hr⟩ := by
  intro δ g
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  have hg_top : g (2 * N) = b := by
    dsimp [g, δ]; push_cast; field_simp; ring
  have hg_mem : ∀ i ≤ 2 * N, g i ∈ Set.Icc a b := by
    intro i hi
    have hiR : (i : ℝ) ≤ (2 * N : ℕ) := Nat.cast_le.mpr hi
    constructor
    · dsimp [g]; linarith [mul_nonneg (Nat.cast_nonneg i) hδ_pos.le]
    · rw [← hg_top]; dsimp [g]; nlinarith
  let sP : Fin N → Set.Icc a b := fun r => ⟨g (2 * r.1 + 1), hg_mem (2 * r.1 + 1) (by omega)⟩
  let cP : Set.Icc a b → Fin N := fun x =>
    ⟨min (N - 1) (Nat.ceil ((x.1 - a) / (2 * δ)) - 1), by omega⟩
  have hcP_cell : ∀ (x : Set.Icc a b),
      (cP x).1 = 0 ∧ x.1 ≤ g 2 ∨
      1 ≤ (cP x).1 ∧ g (2 * (cP x).1) < x.1 ∧ x.1 ≤ g (2 * (cP x).1 + 2) := by
    intro x
    set w : ℝ := (x.1 - a) / (2 * δ)
    have hw_le_N : w ≤ (N : ℝ) := by
      dsimp [w, δ]
      have hba : x.1 - a ≤ b - a := sub_le_sub_right x.2.2 a
      rw [div_le_iff₀ (by positivity)]
      have : (N : ℝ) * (2 * ((b - a) / (2 * (N : ℝ)))) = b - a := by field_simp
      linarith
    set u' : ℕ := Nat.ceil w
    have hu'_le : u' ≤ N := Nat.ceil_le.mpr hw_le_N
    have hcP_val : (cP x).1 = u' - 1 := by
      change min (N - 1) (u' - 1) = u' - 1
      exact min_eq_right (by omega)
    by_cases hu1 : u' ≤ 1
    · left
      refine ⟨by omega, ?_⟩
      have hw1 : w ≤ 1 := le_trans (Nat.le_ceil w) (by exact_mod_cast hu1)
      have h1 : x.1 - a ≤ 2 * δ := by
        have := (div_le_iff₀ (show (0 : ℝ) < 2 * δ by positivity)).mp hw1
        linarith
      dsimp [g]; push_cast; linarith
    · right
      have hu2 : 2 ≤ u' := by omega
      have hlt : ((u' - 1 : ℕ) : ℝ) < w := by
        by_contra hge
        push Not at hge
        have : u' ≤ u' - 1 := Nat.ceil_le.mpr hge
        omega
      have hle : w ≤ (u' : ℝ) := Nat.le_ceil w
      rw [hcP_val]
      refine ⟨by omega, ?_, ?_⟩
      · have h1 := (lt_div_iff₀ (show (0 : ℝ) < 2 * δ by positivity)).mp hlt
        dsimp [g]; push_cast; nlinarith
      · have h1 := (div_le_iff₀ (show (0 : ℝ) < 2 * δ by positivity)).mp hle
        have hu_eq : ((u' - 1 : ℕ) : ℝ) + 1 = (u' : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
        dsimp [g]; push_cast; nlinarith
  have hcP_vor : IsVoronoiPartition sP cP := by
    have hsP_inj : Function.Injective sP := by
      intro i j hij
      have hval := congrArg Subtype.val hij
      dsimp [sP, g] at hval
      have h1 : ((2 * i.1 + 1 : ℕ) : ℝ) = ((2 * j.1 + 1 : ℕ) : ℝ) :=
        mul_right_cancel₀ hδ_pos.ne' (by linarith)
      have h2 : 2 * i.1 + 1 = 2 * j.1 + 1 := Nat.cast_injective h1
      exact Fin.ext (by omega)
    have hmin : ∀ (x : Set.Icc a b) (j : Fin N), dist x (sP (cP x)) ≤ dist x (sP j) := by
      intro x j
      change dist x.1 (g (2 * (cP x).1 + 1)) ≤ dist x.1 (g (2 * j.1 + 1))
      rw [Real.dist_eq, Real.dist_eq]
      have hx_in : g (2 * (cP x).1) ≤ x.1 ∧ x.1 ≤ g (2 * (cP x).1 + 2) := by
        rcases hcP_cell x with ⟨h0, hle⟩ | ⟨_, hgt, hle⟩
        · rw [h0]; exact ⟨by simpa [g] using x.2.1, hle⟩
        · exact ⟨hgt.le, hle⟩
      have hself : |x.1 - g (2 * (cP x).1 + 1)| ≤ δ := by
        rw [abs_le]
        dsimp [g] at hx_in ⊢
        push_cast at hx_in ⊢
        constructor <;> linarith
      rcases lt_trichotomy j.1 (cP x).1 with hjlt | hjeq | hjgt
      · have hle_real : ((2 * j.1 + 1 : ℕ) : ℝ) + 1 ≤ ((2 * (cP x).1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * j.1 + 1 + 1 ≤ 2 * (cP x).1 by omega)
        have hdiff : δ ≤ x.1 - g (2 * j.1 + 1) := by dsimp [g] at hx_in ⊢; nlinarith
        exact le_trans hself (le_trans hdiff (le_abs_self _))
      · have : j = cP x := Fin.ext hjeq
        rw [this]
      · have hle_real : ((2 * (cP x).1 + 2 : ℕ) : ℝ) + 1 ≤ ((2 * j.1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * (cP x).1 + 2 + 1 ≤ 2 * j.1 + 1 by omega)
        have hdiff : δ ≤ g (2 * j.1 + 1) - x.1 := by dsimp [g] at hx_in ⊢; nlinarith
        have hdiff' : δ ≤ |x.1 - g (2 * j.1 + 1)| := by
          rw [abs_sub_comm]; exact le_trans hdiff (le_abs_self _)
        exact le_trans hself hdiff'
    refine ⟨hsP_inj, ?_, hmin⟩
    intro i
    refine ⟨sP i, ?_⟩
    have h0 : dist (sP i) (sP (cP (sP i))) ≤ 0 := by simpa using hmin (sP i) i
    exact (hsP_inj (dist_le_zero.mp h0)).symm
  refine ⟨sP, cP, hcP_vor, ?_⟩
  intro r hr x h0 hpos
  apply Fin.ext
  dsimp only
  rcases hcP_cell x with ⟨hc0, hcle⟩ | ⟨hcpos, hcgt, hcle⟩
  · by_contra hne
    have hr1 : 1 ≤ r := by omega
    have hgt := (hpos hr1).1
    have h2le : g 2 ≤ g (2 * r) := by
      dsimp [g]; have : (2 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * r)
      nlinarith
    linarith
  · by_cases hr0 : r = 0
    · have hle2 := h0 hr0
      have h2le : g 2 ≤ g (2 * (cP x).1) := by
        dsimp [g]
        have : (2 : ℝ) ≤ ((2 * (cP x).1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ 2 * (cP x).1)
        nlinarith
      linarith
    · have ⟨hrgt, hrle⟩ := hpos (by omega)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have hle_g : g (2 * (cP x).1 + 2) ≤ g (2 * r) := by
          dsimp [g]
          have : ((2 * (cP x).1 + 2 : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * (cP x).1 + 2 ≤ 2 * r)
          nlinarith
        linarith
      · have hle_g : g (2 * r + 2) ≤ g (2 * (cP x).1) := by
          dsimp [g]
          have : ((2 * r + 2 : ℕ) : ℝ) ≤ ((2 * (cP x).1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * r + 2 ≤ 2 * (cP x).1)
          nlinarith
        linarith

lemma exists_gridQ {a b : ℝ} (hab : a < b) {N : ℕ} (hN_pos : 0 < N) :
    let δ : ℝ := (b - a) / (2 * (N : ℝ))
    let g : ℕ → ℝ := fun i => a + (i : ℝ) * δ
    ∃ (sQ : Fin (N + 1) → Set.Icc a b) (cQ : Set.Icc a b → Fin (N + 1)),
      IsVoronoiPartition sQ cQ ∧
      ∀ {r : ℕ} (_hr1 : 1 ≤ r) (hr : r < N + 1) (x : Set.Icc a b),
        g (2 * r - 1) < x.1 → x.1 ≤ g (2 * r + 1) → cQ x = ⟨r, hr⟩ := by
  intro δ g
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  have hg_top : g (2 * N) = b := by
    dsimp [g, δ]; push_cast; field_simp; ring
  have hg_mem : ∀ i ≤ 2 * N, g i ∈ Set.Icc a b := by
    intro i hi
    have hiR : (i : ℝ) ≤ (2 * N : ℕ) := Nat.cast_le.mpr hi
    constructor
    · dsimp [g]; linarith [mul_nonneg (Nat.cast_nonneg i) hδ_pos.le]
    · rw [← hg_top]; dsimp [g]; nlinarith
  let sQ : Fin (N + 1) → Set.Icc a b := fun r => ⟨g (2 * r.1), hg_mem (2 * r.1) (by omega)⟩
  let cQ : Set.Icc a b → Fin (N + 1) := fun x =>
    if x.1 ≤ g 1 then ⟨0, Nat.succ_pos N⟩
    else ⟨min N (Nat.ceil ((x.1 - g 1) / (2 * δ))), by omega⟩
  have hcQ_cell : ∀ (x : Set.Icc a b),
      ((cQ x).1 = 0 ∧ x.1 ≤ g 1) ∨
      (1 ≤ (cQ x).1 ∧ (cQ x).1 ≤ N ∧ g (2 * (cQ x).1 - 1) < x.1 ∧ x.1 ≤ g (2 * (cQ x).1 + 1)) := by
    intro x
    by_cases hx1 : x.1 ≤ g 1
    · left
      dsimp [cQ]; rw [if_pos hx1]; exact ⟨rfl, hx1⟩
    · right
      have hxgt : g 1 < x.1 := not_le.mp hx1
      set w : ℝ := (x.1 - g 1) / (2 * δ)
      have hw_pos : 0 < w := div_pos (sub_pos.mpr hxgt) (by positivity)
      have hw_le_N : w ≤ (N : ℝ) := by
        dsimp [w, g, δ]
        rw [div_le_iff₀ (by positivity)]
        have h1 : (N : ℝ) * (2 * ((b - a) / (2 * (N : ℝ)))) = b - a := by field_simp
        have h2 : x.1 ≤ b := x.2.2
        linarith
      set u' : ℕ := Nat.ceil w
      have hu'_pos : 1 ≤ u' := Nat.one_le_iff_ne_zero.mpr (by
        intro hu0
        have : w ≤ 0 := by
          have := Nat.le_ceil w
          simpa [u', hu0] using this
        linarith)
      have hu'_le : u' ≤ N := Nat.ceil_le.mpr hw_le_N
      have hcQ_val : (cQ x).1 = u' := by
        dsimp [cQ]
        rw [if_neg hx1]
        change min N u' = u'
        exact min_eq_right hu'_le
      rw [hcQ_val]
      have hlt : ((u' - 1 : ℕ) : ℝ) < w := by
        by_contra hge
        push Not at hge
        have : u' ≤ u' - 1 := Nat.ceil_le.mpr hge
        omega
      have hle : w ≤ (u' : ℝ) := Nat.le_ceil w
      refine ⟨hu'_pos, hu'_le, ?_, ?_⟩
      · have h1 := (lt_div_iff₀ (show (0 : ℝ) < 2 * δ by positivity)).mp hlt
        have hnat : ((2 * u' - 1 : ℕ) : ℝ) = 2 * (u' : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hu_sub : ((u' - 1 : ℕ) : ℝ) = (u' : ℝ) - 1 := by
          rw [Nat.cast_sub hu'_pos, Nat.cast_one]
        rw [hu_sub] at h1
        simp only [g, Nat.cast_one, one_mul] at h1 ⊢
        rw [hnat]
        linarith
      · have h1 := (div_le_iff₀ (show (0 : ℝ) < 2 * δ by positivity)).mp hle
        simp only [g, Nat.cast_one, one_mul] at h1 ⊢
        push_cast
        linarith
  have hcQ_vor : IsVoronoiPartition sQ cQ := by
    have hsQ_inj : Function.Injective sQ := by
      intro i j hij
      have hval := congrArg Subtype.val hij
      dsimp [sQ, g] at hval
      have h1 : ((2 * i.1 : ℕ) : ℝ) = ((2 * j.1 : ℕ) : ℝ) :=
        mul_right_cancel₀ hδ_pos.ne' (by linarith)
      have h2 : 2 * i.1 = 2 * j.1 := Nat.cast_injective h1
      exact Fin.ext (by omega)
    have hmin : ∀ (x : Set.Icc a b) (j : Fin (N + 1)), dist x (sQ (cQ x)) ≤ dist x (sQ j) := by
      intro x j
      change dist x.1 (g (2 * (cQ x).1)) ≤ dist x.1 (g (2 * j.1))
      rw [Real.dist_eq, Real.dist_eq]
      rcases hcQ_cell x with ⟨h0, hle⟩ | ⟨hpos, _hleN, hgt, hle⟩
      · rw [h0]
        have hself : |x.1 - g 0| ≤ δ := by
          rw [abs_le]
          simp only [g, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hle ⊢
          constructor <;> linarith [x.2.1]
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · rw [hj0]
        · have hj_ge : (2 : ℝ) ≤ ((2 * j.1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * j.1 by omega)
          have hdiff : δ ≤ g (2 * j.1) - x.1 := by
            simp only [g, Nat.cast_one, one_mul] at hle ⊢
            nlinarith
          have hdiff' : δ ≤ |x.1 - g (2 * j.1)| := by
            rw [abs_sub_comm]
            exact le_trans hdiff (le_abs_self _)
          exact le_trans hself hdiff'
      · have hself : |x.1 - g (2 * (cQ x).1)| ≤ δ := by
          rw [abs_le]
          have hnat : ((2 * (cQ x).1 - 1 : ℕ) : ℝ) = 2 * ((cQ x).1 : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          dsimp [g] at hgt hle ⊢
          rw [hnat] at hgt
          push_cast at hle ⊢
          constructor <;> linarith
        rcases lt_trichotomy j.1 (cQ x).1 with hjlt | hjeq | hjgt
        · have hle_real : ((2 * j.1 : ℕ) : ℝ) + 1 ≤ ((2 * (cQ x).1 - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * j.1 + 1 ≤ 2 * (cQ x).1 - 1 by omega)
          have hdiff : δ ≤ x.1 - g (2 * j.1) := by dsimp [g] at hgt ⊢; nlinarith
          exact le_trans hself (le_trans hdiff (le_abs_self _))
        · have : j = cQ x := Fin.ext hjeq
          rw [this]
        · have hle_real : ((2 * (cQ x).1 + 1 : ℕ) : ℝ) + 1 ≤ ((2 * j.1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * (cQ x).1 + 1 + 1 ≤ 2 * j.1 by omega)
          have hdiff : δ ≤ g (2 * j.1) - x.1 := by dsimp [g] at hle ⊢; nlinarith
          have hdiff' : δ ≤ |x.1 - g (2 * j.1)| := by
            rw [abs_sub_comm]; exact le_trans hdiff (le_abs_self _)
          exact le_trans hself hdiff'
    refine ⟨hsQ_inj, ?_, hmin⟩
    intro i
    refine ⟨sQ i, ?_⟩
    have h0 : dist (sQ i) (sQ (cQ (sQ i))) ≤ 0 := by simpa using hmin (sQ i) i
    exact (hsQ_inj (dist_le_zero.mp h0)).symm
  refine ⟨sQ, cQ, hcQ_vor, ?_⟩
  intro r hr1 hr x hgt hle
  apply Fin.ext
  dsimp only
  rcases hcQ_cell x with ⟨hc0, hcle⟩ | ⟨hcpos, _hleN, hcgt, hcle⟩
  · have h1le : g 1 ≤ g (2 * r - 1) := by
      simp only [g, Nat.cast_one, one_mul]
      have : (1 : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r - 1)
      nlinarith
    linarith
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have hle_g : g (2 * (cQ x).1 + 1) ≤ g (2 * r - 1) := by
        dsimp [g]
        have : ((2 * (cQ x).1 + 1 : ℕ) : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * (cQ x).1 + 1 ≤ 2 * r - 1)
        nlinarith
      linarith
    · have hle_g : g (2 * r + 1) ≤ g (2 * (cQ x).1 - 1) := by
        dsimp [g]
        have : ((2 * r + 1 : ℕ) : ℝ) ≤ ((2 * (cQ x).1 - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * (cQ x).1 - 1)
        nlinarith
      linarith

lemma exists_grid_cells {a b : ℝ} (hab : a < b) {N : ℕ} (hN_pos : 0 < N) (f : ℝ → ℝ) :
    let δ : ℝ := (b - a) / (2 * (N : ℝ))
    let g : ℕ → ℝ := fun i => a + (i : ℝ) * δ
    ∃ C : ℕ → ℝ≥0∞,
      (∀ {i : ℕ}, 1 ≤ i → i ≤ 2 * N - 1 →
        ∀ (x y : Set.Icc a b),
          (i = 1 → x.1 ≤ g 2 ∧ y.1 ≤ g 2) →
          (2 ≤ i → g (i - 1) < x.1 ∧ x.1 ≤ g (i + 1) ∧ g (i - 1) < y.1 ∧ y.1 ≤ g (i + 1)) →
          edist (f x.1) (f y.1) ≤ C i) ∧
      ∑ i ∈ Finset.Icc 1 (2 * N - 1), C i ≤
        2 * voronoiVariation (fun x : Set.Icc a b => f x) := by
  intro δ g
  obtain ⟨sP, cP, hcP_vor, hcP_eq_of_mem⟩ := exists_gridP hab hN_pos
  obtain ⟨sQ, cQ, hcQ_vor, hcQ_eq_of_mem⟩ := exists_gridQ hab hN_pos
  let C : ℕ → ℝ≥0∞ := fun i =>
    if hodd : i % 2 = 1 then
      if hr : i / 2 < N then
        Metric.ediam ((fun x : Set.Icc a b => f x) '' {x | cP x = ⟨i / 2, hr⟩})
      else 0
    else
      if hr : i / 2 < N + 1 then
        Metric.ediam ((fun x : Set.Icc a b => f x) '' {x | cQ x = ⟨i / 2, hr⟩})
      else 0
  refine ⟨C, ?_, ?_⟩
  · intro i hi1 hi2 x y h1 h2
    by_cases hodd : i % 2 = 1
    · have hr : i / 2 < N := by omega
      have hC : C i = Metric.ediam ((fun z : Set.Icc a b => f z) '' {z | cP z = ⟨i / 2, hr⟩}) := by
        simp only [C, dif_pos hodd, dif_pos hr]
      rw [hC]
      apply Metric.edist_le_ediam_of_mem
      · refine ⟨x, ?_, rfl⟩
        apply hcP_eq_of_mem hr x
        · intro hr0
          have hi_eq : i = 1 := by omega
          exact (h1 hi_eq).1
        · intro hrpos
          have hi2' : 2 ≤ i := by omega
          have h2' := h2 hi2'
          have h2r : 2 * (i / 2) = i - 1 := by omega
          have h2r2 : 2 * (i / 2) + 2 = i + 1 := by omega
          rw [h2r2, h2r]
          exact ⟨h2'.1, h2'.2.1⟩
      · refine ⟨y, ?_, rfl⟩
        apply hcP_eq_of_mem hr y
        · intro hr0
          have hi_eq : i = 1 := by omega
          exact (h1 hi_eq).2
        · intro hrpos
          have hi2' : 2 ≤ i := by omega
          have h2' := h2 hi2'
          have h2r : 2 * (i / 2) = i - 1 := by omega
          have h2r2 : 2 * (i / 2) + 2 = i + 1 := by omega
          rw [h2r2, h2r]
          exact ⟨h2'.2.2.1, h2'.2.2.2⟩
    · have hr1 : 1 ≤ i / 2 := by omega
      have hr : i / 2 < N + 1 := by omega
      have hi2' : 2 ≤ i := by omega
      have h2' := h2 hi2'
      have hC : C i = Metric.ediam ((fun z : Set.Icc a b => f z) '' {z | cQ z = ⟨i / 2, hr⟩}) := by
        simp only [C, dif_neg hodd, dif_pos hr]
      rw [hC]
      have h2r1 : 2 * (i / 2) - 1 = i - 1 := by omega
      have h2r2 : 2 * (i / 2) + 1 = i + 1 := by omega
      apply Metric.edist_le_ediam_of_mem
      · refine ⟨x, ?_, rfl⟩
        apply hcQ_eq_of_mem hr1 hr x
        · rw [h2r1]; exact h2'.1
        · rw [h2r2]; exact h2'.2.1
      · refine ⟨y, ?_, rfl⟩
        apply hcQ_eq_of_mem hr1 hr y
        · rw [h2r1]; exact h2'.2.2.1
        · rw [h2r2]; exact h2'.2.2.2
  · have hC_sum : ∑ i ∈ Finset.Icc 1 (2 * N - 1), C i ≤
        partitionOsc (fun x : Set.Icc a b => f x) cP +
        partitionOsc (fun x : Set.Icc a b => f x) cQ := by
      let S := Finset.Icc 1 (2 * N - 1)
      rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i % 2 = 1) C]
      refine add_le_add ?_ ?_
      · have hsub : S.filter (fun i => i % 2 = 1) ⊆
            (Finset.univ : Finset (Fin N)).image (fun r : Fin N => 2 * r.1 + 1) := by
          intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ,
            true_and] at hi ⊢
          refine ⟨⟨i / 2, by omega⟩, ?_⟩
          dsimp only; omega
        calc ∑ i ∈ S.filter (fun i => i % 2 = 1), C i
            ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)).image (fun r : Fin N => 2 * r.1 + 1), C i :=
              Finset.sum_le_sum_of_subset hsub
          _ = ∑ r : Fin N, C (2 * r.1 + 1) := by
              rw [Finset.sum_image]
              intro r1 _ r2 _ h
              dsimp only at h
              exact Fin.ext (by omega)
          _ = partitionOsc (fun x : Set.Icc a b => f x) cP := by
              unfold partitionOsc
              refine Finset.sum_congr rfl fun r _ => ?_
              have hodd : (2 * r.1 + 1) % 2 = 1 := by omega
              have hdiv : (2 * r.1 + 1) / 2 = r.1 := by omega
              simp only [C, dif_pos hodd, hdiv, dif_pos r.2, Fin.eta]
      · have hsub : S.filter (fun i => ¬ i % 2 = 1) ⊆
            (Finset.univ : Finset (Fin (N + 1))).image (fun r : Fin (N + 1) => 2 * r.1) := by
          intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ,
            true_and] at hi ⊢
          refine ⟨⟨i / 2, by omega⟩, ?_⟩
          dsimp only; omega
        calc ∑ i ∈ S.filter (fun i => ¬ i % 2 = 1), C i
            ≤ ∑ i ∈ (Finset.univ : Finset (Fin (N + 1))).image (fun r : Fin (N + 1) => 2 * r.1), C i :=
              Finset.sum_le_sum_of_subset hsub
          _ = ∑ r : Fin (N + 1), C (2 * r.1) := by
              rw [Finset.sum_image]
              intro r1 _ r2 _ h
              dsimp only at h
              exact Fin.ext (by omega)
          _ = partitionOsc (fun x : Set.Icc a b => f x) cQ := by
              unfold partitionOsc
              refine Finset.sum_congr rfl fun r _ => ?_
              have heven : ¬ (2 * r.1) % 2 = 1 := by omega
              have hdiv : (2 * r.1) / 2 = r.1 := by omega
              simp only [C, dif_neg heven, hdiv, dif_pos r.2, Fin.eta]
    have hP_le : partitionOsc (fun x : Set.Icc a b => f x) cP ≤
        voronoiVariation (fun x : Set.Icc a b => f x) :=
      le_iSup_of_le N (le_iSup_of_le hN_pos (le_iSup_of_le sP (le_iSup_of_le cP
        (le_iSup_of_le hcP_vor le_rfl))))
    have hQ_le : partitionOsc (fun x : Set.Icc a b => f x) cQ ≤
        voronoiVariation (fun x : Set.Icc a b => f x) :=
      le_iSup_of_le (N + 1) (le_iSup_of_le (Nat.succ_pos N) (le_iSup_of_le sQ (le_iSup_of_le cQ
        (le_iSup_of_le hcQ_vor le_rfl))))
    calc ∑ i ∈ Finset.Icc 1 (2 * N - 1), C i
        ≤ partitionOsc (fun x : Set.Icc a b => f x) cP +
          partitionOsc (fun x : Set.Icc a b => f x) cQ := hC_sum
      _ ≤ voronoiVariation (fun x : Set.Icc a b => f x) +
          voronoiVariation (fun x : Set.Icc a b => f x) := add_le_add hP_le hQ_le
      _ = 2 * voronoiVariation (fun x : Set.Icc a b => f x) := by rw [two_mul]

lemma eVariationOn_le_two_mul_voronoiVariation (a b : ℝ) (f : ℝ → ℝ) :
    eVariationOn f (Set.Icc a b) ≤ 2 * voronoiVariation (fun x : Set.Icc a b => f x) := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le ?_
  rintro ⟨m, ⟨u, hu_strict, hu_mem⟩⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  have ha_lt_b : a < b := by
    have h0 : u 0 ∈ Set.Icc a b := hu_mem 0 (by simp)
    have h1 : u 1 ∈ Set.Icc a b := hu_mem 1 (by simp; omega)
    have hlt : u 0 < u 1 := hu_strict (by simp) (by simp; omega) (by omega)
    linarith [h0.1, h1.2]
  let dmin : ℝ := Finset.inf' (Finset.range m) (Finset.nonempty_range_iff.mpr hm_pos.ne')
    (fun k => u (k + 1) - u k)
  have hdmin_pos : 0 < dmin := by
    dsimp [dmin]
    rw [Finset.lt_inf'_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    have hlt : u k < u (k + 1) := hu_strict (by simp; omega) (by simp; omega) (by omega)
    linarith
  have hdmin_le : ∀ k < m, dmin ≤ u (k + 1) - u k := by
    intro k hk
    exact Finset.inf'_le (fun k => u (k + 1) - u k) (Finset.mem_range.mpr hk)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) ((b - a) / dmin))
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast lt_trans zero_lt_one this
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let δ : ℝ := (b - a) / (2 * (N : ℝ))
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr ha_lt_b) (by positivity)
  have h2δ_lt_dmin : 2 * δ < dmin := by
    have h1 : (b - a) / dmin < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have h2 : b - a < (N : ℝ) * dmin := (div_lt_iff₀ hdmin_pos).mp h1
    dsimp [δ]
    have h3 : 2 * ((b - a) / (2 * (N : ℝ))) = (b - a) / (N : ℝ) := by field_simp
    rw [h3]
    exact (div_lt_iff₀ hN_real_pos).mpr (by linarith)
  let g : ℕ → ℝ := fun i => a + (i : ℝ) * δ
  have hg_zero : g 0 = a := by simp [g]
  have hg_top : g (2 * N) = b := by
    dsimp [g, δ]; push_cast; field_simp; ring
  have hg_mem : ∀ i ≤ 2 * N, g i ∈ Set.Icc a b := by
    intro i hi
    have hiR : (i : ℝ) ≤ (2 * N : ℕ) := Nat.cast_le.mpr hi
    constructor
    · dsimp [g]; linarith [mul_nonneg (Nat.cast_nonneg i) hδ_pos.le]
    · rw [← hg_top]; dsimp [g]; nlinarith
  have hg_lt : ∀ {n1 n2 : ℕ}, n1 < n2 → g n1 < g n2 := by
    intro n1 n2 hn
    dsimp [g]
    have h1 : (n1 : ℝ) < (n2 : ℝ) := Nat.cast_lt.mpr hn
    linarith [mul_lt_mul_of_pos_right h1 hδ_pos]
  have hg_le : ∀ {n1 n2 : ℕ}, n1 ≤ n2 → g n1 ≤ g n2 := by
    intro n1 n2 hn
    dsimp [g]
    have h1 : (n1 : ℝ) ≤ (n2 : ℝ) := Nat.cast_le.mpr hn
    linarith [mul_le_mul_of_nonneg_right h1 hδ_pos.le]
  obtain ⟨C, hed_le_C, hC_le⟩ := exists_grid_cells ha_lt_b hN_pos f
  let j : ℕ → ℕ := fun k => Nat.ceil ((u k - a) / δ) - 1
  have hj_props : ∀ k ≤ m, j k ≤ 2 * N - 1 ∧
      g (j k) ≤ u k ∧ u k ≤ g (j k + 1) ∧ (1 ≤ j k → g (j k) < u k) := by
    intro k hk
    have hmem : u k ∈ Set.Icc a b := hu_mem k hk
    set w : ℝ := (u k - a) / δ
    have hw_le : w ≤ ((2 * N : ℕ) : ℝ) := by
      dsimp [w, δ]
      rw [div_le_iff₀ (by positivity)]
      have h1 : ((2 * N : ℕ) : ℝ) * ((b - a) / (2 * (N : ℝ))) = b - a := by
        push_cast; field_simp
      linarith [hmem.2]
    set u' : ℕ := Nat.ceil w
    have hj_eq : j k = u' - 1 := rfl
    have hu'_le : u' ≤ 2 * N := Nat.ceil_le.mpr hw_le
    have hj_le : j k ≤ 2 * N - 1 := by omega
    by_cases hu0 : u' = 0
    · have hj0 : j k = 0 := by omega
      have hw0 : w ≤ 0 := by
        have := Nat.le_ceil w
        simpa [u', hu0] using this
      have huk_eq : u k = a := by
        have h1 : u k - a ≤ 0 := by
          have := (div_le_iff₀ hδ_pos).mp hw0
          linarith
        linarith [hmem.1]
      refine ⟨hj_le, ?_, ?_, ?_⟩
      · rw [hj0, hg_zero, huk_eq]
      · rw [hj0, huk_eq]; simp only [g, Nat.zero_add, Nat.cast_one, one_mul]; linarith
      · omega
    · have hu'_pos : 1 ≤ u' := by omega
      have hlt : ((u' - 1 : ℕ) : ℝ) < w := by
        by_contra hge
        push Not at hge
        have : u' ≤ u' - 1 := Nat.ceil_le.mpr hge
        omega
      have hle : w ≤ (u' : ℝ) := Nat.le_ceil w
      have hgj_lt : g (j k) < u k := by
        have h1 := (lt_div_iff₀ hδ_pos).mp hlt
        rw [hj_eq]; dsimp [g]; linarith
      have hgj_le : u k ≤ g (j k + 1) := by
        have h1 := (div_le_iff₀ hδ_pos).mp hle
        have hj_add : j k + 1 = u' := by omega
        rw [hj_add]; dsimp [g]; linarith
      exact ⟨hj_le, hgj_lt.le, hgj_le, fun _ => hgj_lt⟩
  have hj_step : ∀ k < m, j k + 2 ≤ j (k + 1) := by
    intro k hk
    have hk1 := hj_props k (le_of_lt hk)
    have hk2 := hj_props (k + 1) (Nat.succ_le_of_lt hk)
    have hgap : 2 * δ < u (k + 1) - u k := lt_of_lt_of_le h2δ_lt_dmin (hdmin_le k hk)
    have hglt : g (j k + 2) < g (j (k + 1) + 1) := by
      dsimp [g] at hk1 hk2 ⊢
      push_cast at hk1 hk2 ⊢
      linarith [hk1.2.1, hk2.2.2.1]
    dsimp [g] at hglt
    have hcast : ((j k + 2 : ℕ) : ℝ) < ((j (k + 1) + 1 : ℕ) : ℝ) := by nlinarith
    have hnat : j k + 2 < j (k + 1) + 1 := Nat.cast_lt.mp hcast
    omega
  have hstep_bound : ∀ k < m,
      edist (f (u (k + 1))) (f (u k)) ≤ ∑ i ∈ Finset.Icc (j k + 1) (j (k + 1)), C i := by
    intro k hk
    have hk1 := hj_props k (le_of_lt hk)
    have hk2 := hj_props (k + 1) (Nat.succ_le_of_lt hk)
    have hgap := hj_step k hk
    let L : ℕ := j (k + 1) - (j k + 1)
    have hL_pos : 1 ≤ L := by omega
    let p : ℕ → ℝ := fun t =>
      if t = 0 then u k
      else if t ≤ L then g (j k + 1 + t)
      else u (k + 1)
    have hp0 : p 0 = u k := rfl
    have hp_end : p (L + 1) = u (k + 1) := by
      have hne0 : ¬ (L + 1 = 0) := Nat.succ_ne_zero L
      have hnotle : ¬ (L + 1 ≤ L) := Nat.not_succ_le_self L
      change (if L + 1 = 0 then u k else if L + 1 ≤ L then g (j k + 1 + (L + 1)) else u (k + 1)) = u (k + 1)
      rw [if_neg hne0, if_neg hnotle]
    rw [edist_comm, ← hp0, ← hp_end]
    calc edist (f (p 0)) (f (p (L + 1)))
        ≤ ∑ t ∈ Finset.range (L + 1), edist (f (p t)) (f (p (t + 1))) :=
          edist_triangle_chain (fun t => f (p t)) (L + 1)
      _ ≤ ∑ t ∈ Finset.range (L + 1), C (j k + 1 + t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.mem_range] at ht
          set i : ℕ := j k + 1 + t
          have hi1 : 1 ≤ i := by omega
          have hi2 : i ≤ 2 * N - 1 := by omega
          by_cases ht0 : t = 0
          · subst ht0
            have hp1' : p 1 = g (j k + 2) := by
              change (if 1 = 0 then u k else if 1 ≤ L then g (j k + 1 + 1) else u (k + 1)) = g (j k + 2)
              rw [if_neg one_ne_zero, if_pos hL_pos]
            rw [hp0, hp1']
            exact hed_le_C hi1 hi2 ⟨u k, hu_mem k (le_of_lt hk)⟩
              ⟨g (j k + 2), hg_mem (j k + 2) (by omega)⟩
              (fun hi_eq => by
                have hjk0 : j k = 0 := by omega
                refine ⟨le_trans hk1.2.2.1 (hg_le (by omega)), hg_le (by omega)⟩)
              (fun hi_ge => by
                have hjk1 : 1 ≤ j k := by omega
                have him1 : i - 1 = j k := by omega
                have hip1 : i + 1 = j k + 2 := by omega
                change g (i - 1) < u k ∧ u k ≤ g (i + 1) ∧
                  g (i - 1) < g (j k + 2) ∧ g (j k + 2) ≤ g (i + 1)
                rw [him1, hip1]
                exact ⟨hk1.2.2.2 hjk1, le_trans hk1.2.2.1 (hg_le (by omega)),
                  hg_lt (by omega), le_rfl⟩)
          · by_cases htL : t < L
            · have hpt : p t = g i := by
                change (if t = 0 then u k else if t ≤ L then g (j k + 1 + t) else u (k + 1)) = g i
                rw [if_neg ht0, if_pos (le_of_lt htL)]
              have hpt1 : p (t + 1) = g (i + 1) := by
                change (if t + 1 = 0 then u k else if t + 1 ≤ L then g (j k + 1 + (t + 1)) else u (k + 1)) = g (i + 1)
                rw [if_neg (Nat.succ_ne_zero t), if_pos (Nat.succ_le_of_lt htL)]
                congr 1
              rw [hpt, hpt1]
              exact hed_le_C hi1 hi2 ⟨g i, hg_mem i (by omega)⟩
                ⟨g (i + 1), hg_mem (i + 1) (by omega)⟩
                (fun _ => by omega)
                (fun _ => ⟨hg_lt (by omega), hg_le (by omega), hg_lt (by omega), le_rfl⟩)
            · have ht_eq : t = L := by omega
              have hi_eq : i = j (k + 1) := by omega
              have hpt : p t = g i := by
                change (if t = 0 then u k else if t ≤ L then g (j k + 1 + t) else u (k + 1)) = g i
                rw [if_neg ht0, if_pos (le_of_eq ht_eq)]
              have hpt1 : p (t + 1) = u (k + 1) := by
                change (if t + 1 = 0 then u k else if t + 1 ≤ L then g (j k + 1 + (t + 1)) else u (k + 1)) = u (k + 1)
                rw [if_neg (Nat.succ_ne_zero t), if_neg (by omega)]
              rw [hpt, hpt1]
              exact hed_le_C hi1 hi2 ⟨g i, hg_mem i (by omega)⟩
                ⟨u (k + 1), hu_mem (k + 1) (Nat.succ_le_of_lt hk)⟩
                (fun _ => by omega)
                (fun _ => by
                  change g (i - 1) < g i ∧ g i ≤ g (i + 1) ∧
                    g (i - 1) < u (k + 1) ∧ u (k + 1) ≤ g (i + 1)
                  rw [hi_eq]
                  exact ⟨hg_lt (by omega), hg_le (by omega),
                    lt_trans (hg_lt (by omega)) (hk2.2.2.2 (by omega)), hk2.2.2.1⟩)
      _ = ∑ i ∈ Finset.Icc (j k + 1) (j (k + 1)), C i := by
          have himg : (Finset.range (L + 1)).image (fun t => j k + 1 + t) =
              Finset.Icc (j k + 1) (j (k + 1)) := by
            ext i
            simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
            constructor
            · rintro ⟨t, ht, rfl⟩; omega
            · intro hi; exact ⟨i - (j k + 1), by omega, by omega⟩
          rw [← himg, Finset.sum_image]
          intro t1 _ t2 _ h
          dsimp only at h
          omega
  have hsub_Icc : Finset.Icc (j 0 + 1) (j m) ⊆ Finset.Icc 1 (2 * N - 1) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    have hjm := (hj_props m le_rfl).1
    omega
  calc ∑ k ∈ Finset.range m, edist (f (u (k + 1))) (f (u k))
      ≤ ∑ k ∈ Finset.range m, ∑ i ∈ Finset.Icc (j k + 1) (j (k + 1)), C i :=
        Finset.sum_le_sum fun k hk => hstep_bound k (Finset.mem_range.mp hk)
    _ = ∑ i ∈ Finset.Icc (j 0 + 1) (j m), C i :=
        sum_Icc_chain C j m (fun k hk => by have := hj_step k hk; omega)
    _ ≤ ∑ i ∈ Finset.Icc 1 (2 * N - 1), C i := Finset.sum_le_sum_of_subset hsub_Icc
    _ ≤ 2 * voronoiVariation (fun x : Set.Icc a b => f x) := hC_le

lemma voronoi_iff_bv (a b : ℝ) (f : ℝ → ℝ) :
    voronoiVariation (fun x : Set.Icc a b => f x) ≠ ⊤ ↔ BoundedVariationOn f (Set.Icc a b) := by
  constructor
  · intro hne
    change eVariationOn f (Set.Icc a b) ≠ ⊤
    intro htop
    have hle := eVariationOn_le_two_mul_voronoiVariation a b f
    rw [htop] at hle
    have htop2 : 2 * voronoiVariation (fun x : Set.Icc a b => f x) = ⊤ := top_unique hle
    have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    exact hne (by
      rcases ENNReal.mul_eq_top.mp htop2 with ⟨_, hv⟩ | ⟨h2, _⟩
      · exact hv
      · exact absurd h2 h2ne)
  · intro hbv htop
    have hle := voronoiVariation_le_eVariationOn a b f
    rw [htop] at hle
    exact hbv (top_unique hle)

/-! Part 4: Sharpness of constants 1 and 2 on `[a, b]` (`a < b`) -/

lemma sharpness_on_interval {a b : ℝ} (hab : a < b) :
    voronoiVariation (fun x : Set.Icc a b => (x : ℝ)) =
      eVariationOn (fun x : ℝ => x) (Set.Icc a b) ∧
    let g : ℝ → ℝ := fun x => if x = (a + b) / 2 then 1 else 0
    voronoiVariation (fun x : Set.Icc a b => g x) = 1 ∧
    eVariationOn g (Set.Icc a b) = 2 := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  let mid : ℝ := (a + b) / 2
  have hmid_mem : mid ∈ Set.Icc a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  let s1 : Fin 1 → Set.Icc a b := fun _ => ⟨a, ha_mem⟩
  let c1 : Set.Icc a b → Fin 1 := fun _ => 0
  have hc1 : IsVoronoiPartition s1 c1 := by
    refine ⟨fun i j _ => Subsingleton.elim i j, fun i => ⟨⟨a, ha_mem⟩, Subsingleton.elim _ _⟩, ?_⟩
    intro x j
    rw [Subsingleton.elim j (c1 x)]
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm (voronoiVariation_le_eVariationOn a b id)
    change eVariationOn id (Set.Icc a b) ≤ voronoiVariation (fun x : Set.Icc a b => (x : ℝ))
    rw [eVariationOn_id_Icc]
    refine le_trans ?_ (le_iSup_of_le 1 (le_iSup_of_le zero_lt_one
      (le_iSup_of_le s1 (le_iSup_of_le c1 (le_iSup_of_le hc1 le_rfl)))))
    unfold partitionOsc
    rw [Fin.sum_univ_one]
    calc ENNReal.ofReal (b - a)
        = edist b a := by rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab.le)]
      _ ≤ Metric.ediam ((fun x : Set.Icc a b => (x : ℝ)) '' {x | c1 x = 0}) :=
          Metric.edist_le_ediam_of_mem ⟨⟨b, hb_mem⟩, rfl, rfl⟩ ⟨⟨a, ha_mem⟩, rfl, rfl⟩
  · set g : ℝ → ℝ := fun x => if x = mid then 1 else 0
    apply le_antisymm
    · unfold voronoiVariation
      refine iSup_le fun n => iSup_le fun _hn => iSup_le fun s => iSup_le fun c => iSup_le fun _hc => ?_
      unfold partitionOsc
      let i0 : Fin n := c ⟨mid, hmid_mem⟩
      have hzero : ∀ i : Fin n, i ≠ i0 →
          Metric.ediam ((fun x : Set.Icc a b => g x) '' {x | c x = i}) = 0 := by
        intro i hi
        rw [Metric.ediam_eq_zero_iff]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have hxne : x.1 ≠ mid := by
          intro hxm
          apply hi
          have : x = ⟨mid, hmid_mem⟩ := Subtype.ext hxm
          rw [← hx, this]
        have hyne : y.1 ≠ mid := by
          intro hym
          apply hi
          have : y = ⟨mid, hmid_mem⟩ := Subtype.ext hym
          rw [← hy, this]
        simp [g, hxne, hyne]
      rw [Finset.sum_eq_single i0 (fun i _ hi => hzero i hi) (fun h => absurd (Finset.mem_univ i0) h)]
      rw [Metric.ediam_le_iff]
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
      dsimp [g]
      split_ifs <;> simp
    · refine le_trans ?_ (le_iSup_of_le 1 (le_iSup_of_le zero_lt_one
        (le_iSup_of_le s1 (le_iSup_of_le c1 (le_iSup_of_le hc1 le_rfl)))))
      unfold partitionOsc
      rw [Fin.sum_univ_one]
      have ha_ne : a ≠ mid := by dsimp [mid]; linarith
      calc (1 : ℝ≥0∞)
          = edist (g mid) (g a) := by simp [g, ha_ne]
        _ ≤ Metric.ediam ((fun x : Set.Icc a b => g x) '' {x | c1 x = 0}) :=
            Metric.edist_le_ediam_of_mem ⟨⟨mid, hmid_mem⟩, rfl, rfl⟩ ⟨⟨a, ha_mem⟩, rfl, rfl⟩
  · set g : ℝ → ℝ := fun x => if x = mid then 1 else 0
    have hvor1 : voronoiVariation (fun x : Set.Icc a b => g x) = 1 := by
      apply le_antisymm
      · unfold voronoiVariation
        refine iSup_le fun n => iSup_le fun _hn => iSup_le fun s => iSup_le fun c => iSup_le fun _hc => ?_
        unfold partitionOsc
        let i0 : Fin n := c ⟨mid, hmid_mem⟩
        have hzero : ∀ i : Fin n, i ≠ i0 →
            Metric.ediam ((fun x : Set.Icc a b => g x) '' {x | c x = i}) = 0 := by
          intro i hi
          rw [Metric.ediam_eq_zero_iff]
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          have hxne : x.1 ≠ mid := by
            intro hxm
            apply hi
            have : x = ⟨mid, hmid_mem⟩ := Subtype.ext hxm
            rw [← hx, this]
          have hyne : y.1 ≠ mid := by
            intro hym
            apply hi
            have : y = ⟨mid, hmid_mem⟩ := Subtype.ext hym
            rw [← hy, this]
          simp [g, hxne, hyne]
        rw [Finset.sum_eq_single i0 (fun i _ hi => hzero i hi) (fun h => absurd (Finset.mem_univ i0) h)]
        rw [Metric.ediam_le_iff]
        rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
        dsimp [g]
        split_ifs <;> simp
      · refine le_trans ?_ (le_iSup_of_le 1 (le_iSup_of_le zero_lt_one
          (le_iSup_of_le s1 (le_iSup_of_le c1 (le_iSup_of_le hc1 le_rfl)))))
        unfold partitionOsc
        rw [Fin.sum_univ_one]
        have ha_ne : a ≠ mid := by dsimp [mid]; linarith
        calc (1 : ℝ≥0∞)
            = edist (g mid) (g a) := by simp [g, ha_ne]
          _ ≤ Metric.ediam ((fun x : Set.Icc a b => g x) '' {x | c1 x = 0}) :=
              Metric.edist_le_ediam_of_mem ⟨⟨mid, hmid_mem⟩, rfl, rfl⟩ ⟨⟨a, ha_mem⟩, rfl, rfl⟩
    apply le_antisymm
    · calc eVariationOn g (Set.Icc a b)
          ≤ 2 * voronoiVariation (fun x : Set.Icc a b => g x) :=
            eVariationOn_le_two_mul_voronoiVariation a b g
        _ = 2 := by rw [hvor1, mul_one]
    · let u : ℕ → ℝ := fun k => if k = 0 then a else if k = 1 then mid else b
      have hmono : MonotoneOn u (Set.Iic 2) := by
        intro i hi j hj hij
        simp only [Set.mem_Iic] at hi hj
        interval_cases i <;> interval_cases j <;> dsimp [u, mid] <;> linarith
      have hmem : ∀ i ≤ 2, u i ∈ Set.Icc a b := by
        intro i hi
        interval_cases i
        · simpa [u] using ha_mem
        · simpa [u] using hmid_mem
        · simpa [u] using hb_mem
      have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := g) (n := 2) hmono hmem
      have ha_ne : a ≠ mid := by dsimp [mid]; linarith
      have hb_ne : b ≠ mid := by dsimp [mid]; linarith
      have hval : ∑ i ∈ Finset.range 2, edist (g (u (i + 1))) (g (u i)) = 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have hu0 : u 0 = a := rfl
        have hu1 : u 1 = mid := rfl
        have hu2 : u 2 = b := rfl
        rw [Nat.zero_add, hu0, hu1, hu2]
        simp only [g, ↓reduceIte, ha_ne, hb_ne, edist_dist, Real.dist_eq, sub_zero, zero_sub,
          abs_neg, abs_one, ENNReal.ofReal_one]
        norm_num
      rwa [hval] at hsum

/-! Part 5, 6, 7: Unit square failure of Candidate 3 (adapted from `mo-234251-c2`) -/

lemma lipschitz_proj1 : LipschitzWith 1 proj₁ := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  simp only [NNReal.coe_one, one_mul, proj₁, Real.dist_eq]
  have hsq : (p.1 0 - q.1 0) ^ 2 ≤ dist p q ^ 2 := by
    change (p.1 0 - q.1 0) ^ 2 ≤ dist p.1 q.1 ^ 2
    rw [euclid_dist_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have habs : |p.1 0 - q.1 0| ^ 2 ≤ dist p q ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (p.1 0 - q.1 0), dist_nonneg (x := p) (y := q)]

lemma square_row_example {n : ℕ} (hn : 0 < n) :
    ∃ s : Fin n → unitSquare,
      (∃ c, IsVoronoiPartition s c) ∧
      ∀ c, IsVoronoiPartition s c → partitionOsc proj₁ c = (n : ℝ≥0∞) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let y : Fin n → ℝ := fun i => (i.1 : ℝ) / (n : ℝ)
  have hy_mem : ∀ i : Fin n, y i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    dsimp [y]
    constructor
    · positivity
    · rw [div_le_one hnR]
      exact_mod_cast le_of_lt i.2
  have hy_inj : Function.Injective y := by
    intro i j hij
    dsimp [y] at hij
    have h1 : (i.1 : ℝ) = (j.1 : ℝ) := (div_left_inj' hnR.ne').mp hij
    exact Fin.ext (Nat.cast_injective h1)
  let s : Fin n → unitSquare := fun i =>
    ⟨mkPt 0 (y i), mkPt_mem_unitSquare ⟨le_rfl, zero_le_one⟩ (hy_mem i)⟩
  have hs_inj : Function.Injective s := by
    intro i j hij
    have h1 : (s i).1 1 = (s j).1 1 := congrArg (fun p : unitSquare => p.1 1) hij
    exact hy_inj h1
  have hrow : ∀ (c : unitSquare → Fin n), IsVoronoiPartition s c →
      ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (i : Fin n),
        c ⟨mkPt x (y i), mkPt_mem_unitSquare hx (hy_mem i)⟩ = i := by
    intro c hc x hx i
    let p : unitSquare := ⟨mkPt x (y i), mkPt_mem_unitSquare hx (hy_mem i)⟩
    have hle : dist p (s (c p)) ≤ dist p (s i) := hc.2.2 p i
    have hsq : dist p.1 (s (c p)).1 ^ 2 ≤ dist p.1 (s i).1 ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hle 2
    rw [euclid_dist_sq, euclid_dist_sq] at hsq
    simp only [p, s, mkPt_apply_zero, mkPt_apply_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hsq
    have hy0 : (y i - y (c p)) ^ 2 ≤ 0 := by linarith
    have hy_eq : y i = y (c p) := by nlinarith
    exact (hy_inj hy_eq).symm
  refine ⟨s, exists_voronoi_of_injective hn hs_inj, ?_⟩
  intro c hc
  unfold partitionOsc
  trans ∑ _i : Fin n, (1 : ℝ≥0∞)
  · refine Finset.sum_congr rfl fun i _ => ?_
    apply le_antisymm
    · rw [Metric.ediam_le_iff]
      rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩
      rw [edist_dist, Real.dist_eq]
      have h1 : |proj₁ p - proj₁ q| ≤ 1 := by
        dsimp only [proj₁]
        rw [abs_le]
        constructor <;> linarith [p.2.1.1, p.2.1.2, q.2.1.1, q.2.1.2]
      calc ENNReal.ofReal |proj₁ p - proj₁ q|
          ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h1
        _ = 1 := ENNReal.ofReal_one
    · calc (1 : ℝ≥0∞)
          = edist (1 : ℝ) 0 := by simp
        _ ≤ Metric.ediam (proj₁ '' {p | c p = i}) := by
            apply Metric.edist_le_ediam_of_mem
            · exact ⟨⟨mkPt 1 (y i), mkPt_mem_unitSquare ⟨zero_le_one, le_rfl⟩ (hy_mem i)⟩,
                hrow c hc 1 ⟨zero_le_one, le_rfl⟩ i, rfl⟩
            · exact ⟨⟨mkPt 0 (y i), mkPt_mem_unitSquare ⟨le_rfl, zero_le_one⟩ (hy_mem i)⟩,
                hrow c hc 0 ⟨le_rfl, zero_le_one⟩ i, rfl⟩
  · simp

lemma voronoiVariation_proj1_eq_top : voronoiVariation proj₁ = ⊤ := by
  apply eq_top_of_forall_nat_le
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨s, ⟨c, hc⟩, hall⟩ := square_row_example hn
    rw [← hall c hc]
    exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le s
      (le_iSup_of_le c (le_iSup_of_le hc le_rfl))))

/-! Part 8: Maximal `(1 / k)`-packing grid on the Euclidean unit square -/

lemma square_eps_net_example {k : ℕ} (hk : 0 < k) :
    ∃ (n : ℕ) (s : Fin n → unitSquare),
      0 < n ∧ IsMaximalEpsPacking (1 / (k : ℝ)) s ∧
      (∃ c, IsVoronoiPartition s c) ∧
      ∀ c, IsVoronoiPartition s c → partitionOsc proj₁ c = ((k + 1 : ℕ) : ℝ≥0∞) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let n : ℕ := (k + 1) * (k + 1)
  have hn : 0 < n := by positivity
  let e : Fin n ≃ Fin (k + 1) × Fin (k + 1) := finProdFinEquiv.symm
  let coord : Fin (k + 1) → ℝ := fun a => (a.1 : ℝ) / (k : ℝ)
  have hcoord_mem : ∀ a : Fin (k + 1), coord a ∈ Set.Icc (0 : ℝ) 1 := by
    intro a
    dsimp [coord]
    constructor
    · positivity
    · rw [div_le_one hkR]
      exact_mod_cast Nat.le_of_lt_succ a.2
  let s : Fin n → unitSquare := fun idx =>
    ⟨mkPt (coord (e idx).1) (coord (e idx).2),
      mkPt_mem_unitSquare (hcoord_mem (e idx).1) (hcoord_mem (e idx).2)⟩
  have hpack : IsMaximalEpsPacking (1 / (k : ℝ)) s := by
    constructor
    · intro i j hij
      have hne : e i ≠ e j := fun h => hij (e.injective h)
      have hsq : (1 / (k : ℝ)) ^ 2 ≤ dist (s i) (s j) ^ 2 := by
        change (1 / (k : ℝ)) ^ 2 ≤ dist (s i).1 (s j).1 ^ 2
        rw [euclid_dist_sq]
        simp only [s, mkPt_apply_zero, mkPt_apply_one, coord]
        by_cases h1 : (e i).1 ≠ (e j).1
        · have hdiff : (1 : ℝ) ≤ |((e i).1.1 : ℝ) - ((e j).1.1 : ℝ)| := by
            have hneNat : (e i).1.1 ≠ (e j).1.1 := fun h => h1 (Fin.ext h)
            rcases lt_or_gt_of_ne hneNat with hlt | hgt
            · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
              have : ((e i).1.1 : ℝ) + 1 ≤ ((e j).1.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith
            · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
              have : ((e j).1.1 : ℝ) + 1 ≤ ((e i).1.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              linarith
          have hterm : (1 / (k : ℝ)) ^ 2 ≤ (((e i).1.1 : ℝ) / (k : ℝ) - ((e j).1.1 : ℝ) / (k : ℝ)) ^ 2 := by
            rw [← sub_div, div_pow, div_pow, one_pow]
            apply div_le_div_of_nonneg_right _ (sq_nonneg _)
            rw [← sq_abs]
            nlinarith
          exact le_trans hterm (le_add_of_nonneg_right (sq_nonneg _))
        · push Not at h1
          have h2 : (e i).2 ≠ (e j).2 := by
            intro h2
            exact hne (Prod.ext h1 h2)
          have hdiff : (1 : ℝ) ≤ |((e i).2.1 : ℝ) - ((e j).2.1 : ℝ)| := by
            have hneNat : (e i).2.1 ≠ (e j).2.1 := fun h => h2 (Fin.ext h)
            rcases lt_or_gt_of_ne hneNat with hlt | hgt
            · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
              have : ((e i).2.1 : ℝ) + 1 ≤ ((e j).2.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith
            · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
              have : ((e j).2.1 : ℝ) + 1 ≤ ((e i).2.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              linarith
          have hterm : (1 / (k : ℝ)) ^ 2 ≤ (((e i).2.1 : ℝ) / (k : ℝ) - ((e j).2.1 : ℝ) / (k : ℝ)) ^ 2 := by
            rw [← sub_div, div_pow, div_pow, one_pow]
            apply div_le_div_of_nonneg_right _ (sq_nonneg _)
            rw [← sq_abs]
            nlinarith
          exact le_trans hterm (le_add_of_nonneg_left (sq_nonneg _))
      nlinarith [dist_nonneg (x := s i) (y := s j), show (0 : ℝ) < 1 / (k : ℝ) by positivity]
    · intro p
      have hround : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ a : Fin (k + 1), |t - coord a| ≤ 1 / (2 * (k : ℝ)) := by
        intro t ht
        let m : ℕ := Nat.floor ((k : ℝ) * t + 1 / 2)
        have hnonneg : 0 ≤ (k : ℝ) * t + 1 / 2 := by
          have : 0 ≤ (k : ℝ) * t := mul_nonneg hkR.le ht.1
          linarith
        have hm_le : (m : ℝ) ≤ (k : ℝ) * t + 1 / 2 := Nat.floor_le hnonneg
        have hm_lt : (k : ℝ) * t + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm_bound : m < k + 1 := by
          have hle_k : (m : ℝ) < ((k + 1 : ℕ) : ℝ) := by
            push_cast
            have : (k : ℝ) * t ≤ (k : ℝ) := by nlinarith [ht.2]
            linarith
          exact Nat.cast_lt.mp hle_k
        refine ⟨⟨m, hm_bound⟩, ?_⟩
        dsimp [coord]
        rw [abs_le]
        have h1 : -1 / 2 ≤ (k : ℝ) * t - (m : ℝ) := by linarith
        have h2 : (k : ℝ) * t - (m : ℝ) ≤ 1 / 2 := by linarith
        have hdiv1 : (-1 / 2) / (k : ℝ) ≤ ((k : ℝ) * t - (m : ℝ)) / (k : ℝ) :=
          div_le_div_of_nonneg_right h1 hkR.le
        have hdiv2 : ((k : ℝ) * t - (m : ℝ)) / (k : ℝ) ≤ (1 / 2) / (k : ℝ) :=
          div_le_div_of_nonneg_right h2 hkR.le
        have hsimp : ((k : ℝ) * t - (m : ℝ)) / (k : ℝ) = t - (m : ℝ) / (k : ℝ) := by
          rw [sub_div, mul_div_cancel_left₀ _ hkR.ne']
        rw [hsimp] at hdiv1 hdiv2
        have hhalf : (1 / 2 : ℝ) / (k : ℝ) = 1 / (2 * (k : ℝ)) := by ring
        have hhalf' : (-1 / 2 : ℝ) / (k : ℝ) = -(1 / (2 * (k : ℝ))) := by ring
        rw [hhalf'] at hdiv1
        rw [hhalf] at hdiv2
        exact ⟨hdiv1, hdiv2⟩
      obtain ⟨a, ha⟩ := hround (p.1 0) p.2.1
      obtain ⟨b, hb⟩ := hround (p.1 1) p.2.2
      refine ⟨e.symm (a, b), ?_⟩
      have hsq : dist p (s (e.symm (a, b))) ^ 2 < (1 / (k : ℝ)) ^ 2 := by
        change dist p.1 (s (e.symm (a, b))).1 ^ 2 < (1 / (k : ℝ)) ^ 2
        rw [euclid_dist_sq]
        simp only [s, Equiv.apply_symm_apply, mkPt_apply_zero, mkPt_apply_one]
        have ha2 : (p.1 0 - coord a) ^ 2 ≤ (1 / (2 * (k : ℝ))) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        have hb2 : (p.1 1 - coord b) ^ 2 ≤ (1 / (2 * (k : ℝ))) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        have hpos : (0 : ℝ) < 1 / (k : ℝ) ^ 2 := by positivity
        have hsum_eq : (1 / (2 * (k : ℝ))) ^ 2 + (1 / (2 * (k : ℝ))) ^ 2 =
            (1 / 2 : ℝ) * (1 / (k : ℝ) ^ 2) := by ring
        have hrhs : (1 / (k : ℝ)) ^ 2 = 1 / (k : ℝ) ^ 2 := by ring
        linarith
      nlinarith [dist_nonneg (x := p) (y := s (e.symm (a, b))),
        show (0 : ℝ) < 1 / (k : ℝ) by positivity]
  have hs_inj : Function.Injective s := by
    intro i j hij
    by_contra hne
    have hle := hpack.1 i j hne
    rw [hij, dist_self] at hle
    have : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    linarith
  -- Boundary endpoints `B i` so that cell `(a, b)` has `x`-projection `[B a.1, B (a.1 + 1)]`.
  let B : ℕ → ℝ := fun i =>
    if i = 0 then 0 else if i ≤ k then ((i : ℝ) - 1 / 2) / (k : ℝ) else 1
  have hB_lt : ∀ a : Fin (k + 1), B a.1 < B (a.1 + 1) := by
    intro a
    by_cases ha0 : a.1 = 0
    · have hk1 : 1 ≤ k := hk
      simp only [B, ha0, ↓reduceIte, Nat.zero_add, one_ne_zero, hk1]
      positivity
    · by_cases hak : a.1 < k
      · have h1 : a.1 ≤ k := le_of_lt hak
        have h2 : a.1 + 1 ≤ k := Nat.succ_le_of_lt hak
        simp only [B, ha0, ↓reduceIte, h1, Nat.succ_ne_zero, h2]
        rw [div_lt_div_iff_of_pos_right hkR]
        push_cast
        linarith
      · have haeq : a.1 = k := by omega
        have hnot : ¬ (k + 1 ≤ k) := by omega
        simp only [B, haeq, hk.ne', ↓reduceIte, le_rfl, Nat.succ_ne_zero, hnot]
        rw [div_lt_one hkR]
        linarith
  have hB_mem : ∀ {a : Fin (k + 1)} {t : ℝ}, B a.1 < t → t < B (a.1 + 1) →
      t ∈ Set.Icc (0 : ℝ) 1 ∧ |t - coord a| < 1 / (2 * (k : ℝ)) := by
    intro a t ht1 ht2
    by_cases ha0 : a.1 = 0
    · have hk1 : 1 ≤ k := hk
      simp only [B, ha0, ↓reduceIte, Nat.zero_add, one_ne_zero, hk1, Nat.cast_one] at ht1 ht2
      have hcoord0 : coord a = 0 := by simp [coord, ha0]
      rw [hcoord0, sub_zero, abs_of_pos ht1]
      have h12 : ((1 : ℝ) - 1 / 2) / (k : ℝ) = 1 / (2 * (k : ℝ)) := by ring
      rw [h12] at ht2
      have hle1 : 1 / (2 * (k : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact ⟨⟨ht1.le, le_trans ht2.le hle1⟩, ht2⟩
    · by_cases hak : a.1 < k
      · have h1 : a.1 ≤ k := le_of_lt hak
        have h2 : a.1 + 1 ≤ k := Nat.succ_le_of_lt hak
        simp only [B, ha0, ↓reduceIte, h1, Nat.succ_ne_zero, h2] at ht1 ht2
        have ha_pos : (1 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast (show 1 ≤ a.1 by omega)
        have hB0 : 0 ≤ ((a.1 : ℝ) - 1 / 2) / (k : ℝ) := by
          apply div_nonneg (by linarith) hkR.le
        have hB1 : (((a.1 + 1 : ℕ) : ℝ) - 1 / 2) / (k : ℝ) ≤ 1 := by
          rw [div_le_one hkR]
          have : ((a.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
          linarith
        refine ⟨⟨le_trans hB0 ht1.le, le_trans ht2.le hB1⟩, ?_⟩
        dsimp [coord]
        rw [abs_lt]
        have hleft : ((a.1 : ℝ) - 1 / 2) / (k : ℝ) = (a.1 : ℝ) / (k : ℝ) - 1 / (2 * (k : ℝ)) := by
          field_simp
        have hright : (((a.1 + 1 : ℕ) : ℝ) - 1 / 2) / (k : ℝ) =
            (a.1 : ℝ) / (k : ℝ) + 1 / (2 * (k : ℝ)) := by
          push_cast; field_simp; ring
        rw [hleft] at ht1
        rw [hright] at ht2
        constructor <;> linarith
      · have haeq : a.1 = k := by omega
        have hnot : ¬ (k + 1 ≤ k) := by omega
        simp only [B, haeq, hk.ne', ↓reduceIte, le_rfl, Nat.succ_ne_zero, hnot] at ht1 ht2
        have hcoord1 : coord a = 1 := by
          dsimp [coord]
          rw [haeq, div_self hkR.ne']
        have hB0 : 0 ≤ ((k : ℝ) - 1 / 2) / (k : ℝ) := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          exact div_nonneg (by linarith) hkR.le
        refine ⟨⟨le_trans hB0 ht1.le, ht2.le⟩, ?_⟩
        rw [hcoord1, abs_lt]
        have hleft : ((k : ℝ) - 1 / 2) / (k : ℝ) = 1 - 1 / (2 * (k : ℝ)) := by
          field_simp
        rw [hleft] at ht1
        have hpos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
        constructor <;> linarith
  refine ⟨n, s, hn, hpack, exists_voronoi_of_injective hn hs_inj, ?_⟩
  intro c hc
  have hcell_osc : ∀ idx : Fin n,
      Metric.ediam (proj₁ '' {p | c p = idx}) =
        ENNReal.ofReal (B ((e idx).1.1 + 1) - B (e idx).1.1) := by
    intro idx
    set a : Fin (k + 1) := (e idx).1
    set b : Fin (k + 1) := (e idx).2
    have hdiff_pos : 0 < B (a.1 + 1) - B a.1 := sub_pos.mpr (hB_lt a)
    apply le_antisymm
    · rw [Metric.ediam_le_iff]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      have hin : ∀ (r : unitSquare), c r = idx → B a.1 ≤ r.1 0 ∧ r.1 0 ≤ B (a.1 + 1) := by
        intro r hr
        constructor
        · by_cases ha0 : a.1 = 0
          · simp only [B, ha0, ↓reduceIte]
            exact r.2.1.1
          · have ha_le : a.1 ≤ k := Nat.le_of_lt_succ a.2
            simp only [B, ha0, ↓reduceIte, ha_le]
            let a' : Fin (k + 1) := ⟨a.1 - 1, by omega⟩
            let idx' : Fin n := e.symm (a', b)
            have hdist := hc.2.2 r idx'
            rw [hr] at hdist
            have hsq : dist r.1 (s idx).1 ^ 2 ≤ dist r.1 (s idx').1 ^ 2 :=
              pow_le_pow_left₀ dist_nonneg hdist 2
            rw [euclid_dist_sq, euclid_dist_sq] at hsq
            simp only [s, idx', Equiv.apply_symm_apply, mkPt_apply_zero, mkPt_apply_one] at hsq
            have hcoord_sq : (r.1 0 - coord a) ^ 2 ≤ (r.1 0 - coord a') ^ 2 := by
              change (r.1 0 - coord (e idx).1) ^ 2 + (r.1 1 - coord (e idx).2) ^ 2 ≤
                (r.1 0 - coord a') ^ 2 + (r.1 1 - coord b) ^ 2 at hsq
              have ha_eq : (e idx).1 = a := rfl
              have hb_eq : (e idx).2 = b := rfl
              rw [ha_eq, hb_eq] at hsq
              linarith
            have hca' : coord a' = coord a - 1 / (k : ℝ) := by
              dsimp [coord, a']
              rw [Nat.cast_sub (by omega)]
              push_cast
              ring
            rw [hca'] at hcoord_sq
            have hlin : (r.1 0 - coord a) * (2 / (k : ℝ)) ≥ -(1 / (k : ℝ)) ^ 2 := by
              have hdiff : (r.1 0 - (coord a - 1 / (k : ℝ))) ^ 2 - (r.1 0 - coord a) ^ 2 =
                  (r.1 0 - coord a) * (2 / (k : ℝ)) + (1 / (k : ℝ)) ^ 2 := by ring
              linarith
            have hmul : (2 / (k : ℝ)) * (r.1 0 - ((a.1 : ℝ) - 1 / 2) / (k : ℝ)) ≥ 0 := by
              dsimp [coord] at hlin
              have heq : (2 / (k : ℝ)) * (r.1 0 - ((a.1 : ℝ) - 1 / 2) / (k : ℝ)) =
                  (r.1 0 - (a.1 : ℝ) / (k : ℝ)) * (2 / (k : ℝ)) + (1 / (k : ℝ)) ^ 2 := by ring
              linarith
            have hpos2 : (0 : ℝ) < 2 / (k : ℝ) := by positivity
            have hge0 : 0 ≤ r.1 0 - ((a.1 : ℝ) - 1 / 2) / (k : ℝ) :=
              nonneg_of_mul_nonneg_right hmul hpos2
            linarith
        · by_cases hak : a.1 < k
          · have h2 : a.1 + 1 ≤ k := Nat.succ_le_of_lt hak
            simp only [B, Nat.succ_ne_zero, ↓reduceIte, h2]
            let a' : Fin (k + 1) := ⟨a.1 + 1, by omega⟩
            let idx' : Fin n := e.symm (a', b)
            have hdist := hc.2.2 r idx'
            rw [hr] at hdist
            have hsq : dist r.1 (s idx).1 ^ 2 ≤ dist r.1 (s idx').1 ^ 2 :=
              pow_le_pow_left₀ dist_nonneg hdist 2
            rw [euclid_dist_sq, euclid_dist_sq] at hsq
            simp only [s, idx', Equiv.apply_symm_apply, mkPt_apply_zero, mkPt_apply_one] at hsq
            have hcoord_sq : (r.1 0 - coord a) ^ 2 ≤ (r.1 0 - coord a') ^ 2 := by
              change (r.1 0 - coord (e idx).1) ^ 2 + (r.1 1 - coord (e idx).2) ^ 2 ≤
                (r.1 0 - coord a') ^ 2 + (r.1 1 - coord b) ^ 2 at hsq
              have ha_eq : (e idx).1 = a := rfl
              have hb_eq : (e idx).2 = b := rfl
              rw [ha_eq, hb_eq] at hsq
              linarith
            have hca' : coord a' = coord a + 1 / (k : ℝ) := by
              dsimp [coord, a']
              push_cast
              ring
            rw [hca'] at hcoord_sq
            have hlin : (r.1 0 - coord a) * (2 / (k : ℝ)) ≤ (1 / (k : ℝ)) ^ 2 := by
              have hdiff : (r.1 0 - (coord a + 1 / (k : ℝ))) ^ 2 - (r.1 0 - coord a) ^ 2 =
                  (1 / (k : ℝ)) ^ 2 - (r.1 0 - coord a) * (2 / (k : ℝ)) := by ring
              linarith
            have hmul : (2 / (k : ℝ)) * ((((a.1 + 1 : ℕ) : ℝ) - 1 / 2) / (k : ℝ) - r.1 0) ≥ 0 := by
              dsimp [coord] at hlin
              have heq : (2 / (k : ℝ)) * ((((a.1 + 1 : ℕ) : ℝ) - 1 / 2) / (k : ℝ) - r.1 0) =
                  (1 / (k : ℝ)) ^ 2 - (r.1 0 - (a.1 : ℝ) / (k : ℝ)) * (2 / (k : ℝ)) := by
                push_cast; ring
              linarith
            have hpos2 : (0 : ℝ) < 2 / (k : ℝ) := by positivity
            have hge0 : 0 ≤ (((a.1 + 1 : ℕ) : ℝ) - 1 / 2) / (k : ℝ) - r.1 0 :=
              nonneg_of_mul_nonneg_right hmul hpos2
            linarith
          · have hnot : ¬ (a.1 + 1 ≤ k) := by omega
            simp only [B, Nat.succ_ne_zero, ↓reduceIte, hnot]
            exact r.2.1.2
      have hpin := hin p hp
      have hqin := hin q hq
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [proj₁]
      rw [abs_le]
      constructor <;> linarith [hpin.1, hpin.2, hqin.1, hqin.2]
    · -- Lower bound: every `t ∈ (B a.1, B (a.1 + 1))` gives `(t, coord b)` strictly closest to `s idx`.
      have hinterior : ∀ {t : ℝ}, B a.1 < t → t < B (a.1 + 1) →
          ∃ p : unitSquare, c p = idx ∧ proj₁ p = t := by
        intro t ht1 ht2
        obtain ⟨ht_mem, ht_close⟩ := hB_mem ht1 ht2
        let p : unitSquare := ⟨mkPt t (coord b), mkPt_mem_unitSquare ht_mem (hcoord_mem b)⟩
        refine ⟨p, ?_, rfl⟩
        by_contra hne
        have hle := hc.2.2 p idx
        have hsq : dist p.1 (s (c p)).1 ^ 2 ≤ dist p.1 (s idx).1 ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hle 2
        rw [euclid_dist_sq, euclid_dist_sq] at hsq
        simp only [p, s, mkPt_apply_zero, mkPt_apply_one] at hsq
        have he_ne : e (c p) ≠ (a, b) := fun h => hne (e.injective h)
        have ha_eq : (e idx).1 = a := rfl
        have hb_eq : (e idx).2 = b := rfl
        rw [ha_eq, hb_eq, sub_self, zero_pow (by norm_num), add_zero] at hsq
        by_cases ha' : (e (c p)).1 = a
        · have hb' : (e (c p)).2 ≠ b := fun h => he_ne (Prod.ext ha' h)
          rw [ha'] at hsq
          have h0 : (coord b - coord (e (c p)).2) ^ 2 ≤ 0 := by linarith
          have heq_b : coord b = coord (e (c p)).2 := by nlinarith
          dsimp [coord] at heq_b
          have hnat : b.1 = (e (c p)).2.1 := Nat.cast_injective ((div_left_inj' hkR.ne').mp heq_b)
          exact hb' (Fin.ext hnat.symm)
        · have hdiff : 1 / (k : ℝ) ≤ |coord (e (c p)).1 - coord a| := by
            dsimp [coord]
            rw [← sub_div, abs_div, abs_of_pos hkR]
            apply div_le_div_of_nonneg_right _ hkR.le
            have hneNat : (e (c p)).1.1 ≠ a.1 := fun h => ha' (Fin.ext h)
            rcases lt_or_gt_of_ne hneNat with hlt | hgt
            · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
              have : ((e (c p)).1.1 : ℝ) + 1 ≤ (a.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith
            · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
              have : (a.1 : ℝ) + 1 ≤ ((e (c p)).1.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              linarith
          have htri : |coord (e (c p)).1 - coord a| ≤
              |t - coord (e (c p)).1| + |t - coord a| := by
            have := abs_sub_le (coord (e (c p)).1) t (coord a)
            rwa [abs_sub_comm (coord (e (c p)).1) t] at this
          have hgt : |t - coord a| < |t - coord (e (c p)).1| := by
            have hhalf : 1 / (k : ℝ) = 2 * (1 / (2 * (k : ℝ))) := by ring
            linarith
          have hsq_lt : (t - coord a) ^ 2 < (t - coord (e (c p)).1) ^ 2 := by
            rw [← sq_abs (t - coord a), ← sq_abs (t - coord (e (c p)).1)]
            nlinarith [abs_nonneg (t - coord a)]
          nlinarith [sq_nonneg (coord b - coord (e (c p)).2)]
      -- Use arbitrarily close interior points to reach `ENNReal.ofReal (B (a.1 + 1) - B a.1)`.
      set d : ℝ := B (a.1 + 1) - B a.1
      have hd_le : ∀ η : ℝ, 0 < η → η < d / 2 →
          ENNReal.ofReal (d - 2 * η) ≤ Metric.ediam (proj₁ '' {p | c p = idx}) := by
        intro η hη hη2
        have ht1_1 : B a.1 < B a.1 + η := by linarith
        have ht1_2 : B a.1 + η < B (a.1 + 1) := by dsimp [d] at hη2; linarith
        have ht2_1 : B a.1 < B (a.1 + 1) - η := by dsimp [d] at hη2; linarith
        have ht2_2 : B (a.1 + 1) - η < B (a.1 + 1) := by linarith
        obtain ⟨p1, hp1c, hp1x⟩ := hinterior ht1_1 ht1_2
        obtain ⟨p2, hp2c, hp2x⟩ := hinterior ht2_1 ht2_2
        calc ENNReal.ofReal (d - 2 * η)
            = edist (proj₁ p2) (proj₁ p1) := by
              rw [hp1x, hp2x, edist_dist, Real.dist_eq, abs_of_nonneg (by dsimp [d] at hη2 ⊢; linarith)]
              congr 1; dsimp [d]; ring
          _ ≤ Metric.ediam (proj₁ '' {p | c p = idx}) :=
              Metric.edist_le_ediam_of_mem ⟨p2, hp2c, rfl⟩ ⟨p1, hp1c, rfl⟩
      by_cases htop : Metric.ediam (proj₁ '' {p | c p = idx}) = ⊤
      · rw [htop]; exact le_top
      · rw [← ENNReal.ofReal_toReal htop]
        apply ENNReal.ofReal_le_ofReal
        by_contra hlt
        push Not at hlt
        set gap : ℝ := d - (Metric.ediam (proj₁ '' {p | c p = idx})).toReal
        have hgap : 0 < gap := sub_pos.mpr hlt
        let η : ℝ := min (gap / 4) (d / 4)
        have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
        have hη_lt : η < d / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hle' := hd_le η hη_pos hη_lt
        have hleR := ENNReal.toReal_mono htop hle'
        rw [ENNReal.toReal_ofReal (by linarith)] at hleR
        have hη_gap : η ≤ gap / 4 := min_le_left _ _
        linarith
  unfold partitionOsc
  rw [Finset.sum_congr rfl (fun idx _ => hcell_osc idx)]
  have hreindex : ∑ idx : Fin n, ENNReal.ofReal (B ((e idx).1.1 + 1) - B (e idx).1.1) =
      ∑ p : Fin (k + 1) × Fin (k + 1), ENNReal.ofReal (B (p.1.1 + 1) - B p.1.1) := by
    exact Equiv.sum_comp e (fun p : Fin (k + 1) × Fin (k + 1) =>
      ENNReal.ofReal (B (p.1.1 + 1) - B p.1.1))
  rw [hreindex, Fintype.sum_prod_type_right]
  have hrow_sum : ∑ a : Fin (k + 1), ENNReal.ofReal (B (a.1 + 1) - B a.1) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => sub_nonneg.mpr (hB_lt a).le)]
    rw [Fin.sum_univ_eq_sum_range (fun i => B (i + 1) - B i) (k + 1)]
    rw [Finset.sum_range_sub B (k + 1)]
    have hB0 : B 0 = 0 := by simp [B]
    have hBtop : B (k + 1) = 1 := by
      have hnot : ¬ (k + 1 ≤ k) := by omega
      simp [B, hnot]
    rw [hBtop, hB0, sub_zero, ENNReal.ofReal_one]
  simp only [hrow_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end OMA.P_mo_234251_c3

theorem OMA.solution : type_of% @OMA.S_mo_234251_c3.main := by
  refine ⟨OMA.P_mo_234251_c3.bv_id_unitInterval, ?_, ?_, ?_,
    OMA.P_mo_234251_c3.lipschitz_proj1, ?_,
    OMA.P_mo_234251_c3.voronoiVariation_proj1_eq_top, ?_⟩
  · intro ε hε
    exact OMA.P_mo_234251_c3.diameterVariation_id_eq_top hε
  · intro a b _hab f
    exact ⟨OMA.P_mo_234251_c3.voronoiVariation_le_eVariationOn a b f,
      OMA.P_mo_234251_c3.eVariationOn_le_two_mul_voronoiVariation a b f,
      OMA.P_mo_234251_c3.voronoi_iff_bv a b f⟩
  · intro a b hab
    exact OMA.P_mo_234251_c3.sharpness_on_interval hab
  · intro n hn
    exact OMA.P_mo_234251_c3.square_row_example hn
  · intro k hk
    exact OMA.P_mo_234251_c3.square_eps_net_example hk
