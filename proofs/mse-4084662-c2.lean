import OMAStatements.S_mse_4084662_c2

open Cardinal Set Filter Topology OMA.S_mse_4084662_c2

namespace OMA.P_mse_4084662_c2

universe u

abbrev Index (κ : Cardinal.{u}) := κ.ord.ToType

noncomputable def decode {A : Type u} [LinearOrder A]
    (p : Σ a : A, ℚ → Iic a × ℝ) (q : ℚ) (b : A) : ℝ :=
  if (p.2 q).1.val = b then (p.2 q).2 else 0

abbrev Space (A : Type u) [LinearOrder A] := range (@decode A _)

theorem mem_space {A : Type u} [LinearOrder A] {g : ℚ → A → ℝ} (a : A)
    (hb : ∀ q b, g q b ≠ 0 → b ≤ a)
    (hs : ∀ q b c, g q b ≠ 0 → g q c ≠ 0 → b = c) : g ∈ Space A := by
  classical
  let code (q : ℚ) : Iic a × ℝ :=
    if h : ∃ b, g q b ≠ 0 then
      (⟨h.choose, hb q _ h.choose_spec⟩, g q h.choose)
    else (⟨a, le_rfl⟩, 0)
  refine ⟨⟨a, code⟩, ?_⟩
  funext q b
  by_cases h : ∃ c, g q c ≠ 0
  · by_cases he : h.choose = b
    · simp [decode, code, h, he]
    · have hz : g q b = 0 := by
        by_contra hn
        exact he (hs q _ _ h.choose_spec hn)
      simp [decode, code, h, he, hz]
  · have hz : g q b = 0 := not_ne_iff.mp (fun hn => h ⟨b, hn⟩)
    simp [decode, code, h, hz]

theorem size_space {κ : Cardinal.{u}} (hk : ℵ₀ < κ) (hp : ∀ μ < κ, μ ^ ℵ₀ ≤ κ) :
    #(Space (Index κ)) = κ := by
  classical
  have hA : #(Index κ) = κ := by rw [Index, mk_toType, card_ord]
  have hc : (𝔠 : Cardinal.{u}) ≤ κ := by rw [← aleph0_power_aleph0]; exact hp _ hk
  refine le_antisymm (mk_range_le.trans ?_) ?_
  · rw [mk_sigma]
    calc
      _ ≤ sum (fun _ : Index κ => κ) := by
        apply sum_le_sum
        intro a
        have ha : #(Iic a) < κ := by
          calc
            _ < #(Index κ) := mk_Iic_lt a (by simpa only [hA] using (Ordinal.type_toType κ.ord).symm)
              (by rw [hA]; exact hk.le)
            _ = κ := hA
        have hq : #(ℚ) = ℵ₀ := le_antisymm mk_le_aleph0 (aleph0_le_mk ℚ)
        simp only [mk_arrow, mk_prod, hq, mk_real, lift_id', lift_aleph0,
          lift_continuum, mul_power, continuum_power_aleph0]
        exact (mul_le_mul' (hp _ ha) hc).trans_eq (mul_eq_self hk.le)
      _ = κ := by rw [sum_const', hA, mul_eq_self hk.le]
  · refine hA.symm.trans_le ?_
    let point (a : Index κ) : Space (Index κ) :=
      ⟨decode ⟨a, fun _ => (⟨a, le_rfl⟩, 1)⟩, ⟨_, rfl⟩⟩
    apply mk_le_of_injective (f := point)
    intro a b h
    by_contra hn
    have he := congrFun (congrFun (congrArg Subtype.val h) 0) a
    simpa [point, decode, Ne.symm hn] using he

theorem embeds {A : Type u} [LinearOrder A] [WellFoundedLT A] {Y : Type u}
    [MetricSpace Y] (e : Y ≃ A) : ∃ f : Y → Space A, IsEmbedding f := by
  classical
  let earlier (a : A) : Set Y := {y | e y < a}
  let gap (q : ℚ) (a : A) (x : Y) : ℝ :=
    if (earlier a).Nonempty then Metric.infDist x (earlier a) - q else 1
  let g (x : Y) (q : ℚ) (a : A) : ℝ :=
    max 0 (min ((q : ℝ) - dist x (e.symm a)) (gap q a x))
  have hg (x : Y) (q : ℚ) (a : A) :
      0 < g x q a ↔ dist x (e.symm a) < q ∧ 0 < gap q a x := by
    simp [g, lt_min_iff, sub_pos]
  have hne (x : Y) (q : ℚ) (a : A) (h : g x q a ≠ 0) : 0 < g x q a :=
    lt_of_le_of_ne (le_max_left _ _) (Ne.symm h)
  have exclude (x : Y) (q : ℚ) (a : A) (hx : 0 < g x q a) {y : Y}
      (hy : e y < a) : (q : ℝ) < dist x y := by
    have hm : y ∈ earlier a := hy
    have hg' := ((hg x q a).mp hx).2
    dsimp only [gap] at hg'
    rw [if_pos ⟨y, hm⟩, sub_pos] at hg'
    exact hg'.trans_le (Metric.infDist_le_dist_of_mem hm)
  have hmem (x : Y) : g x ∈ Space A := by
    apply mem_space (e x)
    · intro q a ha
      by_contra! hh
      have hp := hne x q a ha
      have hq := ((hg x q a).mp hp).1
      have hz := exclude x q a hp hh
      rw [dist_self] at hz
      linarith [dist_nonneg (x := x) (y := e.symm a)]
    · intro q a b ha hb
      have ha' := hne x q a ha
      have hb' := hne x q b hb
      rcases lt_trichotomy a b with h | h | h
      · exact False.elim (((hg x q a).mp ha').1.not_gt
          (exclude x q b hb' (by simpa using h : e (e.symm a) < b)))
      · exact h
      · exact False.elim (((hg x q b).mp hb').1.not_gt
          (exclude x q a ha' (by simpa using h : e (e.symm b) < a)))
  let f (x : Y) : Space A := ⟨g x, hmem x⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk _ hmem
    refine continuous_pi fun q => continuous_pi fun a => continuous_const.max
      ((continuous_const.sub (continuous_id.dist continuous_const)).min ?_)
    by_cases h : (earlier a).Nonempty
    · simp only [gap, if_pos h]
      exact (Metric.continuous_infDist_pt (earlier a)).sub continuous_const
    · simpa [gap, h] using (continuous_const (y := (1 : ℝ)) (X := Y))
  have hlocal (x : Y) (δ : ℝ) (hδ : 0 < δ) :
      ∃ q a, 0 < (f x).val q a ∧ ∀ y, 0 < (f y).val q a → dist y x < δ := by
    let s : Set A := {a | dist x (e.symm a) < δ / 2}
    have hs : s.Nonempty := ⟨e x, by simp [s, hδ]⟩
    let a := wellFounded_lt.min s hs
    have ha : dist x (e.symm a) < δ / 2 := wellFounded_lt.min_mem s hs
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ha
    refine ⟨q, a, (hg x q a).mpr ⟨hq, ?_⟩, ?_⟩
    · by_cases h : (earlier a).Nonempty
      · dsimp only [gap]
        rw [if_pos h, sub_pos]
        refine hq'.trans_le ((Metric.le_infDist h).mpr fun y hy => ?_)
        have hn : e y ∉ s := wellFounded_lt.notMem_of_lt_min hy
        simpa [s, not_lt] using hn
      · simp [gap, h]
    · intro y hy
      have hy' := ((hg y q a).mp hy).1
      have ht := dist_triangle y (e.symm a) x
      rw [dist_comm (e.symm a) x] at ht
      linarith
  refine ⟨f, ⟨?_, ?_⟩⟩
  · apply isInducing_iff_nhds.mpr
    intro x
    refine le_antisymm (Filter.map_le_iff_le_comap.mp hf.continuousAt) ?_
    intro s hs
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨q, a, hx, hy⟩ := hlocal x δ hδ
    have ho : IsOpen {v : Space A | 0 < v.val q a} :=
      isOpen_lt continuous_const ((continuous_apply a).comp
        ((continuous_apply q).comp continuous_subtype_val))
    exact Filter.mem_of_superset (Filter.preimage_mem_comap (ho.mem_nhds hx))
      (fun y h => hsub (hy y h))
  · intro x y he
    by_contra hn
    obtain ⟨q, a, hx, hy⟩ := hlocal x (dist y x) (dist_pos.mpr (Ne.symm hn))
    rw [he] at hx
    exact (lt_irrefl _ (hy y hx))

theorem universal {κ : Cardinal.{u}} (hk : ℵ₀ < κ) (hp : ∀ μ < κ, μ ^ ℵ₀ ≤ κ) :
    HasUniversalSpace κ := by
  classical
  refine ⟨Space (Index κ), inferInstance, size_space hk hp, ?_⟩
  intro Y _ _ hY
  letI := TopologicalSpace.metrizableSpaceMetric Y
  have hA : #(Index κ) = κ := by rw [Index, mk_toType, card_ord]
  exact embeds (Classical.choice (Cardinal.eq.mp (hY.trans hA.symm)))

end OMA.P_mse_4084662_c2

open OMA.P_mse_4084662_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_4084662_c2.main := by
  refine ⟨fun _ => universal, fun h κ hk => universal hk fun μ hμ => ?_⟩
  let ν := max μ ℵ₀
  have hν : ℵ₀ ≤ ν := le_max_right _ _
  calc
    μ ^ ℵ₀ ≤ (2 ^ ν) ^ ℵ₀ :=
      power_le_power_right ((le_max_left _ _).trans (le_of_lt (cantor ν)))
    _ = 2 ^ ν := by rw [← power_mul, Cardinal.mul_eq_left hν hν aleph0_ne_zero]
    _ = Order.succ ν := h ν hν
    _ ≤ κ := Order.succ_le_of_lt (max_lt hμ hk)
