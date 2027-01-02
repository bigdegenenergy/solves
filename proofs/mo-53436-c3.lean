import OMAStatements.S_mo_53436_c3

/-!
The rank-prefix comparison of mo-53436-c2 works in both directions for
index counts without an inversion bound. A change of scale compares the
actual sums with the canonical rank curve for the exact limit.
-/
namespace OMA.P_mo_53436_c3

open OMA.S_mo_53436_c3 Filter Finset
open scoped Topology

private lemma mem_hits_iff {a b : ℕ → ℝ} {σ : Equiv.Perm ℕ} {A : ℝ → ℕ}
    (ca : ∀ L i, a i < L ↔ i < A L) (pb : ∀ i, 0 ≤ b i) {L : ℝ} {i : ℕ} :
    i ∈ hits a b σ A L ↔ a i + b (σ i) < L := by
  classical
  simp only [hits, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨(ca L i).mp (by linarith [pb (σ i)]), h⟩⟩

private lemma count_bounds {A : ℝ → ℕ} {α : ℝ}
    (h : Tendsto (fun L => (A L : ℝ) / L ^ α) atTop (𝓝 1)) :
    ∀ᶠ L : ℝ in atTop, L ^ α / 2 ≤ (A L : ℝ) ∧ (A L : ℝ) ≤ 2 * L ^ α := by
  filter_upwards [(tendsto_order.mp h).1 (1 / 2) (by norm_num),
    (tendsto_order.mp h).2 2 (by norm_num), eventually_gt_atTop 0] with L hl hu hp
  have pp : 0 < L ^ α := Real.rpow_pos_of_pos hp _
  constructor
  · have := (lt_div_iff₀ pp).mp hl
    linarith
  · exact ((div_lt_iff₀ pp).mp hu).le

private lemma order_iff {a b : ℕ → ℝ} {σ : Equiv.Perm ℕ} {A B : ℝ → ℕ} {α : ℝ}
    (hα : 0 < α) (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    (ca : ∀ L i, a i < L ↔ i < A L) (cb : ∀ L i, b i < L ↔ i < B L)
    (hA : ∀ᶠ L : ℝ in atTop, L ^ α / 2 ≤ (A L : ℝ) ∧ (A L : ℝ) ≤ 2 * L ^ α)
    (hB : ∀ᶠ L : ℝ in atTop, L ^ α / 2 ≤ (B L : ℝ) ∧ (B L : ℝ) ≤ 2 * L ^ α) :
    sameOrder (fun L => (hits a b σ A L).card) α ↔ linearOverlap σ := by
  constructor
  · rintro ⟨c, _, hc, _, h⟩
    let level (n : ℕ) : ℝ := ((n : ℝ) / 2) ^ α⁻¹
    have ht : Tendsto level atTop atTop :=
      (tendsto_rpow_atTop (inv_pos.mpr hα)).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
    refine ⟨c / 2, by positivity, ?_⟩
    filter_upwards [ht.eventually h, ht.eventually hA, ht.eventually hB] with n hn hAn hBn
    have hlevel : level n ^ α = (n : ℝ) / 2 :=
      Real.rpow_inv_rpow (by positivity) hα.ne'
    rw [hlevel] at hn hAn hBn
    have hsub : hits a b σ A (level n) ⊆ square σ n := by
      intro i hi
      have hs := (mem_hits_iff ca pb).mp hi
      have ha : A (level n) ≤ n := (Nat.cast_le (α := ℝ)).mp (by linarith [hAn.2])
      have hb : B (level n) ≤ n := (Nat.cast_le (α := ℝ)).mp (by linarith [hBn.2])
      exact mem_filter.mpr ⟨mem_range.mpr (((ca (level n) i).mp (by linarith [pb (σ i)])).trans_le ha),
        ((cb (level n) (σ i)).mp (by linarith [pa i])).trans_le hb⟩
    calc
      c / 2 * (n : ℝ) = c * ((n : ℝ) / 2) := by ring
      _ ≤ ((hits a b σ A (level n)).card : ℝ) := hn.1
      _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
  · rintro ⟨d, hd, hoverlap⟩
    have hhalf : Tendsto (fun L : ℝ => L / 2) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    have hpow : Tendsto (fun L : ℝ => (L / 2) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).comp hhalf
    have hfloor : Tendsto (fun L : ℝ => ⌊(L / 2) ^ α / 2⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (hpow.atTop_div_const (by norm_num))
    refine ⟨d / (4 * 2 ^ α), 2, by positivity, by norm_num, ?_⟩
    filter_upwards [hA, hhalf.eventually hA, hhalf.eventually hB, hfloor.eventually hoverlap,
      hpow.eventually (eventually_ge_atTop 4), eventually_gt_atTop 0] with L hAL hAh hBh hO h4 hL
    let n := ⌊(L / 2) ^ α / 2⌋₊
    have hn : (n : ℝ) ≤ (L / 2) ^ α / 2 := Nat.floor_le (by positivity)
    have hnlow : (L / 2) ^ α / 4 ≤ (n : ℝ) := by
      change 4 ≤ (L / 2) ^ α at h4
      have hlt : (L / 2) ^ α / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hsub : square σ n ⊆ hits a b σ A L := by
      intro i hi
      obtain ⟨hi, hj⟩ := mem_filter.mp hi
      have hai := (ca (L / 2) i).mpr ((mem_range.mp hi).trans_le
        (Nat.cast_le.mp (hn.trans hAh.1)))
      have hbj := (cb (L / 2) (σ i)).mpr (hj.trans_le (Nat.cast_le.mp (hn.trans hBh.1)))
      exact (mem_hits_iff ca pb).mpr (by linarith)
    constructor
    · calc
        d / (4 * 2 ^ α) * L ^ α = d * ((L / 2) ^ α / 4) := by
          rw [Real.div_rpow hL.le (by norm_num)]
          ring
        _ ≤ d * n := mul_le_mul_of_nonneg_left hnlow hd.le
        _ ≤ ((square σ n).card : ℝ) := hO
        _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
    · apply le_trans _ hAL.2
      apply Nat.cast_le.mpr
      classical
      simpa [hits] using card_filter_le (s := range (A L)) (fun i => a i + b (σ i) < L)

private lemma rank_nonneg (α : ℝ) (i : ℕ) : 0 ≤ rank α i :=
  Real.rpow_nonneg (Nat.cast_nonneg i) _

private lemma rank_pow {α : ℝ} (hα : 0 < α) (i : ℕ) :
    rank α i ^ α = (i : ℝ) :=
  Real.rpow_inv_rpow (Nat.cast_nonneg i) hα.ne'

private noncomputable def cutoff (α L : ℝ) : ℕ :=
  if 0 ≤ L then ⌈L ^ α⌉₊ else 0

private lemma rank_prefix {α : ℝ} (hα : 0 < α) (L : ℝ) (i : ℕ) :
    rank α i < L ↔ i < cutoff α L := by
  unfold cutoff
  split_ifs with hL
  · rw [Nat.lt_ceil, ← rank_pow hα i]
    exact (Real.rpow_lt_rpow_iff (rank_nonneg α i) hL hα).symm
  · simp [not_lt.mpr ((le_of_not_ge hL).trans (rank_nonneg α i))]

private lemma at_rank {a : ℕ → ℝ} {A : ℝ → ℕ} (ha : StrictMono a)
    (ca : ∀ L i, a i < L ↔ i < A L) (i : ℕ) : A (a i) = i := by
  apply le_antisymm
  · exact Nat.le_of_not_gt (fun h => (lt_irrefl (a i)) ((ca _ _).mpr h))
  · apply Nat.le_of_not_gt
    intro h
    exact (lt_irrefl (A (a i))) ((ca (a i) (A (a i))).mp (ha h))

private lemma rank_approx {a : ℕ → ℝ} {A : ℝ → ℕ} {α r : ℝ}
    (hα : 0 < α) (hr : 1 < r) (ha : StrictMono a) (pa : ∀ i, 0 < a i)
    (ca : ∀ L i, a i < L ↔ i < A L)
    (hA : Tendsto (fun L => (A L : ℝ) / L ^ α) atTop (𝓝 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, a i ≤ r * rank α i + D ∧ rank α i ≤ r * a i + D := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrp := Real.one_lt_rpow hr hα
  have hta : Tendsto a atTop atTop := by
    refine tendsto_atTop.mpr fun L => ?_
    filter_upwards [eventually_ge_atTop (A L)] with i hi
    exact le_of_not_gt (fun h => (not_lt_of_ge hi) ((ca L i).mp h))
  have approx : ∀ᶠ i : ℕ in atTop, a i ≤ r * rank α i ∧ rank α i ≤ r * a i := by
    have ht := hA.comp hta
    have hsmall : (r ^ α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrp
    filter_upwards [(tendsto_order.mp ht).1 _ hsmall, (tendsto_order.mp ht).2 _ hrp]
      with i hlo hhi
    change (r ^ α)⁻¹ < (A (a i) : ℝ) / a i ^ α at hlo
    change (A (a i) : ℝ) / a i ^ α < r ^ α at hhi
    rw [at_rank ha ca i] at hlo hhi
    have hp := Real.rpow_pos_of_pos (pa i) α
    have hrp0 : 0 < r ^ α := Real.rpow_pos_of_pos hr0 α
    constructor
    · apply (Real.rpow_le_rpow_iff (pa i).le (mul_nonneg hr0.le (rank_nonneg α i)) hα).mp
      rw [Real.mul_rpow hr0.le (rank_nonneg α i), rank_pow hα i]
      have h := (lt_div_iff₀ hp).mp hlo
      rw [inv_mul_eq_div, div_lt_iff₀ hrp0] at h
      linarith
    · apply (Real.rpow_le_rpow_iff (rank_nonneg α i) (mul_nonneg hr0.le (pa i).le) hα).mp
      rw [Real.mul_rpow hr0.le (pa i).le, rank_pow hα i]
      exact ((div_lt_iff₀ hp).mp hhi).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp approx
  have hmono : Monotone (rank α) := fun _ _ hij =>
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hij) (inv_nonneg.mpr hα.le)
  refine ⟨a N + rank α N, add_nonneg (pa N).le (rank_nonneg α N), fun i => ?_⟩
  by_cases hi : N ≤ i
  · obtain ⟨h₁, h₂⟩ := hN i hi
    constructor <;> linarith [pa N, rank_nonneg α N]
  · have hi' : i ≤ N := (lt_of_not_ge hi).le
    constructor
    · linarith [ha.monotone hi', rank_nonneg α N, mul_nonneg hr0.le (rank_nonneg α i)]
    · linarith [hmono hi', pa N, mul_nonneg hr0.le (pa i).le]

private noncomputable def canonical (σ : Equiv.Perm ℕ) (α L : ℝ) : ℕ :=
  (hits (rank α) (rank α) σ (cutoff α) L).card

private lemma canonical_mono (σ : Equiv.Perm ℕ) {α : ℝ} (hα : 0 < α) :
    Monotone (canonical σ α) := by
  intro L M hLM
  apply card_le_card
  intro i hi
  rw [mem_hits_iff (rank_prefix hα) (rank_nonneg α)] at hi ⊢
  exact hi.trans_le hLM

private lemma canonical_sample (σ : Equiv.Perm ℕ) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    canonical σ α (rank α n) = rankCount σ α n := by
  classical
  have hc : cutoff α (rank α n) = n := by
    simp [cutoff, rank_nonneg, rank_pow hα]
  simp [canonical, hits, rankCount, hc]

private lemma count_comparison {a b : ℕ → ℝ} {σ : Equiv.Perm ℕ} {A B : ℝ → ℕ} {α : ℝ}
    (hα : 0 < α) (ha : StrictMono a) (hb : StrictMono b)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i)
    (ca : ∀ L i, a i < L ↔ i < A L) (cb : ∀ L i, b i < L ↔ i < B L)
    (hA : Tendsto (fun L => (A L : ℝ) / L ^ α) atTop (𝓝 1))
    (hB : Tendsto (fun L => (B L : ℝ) / L ^ α) atTop (𝓝 1)) {q : ℝ} (hq : 1 < q) :
    ∀ᶠ L : ℝ in atTop,
      (hits a b σ A L).card ≤ canonical σ α (q * L) ∧
      canonical σ α L ≤ (hits a b σ A (q * L)).card := by
  obtain ⟨r, hr, hrq⟩ := exists_between hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨U, _, hU⟩ := rank_approx hα hr ha pa ca hA
  obtain ⟨V, _, hV⟩ := rank_approx hα hr hb pb cb hB
  filter_upwards [eventually_ge_atTop ((U + V) / (q - r))] with L hL
  have hD : U + V ≤ (q - r) * L := by
    linarith [(div_le_iff₀ (sub_pos.mpr hrq)).mp hL]
  have hmem := @mem_hits_iff a b σ A ca (fun i => (pb i).le)
  have hrmem := @mem_hits_iff (rank α) (rank α) σ (cutoff α)
    (rank_prefix hα) (rank_nonneg α)
  constructor <;> apply card_le_card
  · intro i hi
    have hs := hmem.mp hi
    apply hrmem.mpr
    linarith [(hU i).2, (hV (σ i)).2, mul_lt_mul_of_pos_left hs hr0]
  · intro i hi
    have hs := hrmem.mp hi
    apply hmem.mpr
    linarith [(hU i).1, (hV (σ i)).1, mul_lt_mul_of_pos_left hs hr0]

private lemma scaled_limit {F : ℝ → ℕ} {α C s : ℝ} (hs : 0 < s)
    (h : Tendsto (fun L => (F L : ℝ) / L ^ α) atTop (𝓝 C)) :
    Tendsto (fun L => (F (s * L) : ℝ) / L ^ α) atTop (𝓝 (C * s ^ α)) := by
  have ht := (h.comp (tendsto_id.const_mul_atTop hs)).mul
    (tendsto_const_nhds (x := s ^ α))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change (F (s * L) : ℝ) / (s * L) ^ α * s ^ α = (F (s * L) : ℝ) / L ^ α
  rw [Real.mul_rpow hs.le hL.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hs α), ne_of_gt (Real.rpow_pos_of_pos hL α)]

private lemma transfer_limit {F G : ℝ → ℕ} {α C : ℝ}
    (upper : ∀ q : ℝ, 1 < q → ∀ᶠ L : ℝ in atTop, G L ≤ F (q * L))
    (lower : ∀ q : ℝ, 1 < q → ∀ᶠ L : ℝ in atTop, F L ≤ G (q * L))
    (h : Tendsto (fun L => (F L : ℝ) / L ^ α) atTop (𝓝 C)) :
    Tendsto (fun L => (G L : ℝ) / L ^ α) atTop (𝓝 C) := by
  let : (𝓝[Set.Ioi (1 : ℝ)] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have above : ∀ᶠ q : ℝ in 𝓝[Set.Ioi (1 : ℝ)] (1 : ℝ), 1 < q := self_mem_nhdsWithin
  have near (β : ℝ) : Tendsto (fun q : ℝ => C * q ^ β)
      (𝓝[Set.Ioi (1 : ℝ)] (1 : ℝ)) (𝓝 C) := by
    have hc := (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto
    simpa using (tendsto_const_nhds (x := C)).mul (hc.mono_left nhdsWithin_le_nhds)
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨q, hq, hqy⟩ := (above.and ((tendsto_order.mp (near (-α))).1 y hy)).exists
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hs : 0 < q⁻¹ := inv_pos.mpr hq0
    have hl := scaled_limit hs h
    rw [Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le] at hl
    filter_upwards [(tendsto_order.mp hl).1 y hqy,
      (tendsto_id.const_mul_atTop hs).eventually (lower q hq),
      eventually_gt_atTop (0 : ℝ)] with L hlarge hcomp hL
    change F (q⁻¹ * L) ≤ G (q * (q⁻¹ * L)) at hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul] at hcomp
    exact hlarge.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcomp)
      (Real.rpow_nonneg hL.le _))
  · intro y hy
    obtain ⟨q, hq, hqy⟩ := (above.and ((tendsto_order.mp (near α)).2 y hy)).exists
    have ht := scaled_limit (zero_lt_one.trans hq) h
    filter_upwards [(tendsto_order.mp ht).2 y hqy, upper q hq,
      eventually_gt_atTop (0 : ℝ)] with L hsmall hcomp hL
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcomp)
      (Real.rpow_nonneg hL.le _)).trans_lt hsmall

private lemma sampling_iff (σ : Equiv.Perm ℕ) {α C : ℝ} (hα : 0 < α) :
    Tendsto (fun L => (canonical σ α L : ℝ) / L ^ α) atTop (𝓝 C) ↔
      Tendsto (fun n : ℕ => (rankCount σ α n : ℝ) / n) atTop (𝓝 C) := by
  constructor
  · intro h
    have ht : Tendsto (rank α) atTop atTop :=
      (tendsto_rpow_atTop (inv_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, rank_pow hα, canonical_sample σ hα] using h.comp ht
  · intro h
    have hpow : Tendsto (fun L : ℝ => L ^ α) atTop atTop := tendsto_rpow_atTop hα
    have hf := (h.comp (tendsto_nat_floor_atTop.comp hpow)).mul
      (tendsto_nat_floor_div_atTop.comp hpow)
    have hc := (h.comp (tendsto_nat_ceil_atTop.comp hpow)).mul
      (tendsto_nat_ceil_div_atTop.comp hpow)
    simp only [Function.comp_def, mul_one] at hf hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hc ?_ ?_
    · filter_upwards [hpow.eventually (eventually_ge_atTop (1 : ℝ)),
        eventually_gt_atTop (0 : ℝ)] with L hp hL
      have hfpos : 0 < (⌊L ^ α⌋₊ : ℝ) := by
        exact_mod_cast (Nat.floor_pos.mpr hp)
      have hle : rank α ⌊L ^ α⌋₊ ≤ L := by
        apply (Real.rpow_le_rpow_iff (rank_nonneg α _) hL.le hα).mp
        rw [rank_pow hα]
        exact Nat.floor_le (Real.rpow_nonneg hL.le _)
      rw [div_mul_div_cancel₀ hfpos.ne', ← canonical_sample σ hα]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (canonical_mono σ hα hle))
        (Real.rpow_nonneg hL.le _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      have hcpos : 0 < (⌈L ^ α⌉₊ : ℝ) :=
        (Real.rpow_pos_of_pos hL _).trans_le (Nat.le_ceil _)
      have hle : L ≤ rank α ⌈L ^ α⌉₊ := by
        apply (Real.rpow_le_rpow_iff hL.le (rank_nonneg α _) hα).mp
        rw [rank_pow hα]
        exact Nat.le_ceil _
      rw [div_mul_div_cancel₀ hcpos.ne', ← canonical_sample σ hα]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (canonical_mono σ hα hle))
        (Real.rpow_nonneg hL.le _)

end OMA.P_mo_53436_c3

open OMA.P_mo_53436_c3

theorem OMA.solution : type_of% @OMA.S_mo_53436_c3.main := by
  intro a b σ A B α hα ha hb pa pb ca cb asymA asymB
  refine ⟨order_iff hα (fun i => (pa i).le) (fun i => (pb i).le) ca cb
    (count_bounds asymA) (count_bounds asymB), fun C _ => ?_⟩
  have comparison (q : ℝ) (hq : 1 < q) :=
    count_comparison (σ := σ) hα ha hb pa pb ca cb asymA asymB hq
  refine Iff.trans ?_ (sampling_iff σ hα)
  exact ⟨transfer_limit (fun q hq => (comparison q hq).mono fun _ h => h.2)
      (fun q hq => (comparison q hq).mono fun _ h => h.1),
    transfer_limit (fun q hq => (comparison q hq).mono fun _ h => h.1)
      (fun q hq => (comparison q hq).mono fun _ h => h.2)⟩
