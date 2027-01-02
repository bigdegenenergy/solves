import OMAStatements.S_mo_129276_c3

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace OMA.P_mo_129276_c3

open OMA.S_mo_129276_c3

private theorem side_pos (n : ℤ) : 0 < side n := by
  unfold side
  positivity

private noncomputable def indexOf {d : ℕ} (n : ℤ) (x : Space d) : Index d :=
  fun j => ⌊x j / side n⌋

private theorem mem_cube_iff {d : ℕ} {n : ℤ} {x : Space d} {i : Index d} :
    x ∈ cube n i ↔ indexOf n x = i := by
  simp only [cube, Set.mem_pi, mem_univ, true_implies, mem_Ico, lower, upper,
    funext_iff, indexOf, Int.floor_eq_iff, le_div_iff₀ (side_pos n), div_lt_iff₀ (side_pos n)]

private theorem corner_mem_cube {d : ℕ} (n : ℤ) (i : Index d) :
    lower n i ∈ cube n i := by
  intro j _
  exact ⟨le_rfl, mul_lt_mul_of_pos_right (by linarith) (side_pos n)⟩

private theorem cube_subset_closed {d : ℕ} {n : ℤ} {i : Index d} :
    cube n i ⊆ closedCube n i :=
  fun _ hx j hj => ⟨(hx j hj).1, (hx j hj).2.le⟩

private theorem open_subset_cube {d : ℕ} {n : ℤ} {i : Index d} :
    openCube n i ⊆ cube n i :=
  fun _ hx j hj => ⟨(hx j hj).1.le, (hx j hj).2⟩

private theorem closedCube_dist {d : ℕ} {n : ℤ} {i : Index d} {x y : Space d}
    (hx : x ∈ closedCube n i) (hy : y ∈ closedCube n i) : dist x y ≤ side n := by
  apply (dist_pi_le_iff (side_pos n).le).2
  intro j
  have hxj := hx j (mem_univ j)
  have hyj := hy j (mem_univ j)
  change lower n i j ≤ x j ∧ x j ≤ upper n i j at hxj
  change lower n i j ≤ y j ∧ y j ≤ upper n i j at hyj
  rw [Real.dist_eq, abs_le]
  unfold lower upper at hxj hyj
  constructor <;> linarith [hxj.1, hxj.2, hyj.1, hyj.2]

private def closedHits {d : ℕ} (S : Set (Space d)) (n : ℤ) : Set (Index d) :=
  {i | (closedCube n i ∩ S).Nonempty}

private theorem index_offset {d : ℕ} {B : ℕ} {n : ℤ} {i : Index d} {x y : Space d}
    (hy : y ∈ closedCube n i) (h : dist y x ≤ (B : ℝ) * side n) (j : Fin d) :
    -(B : ℤ) - 1 ≤ i j - indexOf n x j ∧ i j - indexOf n x j ≤ (B : ℤ) + 1 := by
  have hx := ((mem_cube_iff.mpr (rfl : indexOf n x = indexOf n x)) : x ∈ cube n (indexOf n x))
  have hdist := (dist_pi_le_iff (mul_nonneg (Nat.cast_nonneg B) (side_pos n).le)).1 h j
  rw [Real.dist_eq, abs_le] at hdist
  have hxj := hx j (mem_univ j)
  have hyj := hy j (mem_univ j)
  change lower n (indexOf n x) j ≤ x j ∧ x j < upper n (indexOf n x) j at hxj
  change lower n i j ≤ y j ∧ y j ≤ upper n i j at hyj
  unfold lower upper at hxj hyj
  constructor
  · have hr : ((-(B : ℝ) - 1) + (indexOf n x j : ℝ)) * side n ≤ (i j : ℝ) * side n := by
      linarith [hdist.1, hxj.1, hyj.2]
    have hr' := le_of_mul_le_mul_right hr (side_pos n)

    exact_mod_cast (show -(B : ℝ) - 1 ≤ (i j : ℝ) - (indexOf n x j : ℝ) by linarith)
  · have hr : (i j : ℝ) * side n ≤ ((indexOf n x j : ℝ) + ((B : ℝ) + 1)) * side n := by
      linarith [hdist.2, hxj.2, hyj.1]
    have hr' := le_of_mul_le_mul_right hr (side_pos n)
    exact_mod_cast (show (i j : ℝ) - (indexOf n x j : ℝ) ≤ (B : ℝ) + 1 by linarith)

private def offsetCode {d : ℕ} (B : ℕ) (i center : Index d)
    (h : ∀ j, -(B : ℤ) - 1 ≤ i j - center j ∧ i j - center j ≤ (B : ℤ) + 1) :
    Fin d → Fin (2 * B + 3) :=
  fun j => ⟨(i j - center j + (B : ℤ) + 1).toNat, by have := h j; omega⟩

private theorem offsetCode_eq {d B : ℕ} {i i' center : Index d} {h h'}
    (he : offsetCode B i center h = offsetCode B i' center h') : i = i' := by
  funext j
  have eq := congrArg Fin.val (congrFun he j)
  change (i j - center j + (B : ℤ) + 1).toNat =
    (i' j - center j + (B : ℤ) + 1).toNat at eq
  have hi := h j
  have hi' := h' j
  omega

private theorem closedHits_ball {d : ℕ} {S : Set (Space d)} {n : ℤ} {x : Space d} {B : ℕ}
    (hS : S ⊆ Metric.closedBall x ((B : ℝ) * side n)) :
    (closedHits S n).Finite ∧ (closedHits S n).ncard ≤ (2 * B + 3) ^ d := by
  classical
  let code (i : closedHits S n) : Fin d → Fin (2 * B + 3) :=
    offsetCode B i.val (indexOf n x) (by
      obtain ⟨y, hy, hS'⟩ := i.property
      exact fun j => index_offset hy (hS hS') j)
  have hinj : Function.Injective code :=
    fun _ _ h => Subtype.ext (offsetCode_eq h)
  have : Finite (closedHits S n) := Finite.of_injective code hinj
  let _ := Fintype.ofFinite (closedHits S n)
  refine ⟨Set.toFinite _, ?_⟩
  simpa [Set.ncard, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective code hinj

private theorem closedHits_finite {d : ℕ} {S : Set (Space d)} (hS : Bornology.IsBounded S)
    (n : ℤ) : (closedHits S n).Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  obtain ⟨B, hB⟩ := exists_nat_gt (R / side n)
  have hle : R ≤ (B : ℝ) * side n := (div_le_iff₀ (side_pos n)).mp hB.le
  exact (closedHits_ball (hR.trans (Metric.closedBall_subset_closedBall hle))).1

private def mixed {d : ℕ} (E : Set (Space d)) (n : ℤ) := hits E n \ inside E n

private theorem hits_finite {d : ℕ} {E : Set (Space d)} (hE : Bornology.IsBounded E)
    (n : ℤ) : (hits E n).Finite :=
  (closedHits_finite hE n).subset fun _ ⟨x, hx, he⟩ => ⟨x, cube_subset_closed hx, he⟩

private theorem gap_eq_mixed {d : ℕ} {E : Set (Space d)} (hE : Bornology.IsBounded E)
    (n : ℤ) : gap E n = (mixed E n).ncard := by
  have h : inside E n ⊆ hits E n := fun i hi =>
    ⟨lower n i, corner_mem_cube n i, hi (corner_mem_cube n i)⟩
  exact (Set.ncard_sdiff h ((hits_finite hE n).subset h)).symm

private theorem mixed_subset_closedHits {d : ℕ} (E : Set (Space d)) (n : ℤ) :
    mixed E n ⊆ closedHits (frontier E) n := by
  intro i hi
  obtain ⟨x, hxc, hx⟩ := hi.1
  obtain ⟨y, hyc, hy⟩ := Set.not_subset.mp hi.2
  by_contra hn
  have hc : closedCube n i ⊆ interior E ∪ interior Eᶜ := by
    intro z hz
    have hz' : z ∉ frontier E := fun he => hn ⟨z, hz, he⟩
    rw [frontier, Set.mem_sdiff, not_and_or, ← mem_compl_iff, ← interior_compl] at hz'
    exact hz'.symm.imp not_not.mp id
  have hcon : IsPreconnected (closedCube n i) :=
    (convex_pi (s := univ) fun j _ => convex_Icc (lower n i j) (upper n i j)).isPreconnected
  have hdis : Disjoint (interior E) (interior Eᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases hcon.subset_or_subset isOpen_interior isOpen_interior hdis hc with h | h
  · exact hy (interior_subset (h (cube_subset_closed hyc)))
  · exact (interior_subset (h (cube_subset_closed hxc))) hx

private theorem openHits_subset_mixed {d : ℕ} (E : Set (Space d)) (n : ℤ) :
    {i | (openCube n i ∩ frontier E).Nonempty} ⊆ mixed E n := by
  rintro i ⟨x, hx, hxE⟩
  have hopen : IsOpen (openCube n i) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hcl : x ∈ closure E ∧ x ∈ closure Eᶜ := by
    rwa [frontier_eq_closure_inter_closure] at hxE
  obtain ⟨y, hyc, hy⟩ := (mem_closure_iff.1 hcl.1) (openCube n i) hopen hx
  obtain ⟨z, hzc, hz⟩ := (mem_closure_iff.1 hcl.2) (openCube n i) hopen hx
  exact ⟨⟨y, open_subset_cube hyc, hy⟩, fun h => hz (h (open_subset_cube hzc))⟩


private def region {d : ℕ} (E : Set (Space d)) (n : ℤ) : Set (Space d) :=
  ⋃ i : mixed E n, cube n i.val

private theorem region_volume {d : ℕ} {E : Set (Space d)} (hE : Bornology.IsBounded E)
    (n : ℤ) : volume (region E n) = normalized E n := by
  classical
  let hfin : (mixed E n).Finite := (hits_finite hE n).subset sdiff_subset
  let _ := hfin.fintype
  rw [region, normalized, gap_eq_mixed hE, Set.ncard_eq_toFinset_card _ hfin,
    hfin.card_toFinset, measure_iUnion]
  · have hVol (i : mixed E n) :
        volume (cube n i.val) = ENNReal.ofReal (side n) ^ d := by
      rw [cube, Real.volume_pi_Ico]
      have heq (j : Fin d) : upper n i.val j - lower n i.val j = side n := by
        unfold upper lower
        ring
      simp [heq]
    simp [hVol, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
  · intro i l hil
    apply Set.disjoint_left.2
    intro x hi hl
    exact hil (Subtype.ext ((mem_cube_iff.mp hi).symm.trans (mem_cube_iff.mp hl)))
  · intro i
    exact MeasurableSet.pi finite_univ.countable (fun _ _ => measurableSet_Ico)

private def gridFaces {d : ℕ} (n : ℤ) : Set (Space d) :=
  ⋃ (j : Fin d) (q : ℤ), {x | x j = (q : ℝ) * side n}

private theorem gridFaces_null (d : ℕ) (n : ℤ) : volume (gridFaces (d := d) n) = 0 := by
  classical
  unfold gridFaces
  refine measure_iUnion_null fun j => measure_iUnion_null fun q => ?_
  let factors (k : Fin d) : Set ℝ :=
    if k = j then {(q : ℝ) * side n} else univ
  have heq : {x : Space d | x j = (q : ℝ) * side n} = Set.pi univ factors := by
    ext x
    constructor
    · intro hx k _
      by_cases hk : k = j
      · subst k
        simpa [factors] using hx
      · simp [factors, hk]
    · intro hx
      simpa [factors] using hx j (mem_univ j)
  rw [heq, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [factors])

private theorem frontier_subset_region_faces {d : ℕ} (E : Set (Space d)) (n : ℤ) :
    frontier E ⊆ region E n ∪ gridFaces n := by
  intro x hx
  by_cases hface : x ∈ gridFaces n
  · exact Or.inr hface
  · left
    let i := indexOf n x
    have hc : x ∈ cube n i := mem_cube_iff.mpr rfl
    have ho : x ∈ openCube n i := by
      intro j hj
      have hneq : x j ≠ lower n i j :=
        fun he => hface (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i j, he⟩⟩)
      exact ⟨lt_of_le_of_ne (hc j hj).1 (Ne.symm hneq), (hc j hj).2⟩
    have hm : i ∈ mixed E n := openHits_subset_mixed E n ⟨x, ho, hx⟩
    exact mem_iUnion.2 ⟨⟨i, hm⟩, hc⟩

private theorem region_subset_cthickening {d : ℕ} (E : Set (Space d)) (n : ℤ) :
    region E n ⊆ Metric.cthickening (side n) (frontier E) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨y, hy, hE⟩ := mixed_subset_closedHits E n i.property
  exact Metric.mem_cthickening_of_dist_le x y (side n) _ hE
    (closedCube_dist (cube_subset_closed hi) hy)

private theorem general_bounds {d : ℕ} {E : Set (Space d)} (hE : Bornology.IsBounded E)
    (n : ℤ) :
    {i | (openCube n i ∩ frontier E).Nonempty}.ncard ≤ gap E n ∧
    gap E n ≤ {i | (closedCube n i ∩ frontier E).Nonempty}.ncard ∧
    volume (frontier E) ≤ normalized E n ∧
    normalized E n ≤ volume (Metric.cthickening (side n) (frontier E)) := by
  have hFront : Bornology.IsBounded (frontier E) := hE.closure.subset frontier_subset_closure
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gap_eq_mixed hE]
    exact Set.ncard_le_ncard (openHits_subset_mixed E n) ((hits_finite hE n).subset sdiff_subset)
  · rw [gap_eq_mixed hE]
    exact Set.ncard_le_ncard (mixed_subset_closedHits E n) (closedHits_finite hFront n)
  · rw [← region_volume hE]
    calc
      volume (frontier E) ≤ volume (region E n ∪ gridFaces n) :=
        measure_mono (frontier_subset_region_faces E n)
      _ ≤ volume (region E n) + volume (gridFaces n) := measure_union_le _ _
      _ = volume (region E n) := by rw [gridFaces_null, add_zero]
  · rw [← region_volume hE]
    exact measure_mono (region_subset_cthickening E n)

private theorem side_tendsto : Tendsto (fun n : ℕ => side n) atTop (𝓝 0) := by
  simpa [side, zpow_neg, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num))

private theorem normalized_limit {d : ℕ} {E : Set (Space d)} (hE : Bornology.IsBounded E) :
    Tendsto (fun n : ℕ => normalized E n) atTop (𝓝 (volume (frontier E))) := by
  have hc : IsCompact (frontier E) := hE.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_measure_cthickening_of_isCompact (μ := volume) hc).comp side_tendsto)
    (fun n => (general_bounds hE n).2.2.1) (fun n => (general_bounds hE n).2.2.2)


private theorem ncard_le_of_subtype_injective {α β : Type*} {S : Set α} {T : Set β}
    (hT : T.Finite) (f : S → T) (hf : Function.Injective f) : S.ncard ≤ T.ncard := by
  classical
  let _ := hT.fintype
  have : Finite S := Finite.of_injective f hf
  let _ := Fintype.ofFinite S
  simpa [Set.ncard, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf

/-!
The argument that the top point of a compact fiber yields a mixed cube uses mo-129276-c2.
Here it bounds the gap by all occupied columns, without solidity or a prescribed box.
-/
private theorem projection_lower {d : ℕ} {E : Set (Space (d + 1))} (hE : IsCompact E)
    (n : ℤ) : (hits (project '' E) n).ncard ≤ gap E n := by
  classical
  have col (p : hits (project '' E) n) : ∃ i : mixed E n, (fun j => i.val j.succ) = p.val := by
    obtain ⟨z, hz, a, ha, rfl⟩ := p.property
    let fiber := E ∩ {x | ∀ j : Fin d, x j.succ = a j.succ}
    have hclosed : IsClosed {x : Space (d + 1) | ∀ j : Fin d, x j.succ = a j.succ} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_eq (continuous_apply j.succ) continuous_const
    obtain ⟨x, hx, hmax⟩ := (hE.inter_right hclosed).exists_isMaxOn
      (show fiber.Nonempty from ⟨a, ha, fun _ => rfl⟩)
      (continuous_apply (0 : Fin (d + 1))).continuousOn
    let i := indexOf n x
    have hxc : x ∈ cube n i := mem_cube_iff.mpr rfl
    have hi : i ∉ inside E n := by
      intro hall
      let t := (x 0 + upper n i 0) / 2
      let y := Function.update x 0 t
      have hx0 := hxc 0 (mem_univ _)
      change lower n i 0 ≤ x 0 ∧ x 0 < upper n i 0 at hx0
      have hyc : y ∈ cube n i := by
        intro j hj
        by_cases h : j = 0
        · subst j
          change y 0 ∈ Ico (lower n i 0) (upper n i 0)
          simp only [y, Function.update_self, mem_Ico]
          dsimp [t]
          constructor <;> linarith [hx0.1, hx0.2]
        · simpa [y, Function.update_of_ne h] using hxc j hj
      have hy : y ∈ fiber :=
        ⟨hall hyc, fun j => by simpa [y, Function.update_of_ne (Fin.succ_ne_zero j)] using hx.2 j⟩
      have hm : y 0 ≤ x 0 := hmax hy
      simp only [y, Function.update_self, t] at hm
      linarith [hx0.2]
    refine ⟨⟨i, ⟨⟨x, hxc, hx.1⟩, hi⟩⟩, ?_⟩
    funext j
    change ⌊x j.succ / side n⌋ = p.val j
    rw [hx.2 j]
    exact congrFun (mem_cube_iff.mp hz) j
  choose f hf using col
  rw [gap_eq_mixed hE.isBounded]
  refine ncard_le_of_subtype_injective ((hits_finite hE.isBounded n).subset sdiff_subset) f ?_
  intro a b he
  exact Subtype.ext ((hf a).symm.trans ((congrArg (fun (i : mixed E n) (j : Fin d) => i.val j.succ) he).trans (hf b)))

private theorem side_nat (n : ℕ) : side n = ((2 : ℝ) ^ n)⁻¹ := by
  simp [side, zpow_neg]

private theorem side_split (k n : ℕ) :
    (2 : ℝ) ^ n * side (↑k + ↑n) = side k := by
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [← Nat.cast_add, side_nat, side_nat, pow_add, mul_inv, mul_left_comm,
    mul_inv_cancel₀ hne, mul_one]

private theorem projection_box_count {d : ℕ} {S : Set (Space d)} (hS : Bornology.IsBounded S)
    {k : ℕ} {i : Index d} (hi : cube k i ⊆ S) (n : ℕ) :
    (2 ^ n) ^ d ≤ (hits S (↑k + ↑n)).ncard := by
  classical
  let subdiv (a : Fin d → Fin (2 ^ n)) : Index d :=
    fun j => i j * (2 : ℤ) ^ n + (a j).val
  have hsub (a : Fin d → Fin (2 ^ n)) :
      lower (↑k + ↑n) (subdiv a) ∈ cube k i := by
    intro j _
    change lower k i j ≤ lower (↑k + ↑n) (subdiv a) j ∧
      lower (↑k + ↑n) (subdiv a) j < upper k i j
    have ha : ((a j).val : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast (a j).isLt
    have hnon : 0 ≤ ((a j).val : ℝ) := Nat.cast_nonneg _
    have hsplit := side_split k n
    have hpos := side_pos (↑k + ↑n)
    simp only [subdiv, lower, upper, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_natCast]
    constructor
    · calc
        (i j : ℝ) * side k = ((i j : ℝ) * (2 : ℝ) ^ n) * side (↑k + ↑n) := by
          rw [mul_assoc, hsplit]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnon) hpos.le
    · calc
        _ < (((i j : ℝ) + 1) * (2 : ℝ) ^ n) * side (↑k + ↑n) := by
          apply mul_lt_mul_of_pos_right _ hpos
          rw [add_mul, one_mul]
          exact add_lt_add_right ha _
        _ = _ := by rw [mul_assoc, hsplit]
  let f (a : Fin d → Fin (2 ^ n)) : hits S (↑k + ↑n) :=
    ⟨subdiv a, ⟨lower _ _, corner_mem_cube _ _, hi (hsub a)⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    funext j
    apply Fin.ext
    have he := congrFun (congrArg Subtype.val hab) j
    change i j * (2 : ℤ) ^ n + (a j).val = i j * (2 : ℤ) ^ n + (b j).val at he
    omega
  let _ := (hits_finite hS (↑k + ↑n)).fintype
  simpa [Set.ncard, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hinj


private theorem hits_growth {d : ℕ} {S : Set (Space d)} (hS : Bornology.IsBounded S) :
    ∃ A : ℕ, ∀ n : ℕ, (hits S n).ncard ≤ A * (2 ^ n) ^ d := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  obtain ⟨A, hA⟩ := exists_nat_gt R
  refine ⟨(2 * A + 3) ^ d, fun n => ?_⟩
  have hscale : ((A * 2 ^ n : ℕ) : ℝ) * side n = (A : ℝ) := by
    simp only [side_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    rw [mul_inv_cancel₀ (by positivity), mul_one]
  have hh := closedHits_ball (n := (n : ℤ)) (B := A * 2 ^ n)
    (hR.trans (Metric.closedBall_subset_closedBall (by rw [hscale]; exact hA.le)))
  calc
    (hits S n).ncard ≤ (closedHits S n).ncard :=
      Set.ncard_le_ncard (fun _ ⟨x, hx, hs⟩ => ⟨x, cube_subset_closed hx, hs⟩) hh.1
    _ ≤ (2 * (A * 2 ^ n) + 3) ^ d := hh.2
    _ ≤ (2 * A + 3) ^ d * (2 ^ n) ^ d := by
      rw [← mul_pow]
      gcongr
      have hone : 1 ≤ (2 : ℕ) ^ n := Nat.succ_le_iff.mpr (by positivity)
      nlinarith

private theorem chart_count {d D : ℕ} {S : Set (Space d)} {F : Space d → Space D}
    {K : ℝ≥0} (hS : Bornology.IsBounded S) (hF : LipschitzOnWith K F S)
    {B : ℕ} (hB : (K : ℝ) ≤ B) (n : ℤ) :
    (closedHits (F '' S) n).Finite ∧
    (closedHits (F '' S) n).ncard ≤ (hits S n).ncard * (2 * B + 3) ^ D := by
  classical
  have source (i : closedHits (F '' S) n) : ∃ x ∈ S, F x ∈ closedCube n i.val := by
    obtain ⟨_, hy, x, hx, rfl⟩ := i.property
    exact ⟨x, hx, hy⟩
  choose x hx hxF using source
  have representative (j : hits S n) : ∃ z ∈ S, z ∈ cube n j.val := by
    obtain ⟨z, hc, hs⟩ := j.property
    exact ⟨z, hs, hc⟩
  choose z hz hzc using representative
  let input (i : closedHits (F '' S) n) : hits S n :=
    ⟨indexOf n (x i), ⟨x i, mem_cube_iff.mpr rfl, hx i⟩⟩
  have hout (i : closedHits (F '' S) n) : dist (F (x i)) (F (z (input i))) ≤ (B : ℝ) * side n := by
    have hin : dist (x i) (z (input i)) ≤ side n :=
      closedCube_dist (cube_subset_closed (mem_cube_iff.mpr rfl))
        (cube_subset_closed (hzc (input i)))
    exact (hF.dist_le_mul _ (hx i) _ (hz (input i))).trans
      (mul_le_mul hB hin dist_nonneg (Nat.cast_nonneg _))
  let center (i : closedHits (F '' S) n) := indexOf n (F (z (input i)))
  have hOffset (i : closedHits (F '' S) n) := index_offset (hxF i) (hout i)
  let code (i : closedHits (F '' S) n) : hits S n × (Fin D → Fin (2 * B + 3)) :=
    (input i, offsetCode B i.val (center i) (hOffset i))
  have hinj : Function.Injective code := by
    intro i j he
    have hp : input i = input j := congrArg Prod.fst he
    have hc : center i = center j := congrArg (fun k => indexOf n (F (z k))) hp
    apply Subtype.ext
    funext l
    have eq := congrArg (fun v => (v.2 l).val) he
    change (i.val l - center i l + (B : ℤ) + 1).toNat =
      (j.val l - center j l + (B : ℤ) + 1).toNat at eq
    have hi := hOffset i l
    have hj := hOffset j l
    change -(B : ℤ) - 1 ≤ i.val l - center i l ∧ i.val l - center i l ≤ (B : ℤ) + 1 at hi
    change -(B : ℤ) - 1 ≤ j.val l - center j l ∧ j.val l - center j l ≤ (B : ℤ) + 1 at hj
    rw [← hc] at hj eq
    omega
  let _ := (hits_finite hS n).fintype
  have : Finite (closedHits (F '' S) n) := Finite.of_injective code hinj
  let _ := Fintype.ofFinite (closedHits (F '' S) n)
  refine ⟨Set.toFinite _, ?_⟩
  simpa [Set.ncard, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective code hinj

private theorem upper_growth {d : ℕ} {E : Set (Space (d + 1))}
    (hE : Bornology.IsBounded E) (hcover : coveredFrontier E) :
    ∃ C : ℕ, ∀ n : ℕ, gap E n ≤ C * (2 ^ n) ^ d := by
  classical
  obtain ⟨m, S, F, K, hcharts, hcov⟩ := hcover
  choose A hA using fun j => hits_growth (hcharts j).1
  have hB' (j : Fin m) : ∃ B : ℕ, (K j : ℝ) ≤ B := by
    obtain ⟨B, h⟩ := exists_nat_gt (K j : ℝ)
    exact ⟨B, h.le⟩
  choose B hB using hB'
  let C (j : Fin m) := A j * (2 * B j + 3) ^ (d + 1)
  refine ⟨∑ j, C j, fun n => ?_⟩
  let T (j : Fin m) := closedHits (F j '' S j) n
  have hT (j : Fin m) := chart_count (hcharts j).1 (hcharts j).2 (hB j) n
  have hsub : closedHits (frontier E) n ⊆ ⋃ j, T j := by
    rintro i ⟨x, hx, he⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov he)
    exact mem_iUnion.mpr ⟨j, x, hx, hj⟩
  calc
    gap E n ≤ (closedHits (frontier E) n).ncard := (general_bounds hE n).2.1
    _ ≤ (⋃ j, T j).ncard := Set.ncard_le_ncard hsub (finite_iUnion fun j => (hT j).1)
    _ ≤ ∑ j, (T j).ncard := Set.ncard_iUnion_le_of_fintype T
    _ ≤ ∑ j, C j * (2 ^ n) ^ d := by
      apply Finset.sum_le_sum
      intro j _
      calc
        (T j).ncard ≤ (hits (S j) n).ncard * (2 * B j + 3) ^ (d + 1) := (hT j).2
        _ ≤ (A j * (2 ^ n) ^ d) * (2 * B j + 3) ^ (d + 1) :=
          Nat.mul_le_mul_right _ (hA j n)
        _ = _ := by unfold C; ring
    _ = _ := (Finset.sum_mul ..).symm

private theorem box_of_interior {d : ℕ} {S : Set (Space d)} (hS : (interior S).Nonempty) :
    ∃ (k : ℕ) (i : Index d), cube k i ⊆ S := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hs : ∀ᶠ k : ℕ in atTop, side k < r :=
    side_tendsto.eventually (gt_mem_nhds hr)
  obtain ⟨k, hk⟩ := hs.exists
  refine ⟨k, indexOf k x, fun y hy => hb ?_⟩
  have hx' : x ∈ cube k (indexOf k x) := mem_cube_iff.mpr rfl
  exact (closedCube_dist (cube_subset_closed hy) (cube_subset_closed hx')).trans_lt hk

private theorem surface_growth {d : ℕ} {E : Set (Space (d + 1))} (hE : IsCompact E)
    (hproj : (interior (project '' E)).Nonempty) (hcov : coveredFrontier E) :
    surfaceOrder E := by
  obtain ⟨k, i, hi⟩ := box_of_interior (S := project '' E) hproj
  obtain ⟨C, hC⟩ := upper_growth hE.isBounded hcov
  have hS : Bornology.IsBounded (project '' E) :=
    (hE.image (continuous_pi fun j : Fin d => continuous_apply j.succ)).isBounded
  refine ⟨((2 : ℝ) ^ (k * d))⁻¹, C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop k] with l hl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  constructor
  · have hbox := projection_box_count (S := project '' E) hS hi n
    have hproj' := projection_lower (E := E) hE ((k : ℤ) + n)
    have h : ((2 : ℕ) ^ n) ^ d ≤ gap E ((k : ℤ) + n) := hbox.trans hproj'
    have hr : (2 : ℝ) ^ (n * d) ≤ (gap E (↑k + ↑n) : ℝ) := by
      rw [pow_mul]
      exact_mod_cast h
    rw [Nat.add_mul, pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, Nat.cast_add]
    exact hr
  · rw [pow_mul]
    exact_mod_cast hC (k + n)

private theorem disk_closed : IsClosed unitDisk := by
  apply isClosed_le
  · fun_prop
  · exact continuous_const

private theorem disk_compact : IsCompact unitDisk := by
  apply Metric.isCompact_of_isClosed_isBounded disk_closed
  refine Metric.isBounded_closedBall.subset (show unitDisk ⊆ Metric.closedBall 0 1 from ?_)
  intro x hx
  change x 0 ^ 2 + x 1 ^ 2 ≤ 1 at hx
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro j
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
  have hsq : x j ^ 2 ≤ 1 := by
    fin_cases j
    · change x 0 ^ 2 ≤ 1
      linarith [sq_nonneg (x 1)]
    · change x 1 ^ 2 ≤ 1
      linarith [sq_nonneg (x 0)]
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
  exact hsq

private theorem disk_projection : (interior (project '' unitDisk)).Nonempty := by
  refine ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩)⟩
  intro u hu
  refine ⟨Fin.cons 0 u, ?_, rfl⟩
  change (0 : ℝ) ^ 2 + (u 0) ^ 2 ≤ 1
  rw [Metric.mem_ball] at hu
  have hdist := (dist_pi_le_iff (r := 1) zero_le_one).mp hu.le 0
  have hAbs : |u 0| ≤ 1 := by simpa [Real.dist_eq] using hdist
  have hsq := (sq_le_sq₀ (abs_nonneg (u 0)) zero_le_one).mpr hAbs
  simpa [sq_abs] using hsq

private noncomputable def polar (t : Space 1) : Space 2 :=
  ![Real.cos (t 0), Real.sin (t 0)]

private theorem disk_frontier_cover : coveredFrontier unitDisk := by
  let S : Set (Space 1) := Metric.closedBall 0 Real.pi
  refine ⟨1, fun _ => S, fun _ => polar, fun _ => 1, ?_, ?_⟩
  · intro _
    refine ⟨Metric.isBounded_closedBall, ?_⟩
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a _ b _
    have hab := (dist_pi_le_iff dist_nonneg).mp (le_rfl : dist a b ≤ dist a b) 0
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro j
    fin_cases j
    · change dist (Real.cos (a 0)) (Real.cos (b 0)) ≤ dist a b
      refine le_trans ?_ hab
      simpa only [NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul (a 0) (b 0)
    · change dist (Real.sin (a 0)) (Real.sin (b 0)) ≤ dist a b
      refine le_trans ?_ hab
      simpa only [NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul (a 0) (b 0)
  · intro x hx
    have hle : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := disk_closed.frontier_subset hx
    have he : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      apply le_antisymm hle
      by_contra! hlt
      have ho : IsOpen {x : Space 2 | x 0 ^ 2 + x 1 ^ 2 < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      have hsub : {x : Space 2 | x 0 ^ 2 + x 1 ^ 2 < 1} ⊆ unitDisk :=
        fun y h => (show y 0 ^ 2 + y 1 ^ 2 ≤ 1 from le_of_lt h)
      have hi : x ∈ interior unitDisk := interior_maximal hsub ho hlt
      exact hx.2 hi
    let z : ℂ := ⟨x 0, x 1⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      change Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = 1
      rw [he, Real.sqrt_one]
    have hz0 : z ≠ 0 := by
      intro h
      simp [h] at hz
    let t : Space 1 := fun _ => Complex.arg z
    have ht : t ∈ S := by
      change dist t 0 ≤ Real.pi
      apply (dist_pi_le_iff Real.pi_pos.le).2
      intro j
      simp only [t, Pi.zero_apply, Real.dist_eq, sub_zero, abs_le]
      exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
    have hp : polar t = x := by
      funext j
      fin_cases j
      · change Real.cos (Complex.arg z) = x 0
        rw [Complex.cos_arg hz0, hz, div_one]
      · change Real.sin (Complex.arg z) = x 1
        rw [Complex.sin_arg, hz, div_one]
    exact mem_iUnion.mpr ⟨0, t, ht, hp⟩

end OMA.P_mo_129276_c3

open OMA.S_mo_129276_c3 OMA.P_mo_129276_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_129276_c3.main :=
  ⟨fun _ _ hE => ⟨general_bounds hE, normalized_limit hE⟩,
    fun _ _ hE => ⟨projection_lower hE, surface_growth hE⟩,
    surface_growth disk_compact disk_projection disk_frontier_cover⟩
