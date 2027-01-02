import OMAStatements.S_mse_1141526_c2

open OMA.S_mse_1141526_c2

private theorem finiteCases (G : Type) [Group G] [Finite G] :
    IsHyperbolicGroup G ∧ IsCAT0Group G := by
  classical
  letI := Fintype.ofFinite G
  constructor
  · let S : Finset G := Finset.univ
    let B : ℝ := (Finset.univ.sup (wordLength S) : ℕ)
    have bounds (g h : G) : 0 ≤ wordDist S g h ∧ wordDist S g h ≤ B := by
      unfold wordDist
      exact ⟨Nat.cast_nonneg _, by unfold B; exact_mod_cast
        (Finset.le_sup (f := wordLength S) (Finset.mem_univ (g⁻¹ * h)))⟩
    have lo (w x y : G) : -B / 2 ≤ gromovProduct S w x y := by
      unfold gromovProduct
      linarith [(bounds x w).1, (bounds y w).1, (bounds x y).2]
    have hi (w x y : G) : gromovProduct S w x y ≤ B := by
      unfold gromovProduct
      linarith [(bounds x w).2, (bounds y w).2, (bounds x y).1]
    refine ⟨S, ?_, 2 * B, fun w x y z => ?_⟩
    · simp [S]
    · have hB := (bounds w w).1.trans (bounds w w).2
      linarith [min_le_left (gromovProduct S w x z) (gromovProduct S w y z),
        hi w x z, lo w x y]
  · let act : MulAction G PUnit :=
      { smul := fun _ _ => PUnit.unit
        one_smul := fun x => Subsingleton.elim _ _
        mul_smul := fun _ _ _ => rfl }
    refine ⟨PUnit, inferInstance, act, ⟨inferInstance, ?_⟩, ?_, ?_, ?_⟩
    · intro x y
      refine ⟨PUnit.unit, fun z => ?_⟩
      cases x
      cases y
      cases z
      simp
    · intro g
      apply Isometry.of_dist_eq
      intro x y
      cases x
      cases y
      rfl
    · exact fun _ => ⟨1, zero_lt_one, Set.toFinite _⟩
    · exact ⟨{PUnit.unit}, isCompact_singleton, fun x => ⟨1, by cases x; rfl⟩⟩

private def generator : Multiplicative ℤ := Multiplicative.ofAdd 1

private def generators : Finset (Multiplicative ℤ) := {generator}

private theorem generatorWord (g : Multiplicative ℤ) :
    ∃ l : List (Multiplicative ℤ), l.length = g.toAdd.natAbs ∧
      (∀ s ∈ l, s ∈ generators ∨ s⁻¹ ∈ generators) ∧ l.prod = g := by
  have product (s : Multiplicative ℤ) (n : ℕ) :
      (List.replicate n s).prod.toAdd = (n : ℤ) * s.toAdd := by
    induction n with
    | zero => simp [List.replicate]
    | succ n ih =>
      rw [List.replicate_succ, List.prod_cons]
      change s.toAdd + (List.replicate n s).prod.toAdd = (↑(n + 1) : ℤ) * s.toAdd
      rw [ih]
      push_cast
      ring
  cases g using Int.rec with
  | ofNat n =>
    refine ⟨List.replicate n generator, by rw [List.length_replicate]; rfl, ?_, ?_⟩
    · intro s hs
      have h := List.eq_of_mem_replicate hs
      simp [h, generators]
    · change (List.replicate n generator).prod.toAdd = (n : ℤ)
      rw [product]
      simp [generator]
  | negSucc n =>
    refine ⟨List.replicate (n + 1) generator⁻¹, by rw [List.length_replicate]; rfl, ?_, ?_⟩
    · intro s hs
      have h := List.eq_of_mem_replicate hs
      simp [h, generators]
    · change (List.replicate (n + 1) generator⁻¹).prod.toAdd = Int.negSucc n
      rw [product]
      change (↑(n + 1) : ℤ) * (-1) = Int.negSucc n
      omega

private theorem length_eq (g : Multiplicative ℤ) :
    wordLength generators g = g.toAdd.natAbs := by
  have bound (l : List (Multiplicative ℤ))
      (hl : ∀ s ∈ l, s ∈ generators ∨ s⁻¹ ∈ generators) :
      l.prod.toAdd.natAbs ≤ l.length := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons s l ih =>
      have hs : s.toAdd.natAbs = 1 := by
        rcases hl s (by simp) with h | h
        · rw [generators, Finset.mem_singleton] at h
          rw [h]
          rfl
        · rw [generators, Finset.mem_singleton, inv_eq_iff_eq_inv] at h
          rw [h]
          rfl
      have ht := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      change (s.toAdd + l.prod.toAdd).natAbs ≤ l.length + 1
      have := Int.natAbs_add_le s.toAdd l.prod.toAdd
      omega
  refine le_antisymm (Nat.sInf_le (generatorWord g)) (le_csInf ?_ ?_)
  · exact ⟨g.toAdd.natAbs, generatorWord g⟩
  rintro n ⟨l, rfl, hl, rfl⟩
  exact bound l hl

private theorem cyclicHyperbolic : IsHyperbolicGroup (Multiplicative ℤ) := by
  refine ⟨generators, top_unique (fun g _ => ?_), 0, ?_⟩
  · obtain ⟨l, _, hs, rfl⟩ := generatorWord g
    refine Subgroup.list_prod_mem _ fun s h => ?_
    rcases hs s h with h | h
    · exact Subgroup.subset_closure h
    · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure h)
  · have distance (g h : Multiplicative ℤ) :
        wordDist generators g h = |(h.toAdd : ℝ) - g.toAdd| := by
      rw [wordDist, length_eq]
      change (↑((-g.toAdd + h.toAdd).natAbs) : ℝ) = _
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, Int.cast_neg]
      congr 1
      ring
    intro w x y z
    simp only [gromovProduct, distance, sub_zero, abs_eq_max_neg, max_def, min_def]
    split_ifs <;> linarith

private theorem cyclicCAT : IsCAT0Group (Multiplicative ℤ) := by
  let act : MulAction (Multiplicative ℤ) ℝ :=
    { smul := fun g x => (g.toAdd : ℝ) + x
      one_smul := by
        intro x
        change (↑(0 : ℤ) : ℝ) + x = x
        simp
      mul_smul := by
        intro g h x
        change (↑(g.toAdd + h.toAdd) : ℝ) + x = ↑g.toAdd + (↑h.toAdd + x)
        push_cast
        ring }
  refine ⟨ℝ, inferInstance, act, ⟨inferInstance, ?_⟩, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨(x + y) / 2, fun z => le_of_eq ?_⟩
    simp only [Real.dist_eq, sq_abs]
    ring
  · intro g
    apply Isometry.of_dist_eq
    intro x y
    change dist ((g.toAdd : ℝ) + x) ((g.toAdd : ℝ) + y) = dist x y
    simp [Real.dist_eq]
  · intro x
    have finiteSet : ({g : Multiplicative ℤ | -2 ≤ g.toAdd ∧ g.toAdd ≤ 2}).Finite :=
      (Set.finite_Icc (-2 : ℤ) 2).preimage Multiplicative.toAdd.injective.injOn
    refine ⟨1, zero_lt_one, finiteSet.subset ?_⟩
    rintro g ⟨y, hy, hgy⟩
    change -2 ≤ g.toAdd ∧ g.toAdd ≤ 2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    change dist ((g.toAdd : ℝ) + y) x < 1 at hgy
    rw [Real.dist_eq, abs_lt] at hgy
    have low : (-2 : ℝ) ≤ ↑g.toAdd := by linarith [hy.1, hgy.1]
    have high : (g.toAdd : ℝ) ≤ 2 := by linarith [hy.2, hgy.2]
    exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩
  · refine ⟨Set.Icc 0 1, isCompact_Icc, fun x => ⟨Multiplicative.ofAdd (-⌊x⌋), ?_⟩⟩
    change 0 ≤ (↑(-⌊x⌋) : ℝ) + x ∧ (↑(-⌊x⌋) : ℝ) + x ≤ 1
    push_cast
    exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩

theorem OMA.solution : type_of% @OMA.S_mse_1141526_c2.main :=
  ⟨finiteCases, cyclicHyperbolic, cyclicCAT⟩
