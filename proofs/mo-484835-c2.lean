import OMAStatements.S_mo_484835_c2

open OMA.S_mo_484835_c2 Set
open scoped Pointwise


private theorem extendRep {X : Type} (r : Setoid X) (f : ℕ → X)
    (hf : Function.Injective (fun n => Quotient.mk r (f n))) :
    ∃ T, IsTransversal r T ∧ range f ⊆ T := by
  classical
  let g (q : Quotient r) : X :=
    if h : ∃ n, Quotient.mk r (f n) = q then f h.choose else q.out
  have hg (q) : Quotient.mk r (g q) = q := by
    unfold g
    split
    next h => exact h.choose_spec
    next => exact Quotient.out_eq q
  refine ⟨range g, ?_, ?_⟩
  · intro x
    refine ⟨g (Quotient.mk r x), ⟨mem_range_self _, Quotient.exact (hg _).symm⟩, ?_⟩
    rintro y ⟨⟨q, rfl⟩, h⟩
    exact congrArg g ((hg q).symm.trans (Quotient.sound h).symm)
  · rintro _ ⟨n, rfl⟩
    refine ⟨Quotient.mk r (f n), ?_⟩
    unfold g
    split
    next h => exact congrArg f (hf h.choose_spec)
    next h => exact (h ⟨n, rfl⟩).elim

private theorem weak {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (r : Setoid X)
    (h : ∀ U : Set X, IsOpen U → U.Nonempty →
      {q : Quotient r | ∃ x ∈ U, Quotient.mk r x = q}.Infinite) :
    WeaklyDense r := by
  classical
  by_cases hx : Nonempty X
  · letI : Nonempty X := hx
    obtain ⟨B, hc, hz, hb⟩ := TopologicalSpace.exists_countable_basis X
    obtain ⟨x₀⟩ := hx
    have hB : B.Nonempty := by
      obtain ⟨W, hW, _, _⟩ := hb.exists_subset_of_mem_open (mem_univ x₀) isOpen_univ
      exact ⟨W, hW⟩
    obtain ⟨U, rfl⟩ := hc.exists_eq_range hB
    have hU (n : ℕ) : IsOpen (U n) ∧ (U n).Nonempty :=
      ⟨hb.isOpen (mem_range_self _), nonempty_iff_ne_empty.mpr
        (fun he => hz (he ▸ mem_range_self n))⟩
    have hchoose (n : ℕ) (p : Fin n → X) :
        ∃ x ∈ U n, ∀ i, Quotient.mk r x ≠ Quotient.mk r (p i) := by
      obtain ⟨q, ⟨x, hx, rfl⟩, hq⟩ :=
        (h _ (hU n).1 (hU n).2).exists_notMem_finite (finite_range (fun i => Quotient.mk r (p i)))
      exact ⟨x, hx, fun i he => hq ⟨i, he.symm⟩⟩
    let f : ℕ → X := Nat.strongRec fun n p => (hchoose n (fun i => p i i.isLt)).choose
    have hf (n) : f n ∈ U n ∧ ∀ m < n, Quotient.mk r (f n) ≠ Quotient.mk r (f m) := by
      unfold f
      rw [Nat.strongRec_eq]
      exact ⟨(hchoose n _).choose_spec.1, fun m hm => (hchoose n _).choose_spec.2 ⟨m, hm⟩⟩
    obtain ⟨T, hT, hsub⟩ := extendRep r f (fun i j he => by
      rcases lt_trichotomy i j with hij | hij | hij
      · exact ((hf j).2 i hij he.symm).elim
      · exact hij
      · exact ((hf i).2 j hij he).elim)
    refine ⟨T, hT, dense_iff_inter_open.mpr ?_⟩
    intro V hV hVne
    obtain ⟨x, hxV⟩ := hVne
    obtain ⟨W, ⟨n, rfl⟩, _, hWV⟩ := hb.exists_subset_of_mem_open hxV hV
    exact ⟨f n, hWV (hf n).1, hsub (mem_range_self _)⟩
  · exact ⟨∅, fun x => (hx ⟨x⟩).elim, fun x => (hx ⟨x⟩).elim⟩

private noncomputable def repEquiv {X : Type} (r : Setoid X) {T : Set X}
    (hT : IsTransversal r T) : T ≃ Quotient r := by
  refine Equiv.ofBijective (fun x => Quotient.mk r x.val) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨z, hz, hu⟩ := hT x
    exact Subtype.ext ((hu _ ⟨x.property, r.refl _⟩).trans
      (hu _ ⟨y.property, Quotient.exact h⟩).symm)
  · intro q
    obtain ⟨y, hy, _⟩ := hT q.out
    exact ⟨⟨y, hy.1⟩, (Quotient.sound hy.2).symm.trans (Quotient.out_eq q)⟩

private theorem anyRep {X : Type} (r : Setoid X) : ∃ T, IsTransversal r T := by
  refine ⟨range (Quotient.out : Quotient r → X), fun x => ?_⟩
  refine ⟨(Quotient.mk r x).out, ⟨mem_range_self _, Quotient.exact (Quotient.out_eq _).symm⟩, ?_⟩
  rintro y ⟨⟨q, rfl⟩, hq⟩
  exact congrArg Quotient.out ((Quotient.out_eq q).symm.trans (Quotient.sound hq).symm)

private theorem cof {X : Type} [TopologicalSpace X] [Infinite X] (r : Setoid X)
    (ht : HasCofiniteTopology X) :
    (StronglyDense r ↔ Infinite (Quotient r)) ∧ (WeaklyDense r ↔ Infinite (Quotient r)) := by
  have hd (T : Set X) : Dense T ↔ T.Infinite := by
    refine ⟨fun h hf => ?_, fun hi => ?_⟩
    · have he := h.closure_eq
      rw [(ht T).2 (Or.inr hf) |>.closure_eq] at he
      exact infinite_univ (he ▸ hf)
    · rw [dense_iff_closure_eq]
      exact ((ht (closure T)).1 isClosed_closure).resolve_right
        fun hf => hi (hf.subset subset_closure)
  have he (T : Set X) (hT : IsTransversal r T) : Dense T ↔ Infinite (Quotient r) :=
    (hd T).trans (infinite_coe_iff.symm.trans (Equiv.infinite_iff (repEquiv r hT)))
  obtain ⟨T, hT⟩ := anyRep r
  exact ⟨⟨fun h => (he T hT).1 (h T hT), fun h V hV => (he V hV).2 h⟩,
    ⟨fun ⟨V, hV, hdV⟩ => (he V hV).1 hdV, fun h => ⟨T, hT, (he T hT).2 h⟩⟩⟩

private def cr : Setoid Circle where
  r a b := ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ a ^ m = b ^ n
  iseqv := ⟨fun a => ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩,
    fun ⟨m, n, hm, hn, h⟩ => ⟨n, m, hn, hm, h.symm⟩, by
      rintro a b c ⟨m, n, hm, hn, hab⟩ ⟨p, q, hp, hq, hbc⟩
      exact ⟨m*p, q*n, mul_ne_zero hm hp, mul_ne_zero hq hn, by
        rw [zpow_mul, hab, zpow_mul, ← zpow_mul b, mul_comm n p, zpow_mul, hbc]⟩⟩

private theorem circleFiber (a : Circle) (n : ℤ) (hn : n ≠ 0) :
    {b : Circle | b ^ n = a}.Finite := by
  have H (k : ℕ) (hk : k ≠ 0) (c : Circle) : {b : Circle | b ^ k = c}.Finite := by
    classical
    have hpoly := Finset.finite_toSet (Polynomial.X ^ k - Polynomial.C (c : ℂ)).roots.toFinset
    apply (hpoly.preimage Circle.coe_injective.injOn).subset
    intro b hb
    change b ^ k = c at hb
    have hne : (Polynomial.X ^ k - Polynomial.C (c : ℂ)) ≠ 0 := by
      intro h
      have h' := congrArg (fun p : Polynomial ℂ => p.coeff k) h
      simpa [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C, hk] using h'
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_C]
    exact sub_eq_zero.mpr (by simpa using congrArg (fun z : Circle => (z : ℂ)) hb)
  cases n with
  | ofNat k => exact H k (fun h => hn (by simp [h])) a
  | negSucc k =>
    exact (H (k+1) (by omega) a⁻¹).subset fun b hb =>
      (inv_eq_iff_eq_inv.mp (show (b ^ (k+1 : ℕ))⁻¹ = a from hb))

private theorem circleCount (a : Circle) : {b : Circle | cr a b}.Countable := by
  apply (countable_iUnion fun m : ℤ => countable_iUnion fun n : {n : ℤ // n ≠ 0} =>
    (circleFiber (a ^ m) n n.property).countable).mono
  rintro b ⟨m, n, _, hn, h⟩
  exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨⟨n, hn⟩, h.symm⟩⟩

set_option maxHeartbeats 800000 in
private theorem circleOpen (U : Set Circle) (hU : IsOpen U) (hn : U.Nonempty) :
    ¬ U.Countable := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨t, rfl⟩ := Circle.exp_surjective x
  have hpre : IsOpen (Circle.exp ⁻¹' U) := hU.preimage Circle.exp.continuous
  obtain ⟨a, b, ht, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hpre.mem_nhds hx)
  let d : ℝ := min (t - a) (min (b - t) (Real.pi / 2))
  have hd : 0 < d := lt_min (sub_pos.mpr ht.1) (lt_min (sub_pos.mpr ht.2) (by positivity))
  have hda : d ≤ t - a := min_le_left _ _
  have hdb : d ≤ b - t := (min_le_right _ _).trans (min_le_left _ _)
  have hdp : d ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let e := orderIsoIooNegOneOne ℝ
  let f (y : ℝ) := t + d * (e y : ℝ)
  have hf (y : ℝ) : f y ∈ Ioo (t - d) (t + d) := by
    have hy := (e y).property
    exact ⟨by dsimp [f]; nlinarith [hy.1], by dsimp [f]; nlinarith [hy.2]⟩
  intro hc
  let g (y : ℝ) : U := ⟨Circle.exp (f y), hsub
    ⟨by linarith [(hf y).1], by linarith [(hf y).2]⟩⟩
  letI : Countable U := hc
  have hg : Function.Injective g := by
    intro y z he
    have he' : Circle.exp (f y) = Circle.exp (f z) := congrArg Subtype.val he
    have ht' := Circle.exp_injOn_Icc (a := t-d) (b := t+d)
      (by linarith [Real.pi_pos]) (Ioo_subset_Icc_self (hf y)) (Ioo_subset_Icc_self (hf z)) he'
    exact e.injective (Subtype.ext (mul_left_cancel₀ hd.ne' (add_left_cancel ht')))
  exact not_countable_univ (Set.countable_univ_iff.mpr hg.countable)

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_484835_c2.main := by
  classical
  refine ⟨by intro X _ _; exact weak, by intro X _ _; exact cof, ⟨cr, fun _ _ => Iff.rfl, weak cr ?_, ?_⟩, ?_⟩
  · intro U hU hne hfin
    have hc : U.Countable := by
      refine (hfin.countable.biUnion fun q _ => circleCount q.out).mono ?_
      intro x hx
      exact mem_iUnion₂.mpr ⟨Quotient.mk cr x, ⟨x, hx, rfl⟩,
        (show cr ((Quotient.mk cr x).out) x from Quotient.exact (Quotient.out_eq (Quotient.mk cr x)))⟩
    exact circleOpen U hU hne hc
  · intro hs
    let V : Set Circle := {z | 0 ≤ (z : ℂ).re}
    have hV (x : Circle) : ∃ y ∈ V, cr x y := by
      by_cases hx : x ∈ V
      · exact ⟨x, hx, cr.refl x⟩
      · refine ⟨-x, ?_, 2, 2, by norm_num, by norm_num, ?_⟩
        · change ¬ 0 ≤ (x : ℂ).re at hx
          simpa [V] using (le_of_not_ge hx)
        · simp [sq]
    let f (q : Quotient cr) := (hV q.out).choose
    have hf (q) : Quotient.mk cr (f q) = q :=
      (Quotient.sound (hV q.out).choose_spec.2).symm.trans (Quotient.out_eq q)
    have ht : IsTransversal cr (range f) := by
      intro x
      refine ⟨f (Quotient.mk cr x), ⟨mem_range_self _, Quotient.exact (hf _).symm⟩, ?_⟩
      rintro y ⟨⟨q, rfl⟩, hq⟩
      exact congrArg f ((hf q).symm.trans (Quotient.sound hq).symm)
    have hclosed : IsClosed V := isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val)
    have hm : (-1 : Circle) ∉ V := by norm_num [V]
    have hsubset : range f ⊆ V := range_subset_iff.mpr fun q => (hV q.out).choose_spec.1
    have hmem : (-1 : Circle) ∈ closure (range f) := (hs _ ht) _
    exact hm (closure_minimal hsubset hclosed hmem)
  · let r : Setoid ℚ := ⟨fun a b => ∃ k : ℤ, a - b = 2 * k,
      fun a => ⟨0, by simp⟩,
      fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩,
      fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k+l, by push_cast; linarith⟩⟩
    refine ⟨r, fun _ _ => Iff.rfl, fun τ ht => ?_⟩
    letI := τ
    apply ((cof r ht).1).2
    apply Infinite.of_injective (fun n : ℕ => Quotient.mk r (1 / (n + 1 : ℚ)))
    intro a b hab
    have hr : r (1 / (a + 1 : ℚ)) (1 / (b + 1 : ℚ)) := Quotient.exact hab
    obtain ⟨k, hk⟩ := hr
    change (1 : ℚ) / (a + 1) - 1 / (b + 1) = 2 * (k : ℚ) at hk
    have hbounds (n : ℕ) : 0 < (1 : ℚ) / (n + 1) ∧ (1 : ℚ) / (n + 1) ≤ 1 := by
      constructor
      · positivity
      · exact (div_le_iff₀ (by positivity)).2 (by simp)
    have hz : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · have hh : (k : ℚ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        linarith [(hbounds a).1, (hbounds b).2]
      · exact h
      · have hh : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        linarith [(hbounds a).2, (hbounds b).1]
    rw [hz] at hk
    have he : (1 : ℚ) / (a + 1) = 1 / (b + 1) := by push_cast at hk; linarith
    have h := inv_injective (by simpa [one_div] using he : ((a : ℚ) + 1)⁻¹ = ((b : ℚ) + 1)⁻¹)
    exact_mod_cast (add_right_cancel h)
