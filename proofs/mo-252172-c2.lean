import OMAStatements.S_mo_252172_c2

open OMA.S_mo_252172_c2
open Filter
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_252172_c2.main := by
  intro V _ _ _ D H u E μ hsym hu htotal hcont htop
  classical
  have heig : {k | ∃ x ∈ D k, x ≠ 0 ∧ H k x = (μ : ℂ) • x} =
      ⋃ n, {k | E n k = μ} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hx0, hHx⟩
      by_contra hn
      apply hx0
      apply htotal k x
      intro n
      have h := hsym k (u n k) (hu n k).1 x hx
      rw [(hu n k).2.2, hHx, inner_smul_left, inner_smul_right] at h
      simp only [Complex.conj_ofReal] at h
      have hne : (E n k : ℂ) - (μ : ℂ) ≠ 0 := by
        intro hz
        exact hn ⟨n, Complex.ofReal_injective (sub_eq_zero.mp hz)⟩
      apply (mul_eq_zero.mp _).resolve_left hne
      rw [sub_mul, h, sub_self]
    · rintro ⟨n, hn⟩
      refine ⟨u n k, (hu n k).1, ?_, ?_⟩
      · intro hz
        have h := (hu n k).2.1
        rw [hz, norm_zero] at h
        exact zero_ne_one h
      · rw [← hn]
        exact (hu n k).2.2
  have hinter : ∀ n, Interface (E n) μ ⊆ {k | E n k = μ} := by
    intro n k hk
    have hl : closure {p | E n p < μ} ⊆ {p | E n p ≤ μ} :=
      closure_minimal (fun p hp => show E n p ≤ μ from le_of_lt hp) (isClosed_le (hcont n) continuous_const)
    have hr : closure {p | μ < E n p} ⊆ {p | μ ≤ E n p} :=
      closure_minimal (fun p hp => show μ ≤ E n p from le_of_lt hp) (isClosed_le continuous_const (hcont n))
    exact le_antisymm (hl hk.1) (hr hk.2)
  refine ⟨heig, ?_, hinter, ?_⟩
  · rintro n ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    constructor
    · have hc : IsPreconnected (Set.range (E n)) := by
        rw [← Set.image_univ]
        exact isPreconnected_univ.image (E n) (hcont n).continuousOn
      exact hc.ordConnected.out (Set.mem_range_self p) (Set.mem_range_self q)
        ⟨hp.le, hq.le⟩
    · rintro ⟨R, hR⟩
      have hpR := (hR p n hp.ne).mp hp
      obtain ⟨m, hm⟩ := (eventually_atTop.1 ((tendsto_atTop.1 (htop p)) (μ + 1)))
      have hm' : μ < E m p := lt_of_lt_of_le (lt_add_one μ) (hm m le_rfl)
      exact hm'.not_gt ((hR p m hm'.ne.symm).mpr hpR)
  · intro hall
    rw [heig]
    ext k
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨n, hn⟩
      have hk := hall n k hn
      have hnonempty : ∀ s : Set Momentum, k ∈ closure s → s.Nonempty := by
        intro s hs
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hs
        exact hs
      exact ⟨⟨n, hnonempty _ hk.1, hnonempty _ hk.2⟩, hk⟩
    · rintro ⟨n, hn⟩
      exact ⟨n.val, hinter n.val hn⟩
