import OMAStatements.S_mo_157564_c2

open OMA.S_mo_157564_c2 Filter Topology

private theorem small (a : ℕ → ℂ) (R : ℝ) (h : Hyp a R) :
    Tendsto (fun i => ‖a i‖ * R ^ i) atTop (𝓝 0) := by
  obtain ⟨z, hz, ⟨w, hw⟩, _⟩ := h.2.2.2
  have he (n : ℕ) : sums a (Equiv.refl ℕ) z (n+1) -
      sums a (Equiv.refl ℕ) z n = a n * z ^ n := by
    simp [sums, Finset.sum_range_succ]
  have ht := (hw.comp (tendsto_add_atTop_nat 1)).sub hw
  simp only [Function.comp_apply, he, sub_self] at ht
  simpa [norm_mul, norm_pow, hz] using ht.norm

private noncomputable def cut (p : ℕ → OnePoint ℕ) (H K j : ℕ) : OnePoint ℕ :=
  if j < H then (p j).elim OnePoint.infty (fun i => if i < K then ↑i else OnePoint.infty) else OnePoint.infty

private theorem cuterr (a : ℕ → ℂ) (R : ℝ) (p : ℕ → OnePoint ℕ)
    (z : ℂ) (hz : ‖z‖ = R) (H K t : ℕ) (ht : t ≤ H) (b : ℝ)
    (hb : 0 ≤ b) (hk : ∀ i ≥ K, ‖a i‖ * R ^ i ≤ b) :
    dist (poly a (cut p H K) z t) (poly a p z t) ≤ (t : ℝ) * b := by
  rw [dist_eq_norm, poly, poly, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range t, ‖(cut p H K j).elim 0 (fun i => a i * z ^ i) -
        (p j).elim 0 (fun i => a i * z ^ i)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range t, b := by
      apply Finset.sum_le_sum
      intro j hj
      have hjH := lt_of_lt_of_le (Finset.mem_range.mp hj) ht
      by_cases hp : p j = OnePoint.infty
      · simpa [cut, hjH, hp] using hb
      · obtain ⟨i, hi'⟩ := OnePoint.ne_infty_iff_exists.mp hp
        have hp := hi'.symm
        by_cases hi : i < K
        · simpa [cut, hjH, hp, hi] using hb
        · simpa [cut, hjH, hp, hi, norm_mul, norm_pow, hz] using hk i (by omega)
    _ = _ := by simp [nsmul_eq_mul]

private theorem point_cont (a : ℕ → ℂ) (R : ℝ) (h : Hyp a R)
    (z : ℂ) (hz : ‖z‖ = R) :
    Continuous (fun x : OnePoint ℕ => x.elim 0 (fun i => a i * z ^ i)) := by
  apply (OnePoint.continuous_iff_from_nat _).mpr
  change Tendsto (fun i => a i * z ^ i) atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [norm_mul, norm_pow, hz] using small a R h

private theorem poly_cont (a : ℕ → ℂ) (R : ℝ) (h : Hyp a R)
    (z : ℂ) (hz : ‖z‖ = R) (t : ℕ) :
    Continuous (fun p : ℕ → OnePoint ℕ => poly a p z t) := by
  exact continuous_finset_sum _ (fun j _ => (point_cont a R h z hz).comp (continuous_apply j))

private theorem closed_test (a : ℕ → ℂ) (R : ℝ) (h : Hyp a R) (g : ℂ → ℂ)
    (q : Test) (hq : q.valid R) :
    IsClosed {p : ℕ → OnePoint ℕ | q.passes a g p} := by
  cases q with
  | useTerm i t =>
    have hc (j : ℕ) : IsClosed {p : ℕ → OnePoint ℕ | p j = ↑i} := by
      change IsClosed ((fun p : ℕ → OnePoint ℕ => p j) ⁻¹' {(↑i : OnePoint ℕ)})
      exact isClosed_singleton.preimage (continuous_apply j)
    convert isClosed_biUnion_finset (s := Finset.range t) (fun j _ => hc j) using 1
    ext p
    simp [Test.passes, Finset.mem_range]
  | near z ε t => exact isClosed_le ((poly_cont a R h z hq.1 t).dist continuous_const) continuous_const
  | gap z ε s t => exact isClosed_le continuous_const ((poly_cont a R h z hq.1 s).dist (poly_cont a R h z hq.1 t))

private theorem closed_repeat :
    IsClosed {p : ℕ → OnePoint ℕ | NoRepeat p} := by
  simp only [NoRepeat, Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k => ?_
  by_cases e : j = k
  · simp [e]
  · have hc (l : ℕ) : IsClosed {p : ℕ → OnePoint ℕ | p l ≠ ↑i} :=
      by
        have ho : IsOpen ({(↑i : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
          rw [← Set.image_singleton]
          exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)
        change IsClosed ((fun p : ℕ → OnePoint ℕ => p l) ⁻¹' ({(↑i : OnePoint ℕ)}ᶜ))
        exact ho.isClosed_compl.preimage (continuous_apply l)
    convert (hc j).union (hc k) using 1
    ext p
    simp [e, imp_iff_not_or]

private theorem get_matching (a : ℕ → ℂ) (R : ℝ) (h : Hyp a R) (g : ℂ → ℂ)
    (C : Set Test) (hv : ∀ q ∈ C, q.valid R)
    (hf : ∀ F : Finset Test, ↑F ⊆ C → ∀ K,
      (∀ q ∈ F, q.cutoff a R K) → Feasible a g F K) :
    ∃ p, NoRepeat p ∧ ∀ q ∈ C, q.passes a g p := by
  classical
  have hk (q : Test) (hq : q ∈ C) : ∃ K, ∀ L ≥ K, q.cutoff a R L := by
    cases q with
    | useTerm i t => exact ⟨i+1, fun L hL => by simpa [Test.cutoff] using (show i < L by omega)⟩
    | near z ε t =>
      have hb : 0 < ε / (4 * (((Test.near z ε t).horizon : ℝ) + 1)) :=
        div_pos (hv _ hq).2 (by positivity)
      obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp (small a R h)).2 _ hb)
      exact ⟨K, fun L hL i hi => (hK i (hL.trans hi)).le⟩
    | gap z ε s t =>
      have hb : 0 < ε / (4 * (((Test.gap z ε s t).horizon : ℝ) + 1)) :=
        div_pos (hv _ hq).2 (by positivity)
      obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp (small a R h)).2 _ hb)
      exact ⟨K, fun L hL i hi => (hK i (hL.trans hi)).le⟩
  let S (q : C) : Set (ℕ → OnePoint ℕ) := {p | NoRepeat p ∧ q.val.passes a g p}
  by_cases he : Nonempty C
  · have hs (q : C) : IsClosed (S q) := closed_repeat.inter (closed_test a R h g q (hv q q.property))
    have hfin (F : Finset C) : (⋂ q ∈ F, S q).Nonempty := by
      let G : Finset Test := F.image Subtype.val
      have hg : ↑G ⊆ C := by
        intro q hq
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
        exact r.property
      let f (q : C) : ℕ := (hk q q.property).choose
      obtain ⟨p, hp, _, hpass⟩ := hf G hg (F.sup f) (by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        exact (hk r r.property).choose_spec _ (Finset.le_sup (f := f) hr))
      exact ⟨p, Set.mem_iInter₂.mpr fun q hq => ⟨hp, hpass q (Finset.mem_image_of_mem _ hq)⟩⟩
    obtain ⟨p, hp⟩ := CompactSpace.iInter_nonempty hs hfin
    exact ⟨p, (Set.mem_iInter.mp hp (Classical.choice he)).1,
      fun q hq => (Set.mem_iInter.mp hp ⟨q,hq⟩).2⟩
  · exact ⟨fun _ => OnePoint.infty, by simp [NoRepeat], fun q hq => (he ⟨⟨q,hq⟩⟩).elim⟩

private theorem enumerate (a : ℕ → ℂ) (p : ℕ → OnePoint ℕ) (hp : NoRepeat p)
    (hu : ∀ i : ℕ, ∃ j, p j = ↑i) :
    ∃ σ : ℕ ≃ ℕ, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      (∀ z t, poly a p z t = sums a σ z (f t)) ∧ Function.Surjective f := by
  classical
  let j (i : ℕ) := (hu i).choose
  have hj (i : ℕ) : p (j i) = ↑i := (hu i).choose_spec
  have hji : Function.Injective j := by
    intro i k e
    exact OnePoint.coe_injective ((hj i).symm.trans (e ▸ hj k))
  let A : Set ℕ := Set.range j
  have hA : A.Infinite := Set.infinite_range_of_injective hji
  letI := hA.to_subtype
  let e := Nat.Subtype.orderIsoOfNat A
  let σ : ℕ ≃ ℕ := e.toEquiv.trans (Equiv.ofInjective j hji).symm
  let f (t : ℕ) := ((Finset.range t).filter (· ∈ A)).card
  have hcount (t : ℕ) : (Finset.range (f t)).map e.toOrderEmbedding.toEmbedding =
      ((Finset.range t).filter (· ∈ A)).attach.map
        ⟨fun (x : ↥((Finset.range t).filter (· ∈ A))) => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
          fun _ _ h => Subtype.ext (congrArg (fun x : A => (x : ℕ)) h)⟩ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hx
      apply Finset.mem_map.mpr
      have ht : (e n : ℕ) < t := by
        by_contra! hh
        have hsub : ((Finset.range t).filter (· ∈ A)) ⊆
            (Finset.range n).map ⟨fun k => (e k : ℕ), fun _ _ h => e.injective (Subtype.ext h)⟩ := by
          intro k hk
          obtain ⟨hk', hkA⟩ := Finset.mem_filter.mp hk
          refine Finset.mem_map.mpr ⟨e.symm ⟨k,hkA⟩, Finset.mem_range.mpr ?_, ?_⟩
          · apply e.lt_iff_lt.mp
            rw [e.apply_symm_apply]
            exact (Finset.mem_range.mp hk').trans_le hh
          · exact congrArg (fun x : A => (x : ℕ)) (e.apply_symm_apply ⟨k,hkA⟩)
        have := Finset.card_le_card hsub
        simp at this
        exact (not_lt_of_ge this) (Finset.mem_range.mp hn)
      exact ⟨⟨e n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, (e n).property⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    · simp [f]
  have hf (t : ℕ) (n : ℕ) : n < f t ↔ (e n : ℕ) < t := by
    have hm : n < f t ↔ e n ∈ (Finset.range (f t)).map e.toOrderEmbedding.toEmbedding := by
      simp
    rw [hm, hcount]
    constructor
    · intro h
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h
      have hx' : (x : ℕ) = (e n : ℕ) := congrArg (fun x : A => (x : ℕ)) hx
      exact hx' ▸ Finset.mem_range.mp (Finset.mem_filter.mp x.property).1
    · intro h
      exact Finset.mem_map.mpr ⟨⟨e n, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr h, (e n).property⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hft : Tendsto f atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    exact eventually_atTop.mpr ⟨(e n : ℕ)+1, fun t ht => ((hf t n).mpr (by omega)).le⟩
  have hfs : Function.Surjective f := by
    intro n
    refine ⟨e n, le_antisymm (by exact Nat.le_of_not_gt fun h => (lt_irrefl _) ((hf _ _).mp h)) ?_⟩
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (hf _ n).mpr (e.strictMono (Nat.lt_succ_self n))
  refine ⟨σ, f, hft, ?_, hfs⟩
  intro z t
  have hval (x : A) : p x = (↑((Equiv.ofInjective j hji).symm x) : OnePoint ℕ) := by
    have hx : j ((Equiv.ofInjective j hji).symm x) = (x : ℕ) :=
      congrArg (fun y : A => (y : ℕ)) ((Equiv.ofInjective j hji).apply_symm_apply x)
    exact hx ▸ hj _
  have hout (k : ℕ) (hk : k ∉ A) : p k = OnePoint.infty := by
    by_contra hn
    obtain ⟨i, hi⟩ := OnePoint.ne_infty_iff_exists.mp hn
    exact hk ⟨i, hp i (j i) k (hj i) hi.symm⟩
  rw [poly, sums, ← Finset.sum_filter_of_ne (p := fun k => k ∈ A) (fun k _ hk => by
    by_contra hn
    exact hk (by simp [hout k hn]))]
  let w (x : A) := a ((Equiv.ofInjective j hji).symm x) * z ^ ((Equiv.ofInjective j hji).symm x)
  have hh := congrArg (fun s : Finset A => ∑ x ∈ s, w x) (hcount t)
  simp only [Finset.sum_map] at hh
  rw [← Finset.sum_attach]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hh.symm
  have hx := hval ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
  change (p x).elim 0 (fun i => a i * z ^ i) = w ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
  rw [hx]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_157564_c2.main := by
  classical
  intro a R h D hD g
  constructor
  · rintro ⟨σ, hc, hd⟩
    let p (j : ℕ) : OnePoint ℕ := ↑(σ j)
    have he (z : ℂ) (t : ℕ) : poly a p z t = sums a σ z t := by simp [poly, p, sums]
    let C : Set Test := {q | q.valid R ∧ match q with
      | .useTerm i t => ∃ j < t, p j = ↑i
      | .near z ε t => dist (sums a σ z t) (g z) ≤ ε / 2
      | .gap z ε s t => 2 * ε ≤ dist (sums a σ z s) (sums a σ z t)}
    refine ⟨C, fun q hq => hq.1, ?_, ?_, ?_, ?_⟩
    · exact fun i => ⟨σ.symm i + 1, trivial, σ.symm i, Nat.lt_succ_self _, by simp [p]⟩
    · intro z hz ε hε
      filter_upwards [Metric.tendsto_atTop.mp (hc z hz) (ε/2) (by positivity) |> eventually_atTop.mpr] with t ht
      exact ⟨⟨hD hz, hε⟩, ht.le⟩
    · intro z hz hn
      have hb : ¬ CauchySeq (sums a σ z) := fun hh => hd z hz hn (cauchySeq_tendsto_of_complete hh)
      rw [Metric.cauchySeq_iff] at hb
      push_neg at hb
      obtain ⟨δ, hδ, hbad⟩ := hb
      refine ⟨δ/2, by positivity, fun N => ?_⟩
      obtain ⟨s, hs, t, ht, hh⟩ := hbad N
      exact ⟨s, hs, t, ht, ⟨hz, by positivity⟩, by linarith⟩
    · intro F hF K hk
      let H := F.sup Test.horizon
      refine ⟨cut p H K, ?_, ?_, ?_⟩
      · intro i j k hj hk'
        have aux (l : ℕ) (hl : cut p H K l = ↑i) : σ l = i := by
          by_cases hh : l < H <;> by_cases hi : σ l < K <;> simpa [cut, p, hh, hi] using hl
        exact σ.injective ((aux j hj).trans (aux k hk').symm)
      · intro j i hj
        by_cases hh : j < H <;> by_cases hi : σ j < K
        · have e : σ j = i := by simpa [cut, p, hh, hi] using hj
          exact ⟨hh, e ▸ hi⟩
        all_goals simp [cut, p, hh, hi] at hj
      · intro q hq
        have hH : q.horizon ≤ H := Finset.le_sup hq
        have hv := hF hq
        have hh := hk q hq
        cases q with
        | useTerm i t =>
          obtain ⟨j,hjt,hji⟩ := hv.2
          have hjH : j < H := hjt.trans_le hH
          refine ⟨j, hjt, ?_⟩
          change cut p H K j = _
          unfold cut
          rw [if_pos hjH, hji]
          have hi : i < K := hh
          simp [hi]
        | near z ε t =>
          have hε := hv.1.2
          have herr := cuterr a R p z hv.1.1 H K t hH _ (by positivity) hh
          rw [he] at herr
          have hb : (t : ℝ) * (ε / (4 * ((t : ℝ) + 1))) ≤ ε / 4 := by
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith
          exact (dist_triangle _ (sums a σ z t) _).trans (by dsimp [Test.horizon] at herr; linarith [hv.2])
        | gap z ε s t =>
          have hε := hv.1.2
          have hs := cuterr a R p z hv.1.1 H K s ((le_max_left _ _).trans hH) _ (by positivity) hh
          have ht := cuterr a R p z hv.1.1 H K t ((le_max_right _ _).trans hH) _ (by positivity) hh
          rw [he] at hs ht
          have hb (n : ℕ) (hn : n ≤ max s t) :
              (n : ℝ) * (ε / (4 * ((max s t : ℕ) + 1 : ℝ))) ≤ ε / 4 := by
            have hn' : (n : ℝ) ≤ (max s t : ℕ) := by exact_mod_cast hn
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hn')]
          have h1 := dist_triangle (sums a σ z s) (poly a (cut p H K) z s) (sums a σ z t)
          have h2 := dist_triangle (poly a (cut p H K) z s) (poly a (cut p H K) z t) (sums a σ z t)
          rw [dist_comm (poly a (cut p H K) z s) (sums a σ z s)] at hs
          change ε ≤ _
          dsimp [Test.horizon] at hs ht
          linarith [hv.2, hb s (le_max_left s t), hb t (le_max_right s t)]
  · rintro ⟨C, hv, hu, hc, hd, hf⟩
    obtain ⟨p, hp, hpass⟩ := get_matching a R h g C hv hf
    obtain ⟨σ, f, hft, he, hfs⟩ := enumerate a p hp (fun (i : ℕ) => by
      obtain ⟨t, ht⟩ := hu i
      obtain ⟨j, _, hj⟩ := hpass _ ht
      exact ⟨j,hj⟩)
    refine ⟨σ, ?_, ?_⟩
    · intro z hz
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hc z hz (ε/2) (by positivity))
      refine ⟨(Finset.range N).sup f + 1, fun n hn => ?_⟩
      obtain ⟨t,rfl⟩ := hfs n
      have ht : N ≤ t := by
        by_contra! hh
        have := Finset.le_sup (f := f) (Finset.mem_range.mpr hh)
        omega
      have hh : dist (poly a p z t) (g z) ≤ ε/2 := hpass _ (hN t ht)
      rw [he] at hh
      linarith
    · intro z hz hn ⟨w, hw⟩
      obtain ⟨ε,hε,hgap⟩ := hd z hz hn
      have ht : Tendsto (poly a p z) atTop (𝓝 w) := by
        have hh := hw.comp hft
        change Tendsto (fun t => sums a σ z (f t)) atTop (𝓝 w) at hh
        exact (show (fun t => sums a σ z (f t)) = poly a p z from funext fun t => (he z t).symm) ▸ hh
      obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (ε/2) (by positivity)
      obtain ⟨s,hs,t,ht',hg⟩ := hgap N
      have hh : ε ≤ dist (poly a p z s) (poly a p z t) := hpass _ hg
      have hh' := dist_triangle (poly a p z s) w (poly a p z t)
      rw [dist_comm w] at hh'
      linarith [hN s hs, hN t ht']
