import OMAStatements.S_mo_463724_c2

open OMA.S_mo_463724_c2 Set Filter Topology
open scoped ContDiff

private def sections : Sections := fun _ _ _ U f => ContDiffOn ℝ ∞ f U

private theorem bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U) : 
    ∀ f g : E → ℝ, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
    ∀ p ∈ U, 0 < f p → ∃ n : ℕ, ∀ᶠ q in 𝓝 p, g q < (n : ℝ) * f q := by
  intro f g hf hg p hp hfp
  obtain ⟨n, hn⟩ := exists_nat_gt (g p / f p)
  refine ⟨n, ContinuousAt.eventually_lt ?_ ?_ ((div_lt_iff₀ hfp).mp hn)⟩
  · exact (hg.continuousOn p hp).continuousAt (hU.mem_nhds hp)
  · exact continuousAt_const.mul ((hf.continuousOn p hp).continuousAt (hU.mem_nhds hp))

private theorem arch : ArchField sections := by
  intro E _ _ U hU
  change (∀ f, ContDiffOn ℝ ∞ f U ↔ _) ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, bounds U hU, ?_⟩
  · intro f
    constructor
    · intro hf p hp
      exact ⟨U, hU, hp, Subset.rfl, f, hf, fun _ _ => rfl⟩
    · intro hf p hp
      obtain ⟨V, hV, hpV, hVU, g, hg, he⟩ := hf p hp
      exact ((hg.congr he).contDiffAt (hV.mem_nhds hpV)).contDiffWithinAt
  · exact fun f hf => hf.continuousOn
  · exact fun f hf B _ _ V hV a ha hs => hf.comp hs ha
  · exact fun c => contDiffOn_const
  · exact fun f g hf hg => ⟨hf.sub hg, hf.mul hg⟩
  · exact fun f hf h => hf.inv h
  · intro f hf p hp
    obtain ⟨n, hn⟩ := exists_nat_gt |f p|
    refine ⟨n, ?_⟩
    exact (((hf.continuousOn p hp).continuousAt (hU.mem_nhds hp)).abs).eventually_lt continuousAt_const hn

private theorem estimates {B E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (E × ℝ)} (hS : IsOpen S) {d : E × ℝ → ℝ}
    (hd : ContDiffOn ℝ ∞ d S) {y : B → E × ℝ} {e : B → ℝ} {p : B}
    (hy : ContinuousAt y p) (he : ContinuousAt e p) (hp : y p ∈ S) (hepos : 0 < e p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, ∀ h : ℝ, |h| < δ →
      |d ((y q).1, (y q).2 + h) - d (y q)| < e q ∧
      (h ≠ 0 → |(d ((y q).1, (y q).2 + h) - d (y q)) / h -
        fderiv ℝ d (y q) (0, 1)| < e q) := by
  let v : E × ℝ := (0, 1)
  let L : (E × ℝ) →L[ℝ] ℝ := fderiv ℝ d (y p)
  let k := e p / 4
  have hk : 0 < k := by dsimp [k]; positivity
  have hc := (hd.continuousOn (y p) hp).continuousAt (hS.mem_nhds hp)
  have hl : ContinuousAt (fderiv ℝ d) (y p) :=
    ((hd.fderiv_of_isOpen hS (by simp) :
      ContDiffOn ℝ 0 (fderiv ℝ d) S).continuousOn (y p) hp).continuousAt (hS.mem_nhds hp)
  have hle : ContinuousAt (fun z => fderiv ℝ d z v) (y p) :=
    hl.clm_apply continuousAt_const
  have hb : ∀ᶠ z in 𝓝 (y p),
      z ∈ S ∧ |d z - d (y p)| < k ∧ |fderiv ℝ d z v - L v| < k := by
    filter_upwards [hS.mem_nhds hp,
      (hc.sub continuousAt_const).abs.eventually_lt continuousAt_const
        (show |d (y p) - d (y p)| < k by simpa using hk),
      (hle.sub continuousAt_const).abs.eventually_lt continuousAt_const
        (show |fderiv ℝ d (y p) v - L v| < k by simpa [L] using hk)] with z hz h₁ h₂
    exact ⟨hz, h₁, h₂⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hb
  have hr2 : 0 < r / 2 := by positivity
  refine ⟨r / 2, hr2, ?_⟩
  have hn : ∀ᶠ q in 𝓝 p, y q ∈ Metric.ball (y p) (r / 2) :=
    hy (Metric.ball_mem_nhds _ hr2)
  have hke : ∀ᶠ q in 𝓝 p, 2 * k < e q :=
    continuousAt_const.eventually_lt he (by dsimp [k]; linarith)
  filter_upwards [hn, hke] with q hq heq h hh
  have hb' : ∀ t : ℝ, |t| ≤ |h| →
      ((y q).1, (y q).2 + t) ∈ Metric.ball (y p) r := by
    intro t ht
    rw [Metric.mem_ball] at hq ⊢
    have hdist : dist ((y q).1, (y q).2 + t) (y q) = |t| := by
      rw [Prod.dist_eq]
      simp [Real.dist_eq]
    linarith [dist_triangle (((y q).1), (y q).2 + t) (y q) (y p)]
  have h₀ := hball (hb' 0 (by simp))
  simp only [add_zero, Prod.eta] at h₀
  have h₁ := hball (hb' h le_rfl)
  refine ⟨?_, ?_⟩
  · have htri := abs_sub_le (d ((y q).1, (y q).2 + h)) (d (y p)) (d (y q))
    rw [abs_sub_comm (d (y p)) (d (y q))] at htri
    linarith [h₀.2.1, h₁.2.1]
  · intro hh0
    let φ : ℝ → ℝ := fun t => d ((y q).1, (y q).2 + t)
    have hf : ∀ t, |t| ≤ |h| → HasDerivAt φ
        (fderiv ℝ d ((y q).1, (y q).2 + t) v) t := by
      intro t ht
      have hm := (hball (hb' t ht)).1
      have hd' := ((hd.differentiableOn (by simp)) _ hm).differentiableAt (hS.mem_nhds hm)
      have hadd : HasDerivAt (fun s : ℝ => (y q).2 + s) 1 t := by
        exact (hasDerivAt_const_add_iff (y q).2).mpr (hasDerivAt_id' t)
      exact hd'.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (y q).1).prodMk hadd)
    obtain ⟨t, ht, hmean⟩ : ∃ t, |t| ≤ |h| ∧
        (φ h - φ 0) / h = fderiv ℝ d ((y q).1, (y q).2 + t) v := by
      have aux : ∀ a b : ℝ, a < b → (∀ t ∈ Icc a b, |t| ≤ |h|) →
          ∃ t, |t| ≤ |h| ∧
            deriv φ t = (φ b - φ a) / (b - a) := by
        intro a b hab hbound
        obtain ⟨t, ht, hm⟩ := exists_deriv_eq_slope φ hab
          (fun t ht => (hf t (hbound t ht)).continuousAt.continuousWithinAt)
          (fun t ht => (hf t (hbound t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
        exact ⟨t, hbound t (Ioo_subset_Icc_self ht), hm⟩
      rcases lt_or_gt_of_ne hh0 with hhneg | hhpos
      · obtain ⟨t, ht, hm⟩ := aux h 0 hhneg (fun t ht => by
          rw [abs_of_nonpos ht.2, abs_of_neg hhneg]; linarith [ht.1])
        refine ⟨t, ht, ?_⟩
        rw [← (hf t ht).deriv, hm, zero_sub, div_neg, ← neg_div, neg_sub]
      · obtain ⟨t, ht, hm⟩ := aux 0 h hhpos (fun t ht => by
          rw [abs_of_nonneg ht.1, abs_of_pos hhpos]; exact ht.2)
        exact ⟨t, ht, by simpa [(hf t ht).deriv] using hm.symm⟩
    simp only [φ, add_zero, Prod.eta] at hmean
    rw [hmean]
    have ht' := (hball (hb' t ht)).2.2
    have hq' := h₀.2.2
    have htri := abs_sub_le (fderiv ℝ d ((y q).1, (y q).2 + t) v) (L v)
      (fderiv ℝ d (y q) v)
    change |fderiv ℝ d ((y q).1, (y q).2 + t) v - fderiv ℝ d (y q) v| < e q
    rw [abs_sub_comm (L v)] at htri
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_463724_c2.main := by
  refine ⟨sections, arch, ?_⟩
  intro E _ _ U hU F hF
  let S : Set (E × ℝ) := U ×ˢ univ
  have hS : IsOpen S := hU.prod isOpen_univ
  have hfst : MapsTo Prod.fst S U := fun _ hp => hp.1
  obtain ⟨hbase, hnat⟩ := hF (E × ℝ) S hS Prod.fst Prod.snd hfst
    contDiff_fst.contDiffOn contDiff_snd.contDiffOn
  constructor
  · intro ⟨p, hp⟩ habs
    have he := habs (E × ℝ) S hS Prod.fst Prod.snd hfst
      contDiff_fst.contDiffOn contDiff_snd.contDiffOn
    let a : ℝ → E × ℝ := fun t => (p, t)
    have ha : ContDiff ℝ ∞ a := contDiff_const.prodMk contDiff_id
    have hm : MapsTo a univ S := fun _ _ => ⟨hp, mem_univ _⟩
    have hs : ContDiffOn ℝ ∞ (fun t : ℝ => |t|) univ :=
      ((hbase : ContDiffOn ℝ ∞ _ S).comp ha.contDiffOn hm).congr
        (fun t ht => (he (hm ht)).symm)
    have hd := (hs.differentiableOn (by simp) 0 (mem_univ _)).differentiableAt
      (Filter.univ_mem : (univ : Set ℝ) ∈ 𝓝 0)
    exact not_differentiableAt_abs_zero hd
  · let D : ℕ → E × ℝ → ℝ := Nat.rec (F (E × ℝ) S Prod.fst Prod.snd)
      (fun _ d z => fderiv ℝ d z (0, 1))
    have hD : ∀ n, ContDiffOn ℝ ∞ (D n) S := by
      intro n
      induction n with
      | zero => exact hbase
      | succ n ih =>
        exact (ih.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const
    refine ⟨D, ?_⟩
    intro B _ _ V hV a x ha hsa hx
    let y : B → E × ℝ := fun q => (a q, x q)
    have hy : ContDiffOn ℝ ∞ y V := hsa.prodMk hx
    have hm : MapsTo y V S := fun _ hq => ⟨ha hq, mem_univ _⟩
    refine ⟨(hnat B V hV y hm hy a x (fun _ _ => rfl) (fun _ _ => rfl)), ?_⟩
    intro n
    refine ⟨(hD n).comp hy hm, ?_⟩
    intro ε hε p hp hep
    exact estimates hS (hD n)
      ((hy.continuousOn p hp).continuousAt (hV.mem_nhds hp))
      (((hε : ContDiffOn ℝ ∞ ε V).continuousOn p hp).continuousAt (hV.mem_nhds hp))
      (hm hp) hep
