import OMAStatements.S_mo_323880_c3

/-!
Proof of the necessary and sufficient C³ compatibility characterization for the
1D Dirichlet wave equation on `[0, 1] × [0, T]`.

The homogeneous d'Alembert splitting (`free_dalembert`, using `A`, `B`, and
antiderivative symmetry via `is_const_of_deriv_eq_zero`) adapts the pattern from
`mo-323880-c2` to `ContDiff ℝ 3` odd periodic extensions; the necessary
direction, cubic boundary corrector, C² Hestenes time extension, odd/even C³
gluing, and Duhamel C³ regularity proof are developed here.
-/

open scoped ContDiff
open Set

namespace OMA.P_mo_323880_c3

/-!
Part 1: Necessary direction
-/

private lemma eqOn_of_continuousOn_closure {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {U S : Set α}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hUS : U ⊆ S) (hSU : S ⊆ closure U) (heq : EqOn f g U) : EqOn f g S := by
  intro x hx
  have h1 : Filter.Tendsto f (nhdsWithin x U) (nhds (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x hUS)
  have h2 : Filter.Tendsto g (nhdsWithin x U) (nhds (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x hUS)
  have h1' : Filter.Tendsto g (nhdsWithin x U) (nhds (f x)) :=
    h1.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq)
  have : (nhdsWithin x U).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hSU hx)
  exact tendsto_nhds_unique h1' h2

private lemma uniqueDiffOn_rect {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) :=
  (uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc hT)

private lemma hasDerivWithinAt_fst {T : ℝ} {v : ℝ × ℝ → ℝ}
    (hv : DifferentiableOn ℝ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T))
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun y => v (y, t))
      (fderivWithin ℝ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) (x, t) (1, 0))
      (Icc (0 : ℝ) 1) x := by
  have h1 : HasDerivWithinAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) (Icc (0 : ℝ) 1) x :=
    (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ t)
  have h2 : HasFDerivWithinAt v
      (fderivWithin ℝ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) (x, t))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) (x, t) :=
    (hv (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  exact h2.comp_hasDerivWithinAt x h1 (fun y hy => Set.mk_mem_prod hy ht)

private lemma hasDerivWithinAt_snd {T : ℝ} {v : ℝ × ℝ → ℝ}
    (hv : DifferentiableOn ℝ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T))
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun r => v (x, r))
      (fderivWithin ℝ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) (x, t) (0, 1))
      (Icc (0 : ℝ) T) t := by
  have h1 : HasDerivWithinAt (fun r : ℝ => (x, r)) ((0 : ℝ), (1 : ℝ)) (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_const t _ x).prodMk (hasDerivWithinAt_id t _)
  have h2 : HasFDerivWithinAt v
      (fderivWithin ℝ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) (x, t))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) (x, t) :=
    (hv (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  exact h2.comp_hasDerivWithinAt t h1 (fun r hr => Set.mk_mem_prod hx hr)

private lemma contDiffOn_dir {T : ℝ} (hT : 0 < T) {n : ℕ} {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ (n + 1 : ℕ) v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T))
    (e : ℝ × ℝ) :
    ContDiffOn ℝ (n : ℕ)
      (fun z => fderivWithin ℝ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) z e)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) := by
  have hfd : ContDiffOn ℝ (n : ℕ)
      (fderivWithin ℝ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) :=
    hv.fderivWithin (uniqueDiffOn_rect hT) (by norm_cast)
  exact ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.of_le le_top).comp_contDiffOn hfd

private lemma contDiffOn_dir_infty {T : ℝ} (hT : 0 < T) {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T))
    (e : ℝ × ℝ) :
    ContDiffOn ℝ ∞
      (fun z => fderivWithin ℝ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) z e)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) := by
  have hfd : ContDiffOn ℝ ∞
      (fderivWithin ℝ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) :=
    hv.fderivWithin (uniqueDiffOn_rect hT) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp_contDiffOn hfd

theorem necessary {ρ E T : ℝ} (hT : 0 < T)
    {p q : ℝ → ℝ} {f u : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 1 ×ˢ Icc 0 T))
    (hu : ContDiffOn ℝ 3 u (Icc 0 1 ×ˢ Icc 0 T))
    (hbd : ∀ t ∈ Icc (0 : ℝ) T, u (0, t) = 0 ∧ u (1, t) = 0)
    (hic : ∀ x ∈ Icc (0 : ℝ) 1, u (x, 0) = p x ∧
      derivWithin (fun t => u (x, t)) (Icc 0 T) 0 = q x)
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
      ρ * deriv (deriv (fun r => u (x, r))) t -
      E * deriv (deriv (fun y => u (y, t))) x = f (x, t)) :
    ∀ a : ℝ, a = 0 ∨ a = 1 →
      q a = 0 ∧
      E * derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1) a + f (a, 0) = 0 ∧
      E * derivWithin (derivWithin q (Icc 0 1)) (Icc 0 1) a +
        derivWithin (fun t => f (a, t)) (Icc 0 T) 0 = 0 := by
  set Sx : Set ℝ := Icc 0 1
  set St : Set ℝ := Icc 0 T
  set S : Set (ℝ × ℝ) := Sx ×ˢ St
  have hUSx : UniqueDiffOn ℝ Sx := uniqueDiffOn_Icc (by norm_num)
  have hUSt : UniqueDiffOn ℝ St := uniqueDiffOn_Icc hT
  let ux : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ u S z (1, 0)
  let ut : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ u S z (0, 1)
  let uxx : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ ux S z (1, 0)
  let utt : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ ut S z (0, 1)
  let utx : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ ut S z (1, 0)
  let uxt : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ ux S z (0, 1)
  let uxxt : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ uxx S z (0, 1)
  let uttt : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ utt S z (0, 1)
  let utxx : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ utx S z (1, 0)
  let ft : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ f S z (0, 1)
  have hux : ContDiffOn ℝ 2 ux S := contDiffOn_dir hT (by exact_mod_cast hu) (1, 0)
  have hut : ContDiffOn ℝ 2 ut S := contDiffOn_dir hT (by exact_mod_cast hu) (0, 1)
  have huxx : ContDiffOn ℝ 1 uxx S := contDiffOn_dir hT (by exact_mod_cast hux) (1, 0)
  have hutt : ContDiffOn ℝ 1 utt S := contDiffOn_dir hT (by exact_mod_cast hut) (0, 1)
  have hutx : ContDiffOn ℝ 1 utx S := contDiffOn_dir hT (by exact_mod_cast hut) (1, 0)
  have huxxt : ContinuousOn uxxt S := (contDiffOn_dir hT (by exact_mod_cast huxx) (0, 1)).continuousOn
  have huttt : ContinuousOn uttt S := (contDiffOn_dir hT (by exact_mod_cast hutt) (0, 1)).continuousOn
  have hutxx : ContinuousOn utxx S := (contDiffOn_dir hT (by exact_mod_cast hutx) (1, 0)).continuousOn
  have hdu : DifferentiableOn ℝ u S := hu.differentiableOn (by norm_num)
  have hdux : DifferentiableOn ℝ ux S := hux.differentiableOn (by norm_num)
  have hdut : DifferentiableOn ℝ ut S := hut.differentiableOn (by norm_num)
  have hduxx : DifferentiableOn ℝ uxx S := huxx.differentiableOn (by norm_num)
  have hdutt : DifferentiableOn ℝ utt S := hutt.differentiableOn (by norm_num)
  have hdutx : DifferentiableOn ℝ utx S := hutx.differentiableOn (by norm_num)
  have hdf : DifferentiableOn ℝ f S := hf.differentiableOn (by simp)
  have eq_ux : ∀ x ∈ Sx, ∀ t ∈ St, derivWithin (fun y => u (y, t)) Sx x = ux (x, t) :=
    fun x hx t ht => (hasDerivWithinAt_fst hdu hx ht).derivWithin (hUSx x hx)
  have eq_ut : ∀ x ∈ Sx, ∀ t ∈ St, derivWithin (fun r => u (x, r)) St t = ut (x, t) :=
    fun x hx t ht => (hasDerivWithinAt_snd hdu hx ht).derivWithin (hUSt t ht)
  have eq_uxx : ∀ x ∈ Sx, ∀ t ∈ St, derivWithin (fun y => ux (y, t)) Sx x = uxx (x, t) :=
    fun x hx t ht => (hasDerivWithinAt_fst hdux hx ht).derivWithin (hUSx x hx)
  have eq_utt : ∀ x ∈ Sx, ∀ t ∈ St, derivWithin (fun r => ut (x, r)) St t = utt (x, t) :=
    fun x hx t ht => (hasDerivWithinAt_snd hdut hx ht).derivWithin (hUSt t ht)
  have eq_utx : ∀ x ∈ Sx, ∀ t ∈ St, derivWithin (fun y => ut (y, t)) Sx x = utx (x, t) :=
    fun x hx t ht => (hasDerivWithinAt_fst hdut hx ht).derivWithin (hUSx x hx)
  have eq_utxx : ∀ x ∈ Sx, ∀ t ∈ St, derivWithin (fun y => utx (y, t)) Sx x = utxx (x, t) :=
    fun x hx t ht => (hasDerivWithinAt_fst hdutx hx ht).derivWithin (hUSx x hx)
  have eq_uttt : ∀ x ∈ Sx, ∀ t ∈ St, derivWithin (fun r => utt (x, r)) St t = uttt (x, t) :=
    fun x hx t ht => (hasDerivWithinAt_snd hdutt hx ht).derivWithin (hUSt t ht)
  have eq_ft : ∀ x ∈ Sx, ∀ t ∈ St, derivWithin (fun r => f (x, r)) St t = ft (x, t) :=
    fun x hx t ht => (hasDerivWithinAt_snd hdf hx ht).derivWithin (hUSt t ht)
  let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 T
  have hUSub : U ⊆ S := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hUcl : S ⊆ closure U := by
    rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_Ioo hT.ne]
  have hpdeU : ∀ z ∈ U, ρ * utt z - E * uxx z = f z := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hxS : x ∈ Sx := Ioo_subset_Icc_self hx
    have htS : t ∈ St := Ioo_subset_Icc_self ht
    have hdt : ∀ r ∈ Ioo (0 : ℝ) T, deriv (fun s => u (x, s)) r = ut (x, r) := fun r hr => by
      have := hasDerivWithinAt_snd hdu hxS (Ioo_subset_Icc_self hr)
      exact (this.hasDerivAt (Icc_mem_nhds hr.1 hr.2)).deriv
    have hdtt : deriv (deriv (fun s => u (x, s))) t = utt (x, t) := by
      have hev : deriv (fun s => u (x, s)) =ᶠ[nhds t] fun s => ut (x, s) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hdt
      rw [hev.deriv_eq]
      exact ((hasDerivWithinAt_snd hdut hxS htS).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
    have hdx : ∀ y ∈ Ioo (0 : ℝ) 1, deriv (fun w => u (w, t)) y = ux (y, t) := fun y hy => by
      have := hasDerivWithinAt_fst hdu (Ioo_subset_Icc_self hy) htS
      exact (this.hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv
    have hdxx : deriv (deriv (fun w => u (w, t))) x = uxx (x, t) := by
      have hev : deriv (fun w => u (w, t)) =ᶠ[nhds x] fun w => ux (w, t) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hdx
      rw [hev.deriv_eq]
      exact ((hasDerivWithinAt_fst hdux hxS htS).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
    rw [← hdtt, ← hdxx]
    exact hpde x hx t ht
  have hpdeS : ∀ z ∈ S, ρ * utt z - E * uxx z = f z := by
    have hcont1 : ContinuousOn (fun z => ρ * utt z - E * uxx z) S :=
      (continuousOn_const.mul hutt.continuousOn).sub (continuousOn_const.mul huxx.continuousOn)
    intro z hz
    exact (eqOn_of_continuousOn_closure hcont1 hf.continuousOn hUSub hUcl hpdeU) hz
  have hsym1 : ∀ z ∈ U, uxt z = utx z := by
    intro z hz
    have hUopen : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have hSnhds : S ∈ nhds z := Filter.mem_of_superset (hUopen.mem_nhds hz) hUSub
    have huC2 : ContDiffAt ℝ 2 u z := (hu.contDiffAt hSnhds).of_le (by norm_num)
    have hsym := huC2.isSymmSndFDerivAt (by norm_num)
    have hfd_eq : fderivWithin ℝ u S =ᶠ[nhds z] fderiv ℝ u :=
      Filter.eventually_of_mem (hUopen.mem_nhds hz) fun w hw =>
        fderivWithin_of_mem_nhds (Filter.mem_of_superset (hUopen.mem_nhds hw) hUSub)
    have hux_eq : ux =ᶠ[nhds z] fun w => fderiv ℝ u w (1, 0) :=
      hfd_eq.mono fun w hw => by simp [ux, hw]
    have hut_eq : ut =ᶠ[nhds z] fun w => fderiv ℝ u w (0, 1) :=
      hfd_eq.mono fun w hw => by simp [ut, hw]
    have h1 : uxt z = fderiv ℝ (fderiv ℝ u) z (0, 1) (1, 0) := by
      simp only [uxt]
      rw [fderivWithin_of_mem_nhds hSnhds, hux_eq.fderiv_eq]
      have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
        (huC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      have := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp z hd.hasFDerivAt
      simpa [Function.comp_def] using congrArg (fun L => L (0, 1)) this.fderiv
    have h2 : utx z = fderiv ℝ (fderiv ℝ u) z (1, 0) (0, 1) := by
      simp only [utx]
      rw [fderivWithin_of_mem_nhds hSnhds, hut_eq.fderiv_eq]
      have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
        (huC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      have := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp z hd.hasFDerivAt
      simpa [Function.comp_def] using congrArg (fun L => L (1, 0)) this.fderiv
    rw [h1, h2, hsym.eq]
  have hsym2 : ∀ z ∈ U, uxxt z = utxx z := by
    intro z hz
    have hUopen : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have hSnhds : S ∈ nhds z := Filter.mem_of_superset (hUopen.mem_nhds hz) hUSub
    have huxC2 : ContDiffAt ℝ 2 ux z := hux.contDiffAt hSnhds
    have hsym := huxC2.isSymmSndFDerivAt (by norm_num)
    have hfd_eq : fderivWithin ℝ ux S =ᶠ[nhds z] fderiv ℝ ux :=
      Filter.eventually_of_mem (hUopen.mem_nhds hz) fun w hw =>
        fderivWithin_of_mem_nhds (Filter.mem_of_superset (hUopen.mem_nhds hw) hUSub)
    have huxx_eq : uxx =ᶠ[nhds z] fun w => fderiv ℝ ux w (1, 0) :=
      hfd_eq.mono fun w hw => by simp [uxx, hw]
    have huxt_eq : uxt =ᶠ[nhds z] fun w => fderiv ℝ ux w (0, 1) :=
      hfd_eq.mono fun w hw => by simp [uxt, hw]
    have hutx_eq : utx =ᶠ[nhds z] uxt :=
      Filter.eventuallyEq_of_mem (hUopen.mem_nhds hz) fun w hw => (hsym1 w hw).symm
    have h1 : uxxt z = fderiv ℝ (fderiv ℝ ux) z (0, 1) (1, 0) := by
      simp only [uxxt]
      rw [fderivWithin_of_mem_nhds hSnhds, huxx_eq.fderiv_eq]
      have hd : DifferentiableAt ℝ (fderiv ℝ ux) z :=
        (huxC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      have := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp z hd.hasFDerivAt
      simpa [Function.comp_def] using congrArg (fun L => L (0, 1)) this.fderiv
    have h2 : utxx z = fderiv ℝ (fderiv ℝ ux) z (1, 0) (0, 1) := by
      simp only [utxx]
      rw [fderivWithin_of_mem_nhds hSnhds, hutx_eq.fderiv_eq, huxt_eq.fderiv_eq]
      have hd : DifferentiableAt ℝ (fderiv ℝ ux) z :=
        (huxC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      have := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp z hd.hasFDerivAt
      simpa [Function.comp_def] using congrArg (fun L => L (1, 0)) this.fderiv
    rw [h1, h2, hsym.eq]
  have hsymS : ∀ z ∈ S, uxxt z = utxx z := fun z hz =>
    (eqOn_of_continuousOn_closure huxxt hutxx hUSub hUcl hsym2) hz
  intro a ha
  have haS : a ∈ Sx := by rcases ha with rfl | rfl <;> simp [Sx]
  have h0St : (0 : ℝ) ∈ St := ⟨le_rfl, hT.le⟩
  have hua : ∀ t ∈ St, u (a, t) = 0 := fun t ht => by
    rcases ha with rfl | rfl
    · exact (hbd t ht).1
    · exact (hbd t ht).2
  have huta : ∀ t ∈ St, ut (a, t) = 0 := fun t ht => by
    rw [← eq_ut a haS t ht]
    have hEq : EqOn (fun r => u (a, r)) (fun _ => (0 : ℝ)) St := hua
    rw [derivWithin_congr hEq (hua t ht)]
    exact (hasDerivWithinAt_const t St (0 : ℝ)).derivWithin (hUSt t ht)
  have hutta : ∀ t ∈ St, utt (a, t) = 0 := fun t ht => by
    rw [← eq_utt a haS t ht]
    have hEq : EqOn (fun r => ut (a, r)) (fun _ => (0 : ℝ)) St := huta
    rw [derivWithin_congr hEq (huta t ht)]
    exact (hasDerivWithinAt_const t St (0 : ℝ)).derivWithin (hUSt t ht)
  have huttta : uttt (a, 0) = 0 := by
    rw [← eq_uttt a haS 0 h0St]
    have hEq : EqOn (fun r => utt (a, r)) (fun _ => (0 : ℝ)) St := hutta
    rw [derivWithin_congr hEq (hutta 0 h0St)]
    exact (hasDerivWithinAt_const 0 St (0 : ℝ)).derivWithin (hUSt 0 h0St)
  have hqa : q a = 0 := by
    rw [← (hic a haS).2, eq_ut a haS 0 h0St, huta 0 h0St]
  have hux0 : ∀ x ∈ Sx, ux (x, 0) = derivWithin p Sx x := fun x hx => by
    rw [← eq_ux x hx 0 h0St]
    exact derivWithin_congr (fun y hy => (hic y hy).1) (hic x hx).1
  have huxx0 : uxx (a, 0) = derivWithin (derivWithin p Sx) Sx a := by
    rw [← eq_uxx a haS 0 h0St]
    exact derivWithin_congr hux0 (hux0 a haS)
  have hcond2 : E * derivWithin (derivWithin p Sx) Sx a + f (a, 0) = 0 := by
    have h1 := hpdeS (a, 0) ⟨haS, h0St⟩
    rw [hutta 0 h0St, huxx0] at h1
    linarith
  have hut0 : ∀ x ∈ Sx, ut (x, 0) = q x := fun x hx => by
    rw [← eq_ut x hx 0 h0St]
    exact (hic x hx).2
  have hutx0 : ∀ x ∈ Sx, utx (x, 0) = derivWithin q Sx x := fun x hx => by
    rw [← eq_utx x hx 0 h0St]
    exact derivWithin_congr hut0 (hut0 x hx)
  have hutxx0 : utxx (a, 0) = derivWithin (derivWithin q Sx) Sx a := by
    rw [← eq_utxx a haS 0 h0St]
    exact derivWithin_congr hutx0 (hutx0 a haS)
  have hdt_pde : ρ * uttt (a, 0) - E * uxxt (a, 0) = ft (a, 0) := by
    have h1 : HasDerivWithinAt (fun r => ρ * utt (a, r) - E * uxx (a, r))
        (ρ * uttt (a, 0) - E * uxxt (a, 0)) St 0 :=
      ((hasDerivWithinAt_snd hdutt haS h0St).const_mul ρ).sub
        ((hasDerivWithinAt_snd hduxx haS h0St).const_mul E)
    have h2 : HasDerivWithinAt (fun r => f (a, r)) (ft (a, 0)) St 0 :=
      hasDerivWithinAt_snd hdf haS h0St
    have h1' : HasDerivWithinAt (fun r => f (a, r)) (ρ * uttt (a, 0) - E * uxxt (a, 0)) St 0 :=
      h1.congr (fun r hr => (hpdeS (a, r) ⟨haS, hr⟩).symm) (hpdeS (a, 0) ⟨haS, h0St⟩).symm
    exact (h1'.derivWithin (hUSt 0 h0St)).symm.trans (h2.derivWithin (hUSt 0 h0St))
  have hcond3 : E * derivWithin (derivWithin q Sx) Sx a +
      derivWithin (fun t => f (a, t)) St 0 = 0 := by
    rw [eq_ft a haS 0 h0St, ← hdt_pde, huttta, hsymS (a, 0) ⟨haS, h0St⟩, hutxx0]
    linarith
  exact ⟨hqa, hcond2, hcond3⟩

/-!
Part 2: Odd and even 2-periodic extensions
-/

private noncomputable def oddExt (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  let r := x - 2 * (⌊x / 2⌋ : ℝ)
  if r ≤ 1 then g r else -g (2 - r)

private noncomputable def evenExt (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  let r := x - 2 * (⌊x / 2⌋ : ℝ)
  if r ≤ 1 then h r else h (2 - r)

private lemma floor_div_two_add_two (x : ℝ) : ⌊(x + 2) / 2⌋ = ⌊x / 2⌋ + 1 := by
  have : (x + 2) / 2 = x / 2 + 1 := by ring
  rw [this, Int.floor_add_one]

private lemma oddExt_add_two (g : ℝ → ℝ) (x : ℝ) : oddExt g (x + 2) = oddExt g x := by
  unfold oddExt
  rw [floor_div_two_add_two]
  push_cast
  have : x + 2 - 2 * ((⌊x / 2⌋ : ℝ) + 1) = x - 2 * (⌊x / 2⌋ : ℝ) := by ring
  simp only [this]

private lemma evenExt_add_two (h : ℝ → ℝ) (x : ℝ) : evenExt h (x + 2) = evenExt h x := by
  unfold evenExt
  rw [floor_div_two_add_two]
  push_cast
  have : x + 2 - 2 * ((⌊x / 2⌋ : ℝ) + 1) = x - 2 * (⌊x / 2⌋ : ℝ) := by ring
  simp only [this]

private lemma oddExt_add_two_mul_int (g : ℝ → ℝ) (x : ℝ) (k : ℤ) :
    oddExt g (x + 2 * k) = oddExt g x := by
  unfold oddExt
  have h1 : (x + 2 * (k : ℝ)) / 2 = x / 2 + k := by ring
  rw [h1, Int.floor_add_intCast]
  push_cast
  have h2 : x + 2 * (k : ℝ) - 2 * ((⌊x / 2⌋ : ℝ) + k) = x - 2 * (⌊x / 2⌋ : ℝ) := by ring
  simp only [h2]

private lemma evenExt_add_two_mul_int (h : ℝ → ℝ) (x : ℝ) (k : ℤ) :
    evenExt h (x + 2 * k) = evenExt h x := by
  unfold evenExt
  have h1 : (x + 2 * (k : ℝ)) / 2 = x / 2 + k := by ring
  rw [h1, Int.floor_add_intCast]
  push_cast
  have h2 : x + 2 * (k : ℝ) - 2 * ((⌊x / 2⌋ : ℝ) + k) = x - 2 * (⌊x / 2⌋ : ℝ) := by ring
  simp only [h2]

private lemma oddExt_eq_on_Icc {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    oddExt g x = g x := by
  unfold oddExt
  have hf : ⌊x / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp [hf, hx.2]

private lemma evenExt_eq_on_Icc {h : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    evenExt h x = h x := by
  unfold evenExt
  have hf : ⌊x / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp [hf, hx.2]

private lemma oddExt_eq_on_Icc_one_two {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    oddExt g x = -g (2 - x) := by
  by_cases h2 : x = 2
  · subst h2
    have := oddExt_add_two g 0
    rw [zero_add] at this
    rw [this, oddExt_eq_on_Icc (by norm_num)]
    simp [hg0]
  · have hlt : x < 2 := lt_of_le_of_ne hx.2 h2
    unfold oddExt
    have hf : ⌊x / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hx.1], by linarith⟩
    simp only [hf, Int.cast_zero, mul_zero, sub_zero]
    by_cases h1 : x ≤ 1
    · have : x = 1 := le_antisymm h1 hx.1
      subst this; norm_num [hg1]
    · simp [h1]

private lemma oddExt_eq_on_Icc_neg {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) :
    oddExt g x = -g (-x) := by
  rw [← oddExt_add_two g x]
  have hx2 : x + 2 ∈ Icc (1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [oddExt_eq_on_Icc_one_two hg0 hg1 hx2]
  ring_nf

private lemma evenExt_eq_on_Icc_one_two {h : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    evenExt h x = h (2 - x) := by
  by_cases h2 : x = 2
  · subst h2
    have := evenExt_add_two h 0
    rw [zero_add] at this
    rw [this, evenExt_eq_on_Icc (by norm_num)]
    norm_num
  · have hlt : x < 2 := lt_of_le_of_ne hx.2 h2
    unfold evenExt
    have hf : ⌊x / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hx.1], by linarith⟩
    simp only [hf, Int.cast_zero, mul_zero, sub_zero]
    by_cases h1 : x ≤ 1
    · have : x = 1 := le_antisymm h1 hx.1
      subst this; norm_num
    · simp [h1]

private lemma evenExt_eq_on_Icc_neg {h : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) :
    evenExt h x = h (-x) := by
  rw [← evenExt_add_two h x]
  have hx2 : x + 2 ∈ Icc (1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [evenExt_eq_on_Icc_one_two hx2]
  ring_nf

private lemma oddExt_neg {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = 0) (x : ℝ) :
    oddExt g (-x) = -oddExt g x := by
  let k : ℤ := ⌊x / 2⌋
  let r : ℝ := x - 2 * k
  have hr0 : 0 ≤ r := by linarith [Int.floor_le (x / 2)]
  have hr2 : r < 2 := by linarith [Int.lt_floor_add_one (x / 2)]
  have hx : x = r + 2 * k := by ring
  have hnx : -x = -r + 2 * (-k : ℤ) := by push_cast; ring
  conv_lhs => rw [hnx]
  conv_rhs => rw [hx]
  rw [oddExt_add_two_mul_int, oddExt_add_two_mul_int]
  by_cases hr1 : r ≤ 1
  · rw [oddExt_eq_on_Icc ⟨hr0, hr1⟩, oddExt_eq_on_Icc_neg hg0 hg1 ⟨by linarith, by linarith⟩]
    ring_nf
  · have h1r : r ∈ Icc (1 : ℝ) 2 := ⟨by linarith, hr2.le⟩
    rw [oddExt_eq_on_Icc_one_two hg0 hg1 h1r]
    have h2mr : 2 - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [← oddExt_add_two g (-r)]
    have : -r + 2 = 2 - r := by ring
    rw [this, oddExt_eq_on_Icc h2mr]
    ring

private lemma oddExt_symm_one {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = 0) (y : ℝ) :
    oddExt g (1 - y) = -oddExt g (1 + y) := by
  have h1 : 1 - y = -(1 + y) + 2 := by ring
  rw [h1, oddExt_add_two, oddExt_neg hg0 hg1]

private lemma continuous_evenExt {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) :
    Continuous (evenExt h) := by
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := ⌊x / 2⌋
  let r : ℝ := x - 2 * k
  have hr0 : 0 ≤ r := by linarith [Int.floor_le (x / 2)]
  have hr2 : r < 2 := by linarith [Int.lt_floor_add_one (x / 2)]
  have hshift : ContinuousAt (evenExt h) r → ContinuousAt (evenExt h) x := by
    intro hr
    have h1 : evenExt h = fun y => evenExt h (y - 2 * k) := funext fun y => by
      have : y - 2 * (k : ℝ) = y + 2 * (-k : ℤ) := by push_cast; ring
      rw [this, evenExt_add_two_mul_int]
    rw [h1]
    exact ContinuousAt.comp (f := fun y : ℝ => y - 2 * (k : ℝ)) hr (by fun_prop)
  apply hshift
  have hc1 : ContinuousOn (evenExt h) (Icc (0 : ℝ) 1) :=
    hh.congr (fun y hy => evenExt_eq_on_Icc hy)
  have hc2 : ContinuousOn (evenExt h) (Icc (1 : ℝ) 2) :=
    (hh.comp (by fun_prop : ContinuousOn (fun y : ℝ => 2 - y) (Icc 1 2))
      (fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)).congr
      (fun y hy => evenExt_eq_on_Icc_one_two hy)
  have hc0 : ContinuousOn (evenExt h) (Icc (-1 : ℝ) 0) :=
    (hh.comp continuous_neg.continuousOn (fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)).congr
      (fun y hy => evenExt_eq_on_Icc_neg hy)
  have hc_02 : ContinuousOn (evenExt h) (Icc (-1 : ℝ) 2) := by
    have h1 : Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 := by
      ext y; simp only [mem_Icc, mem_union]; constructor
      · intro ⟨h1, h2⟩; rcases le_total y 0 with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    have h2 : Icc (-1 : ℝ) 2 = Icc (-1 : ℝ) 1 ∪ Icc (1 : ℝ) 2 := by
      ext y; simp only [mem_Icc, mem_union]; constructor
      · intro ⟨h1, h2⟩; rcases le_total y 1 with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    have h01 : ContinuousOn (evenExt h) (Icc (-1 : ℝ) 1) := by
      rw [h1]; exact hc0.union_of_isClosed hc1 isClosed_Icc isClosed_Icc
    rw [h2]; exact h01.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  exact hc_02.continuousAt (Icc_mem_nhds (by linarith) hr2)

private lemma continuousOn_oddExt_2d {T : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 T))
    (h0 : ∀ t ∈ Icc (0 : ℝ) T, G (0, t) = 0)
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, G (1, t) = 0) :
    ContinuousOn (fun z : ℝ × ℝ => oddExt (fun y => G (y, z.2)) z.1) (univ ×ˢ Icc 0 T) := by
  let F : ℝ × ℝ → ℝ := fun z => oddExt (fun y => G (y, z.2)) z.1
  have hc1 : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
    hG.congr (fun z hz => oddExt_eq_on_Icc hz.1)
  have hc2 : ContinuousOn F (Icc (1 : ℝ) 2 ×ˢ Icc 0 T) :=
    ((hG.comp (by fun_prop : ContinuousOn (fun z : ℝ × ℝ => (2 - z.1, z.2)) (Icc 1 2 ×ˢ Icc 0 T))
      (fun z hz => ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩)).neg).congr
      (fun z hz => oddExt_eq_on_Icc_one_two (h0 z.2 hz.2) (h1 z.2 hz.2) hz.1)
  have hc0 : ContinuousOn F (Icc (-1 : ℝ) 0 ×ˢ Icc 0 T) :=
    ((hG.comp (by fun_prop : ContinuousOn (fun z : ℝ × ℝ => (-z.1, z.2)) (Icc (-1) 0 ×ˢ Icc 0 T))
      (fun z hz => ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩)).neg).congr
      (fun z hz => oddExt_eq_on_Icc_neg (h0 z.2 hz.2) (h1 z.2 hz.2) hz.1)
  have hc_02 : ContinuousOn F (Icc (-1 : ℝ) 2 ×ˢ Icc 0 T) := by
    have ha : Icc (-1 : ℝ) 1 ×ˢ Icc 0 T = (Icc (-1 : ℝ) 0 ×ˢ Icc 0 T) ∪ (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) := by
      ext ⟨y, t⟩; simp only [mem_prod, mem_Icc, mem_union]; constructor
      · rintro ⟨⟨a1, a2⟩, ht⟩; rcases le_total y 0 with h | h
        · exact Or.inl ⟨⟨a1, h⟩, ht⟩
        · exact Or.inr ⟨⟨h, a2⟩, ht⟩
      · rintro (⟨⟨a1, a2⟩, ht⟩ | ⟨⟨a1, a2⟩, ht⟩) <;> exact ⟨⟨by linarith, by linarith⟩, ht⟩
    have hb : Icc (-1 : ℝ) 2 ×ˢ Icc 0 T = (Icc (-1 : ℝ) 1 ×ˢ Icc 0 T) ∪ (Icc (1 : ℝ) 2 ×ˢ Icc 0 T) := by
      ext ⟨y, t⟩; simp only [mem_prod, mem_Icc, mem_union]; constructor
      · rintro ⟨⟨a1, a2⟩, ht⟩; rcases le_total y 1 with h | h
        · exact Or.inl ⟨⟨a1, h⟩, ht⟩
        · exact Or.inr ⟨⟨h, a2⟩, ht⟩
      · rintro (⟨⟨a1, a2⟩, ht⟩ | ⟨⟨a1, a2⟩, ht⟩) <;> exact ⟨⟨by linarith, by linarith⟩, ht⟩
    have h01 : ContinuousOn F (Icc (-1 : ℝ) 1 ×ˢ Icc 0 T) := by
      rw [ha]; exact hc0.union_of_isClosed hc1 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    rw [hb]; exact h01.union_of_isClosed hc2 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  rintro ⟨x, t⟩ ⟨_, ht⟩
  let k : ℤ := ⌊x / 2⌋
  let r : ℝ := x - 2 * k
  have hr0 : 0 ≤ r := by linarith [Int.floor_le (x / 2)]
  have hr2 : r < 2 := by linarith [Int.lt_floor_add_one (x / 2)]
  have hcw : ContinuousWithinAt F (Icc (-1 : ℝ) 2 ×ˢ Icc 0 T) (r, t) :=
    hc_02 (r, t) ⟨⟨by linarith, hr2.le⟩, ht⟩
  have hcw' : ContinuousWithinAt F (univ ×ˢ Icc 0 T) (r, t) := by
    have hnhds : Icc (-1 : ℝ) 2 ×ˢ Icc 0 T ∈ nhdsWithin (r, t) (univ ×ˢ Icc 0 T) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) hr2) self_mem_nhdsWithin
    exact hcw.mono_of_mem_nhdsWithin hnhds
  have hF_shift : F = fun z : ℝ × ℝ => F (z.1 - 2 * (k : ℝ), z.2) := funext fun z => by
    simp only [F]
    have : z.1 - 2 * (k : ℝ) = z.1 + 2 * (-k : ℤ) := by push_cast; ring
    rw [this, oddExt_add_two_mul_int]
  change ContinuousWithinAt F (univ ×ˢ Icc 0 T) (x, t)
  rw [hF_shift]
  have hmap : MapsTo (fun z : ℝ × ℝ => (z.1 - 2 * (k : ℝ), z.2))
      (univ ×ˢ Icc 0 T) (univ ×ˢ Icc 0 T) := fun z hz => ⟨trivial, hz.2⟩
  have hcont : ContinuousWithinAt (fun z : ℝ × ℝ => (z.1 - 2 * (k : ℝ), z.2))
      (univ ×ˢ Icc 0 T) (x, t) :=
    (by fun_prop : Continuous (fun z : ℝ × ℝ => (z.1 - 2 * (k : ℝ), z.2))).continuousWithinAt
  exact hcw'.tendsto.comp (hcont.tendsto_nhdsWithin hmap)

private lemma continuousOn_evenExt_2d {T : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 T)) :
    ContinuousOn (fun z : ℝ × ℝ => evenExt (fun y => G (y, z.2)) z.1) (univ ×ˢ Icc 0 T) := by
  let F : ℝ × ℝ → ℝ := fun z => evenExt (fun y => G (y, z.2)) z.1
  have hc1 : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
    hG.congr (fun z hz => evenExt_eq_on_Icc hz.1)
  have hc2 : ContinuousOn F (Icc (1 : ℝ) 2 ×ˢ Icc 0 T) :=
    (hG.comp (by fun_prop : ContinuousOn (fun z : ℝ × ℝ => (2 - z.1, z.2)) (Icc 1 2 ×ˢ Icc 0 T))
      (fun z hz => ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩)).congr
      (fun z hz => evenExt_eq_on_Icc_one_two hz.1)
  have hc0 : ContinuousOn F (Icc (-1 : ℝ) 0 ×ˢ Icc 0 T) :=
    (hG.comp (by fun_prop : ContinuousOn (fun z : ℝ × ℝ => (-z.1, z.2)) (Icc (-1) 0 ×ˢ Icc 0 T))
      (fun z hz => ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩)).congr
      (fun z hz => evenExt_eq_on_Icc_neg hz.1)
  have hc_02 : ContinuousOn F (Icc (-1 : ℝ) 2 ×ˢ Icc 0 T) := by
    have ha : Icc (-1 : ℝ) 1 ×ˢ Icc 0 T = (Icc (-1 : ℝ) 0 ×ˢ Icc 0 T) ∪ (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) := by
      ext ⟨y, t⟩; simp only [mem_prod, mem_Icc, mem_union]; constructor
      · rintro ⟨⟨a1, a2⟩, ht⟩; rcases le_total y 0 with h | h
        · exact Or.inl ⟨⟨a1, h⟩, ht⟩
        · exact Or.inr ⟨⟨h, a2⟩, ht⟩
      · rintro (⟨⟨a1, a2⟩, ht⟩ | ⟨⟨a1, a2⟩, ht⟩) <;> exact ⟨⟨by linarith, by linarith⟩, ht⟩
    have hb : Icc (-1 : ℝ) 2 ×ˢ Icc 0 T = (Icc (-1 : ℝ) 1 ×ˢ Icc 0 T) ∪ (Icc (1 : ℝ) 2 ×ˢ Icc 0 T) := by
      ext ⟨y, t⟩; simp only [mem_prod, mem_Icc, mem_union]; constructor
      · rintro ⟨⟨a1, a2⟩, ht⟩; rcases le_total y 1 with h | h
        · exact Or.inl ⟨⟨a1, h⟩, ht⟩
        · exact Or.inr ⟨⟨h, a2⟩, ht⟩
      · rintro (⟨⟨a1, a2⟩, ht⟩ | ⟨⟨a1, a2⟩, ht⟩) <;> exact ⟨⟨by linarith, by linarith⟩, ht⟩
    have h01 : ContinuousOn F (Icc (-1 : ℝ) 1 ×ˢ Icc 0 T) := by
      rw [ha]; exact hc0.union_of_isClosed hc1 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    rw [hb]; exact h01.union_of_isClosed hc2 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  rintro ⟨x, t⟩ ⟨_, ht⟩
  let k : ℤ := ⌊x / 2⌋
  let r : ℝ := x - 2 * k
  have hr0 : 0 ≤ r := by linarith [Int.floor_le (x / 2)]
  have hr2 : r < 2 := by linarith [Int.lt_floor_add_one (x / 2)]
  have hcw : ContinuousWithinAt F (Icc (-1 : ℝ) 2 ×ˢ Icc 0 T) (r, t) :=
    hc_02 (r, t) ⟨⟨by linarith, hr2.le⟩, ht⟩
  have hcw' : ContinuousWithinAt F (univ ×ˢ Icc 0 T) (r, t) := by
    have hnhds : Icc (-1 : ℝ) 2 ×ˢ Icc 0 T ∈ nhdsWithin (r, t) (univ ×ˢ Icc 0 T) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) hr2) self_mem_nhdsWithin
    exact hcw.mono_of_mem_nhdsWithin hnhds
  have hF_shift : F = fun z : ℝ × ℝ => F (z.1 - 2 * (k : ℝ), z.2) := funext fun z => by
    simp only [F]
    have : z.1 - 2 * (k : ℝ) = z.1 + 2 * (-k : ℤ) := by push_cast; ring
    rw [this, evenExt_add_two_mul_int]
  change ContinuousWithinAt F (univ ×ˢ Icc 0 T) (x, t)
  rw [hF_shift]
  have hmap : MapsTo (fun z : ℝ × ℝ => (z.1 - 2 * (k : ℝ), z.2))
      (univ ×ˢ Icc 0 T) (univ ×ˢ Icc 0 T) := fun z hz => ⟨trivial, hz.2⟩
  have hcont : ContinuousWithinAt (fun z : ℝ × ℝ => (z.1 - 2 * (k : ℝ), z.2))
      (univ ×ˢ Icc 0 T) (x, t) :=
    (by fun_prop : Continuous (fun z : ℝ × ℝ => (z.1 - 2 * (k : ℝ), z.2))).continuousWithinAt
  exact hcw'.tendsto.comp (hcont.tendsto_nhdsWithin hmap)

private lemma hasDerivAt_oddExt {g g' : ℝ → ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' x) (Icc 0 1) x) (x : ℝ) :
    HasDerivAt (oddExt g) (evenExt g' x) x := by
  let k : ℤ := ⌊x / 2⌋
  let r : ℝ := x - 2 * k
  have hr0 : 0 ≤ r := by linarith [Int.floor_le (x / 2)]
  have hr2 : r < 2 := by linarith [Int.lt_floor_add_one (x / 2)]
  have hshift : HasDerivAt (oddExt g) (evenExt g' r) r →
      HasDerivAt (oddExt g) (evenExt g' x) x := by
    intro hr
    have hx : x = r + 2 * k := by ring
    rw [hx, evenExt_add_two_mul_int]
    have h1 : (fun y => oddExt g (y - 2 * k)) = oddExt g := funext fun y => by
      have : y - 2 * (k : ℝ) = y + 2 * (-k : ℤ) := by push_cast; ring
      rw [this, oddExt_add_two_mul_int]
    have hr' : HasDerivAt (oddExt g) (evenExt g' r) ((r + 2 * (k : ℝ)) - 2 * k) := by
      simpa [add_sub_cancel_right] using hr
    have h2 := hr'.comp (r + 2 * k) ((hasDerivAt_id' (r + 2 * k)).sub_const (2 * (k : ℝ)))
    simpa [Function.comp_def, h1] using h2
  apply hshift
  clear hshift
  have hr_mem : r ∈ Ico (0 : ℝ) 2 := ⟨hr0, hr2⟩
  clear hr0 hr2
  revert hr_mem
  generalize r = r0
  intro ⟨hr0, hr2⟩
  have hd_01 : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (oddExt g) (g' y) (Icc 0 1) y :=
    fun y hy => (hd y hy).congr (fun z hz => oddExt_eq_on_Icc hz) (oddExt_eq_on_Icc hy)
  have hd_12 : ∀ y ∈ Icc (1 : ℝ) 2, HasDerivWithinAt (oddExt g) (g' (2 - y)) (Icc 1 2) y := by
    intro y hy
    have h2y : 2 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hsub : HasDerivWithinAt (fun z : ℝ => 2 - z) (-1) (Icc 1 2) y :=
      (hasDerivWithinAt_const y _ 2).sub (hasDerivWithinAt_id y _) |>.congr_deriv (by ring)
    have hcomp := ((hd (2 - y) h2y).comp y hsub (fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩)).neg
    exact (hcomp.congr (fun z hz => oddExt_eq_on_Icc_one_two hg0 hg1 hz)
      (oddExt_eq_on_Icc_one_two hg0 hg1 hy)).congr_deriv (by ring)
  have hd_neg : ∀ y ∈ Icc (-1 : ℝ) 0, HasDerivWithinAt (oddExt g) (g' (-y)) (Icc (-1) 0) y := by
    intro y hy
    have hny : -y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hneg : HasDerivWithinAt (fun z : ℝ => -z) (-1) (Icc (-1) 0) y :=
      (hasDerivWithinAt_id y _).neg
    have hcomp := ((hd (-y) hny).comp y hneg (fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩)).neg
    exact (hcomp.congr (fun z hz => oddExt_eq_on_Icc_neg hg0 hg1 hz)
      (oddExt_eq_on_Icc_neg hg0 hg1 hy)).congr_deriv (by ring)
  rcases lt_or_eq_of_le hr0 with hr0' | rfl
  · rcases lt_trichotomy r0 1 with hr1 | rfl | hr1
    · rw [evenExt_eq_on_Icc ⟨hr0'.le, hr1.le⟩]
      exact (hd_01 r0 ⟨hr0'.le, hr1.le⟩).hasDerivAt (Icc_mem_nhds hr0' hr1)
    · rw [evenExt_eq_on_Icc (by norm_num)]
      have hL := hd_01 1 (by norm_num)
      have hR := hd_12 1 (by norm_num)
      simp only [show (2 : ℝ) - 1 = 1 by norm_num] at hR
      have hmem : Icc (0 : ℝ) 1 ∪ Icc (1 : ℝ) 2 ∈ nhds (1 : ℝ) := by
        have : Icc (0 : ℝ) 2 ⊆ Icc (0 : ℝ) 1 ∪ Icc (1 : ℝ) 2 := fun z hz => by
          rcases le_total z 1 with h | h; exact Or.inl ⟨hz.1, h⟩; exact Or.inr ⟨h, hz.2⟩
        exact Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) this
      exact (hL.union hR).hasDerivAt hmem
    · rw [evenExt_eq_on_Icc_one_two ⟨hr1.le, hr2.le⟩]
      exact (hd_12 r0 ⟨hr1.le, hr2.le⟩).hasDerivAt (Icc_mem_nhds hr1 hr2)
  · rw [evenExt_eq_on_Icc (by norm_num)]
    have hL := hd_neg 0 (by norm_num)
    simp only [neg_zero] at hL
    have hR := hd_01 0 (by norm_num)
    have hmem : Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 ∈ nhds (0 : ℝ) := by
      have : Icc (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 := fun z hz => by
        rcases le_total z 0 with h | h; exact Or.inl ⟨hz.1, h⟩; exact Or.inr ⟨h, hz.2⟩
      exact Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) this
    exact (hL.union hR).hasDerivAt hmem

private lemma hasDerivAt_evenExt {h h' : ℝ → ℝ} (hh'0 : h' 0 = 0) (hh'1 : h' 1 = 0)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt h (h' x) (Icc 0 1) x) (x : ℝ) :
    HasDerivAt (evenExt h) (oddExt h' x) x := by
  let k : ℤ := ⌊x / 2⌋
  let r : ℝ := x - 2 * k
  have hr0 : 0 ≤ r := by linarith [Int.floor_le (x / 2)]
  have hr2 : r < 2 := by linarith [Int.lt_floor_add_one (x / 2)]
  have hshift : HasDerivAt (evenExt h) (oddExt h' r) r →
      HasDerivAt (evenExt h) (oddExt h' x) x := by
    intro hr
    have hx : x = r + 2 * k := by ring
    rw [hx, oddExt_add_two_mul_int]
    have h1 : (fun y => evenExt h (y - 2 * k)) = evenExt h := funext fun y => by
      have : y - 2 * (k : ℝ) = y + 2 * (-k : ℤ) := by push_cast; ring
      rw [this, evenExt_add_two_mul_int]
    have hr' : HasDerivAt (evenExt h) (oddExt h' r) ((r + 2 * (k : ℝ)) - 2 * k) := by
      simpa [add_sub_cancel_right] using hr
    have h2 := hr'.comp (r + 2 * k) ((hasDerivAt_id' (r + 2 * k)).sub_const (2 * (k : ℝ)))
    simpa [Function.comp_def, h1] using h2
  apply hshift
  clear hshift
  have hr_mem : r ∈ Ico (0 : ℝ) 2 := ⟨hr0, hr2⟩
  clear hr0 hr2
  revert hr_mem
  generalize r = r0
  intro ⟨hr0, hr2⟩
  have hd_01 : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (evenExt h) (h' y) (Icc 0 1) y :=
    fun y hy => (hd y hy).congr (fun z hz => evenExt_eq_on_Icc hz) (evenExt_eq_on_Icc hy)
  have hd_12 : ∀ y ∈ Icc (1 : ℝ) 2, HasDerivWithinAt (evenExt h) (-h' (2 - y)) (Icc 1 2) y := by
    intro y hy
    have h2y : 2 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hsub : HasDerivWithinAt (fun z : ℝ => 2 - z) (-1) (Icc 1 2) y :=
      (hasDerivWithinAt_const y _ 2).sub (hasDerivWithinAt_id y _) |>.congr_deriv (by ring)
    have hcomp := (hd (2 - y) h2y).comp y hsub (fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩)
    exact (hcomp.congr (fun z hz => evenExt_eq_on_Icc_one_two hz)
      (evenExt_eq_on_Icc_one_two hy)).congr_deriv (by ring)
  have hd_neg : ∀ y ∈ Icc (-1 : ℝ) 0, HasDerivWithinAt (evenExt h) (-h' (-y)) (Icc (-1) 0) y := by
    intro y hy
    have hny : -y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hneg : HasDerivWithinAt (fun z : ℝ => -z) (-1) (Icc (-1) 0) y :=
      (hasDerivWithinAt_id y _).neg
    have hcomp := (hd (-y) hny).comp y hneg (fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩)
    exact (hcomp.congr (fun z hz => evenExt_eq_on_Icc_neg hz)
      (evenExt_eq_on_Icc_neg hy)).congr_deriv (by ring)
  rcases lt_or_eq_of_le hr0 with hr0' | rfl
  · rcases lt_trichotomy r0 1 with hr1 | rfl | hr1
    · rw [oddExt_eq_on_Icc ⟨hr0'.le, hr1.le⟩]
      exact (hd_01 r0 ⟨hr0'.le, hr1.le⟩).hasDerivAt (Icc_mem_nhds hr0' hr1)
    · rw [oddExt_eq_on_Icc (by norm_num), hh'1]
      have hL := (hd_01 1 (by norm_num)).congr_deriv hh'1
      have hR := (hd_12 1 (by norm_num)).congr_deriv (by norm_num; exact neg_eq_zero.mpr hh'1)
      have hmem : Icc (0 : ℝ) 1 ∪ Icc (1 : ℝ) 2 ∈ nhds (1 : ℝ) := by
        have : Icc (0 : ℝ) 2 ⊆ Icc (0 : ℝ) 1 ∪ Icc (1 : ℝ) 2 := fun z hz => by
          rcases le_total z 1 with h | h; exact Or.inl ⟨hz.1, h⟩; exact Or.inr ⟨h, hz.2⟩
        exact Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) this
      exact (hL.union hR).hasDerivAt hmem
    · rw [oddExt_eq_on_Icc_one_two hh'0 hh'1 ⟨hr1.le, hr2.le⟩]
      exact (hd_12 r0 ⟨hr1.le, hr2.le⟩).hasDerivAt (Icc_mem_nhds hr1 hr2)
  · rw [oddExt_eq_on_Icc (by norm_num), hh'0]
    have hL : HasDerivWithinAt (evenExt h) 0 (Icc (-1) 0) 0 :=
      (hd_neg 0 (by norm_num)).congr_deriv (by simp [hh'0])
    have hR : HasDerivWithinAt (evenExt h) 0 (Icc 0 1) 0 :=
      (hd_01 0 (by norm_num)).congr_deriv hh'0
    have hmem : Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 ∈ nhds (0 : ℝ) := by
      have : Icc (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 := fun z hz => by
        rcases le_total z 0 with h | h; exact Or.inl ⟨hz.1, h⟩; exact Or.inr ⟨h, hz.2⟩
      exact Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) this
    exact (hL.union hR).hasDerivAt hmem

private lemma contDiff_three_oddExt {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Icc 0 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hg20 : derivWithin (derivWithin g (Icc 0 1)) (Icc 0 1) 0 = 0)
    (hg21 : derivWithin (derivWithin g (Icc 0 1)) (Icc 0 1) 1 = 0) :
    ContDiff ℝ 3 (oddExt g) := by
  set Sx : Set ℝ := Icc 0 1
  have hUSx : UniqueDiffOn ℝ Sx := uniqueDiffOn_Icc (by norm_num)
  let g1 := derivWithin g Sx
  let g2 := derivWithin g1 Sx
  let g3 := derivWithin g2 Sx
  have hg1_cd : ContDiffOn ℝ ∞ g1 Sx := hg.derivWithin hUSx (by simp)
  have hg2_cd : ContDiffOn ℝ ∞ g2 Sx := hg1_cd.derivWithin hUSx (by simp)
  have hg3_cd : ContDiffOn ℝ ∞ g3 Sx := hg2_cd.derivWithin hUSx (by simp)
  have hd1 : ∀ x ∈ Sx, HasDerivWithinAt g (g1 x) Sx x := fun x hx =>
    (hg.differentiableOn (by simp) x hx).hasDerivWithinAt
  have hd2 : ∀ x ∈ Sx, HasDerivWithinAt g1 (g2 x) Sx x := fun x hx =>
    (hg1_cd.differentiableOn (by simp) x hx).hasDerivWithinAt
  have hd3 : ∀ x ∈ Sx, HasDerivWithinAt g2 (g3 x) Sx x := fun x hx =>
    (hg2_cd.differentiableOn (by simp) x hx).hasDerivWithinAt
  have hD1 : ∀ x, HasDerivAt (oddExt g) (evenExt g1 x) x := hasDerivAt_oddExt hg0 hg1 hd1
  have hD2 : ∀ x, HasDerivAt (evenExt g1) (oddExt g2 x) x := hasDerivAt_evenExt hg20 hg21 hd2
  have hD3 : ∀ x, HasDerivAt (oddExt g2) (evenExt g3 x) x := hasDerivAt_oddExt hg20 hg21 hd3
  have hc3 : Continuous (evenExt g3) := continuous_evenExt hg3_cd.continuousOn
  have hcd1 : ContDiff ℝ 1 (oddExt g2) :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hD3 x).differentiableAt,
      by rwa [show deriv (oddExt g2) = evenExt g3 from funext fun x => (hD3 x).deriv]⟩
  have hcd2 : ContDiff ℝ 2 (evenExt g1) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hD2 x).differentiableAt, by simp, ?_⟩
    rwa [show deriv (evenExt g1) = oddExt g2 from funext fun x => (hD2 x).deriv]
  rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hD1 x).differentiableAt, by simp, ?_⟩
  rwa [show deriv (oddExt g) = evenExt g1 from funext fun x => (hD1 x).deriv]

/-!
Part 3: Hestenes C² time extension
-/

private noncomputable def hestenes (T a1 a2 a3 : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < 0 then
    a1 * g (-s) + a2 * g (-s / 2) + a3 * g (-s / 4)
  else if s ≤ T then
    g s
  else
    a1 * g (2 * T - s) + a2 * g (T - (s - T) / 2) + a3 * g (T - (s - T) / 4)

private lemma hestenes_eq_on_Icc {T a1 a2 a3 : ℝ} {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc 0 T) :
    hestenes T a1 a2 a3 g s = g s := by
  unfold hestenes
  rw [if_neg (not_lt.mpr hs.1), if_pos hs.2]

private lemma hestenes_eq_neg {T a1 a2 a3 : ℝ} (hT : 0 < T) (hsum : a1 + a2 + a3 = 1)
    {g : ℝ → ℝ} {s : ℝ} (hs : s ≤ 0) :
    hestenes T a1 a2 a3 g s = a1 * g (-s) + a2 * g (-s / 2) + a3 * g (-s / 4) := by
  unfold hestenes
  rcases lt_or_eq_of_le hs with hlt | rfl
  · rw [if_pos hlt]
  · rw [if_neg (lt_irrefl _), if_pos hT.le]
    simp only [neg_zero, zero_div]
    linear_combination g 0 * hsum.symm

private lemma hestenes_eq_pos {T a1 a2 a3 : ℝ} (hT : 0 < T) (hsum : a1 + a2 + a3 = 1)
    {g : ℝ → ℝ} {s : ℝ} (hs : T ≤ s) :
    hestenes T a1 a2 a3 g s =
      a1 * g (2 * T - s) + a2 * g (T - (s - T) / 2) + a3 * g (T - (s - T) / 4) := by
  unfold hestenes
  rw [if_neg (not_lt.mpr (le_trans hT.le hs))]
  rcases lt_or_eq_of_le hs with hgt | rfl
  · rw [if_neg (not_le.mpr hgt)]
  · rw [if_pos le_rfl]
    have h1 : 2 * T - T = T := by ring
    simp only [h1, sub_self, zero_div, sub_zero]
    linear_combination g T * hsum.symm

private lemma hasDerivAt_hestenes {T a1 a2 a3 : ℝ} (hT : 0 < T)
    (hsum0 : a1 + a2 + a3 = 1) (hsum1 : -a1 - a2 / 2 - a3 / 4 = 1)
    {g g' : ℝ → ℝ}
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt g (g' s) (Icc 0 T) s)
    {s : ℝ} (hs : s ∈ Ioo (-T) (2 * T)) :
    HasDerivAt (hestenes T a1 a2 a3 g)
      (hestenes T (-a1) (-a2 / 2) (-a3 / 4) g' s) s := by
  have hsum1' : (-a1) + (-a2 / 2) + (-a3 / 4) = 1 := by linarith
  have hd_mid : ∀ r ∈ Icc 0 T, HasDerivWithinAt (hestenes T a1 a2 a3 g) (g' r) (Icc 0 T) r :=
    fun r hr => (hd r hr).congr (fun u hu => hestenes_eq_on_Icc hu) (hestenes_eq_on_Icc hr)
  have hd_neg : ∀ r ∈ Ioc (-T) 0,
      HasDerivWithinAt (hestenes T a1 a2 a3 g)
        ((-a1) * g' (-r) + (-a2 / 2) * g' (-r / 2) + (-a3 / 4) * g' (-r / 4)) (Icc (-T) 0) r := by
    intro r hr
    have h1 : HasDerivWithinAt (fun u : ℝ => -u) (-1) (Icc (-T) 0) r := (hasDerivWithinAt_id r _).neg
    have h2 : HasDerivWithinAt (fun u : ℝ => -u / 2) (-1 / 2) (Icc (-T) 0) r := h1.div_const 2
    have h3 : HasDerivWithinAt (fun u : ℝ => -u / 4) (-1 / 4) (Icc (-T) 0) r := h1.div_const 4
    have hm1 : MapsTo (fun u : ℝ => -u) (Icc (-T) 0) (Icc 0 T) := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hm2 : MapsTo (fun u : ℝ => -u / 2) (Icc (-T) 0) (Icc 0 T) := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hm3 : MapsTo (fun u : ℝ => -u / 4) (Icc (-T) 0) (Icc 0 T) := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have c1 := ((hd (-r) (hm1 ⟨hr.1.le, hr.2⟩)).comp r h1 hm1).const_mul a1
    have c2 := ((hd (-r / 2) (hm2 ⟨hr.1.le, hr.2⟩)).comp r h2 hm2).const_mul a2
    have c3 := ((hd (-r / 4) (hm3 ⟨hr.1.le, hr.2⟩)).comp r h3 hm3).const_mul a3
    exact (((c1.add c2).add c3).congr (fun u hu => hestenes_eq_neg hT hsum0 hu.2)
      (hestenes_eq_neg hT hsum0 hr.2)).congr_deriv (by ring)
  have hd_pos : ∀ r ∈ Ico T (2 * T),
      HasDerivWithinAt (hestenes T a1 a2 a3 g)
        ((-a1) * g' (2 * T - r) + (-a2 / 2) * g' (T - (r - T) / 2) +
          (-a3 / 4) * g' (T - (r - T) / 4)) (Icc T (2 * T)) r := by
    intro r hr
    have h1 : HasDerivWithinAt (fun u : ℝ => 2 * T - u) (-1) (Icc T (2 * T)) r :=
      ((hasDerivWithinAt_const r _ (2 * T)).sub (hasDerivWithinAt_id r _)).congr_deriv (by ring)
    have h2 : HasDerivWithinAt (fun u : ℝ => T - (u - T) / 2) (-1 / 2) (Icc T (2 * T)) r :=
      ((hasDerivWithinAt_const r _ T).sub
        (((hasDerivWithinAt_id r _).sub (hasDerivWithinAt_const r _ T)).div_const 2)).congr_deriv (by ring)
    have h3 : HasDerivWithinAt (fun u : ℝ => T - (u - T) / 4) (-1 / 4) (Icc T (2 * T)) r :=
      ((hasDerivWithinAt_const r _ T).sub
        (((hasDerivWithinAt_id r _).sub (hasDerivWithinAt_const r _ T)).div_const 4)).congr_deriv (by ring)
    have hm1 : MapsTo (fun u : ℝ => 2 * T - u) (Icc T (2 * T)) (Icc 0 T) := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hm2 : MapsTo (fun u : ℝ => T - (u - T) / 2) (Icc T (2 * T)) (Icc 0 T) := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hm3 : MapsTo (fun u : ℝ => T - (u - T) / 4) (Icc T (2 * T)) (Icc 0 T) := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have c1 := ((hd (2 * T - r) (hm1 ⟨hr.1, hr.2.le⟩)).comp r h1 hm1).const_mul a1
    have c2 := ((hd (T - (r - T) / 2) (hm2 ⟨hr.1, hr.2.le⟩)).comp r h2 hm2).const_mul a2
    have c3 := ((hd (T - (r - T) / 4) (hm3 ⟨hr.1, hr.2.le⟩)).comp r h3 hm3).const_mul a3
    exact (((c1.add c2).add c3).congr (fun u hu => hestenes_eq_pos hT hsum0 hu.1)
      (hestenes_eq_pos hT hsum0 hr.1)).congr_deriv (by ring)
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · rw [hestenes_eq_neg hT hsum1' hlt.le]
    exact (hd_neg s ⟨hs.1, hlt.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hlt)
  · rw [hestenes_eq_on_Icc ⟨le_rfl, hT.le⟩]
    have hL : HasDerivWithinAt (hestenes T a1 a2 a3 g) (g' 0) (Icc (-T) 0) 0 :=
      (hd_neg 0 ⟨hs.1, le_rfl⟩).congr_deriv (by simp only [neg_zero, zero_div]; linear_combination g' 0 * hsum1')
    have hR := hd_mid 0 ⟨le_rfl, hT.le⟩
    have hmem : Icc (-T) 0 ∪ Icc 0 T ∈ nhds (0 : ℝ) := by
      have : Icc (-T) T ⊆ Icc (-T) 0 ∪ Icc 0 T := fun u hu => by
        rcases le_total u 0 with h | h; exact Or.inl ⟨hu.1, h⟩; exact Or.inr ⟨h, hu.2⟩
      exact Filter.mem_of_superset (Icc_mem_nhds (by linarith) hT) this
    exact (hL.union hR).hasDerivAt hmem
  · rcases lt_trichotomy s T with hltT | hsT | hgtT
    · rw [hestenes_eq_on_Icc ⟨hgt.le, hltT.le⟩]
      exact (hd_mid s ⟨hgt.le, hltT.le⟩).hasDerivAt (Icc_mem_nhds hgt hltT)
    · rw [hsT] at hs ⊢
      rw [hestenes_eq_on_Icc ⟨hT.le, le_rfl⟩]
      have hL := hd_mid T ⟨hT.le, le_rfl⟩
      have hR : HasDerivWithinAt (hestenes T a1 a2 a3 g) (g' T) (Icc T (2 * T)) T :=
        (hd_pos T ⟨le_rfl, hs.2⟩).congr_deriv (by
          have h1 : 2 * T - T = T := by ring
          simp only [h1, sub_self, zero_div, sub_zero]
          linear_combination g' T * hsum1')
      have hmem : Icc 0 T ∪ Icc T (2 * T) ∈ nhds T := by
        have : Icc 0 (2 * T) ⊆ Icc 0 T ∪ Icc T (2 * T) := fun u hu => by
          rcases le_total u T with h | h; exact Or.inl ⟨hu.1, h⟩; exact Or.inr ⟨h, hu.2⟩
        exact Filter.mem_of_superset (Icc_mem_nhds hT (by linarith)) this
      exact (hL.union hR).hasDerivAt hmem
    · rw [hestenes_eq_pos hT hsum1' hgtT.le]
      exact (hd_pos s ⟨hgtT.le, hs.2⟩).hasDerivAt (Icc_mem_nhds hgtT hs.2)

private lemma continuousOn_hestenes_2d {T a1 a2 a3 : ℝ} (hT : 0 < T) (hsum : a1 + a2 + a3 = 1)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun z : ℝ × ℝ => hestenes T a1 a2 a3 (fun s => G (z.1, s)) z.2)
      (univ ×ˢ Ioo (-T) (2 * T)) := by
  have hc_mid : ContinuousOn (fun z : ℝ × ℝ => hestenes T a1 a2 a3 (fun s => G (z.1, s)) z.2)
      (univ ×ˢ Icc 0 T) :=
    hG.congr fun z hz => hestenes_eq_on_Icc hz.2
  have hc_neg : ContinuousOn (fun z : ℝ × ℝ => hestenes T a1 a2 a3 (fun s => G (z.1, s)) z.2)
      (univ ×ˢ Icc (-T) 0) := by
    have hEq : EqOn (fun z : ℝ × ℝ => hestenes T a1 a2 a3 (fun s => G (z.1, s)) z.2)
        (fun z : ℝ × ℝ => a1 * G (z.1, -z.2) + a2 * G (z.1, -z.2 / 2) + a3 * G (z.1, -z.2 / 4))
        (univ ×ˢ Icc (-T) 0) := fun z hz => hestenes_eq_neg hT hsum hz.2.2
    refine ContinuousOn.congr ?_ hEq
    refine ((continuousOn_const.mul (hG.comp (by fun_prop) fun z hz => ⟨trivial, by linarith [hz.2.2], by linarith [hz.2.1]⟩)).add
      (continuousOn_const.mul (hG.comp (by fun_prop) fun z hz => ⟨trivial, by linarith [hz.2.2], by linarith [hz.2.1]⟩))).add
      (continuousOn_const.mul (hG.comp (by fun_prop) fun z hz => ⟨trivial, by linarith [hz.2.2], by linarith [hz.2.1]⟩))
  have hc_pos : ContinuousOn (fun z : ℝ × ℝ => hestenes T a1 a2 a3 (fun s => G (z.1, s)) z.2)
      (univ ×ˢ Icc T (2 * T)) := by
    have hEq : EqOn (fun z : ℝ × ℝ => hestenes T a1 a2 a3 (fun s => G (z.1, s)) z.2)
        (fun z : ℝ × ℝ => a1 * G (z.1, 2 * T - z.2) + a2 * G (z.1, T - (z.2 - T) / 2) +
          a3 * G (z.1, T - (z.2 - T) / 4))
        (univ ×ˢ Icc T (2 * T)) := fun z hz => hestenes_eq_pos hT hsum hz.2.1
    refine ContinuousOn.congr ?_ hEq
    refine ((continuousOn_const.mul (hG.comp (by fun_prop) fun z hz => ⟨trivial, by linarith [hz.2.2], by linarith [hz.2.1]⟩)).add
      (continuousOn_const.mul (hG.comp (by fun_prop) fun z hz => ⟨trivial, by linarith [hz.2.2], by linarith [hz.2.1]⟩))).add
      (continuousOn_const.mul (hG.comp (by fun_prop) fun z hz => ⟨trivial, by linarith [hz.2.2], by linarith [hz.2.1]⟩))
  have hc_all : ContinuousOn (fun z : ℝ × ℝ => hestenes T a1 a2 a3 (fun s => G (z.1, s)) z.2)
      (univ ×ˢ Icc (-T) (2 * T)) := by
    have h1 : (univ : Set ℝ) ×ˢ Icc (-T) T = (univ ×ˢ Icc (-T) 0) ∪ (univ ×ˢ Icc 0 T) := by
      ext ⟨x, s⟩; simp only [mem_prod, mem_univ, true_and, mem_Icc, mem_union]; constructor
      · intro ⟨h1, h2⟩; rcases le_total s 0 with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    have h2 : (univ : Set ℝ) ×ˢ Icc (-T) (2 * T) = (univ ×ˢ Icc (-T) T) ∪ (univ ×ˢ Icc T (2 * T)) := by
      ext ⟨x, s⟩; simp only [mem_prod, mem_univ, true_and, mem_Icc, mem_union]; constructor
      · intro ⟨h1, h2⟩; rcases le_total s T with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    have h01 : ContinuousOn (fun z : ℝ × ℝ => hestenes T a1 a2 a3 (fun s => G (z.1, s)) z.2)
        (univ ×ˢ Icc (-T) T) := by
      rw [h1]
      exact hc_neg.union_of_isClosed hc_mid (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
    rw [h2]
    exact h01.union_of_isClosed hc_pos (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
  exact hc_all.mono (prod_mono Subset.rfl Ioo_subset_Icc_self)

/-!
Part 4: 2D differentiability from coordinate derivatives and Duhamel solver
-/

private noncomputable def Iplus (c : ℝ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / c) * ∫ ξ in z.1..(z.1 + c * z.2), h (ξ, z.2 - (ξ - z.1) / c)

private noncomputable def Iminus (c : ℝ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Iplus c (fun p => h (-p.1, p.2)) (-z.1, z.2)

private lemma hasFDerivAt_of_coords {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F Fx Ft : ℝ × ℝ → ℝ}
    (hdx : ∀ z ∈ U, HasDerivAt (fun x' => F (x', z.2)) (Fx z) z.1)
    (hdt : ∀ z ∈ U, HasDerivAt (fun t' => F (z.1, t')) (Ft z) z.2)
    (hcx : ContinuousOn Fx U) (hct : ContinuousOn Ft U)
    {z : ℝ × ℝ} (hz : z ∈ U) :
    HasFDerivAt F
      (Fx z • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  rcases z with ⟨x, t⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU (x, t) hz
  have hcxAt : ContinuousAt Fx (x, t) := hcx.continuousAt (hU.mem_nhds hz)
  have hctAt : ContinuousAt Ft (x, t) := hct.continuousAt (hU.mem_nhds hz)
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hcxAt (c / 2) (by linarith)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hctAt (c / 2) (by linarith)
  let r := min δ (min δ1 δ2)
  have hr : 0 < r := lt_min hδ (lt_min hδ1 hδ2)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ × ℝ) hr) ?_
  rintro ⟨h, k⟩ hhk
  simp only [Metric.mem_ball, dist_zero_right] at hhk
  have hh_lt : |h| < r := lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.norm_def] using hhk)
  have hk_lt : |k| < r := lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.norm_def] using hhk)
  have hmem : ∀ a b : ℝ, |a - x| < r → |b - t| < r → (a, b) ∈ U := fun a b ha hb => by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le ha (min_le_left _ _)) (lt_of_lt_of_le hb (min_le_left _ _))
  have hmx : |F (x + h, t + k) - F (x, t + k) - Fx (x, t) * h| ≤ (c / 2) * |h| := by
    have hdiff : ∀ a ∈ uIcc x (x + h),
        HasDerivAt (fun x' => F (x', t + k) - Fx (x, t) * x') (Fx (a, t + k) - Fx (x, t)) a := by
      intro a ha
      have ha_dist : |a - x| ≤ |h| := by
        rw [Set.uIcc_eq_union] at ha
        rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have haU : (a, t + k) ∈ U := hmem a (t + k) (lt_of_le_of_lt ha_dist hh_lt) (by simpa using hk_lt)
      exact (hdx (a, t + k) haU).sub (((hasDerivAt_id' a).const_mul (Fx (x, t))).congr_deriv (mul_one _))
    have hbound : ∀ a ∈ uIcc x (x + h), ‖Fx (a, t + k) - Fx (x, t)‖ ≤ c / 2 := by
      intro a ha
      have ha_dist : |a - x| ≤ |h| := by
        rw [Set.uIcc_eq_union] at ha
        rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hdist : dist (a, t + k) (x, t) < δ1 := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · exact lt_of_le_of_lt ha_dist (lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _) (min_le_left _ _)))
        · simpa [Real.dist_eq] using lt_of_lt_of_le hk_lt (le_trans (min_le_right _ _) (min_le_left _ _))
      exact (h1 hdist).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x' => F (x', t + k) - Fx (x, t) * x')
      (f' := fun a => Fx (a, t + k) - Fx (x, t))
      (s := uIcc x (x + h))
      (fun a ha => (hdiff a ha).hasDerivWithinAt)
      hbound (convex_uIcc x (x + h)) left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs, sub_mul, add_sub_cancel_left, show F (x + h, t + k) - Fx (x, t) * (x + h) -
      (F (x, t + k) - Fx (x, t) * x) = F (x + h, t + k) - F (x, t + k) - Fx (x, t) * h by ring] using hmvt
  have hmt : |F (x, t + k) - F (x, t) - Ft (x, t) * k| ≤ (c / 2) * |k| := by
    have hdiff : ∀ b ∈ uIcc t (t + k),
        HasDerivAt (fun t' => F (x, t') - Ft (x, t) * t') (Ft (x, b) - Ft (x, t)) b := by
      intro b hb
      have hb_dist : |b - t| ≤ |k| := by
        rw [Set.uIcc_eq_union] at hb
        rcases hb with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hbU : (x, b) ∈ U := hmem x b (by simpa using hr) (lt_of_le_of_lt hb_dist hk_lt)
      exact (hdt (x, b) hbU).sub (((hasDerivAt_id' b).const_mul (Ft (x, t))).congr_deriv (mul_one _))
    have hbound : ∀ b ∈ uIcc t (t + k), ‖Ft (x, b) - Ft (x, t)‖ ≤ c / 2 := by
      intro b hb
      have hb_dist : |b - t| ≤ |k| := by
        rw [Set.uIcc_eq_union] at hb
        rcases hb with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hdist : dist (x, b) (x, t) < δ2 := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · simpa using hδ2
        · exact lt_of_le_of_lt hb_dist (lt_of_lt_of_le hk_lt (le_trans (min_le_right _ _) (min_le_right _ _)))
      exact (h2 hdist).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t' => F (x, t') - Ft (x, t) * t')
      (f' := fun b => Ft (x, b) - Ft (x, t))
      (s := uIcc t (t + k))
      (fun b hb => (hdiff b hb).hasDerivWithinAt)
      hbound (convex_uIcc t (t + k)) left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs, sub_mul, add_sub_cancel_left, show F (x, t + k) - Ft (x, t) * (t + k) -
      (F (x, t) - Ft (x, t) * t) = F (x, t + k) - F (x, t) - Ft (x, t) * k by ring] using hmvt
  have hcomb : F (x + h, t + k) - F (x, t) - (Fx (x, t) * h + Ft (x, t) * k) =
      (F (x + h, t + k) - F (x, t + k) - Fx (x, t) * h) +
      (F (x, t + k) - F (x, t) - Ft (x, t) * k) := by ring
  simp only [Set.mem_ofPred_eq, Prod.mk_add_mk, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul,
    Real.norm_eq_abs, Prod.norm_def]
  rw [hcomb]
  calc |F (x + h, t + k) - F (x, t + k) - Fx (x, t) * h +
        (F (x, t + k) - F (x, t) - Ft (x, t) * k)|
      ≤ |F (x + h, t + k) - F (x, t + k) - Fx (x, t) * h| +
        |F (x, t + k) - F (x, t) - Ft (x, t) * k| := abs_add_le _ _
    _ ≤ (c / 2) * |h| + (c / 2) * |k| := add_le_add hmx hmt
    _ ≤ (c / 2) * max |h| |k| + (c / 2) * max |h| |k| := by
        gcongr; exact le_max_left _ _; exact le_max_right _ _
    _ = c * max |h| |k| := by ring

private lemma contDiffOn_succ_of_coords {U : Set (ℝ × ℝ)} (hU : IsOpen U) {n : ℕ}
    {F Fx Ft : ℝ × ℝ → ℝ}
    (hdx : ∀ z ∈ U, HasDerivAt (fun x' => F (x', z.2)) (Fx z) z.1)
    (hdt : ∀ z ∈ U, HasDerivAt (fun t' => F (z.1, t')) (Ft z) z.2)
    (hFx : ContDiffOn ℝ (n : ℕ) Fx U) (hFt : ContDiffOn ℝ (n : ℕ) Ft U) :
    ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F U := by
  have hfd : ∀ z ∈ U, HasFDerivAt F
      (Fx z • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft z • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    fun z hz => hasFDerivAt_of_coords hU hdx hdt hFx.continuousOn hFt.continuousOn hz
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
  refine ⟨fun z hz => (hfd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hEq : EqOn (fderivWithin ℝ F U)
      (fun z => Fx z • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft z • ContinuousLinearMap.snd ℝ ℝ ℝ) U := by
    intro z hz
    rw [fderivWithin_of_isOpen hU hz, (hfd z hz).fderiv]
  refine ContDiffOn.congr ?_ hEq
  exact (hFx.smul contDiffOn_const).add (hFt.smul contDiffOn_const)

private lemma continuousAt_intervalIntegral_param {K : ℝ × ℝ → ℝ} {a₀ b₀ w₀ r : ℝ} (hr : 0 < r)
    (hK : ContinuousOn K (Icc (min a₀ (b₀ - r)) (max a₀ (b₀ + r)) ×ˢ Icc (w₀ - r) (w₀ + r))) :
    ContinuousAt (fun p : ℝ × ℝ => ∫ ξ in a₀..p.1, K (ξ, p.2)) (b₀, w₀) := by
  let I : Set ℝ := Icc (min a₀ (b₀ - r)) (max a₀ (b₀ + r))
  let J : Set ℝ := Icc (w₀ - r) (w₀ + r)
  have hcomp : IsCompact (I ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hK
  have hM0 : 0 ≤ M := by
    have hmem : (a₀, w₀) ∈ I ×ˢ J :=
      ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨by linarith, by linarith⟩⟩
    exact le_trans (norm_nonneg _) (hM (a₀, w₀) hmem)
  have huc := hcomp.uniformContinuousOn_of_continuous hK
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := |b₀ - a₀| + 1
  have hL : 0 < L := by positivity
  obtain ⟨δ1, hδ1, huc'⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * L)) (by positivity)
  let δ := min (min r δ1) (min 1 (ε / (2 * (M + 1))))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨b, w⟩ hbw
  rw [Prod.dist_eq] at hbw
  have hb : |b - b₀| < δ := by simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hbw
  have hw : |w - w₀| < δ := by simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hbw
  have hb_r : |b - b₀| < r := lt_of_lt_of_le hb (le_trans (min_le_left _ _) (min_le_left _ _))
  have hw_r : |w - w₀| < r := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_left _ _))
  have hw_d1 : |w - w₀| < δ1 := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_right _ _))
  have hb_M : |b - b₀| < ε / (2 * (M + 1)) := lt_of_lt_of_le hb (le_trans (min_le_right _ _) (min_le_right _ _))
  have hwJ : w ∈ J := ⟨by linarith [(abs_lt.mp hw_r).1], by linarith [(abs_lt.mp hw_r).2]⟩
  have hw0J : w₀ ∈ J := ⟨by linarith, by linarith⟩
  have huIcc_sub : ∀ x ∈ Icc (b₀ - r) (b₀ + r), uIcc a₀ x ⊆ I := fun x hx ξ hξ => by
    rw [Set.uIcc_eq_union] at hξ
    rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_trans hx.2 (le_max_right _ _))⟩
    · exact ⟨le_trans (le_trans (min_le_right _ _) hx.1) h1, le_trans h2 (le_max_left _ _)⟩
  have hb_in : b ∈ Icc (b₀ - r) (b₀ + r) := ⟨by linarith [(abs_lt.mp hb_r).1], by linarith [(abs_lt.mp hb_r).2]⟩
  have hb0_in : b₀ ∈ Icc (b₀ - r) (b₀ + r) := ⟨by linarith, by linarith⟩
  have hsub_bb0 : uIcc b₀ b ⊆ I := fun ξ hξ => by
    rw [Set.uIcc_eq_union] at hξ
    rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans h2 (le_trans hb_in.2 (le_max_right _ _))⟩
    · exact ⟨le_trans (min_le_right _ _) (le_trans hb_in.1 h1), le_trans h2 (le_trans hb0_in.2 (le_max_right _ _))⟩
  have hint_b0_w : IntervalIntegrable (fun ξ => K (ξ, w)) MeasureTheory.volume a₀ b₀ :=
    (hK.comp (continuousOn_id.prodMk continuousOn_const) (fun ξ hξ => ⟨huIcc_sub b₀ hb0_in hξ, hwJ⟩)).intervalIntegrable
  have hint_b0_w0 : IntervalIntegrable (fun ξ => K (ξ, w₀)) MeasureTheory.volume a₀ b₀ :=
    (hK.comp (continuousOn_id.prodMk continuousOn_const) (fun ξ hξ => ⟨huIcc_sub b₀ hb0_in hξ, hw0J⟩)).intervalIntegrable
  have hint_tail : IntervalIntegrable (fun ξ => K (ξ, w)) MeasureTheory.volume b₀ b :=
    (hK.comp (continuousOn_id.prodMk continuousOn_const) (fun ξ hξ => ⟨hsub_bb0 hξ, hwJ⟩)).intervalIntegrable
  have hsplit : (∫ ξ in a₀..b, K (ξ, w)) - (∫ ξ in a₀..b₀, K (ξ, w₀)) =
      (∫ ξ in b₀..b, K (ξ, w)) + (∫ ξ in a₀..b₀, (K (ξ, w) - K (ξ, w₀))) := by
    rw [intervalIntegral.integral_sub hint_b0_w hint_b0_w0,
      ← intervalIntegral.integral_add_adjacent_intervals hint_b0_w hint_tail]
    ring
  rw [Real.dist_eq, hsplit]
  have hterm1 : |∫ ξ in b₀..b, K (ξ, w)| ≤ M * |b - b₀| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (f := fun ξ => K (ξ, w)) (a := b₀) (b := b) fun ξ hξ =>
        hM (ξ, w) ⟨hsub_bb0 (Set.uIoc_subset_uIcc hξ), hwJ⟩
    simpa [Real.norm_eq_abs] using this
  have hterm2 : |∫ ξ in a₀..b₀, (K (ξ, w) - K (ξ, w₀))| ≤ (ε / (2 * L)) * |b₀ - a₀| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * L))
      (f := fun ξ => K (ξ, w) - K (ξ, w₀)) (a := a₀) (b := b₀) fun ξ hξ => by
        have hξI : ξ ∈ I := huIcc_sub b₀ hb0_in (Set.uIoc_subset_uIcc hξ)
        have hdist : dist (ξ, w) (ξ, w₀) < δ1 := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          exact max_lt hδ1 hw_d1
        have hres := huc' (ξ, w) ⟨hξI, hwJ⟩ (ξ, w₀) ⟨hξI, hw0J⟩ hdist
        simpa [Real.dist_eq, Real.norm_eq_abs] using hres.le
    simpa [Real.norm_eq_abs] using this
  have h1_lt : M * |b - b₀| < ε / 2 := by
    have hM1 : 0 < M + 1 := by linarith
    calc M * |b - b₀| ≤ (M + 1) * |b - b₀| := by nlinarith [abs_nonneg (b - b₀)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hb_M hM1
      _ = ε / 2 := by field_simp
  have h2_le : (ε / (2 * L)) * |b₀ - a₀| ≤ ε / 2 := by
    have hle : |b₀ - a₀| ≤ L := by dsimp [L]; linarith
    calc (ε / (2 * L)) * |b₀ - a₀| ≤ (ε / (2 * L)) * L := by gcongr
      _ = ε / 2 := by field_simp
  calc |(∫ ξ in b₀..b, K (ξ, w)) + (∫ ξ in a₀..b₀, (K (ξ, w) - K (ξ, w₀)))|
      ≤ |∫ ξ in b₀..b, K (ξ, w)| + |∫ ξ in a₀..b₀, (K (ξ, w) - K (ξ, w₀))| := abs_add_le _ _
    _ ≤ M * |b - b₀| + (ε / (2 * L)) * |b₀ - a₀| := add_le_add hterm1 hterm2
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma hasDerivAt_intervalIntegral_param_snd {K Kw : ℝ × ℝ → ℝ} {a₀ b w₀ r : ℝ} (hr : 0 < r)
    (hK : ContinuousOn K (uIcc a₀ b ×ˢ Icc (w₀ - r) (w₀ + r)))
    (hKw : ContinuousOn Kw (uIcc a₀ b ×ˢ Icc (w₀ - r) (w₀ + r)))
    (hd : ∀ ξ ∈ uIcc a₀ b, ∀ w ∈ Ioo (w₀ - r) (w₀ + r),
      HasDerivAt (fun w' => K (ξ, w')) (Kw (ξ, w)) w) :
    HasDerivAt (fun w => ∫ ξ in a₀..b, K (ξ, w)) (∫ ξ in a₀..b, Kw (ξ, w₀)) w₀ := by
  have hcomp : IsCompact (uIcc a₀ b ×ˢ Icc (w₀ - r) (w₀ + r)) := isCompact_uIcc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hKw
  have hs : Metric.ball w₀ r ∈ nhds w₀ := Metric.ball_mem_nhds w₀ hr
  have hball_sub : ∀ w ∈ Metric.ball w₀ r, w ∈ Ioo (w₀ - r) (w₀ + r) := fun w hw => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
    exact ⟨by linarith, by linarith⟩
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w ξ => K (ξ, w)) (F' := fun w ξ => Kw (ξ, w))
    (bound := fun _ => M) (a := a₀) (b := b) (x₀ := w₀) (s := Metric.ball w₀ r)
    hs
    (Filter.eventually_of_mem hs fun w hw =>
      (hK.comp (continuousOn_id.prodMk continuousOn_const)
        (fun ξ hξ => ⟨hξ, Ioo_subset_Icc_self (hball_sub w hw)⟩)).aestronglyMeasurable measurableSet_uIcc |>.mono_set Set.uIoc_subset_uIcc)
    ((hK.comp (continuousOn_id.prodMk continuousOn_const)
      (fun ξ hξ => ⟨hξ, ⟨by linarith, by linarith⟩⟩)).intervalIntegrable)
    ((hKw.comp (continuousOn_id.prodMk continuousOn_const)
      (fun ξ hξ => ⟨hξ, ⟨by linarith, by linarith⟩⟩)).aestronglyMeasurable measurableSet_uIcc |>.mono_set Set.uIoc_subset_uIcc)
    (Filter.Eventually.of_forall fun ξ hξ w hw =>
      hM (ξ, w) ⟨Set.uIoc_subset_uIcc hξ, Ioo_subset_Icc_self (hball_sub w hw)⟩)
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (Filter.Eventually.of_forall fun ξ hξ w hw =>
      hd ξ (Set.uIoc_subset_uIcc hξ) w (hball_sub w hw))
  exact hres.2

private lemma hasFDerivAt_intervalIntegral_param {K Kw : ℝ × ℝ → ℝ} {a₀ b₀ w₀ r : ℝ} (hr : 0 < r)
    (hK : ContinuousOn K (Icc (min a₀ (b₀ - r)) (max a₀ (b₀ + r)) ×ˢ Icc (w₀ - r) (w₀ + r)))
    (hKw : ContinuousOn Kw (Icc (min a₀ (b₀ - r)) (max a₀ (b₀ + r)) ×ˢ Icc (w₀ - r) (w₀ + r)))
    (hd : ∀ ξ ∈ Icc (min a₀ (b₀ - r)) (max a₀ (b₀ + r)), ∀ w ∈ Ioo (w₀ - r) (w₀ + r),
      HasDerivAt (fun w' => K (ξ, w')) (Kw (ξ, w)) w) :
    HasFDerivAt (fun p : ℝ × ℝ => ∫ ξ in a₀..p.1, K (ξ, p.2))
      (K (b₀, w₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ ξ in a₀..b₀, Kw (ξ, w₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (b₀, w₀) := by
  let B : Set (ℝ × ℝ) := Ioo (b₀ - r / 2) (b₀ + r / 2) ×ˢ Ioo (w₀ - r / 2) (w₀ + r / 2)
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hmem : (b₀, w₀) ∈ B := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hIsub : ∀ b ∈ Ioo (b₀ - r / 2) (b₀ + r / 2),
      uIcc a₀ b ⊆ Icc (min a₀ (b₀ - r)) (max a₀ (b₀ + r)) := fun b hb ξ hξ => by
    rw [Set.uIcc_eq_union] at hξ
    rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_trans (by linarith [hb.2]) (le_max_right _ _))⟩
    · exact ⟨le_trans (le_trans (min_le_right _ _) (by linarith [hb.1])) h1, le_trans h2 (le_max_left _ _)⟩
  have hdx : ∀ p ∈ B, HasDerivAt (fun b' => ∫ ξ in a₀..b', K (ξ, p.2)) (K p) p.1 := by
    rintro ⟨b, w⟩ ⟨hb, hw⟩
    have hwJ : w ∈ Icc (w₀ - r) (w₀ + r) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hint : IntervalIntegrable (fun ξ => K (ξ, w)) MeasureTheory.volume a₀ b :=
      (hK.comp (continuousOn_id.prodMk continuousOn_const)
        (fun ξ hξ => ⟨hIsub b hb hξ, hwJ⟩)).intervalIntegrable
    have hcont : ContinuousOn (fun ξ => K (ξ, w)) (Icc (min a₀ (b₀ - r)) (max a₀ (b₀ + r))) :=
      hK.comp (continuousOn_id.prodMk continuousOn_const) (fun ξ hξ => ⟨hξ, hwJ⟩)
    have hbl : min a₀ (b₀ - r) < b := lt_of_le_of_lt (min_le_right _ _) (by linarith [hb.1])
    have hbr : b < max a₀ (b₀ + r) := lt_of_lt_of_le (by linarith [hb.2]) (le_max_right _ _)
    have hmeas : StronglyMeasurableAtFilter (fun ξ => K (ξ, w)) (nhds b) MeasureTheory.volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcont.mono Ioo_subset_Icc_self) b ⟨hbl, hbr⟩
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hcont.continuousAt (Icc_mem_nhds hbl hbr))
  have hdt : ∀ p ∈ B, HasDerivAt (fun w' => ∫ ξ in a₀..p.1, K (ξ, w')) (∫ ξ in a₀..p.1, Kw (ξ, p.2)) p.2 := by
    rintro ⟨b, w⟩ ⟨hb, hw⟩
    refine hasDerivAt_intervalIntegral_param_snd (r := r / 2) (by linarith) ?_ ?_ ?_
    · exact hK.mono (prod_mono (hIsub b hb) (fun u hu => ⟨by linarith [hw.1, hu.1], by linarith [hw.2, hu.2]⟩))
    · exact hKw.mono (prod_mono (hIsub b hb) (fun u hu => ⟨by linarith [hw.1, hu.1], by linarith [hw.2, hu.2]⟩))
    · intro ξ hξ u hu
      exact hd ξ (hIsub b hb hξ) u ⟨by linarith [hw.1, hu.1], by linarith [hw.2, hu.2]⟩
  have hcx : ContinuousOn K B :=
    hK.mono (prod_mono
      (fun b hb => ⟨le_trans (min_le_right _ _) (by linarith [hb.1]),
        le_trans (by linarith [hb.2]) (le_max_right _ _)⟩)
      (fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩))
  have hct : ContinuousOn (fun p : ℝ × ℝ => ∫ ξ in a₀..p.1, Kw (ξ, p.2)) B := by
    rintro ⟨b, w⟩ ⟨hb, hw⟩
    apply ContinuousAt.continuousWithinAt
    refine continuousAt_intervalIntegral_param (r := r / 2) (by linarith) ?_
    refine hKw.mono (prod_mono ?_ ?_)
    · intro ξ hξ
      exact ⟨le_trans (min_le_min le_rfl (by linarith [hb.1])) hξ.1,
        le_trans hξ.2 (max_le_max le_rfl (by linarith [hb.2]))⟩
    · intro u hu
      exact ⟨by linarith [hw.1, hu.1], by linarith [hw.2, hu.2]⟩
  exact hasFDerivAt_of_coords hB hdx hdt hcx hct hmem

private lemma iplus_box_mapsTo {c T x₀ t₀ b₀ : ℝ} (hc : 0 < c) (hT : 0 < T)
    (ht0 : t₀ ∈ Ioo (-T / 2) (3 * T / 2)) (hb₀ : b₀ = x₀ + c * t₀ ∨ b₀ = x₀) :
    let r := min (T / 8) (c * T / 8)
    MapsTo (fun p : ℝ × ℝ => (p.1, p.2 - p.1 / c))
      (Icc (min x₀ (b₀ - r)) (max x₀ (b₀ + r)) ×ˢ Icc (t₀ + x₀ / c - r) (t₀ + x₀ / c + r))
      (univ ×ˢ Ioo (-T) (2 * T)) := by
  intro r ⟨ξ, w⟩ ⟨⟨hξ1, hξ2⟩, hw1, hw2⟩
  have hr : 0 < r := by positivity
  have hr1 : r ≤ T / 8 := min_le_left _ _
  have hr2 : r ≤ c * T / 8 := min_le_right _ _
  have hr2' : r / c ≤ T / 8 := (div_le_iff₀ hc).mpr (by linarith [show T / 8 * c = c * T / 8 by ring])
  have h1 : w - ξ / c = (w - (t₀ + x₀ / c)) + t₀ - (ξ - x₀) / c := by ring
  refine ⟨trivial, ?_, ?_⟩
  · rcases hb₀ with hb | hb
    · rw [hb] at hξ2
      have hξ_hi : (ξ - x₀) / c ≤ max 0 t₀ + r / c := by
        rcases le_max_iff.mp hξ2 with h | h
        · have : (ξ - x₀) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
          linarith [le_max_left (0 : ℝ) t₀, div_nonneg hr.le hc.le]
        · have h' : (ξ - x₀) / c ≤ t₀ + r / c := by
            rw [div_le_iff₀ hc]; linarith [show (t₀ + r / c) * c = c * t₀ + r by field_simp]
          linarith [le_max_right (0 : ℝ) t₀]
      have hmax : t₀ - max 0 t₀ ≥ -T / 2 := by
        rcases le_total 0 t₀ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith [ht0.1]
      linarith
    · rw [hb] at hξ2
      have hξ_hi : (ξ - x₀) / c ≤ r / c := by
        have : ξ ≤ x₀ + r := le_trans hξ2 (max_le (by linarith) le_rfl)
        rw [div_le_iff₀ hc]; linarith [show r / c * c = r by field_simp]
      linarith [ht0.1]
  · rcases hb₀ with hb | hb
    · rw [hb] at hξ1
      have hξ_lo : min 0 t₀ - r / c ≤ (ξ - x₀) / c := by
        rcases min_le_iff.mp hξ1 with h | h
        · have : 0 ≤ (ξ - x₀) / c := div_nonneg (by linarith) hc.le
          linarith [min_le_left (0 : ℝ) t₀, div_nonneg hr.le hc.le]
        · have h' : t₀ - r / c ≤ (ξ - x₀) / c := by
            rw [le_div_iff₀ hc]; linarith [show (t₀ - r / c) * c = c * t₀ - r by field_simp]
          linarith [min_le_right (0 : ℝ) t₀]
      have hmin : t₀ - min 0 t₀ ≤ 3 * T / 2 := by
        rcases le_total 0 t₀ with h | h
        · rw [min_eq_left h]; linarith [ht0.2]
        · rw [min_eq_right h]; linarith
      linarith
    · rw [hb] at hξ1
      have hξ_lo : -r / c ≤ (ξ - x₀) / c := by
        have : x₀ - r ≤ ξ := le_trans (le_min (by linarith) le_rfl) hξ1
        rw [le_div_iff₀ hc]; linarith [show (-r / c) * c = -r by field_simp]
      have h_neg : -r / c = -(r / c) := by ring
      linarith [ht0.2]

private lemma iplus_eventuallyEq_sub {c T x₀ t₀ : ℝ} (hc : 0 < c) (hT : 0 < T)
    {h : ℝ × ℝ → ℝ} (hh : ContinuousOn h (univ ×ˢ Ioo (-T) (2 * T)))
    (ht0 : t₀ ∈ Ioo (-T / 2) (3 * T / 2)) :
    (fun z : ℝ × ℝ => (1 / c) * ((∫ ξ in x₀..(z.1 + c * z.2), h (ξ, z.2 + z.1 / c - ξ / c)) -
      (∫ ξ in x₀..z.1, h (ξ, z.2 + z.1 / c - ξ / c)))) =ᶠ[nhds (x₀, t₀)] Iplus c h := by
  let r : ℝ := min (T / 8) (c * T / 8)
  have hr : 0 < r := by positivity
  let K : ℝ × ℝ → ℝ := fun p => h (p.1, p.2 - p.1 / c)
  have hK_cont : ∀ b₀ : ℝ, b₀ = x₀ + c * t₀ ∨ b₀ = x₀ →
      ContinuousOn K (Icc (min x₀ (b₀ - r)) (max x₀ (b₀ + r)) ×ˢ
        Icc (t₀ + x₀ / c - r) (t₀ + x₀ / c + r)) := fun b₀ hb₀ =>
    hh.comp (by fun_prop) (iplus_box_mapsTo (x₀ := x₀) hc hT ht0 hb₀)
  let δ := min (r / 2) (r / (2 * (c + 1 + 1 / c)))
  have hδ : 0 < δ := by positivity
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (x₀, t₀) hδ) ?_
  rintro ⟨x, t⟩ hxt
  rw [Metric.mem_ball, Prod.dist_eq] at hxt
  have hx : |x - x₀| < δ := by simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hxt
  have ht : |t - t₀| < δ := by simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hxt
  have hw_r : |(t + x / c) - (t₀ + x₀ / c)| < r := by
    have h1 : |(t + x / c) - (t₀ + x₀ / c)| ≤ |t - t₀| + |x - x₀| / c := by
      have : (t + x / c) - (t₀ + x₀ / c) = (t - t₀) + (x - x₀) / c := by ring
      rw [this]
      calc |(t - t₀) + (x - x₀) / c| ≤ |t - t₀| + |(x - x₀) / c| := abs_add_le _ _
        _ = |t - t₀| + |x - x₀| / c := by rw [abs_div, abs_of_pos hc]
    have hδ_le : δ ≤ r / (2 * (c + 1 + 1 / c)) := min_le_right _ _
    have hpos : 0 < c + 1 + 1 / c := by positivity
    have h2 : δ * (1 + 1 / c) < r := by
      calc δ * (1 + 1 / c) ≤ (r / (2 * (c + 1 + 1 / c))) * (1 + 1 / c) := by gcongr
        _ < (r / (2 * (c + 1 + 1 / c))) * (2 * (c + 1 + 1 / c)) := by gcongr; linarith
        _ = r := by field_simp
    have hdiv : |x - x₀| / c < δ / c := div_lt_div_of_pos_right hx hc
    linarith [show δ * (1 + 1 / c) = δ + δ / c by ring]
  have hb1_r : |(x + c * t) - (x₀ + c * t₀)| < r := by
    have h1 : |(x + c * t) - (x₀ + c * t₀)| ≤ |x - x₀| + c * |t - t₀| := by
      have : (x + c * t) - (x₀ + c * t₀) = (x - x₀) + c * (t - t₀) := by ring
      rw [this]
      calc |(x - x₀) + c * (t - t₀)| ≤ |x - x₀| + |c * (t - t₀)| := abs_add_le _ _
        _ = |x - x₀| + c * |t - t₀| := by rw [abs_mul, abs_of_pos hc]
    have hδ_le : δ ≤ r / (2 * (c + 1 + 1 / c)) := min_le_right _ _
    have hpos : 0 < c + 1 + 1 / c := by positivity
    have h2 : δ * (1 + c) < r := by
      calc δ * (1 + c) ≤ (r / (2 * (c + 1 + 1 / c))) * (1 + c) := by gcongr
        _ < (r / (2 * (c + 1 + 1 / c))) * (2 * (c + 1 + 1 / c)) := by
            gcongr; linarith [div_pos one_pos hc]
        _ = r := by field_simp
    nlinarith
  have hb2_r : |x - x₀| < r := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (by linarith))
  have hint1 : IntervalIntegrable (fun ξ => K (ξ, t + x / c)) MeasureTheory.volume x₀ (x + c * t) := by
    refine ((hK_cont (x₀ + c * t₀) (.inl rfl)).comp (continuousOn_id.prodMk continuousOn_const) ?_).intervalIntegrable
    intro ξ hξ
    refine ⟨?_, ⟨by linarith [(abs_lt.mp hw_r).1], by linarith [(abs_lt.mp hw_r).2]⟩⟩
    rw [Set.uIcc_eq_union] at hξ
    rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_trans (by linarith [(abs_lt.mp hb1_r).2]) (le_max_right _ _))⟩
    · exact ⟨le_trans (le_trans (min_le_right _ _) (by linarith [(abs_lt.mp hb1_r).1])) h1, le_trans h2 (le_max_left _ _)⟩
  have hint2 : IntervalIntegrable (fun ξ => K (ξ, t + x / c)) MeasureTheory.volume x₀ x := by
    refine ((hK_cont x₀ (.inr rfl)).comp (continuousOn_id.prodMk continuousOn_const) ?_).intervalIntegrable
    intro ξ hξ
    refine ⟨?_, ⟨by linarith [(abs_lt.mp hw_r).1], by linarith [(abs_lt.mp hw_r).2]⟩⟩
    rw [Set.uIcc_eq_union] at hξ
    rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_trans (by linarith [(abs_lt.mp hb2_r).2]) (le_max_right _ _))⟩
    · exact ⟨le_trans (le_trans (min_le_right _ _) (by linarith [(abs_lt.mp hb2_r).1])) h1, le_trans h2 (le_max_left _ _)⟩
  show (1 / c) * ((∫ ξ in x₀..(x + c * t), h (ξ, t + x / c - ξ / c)) -
      (∫ ξ in x₀..x, h (ξ, t + x / c - ξ / c))) =
      (1 / c) * ∫ ξ in x..(x + c * t), h (ξ, t - (ξ - x) / c)
  have harg : ∀ ξ, t + x / c - ξ / c = t - (ξ - x) / c := fun ξ => by ring
  simp only [K] at hint1 hint2
  simp_rw [harg] at hint1 hint2 ⊢
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint2.symm hint1
  have hsymm : ∫ ξ in x..x₀, h (ξ, t - (ξ - x) / c) = -(∫ ξ in x₀..x, h (ξ, t - (ξ - x) / c)) :=
    intervalIntegral.integral_symm x₀ x
  rw [hsymm] at hadj
  congr 1; linarith

private lemma continuousOn_Iplus {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h (univ ×ˢ Ioo (-T) (2 * T))) :
    ContinuousOn (Iplus c h) (univ ×ˢ Ioo (-T / 2) (3 * T / 2)) := by
  rintro ⟨x₀, t₀⟩ ⟨_, ht0⟩
  dsimp only at ht0
  apply ContinuousAt.continuousWithinAt
  let r : ℝ := min (T / 8) (c * T / 8)
  have hr : 0 < r := by positivity
  let K : ℝ × ℝ → ℝ := fun p => h (p.1, p.2 - p.1 / c)
  have hK1 := hh.comp (by fun_prop) (iplus_box_mapsTo (x₀ := x₀) hc hT ht0 (.inl rfl))
  have hK2 := hh.comp (by fun_prop) (iplus_box_mapsTo (x₀ := x₀) hc hT ht0 (.inr rfl))
  have hF1 := continuousAt_intervalIntegral_param hr hK1
  have hF2 := continuousAt_intervalIntegral_param hr hK2
  have hm1 : ContinuousAt (fun z : ℝ × ℝ => (z.1 + c * z.2, z.2 + z.1 / c)) (x₀, t₀) := by fun_prop
  have hm2 : ContinuousAt (fun z : ℝ × ℝ => (z.1, z.2 + z.1 / c)) (x₀, t₀) := by fun_prop
  have hC1 : ContinuousAt (fun z : ℝ × ℝ => ∫ ξ in x₀..(z.1 + c * z.2), K (ξ, z.2 + z.1 / c)) (x₀, t₀) :=
    hF1.tendsto.comp hm1.tendsto
  have hC2 : ContinuousAt (fun z : ℝ × ℝ => ∫ ξ in x₀..z.1, K (ξ, z.2 + z.1 / c)) (x₀, t₀) :=
    hF2.tendsto.comp hm2.tendsto
  exact (continuousAt_const.mul (hC1.sub hC2)).congr (iplus_eventuallyEq_sub (x₀ := x₀) hc hT hh ht0)

private lemma hasDerivAt_Iplus {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {h hs : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h (univ ×ˢ Ioo (-T) (2 * T)))
    (hhs : ContinuousOn hs (univ ×ˢ Ioo (-T) (2 * T)))
    (hd : ∀ ξ, ∀ s ∈ Ioo (-T) (2 * T), HasDerivAt (fun s' => h (ξ, s')) (hs (ξ, s)) s)
    {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ Ioo (-T / 2) (3 * T / 2)) :
    HasDerivAt (fun x' => Iplus c h (x', z.2))
      ((1 / c) * h (z.1 + c * z.2, 0) - (1 / c) * h (z.1, z.2) + (1 / c) * Iplus c hs z) z.1 ∧
    HasDerivAt (fun t' => Iplus c h (z.1, t'))
      (h (z.1 + c * z.2, 0) + Iplus c hs z) z.2 := by
  rcases z with ⟨x₀, t₀⟩
  rcases hz with ⟨_, ht0⟩
  dsimp only at ht0 ⊢
  let r : ℝ := min (T / 8) (c * T / 8)
  have hr : 0 < r := by positivity
  let K : ℝ × ℝ → ℝ := fun p => h (p.1, p.2 - p.1 / c)
  let Kw : ℝ × ℝ → ℝ := fun p => hs (p.1, p.2 - p.1 / c)
  have hF_fd : ∀ b₀ : ℝ, b₀ = x₀ + c * t₀ ∨ b₀ = x₀ →
      HasFDerivAt (fun p : ℝ × ℝ => ∫ ξ in x₀..p.1, K (ξ, p.2))
        (K (b₀, t₀ + x₀ / c) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (∫ ξ in x₀..b₀, Kw (ξ, t₀ + x₀ / c)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (b₀, t₀ + x₀ / c) := by
    intro b₀ hb₀
    have hmap := iplus_box_mapsTo (x₀ := x₀) hc hT ht0 hb₀
    refine hasFDerivAt_intervalIntegral_param hr (hh.comp (by fun_prop) hmap)
      (hhs.comp (by fun_prop) hmap) ?_
    intro ξ hξ w hw
    have hw_mem : w - ξ / c ∈ Ioo (-T) (2 * T) :=
      (hmap (Set.mk_mem_prod hξ (Ioo_subset_Icc_self hw))).2
    have hsub : HasDerivAt (fun w' => w' - ξ / c) 1 w := (hasDerivAt_id' w).sub_const (ξ / c)
    simpa [K, Kw, Function.comp_def] using (hd ξ (w - ξ / c) hw_mem).comp w hsub
  have hF1 := hF_fd (x₀ + c * t₀) (.inl rfl)
  have hF2 := hF_fd x₀ (.inr rfl)
  have hev := iplus_eventuallyEq_sub (x₀ := x₀) hc hT hh ht0
  have harg0 : t₀ + x₀ / c - (x₀ + c * t₀) / c = 0 := by field_simp; ring
  have hargx : t₀ + x₀ / c - x₀ / c = t₀ := by ring
  have hKw_eq : ∫ ξ in x₀..(x₀ + c * t₀), Kw (ξ, t₀ + x₀ / c) = c * Iplus c hs (x₀, t₀) := by
    unfold Iplus
    have : ∀ ξ, t₀ + x₀ / c - ξ / c = t₀ - (ξ - x₀) / c := fun ξ => by ring
    simp only [Kw, this]
    field_simp
  constructor
  · have hev_x : (fun x' => (1 / c) * ((∫ ξ in x₀..(x' + c * t₀), K (ξ, t₀ + x' / c)) -
        (∫ ξ in x₀..x', K (ξ, t₀ + x' / c)))) =ᶠ[nhds x₀] (fun x' => Iplus c h (x', t₀)) := by
      have hcont : ContinuousAt (fun x' : ℝ => (x', t₀)) x₀ := by fun_prop
      exact hcont.eventually hev
    have hg1 : HasDerivAt (fun x' : ℝ => (x' + c * t₀, t₀ + x' / c)) (1, 1 / c) x₀ :=
      ((hasDerivAt_id' x₀).add_const (c * t₀)).prodMk
        (((hasDerivAt_id' x₀).div_const c).const_add t₀)
    have hg2 : HasDerivAt (fun x' : ℝ => (x', t₀ + x' / c)) (1, 1 / c) x₀ :=
      (hasDerivAt_id' x₀).prodMk (((hasDerivAt_id' x₀).div_const c).const_add t₀)
    have hdiff := ((hF1.comp_hasDerivAt x₀ hg1).sub (hF2.comp_hasDerivAt x₀ hg2)).const_mul (1 / c)
    refine (hdiff.congr_of_eventuallyEq hev_x.symm).congr_deriv ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      intervalIntegral.integral_same, K, harg0, hargx, hKw_eq]
    field_simp; ring
  · have hev_t : (fun t' => (1 / c) * ((∫ ξ in x₀..(x₀ + c * t'), K (ξ, t' + x₀ / c)) -
        (∫ ξ in x₀..x₀, K (ξ, t' + x₀ / c)))) =ᶠ[nhds t₀] (fun t' => Iplus c h (x₀, t')) := by
      have hcont : ContinuousAt (fun t' : ℝ => (x₀, t')) t₀ := by fun_prop
      exact hcont.eventually hev
    have hg1 : HasDerivAt (fun t' : ℝ => (x₀ + c * t', t' + x₀ / c)) (c, 1) t₀ :=
      ((((hasDerivAt_id' t₀).const_mul c).congr_deriv (mul_one c)).const_add x₀).prodMk
        ((hasDerivAt_id' t₀).add_const (x₀ / c))
    have hzero : ∀ t', (∫ ξ in x₀..x₀, K (ξ, t' + x₀ / c)) = 0 := fun _ => intervalIntegral.integral_same
    have hev_t' : (fun t' => (1 / c) * (∫ ξ in x₀..(x₀ + c * t'), K (ξ, t' + x₀ / c))) =ᶠ[nhds t₀]
        (fun t' => Iplus c h (x₀, t')) := by
      simpa [hzero] using hev_t
    have hdiff := (hF1.comp_hasDerivAt t₀ hg1).const_mul (1 / c)
    refine (hdiff.congr_of_eventuallyEq hev_t'.symm).congr_deriv ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      K, harg0, hKw_eq]
    field_simp

private lemma continuousOn_Iminus {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {h : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h (univ ×ˢ Ioo (-T) (2 * T))) :
    ContinuousOn (Iminus c h) (univ ×ˢ Ioo (-T / 2) (3 * T / 2)) := by
  have hh' : ContinuousOn (fun p : ℝ × ℝ => h (-p.1, p.2)) (univ ×ˢ Ioo (-T) (2 * T)) :=
    hh.comp (by fun_prop) (fun p hp => ⟨trivial, hp.2⟩)
  exact (continuousOn_Iplus hc hT hh').comp (by fun_prop) (fun z hz => ⟨trivial, hz.2⟩)

private lemma hasDerivAt_Iminus {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {h hs : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h (univ ×ˢ Ioo (-T) (2 * T)))
    (hhs : ContinuousOn hs (univ ×ˢ Ioo (-T) (2 * T)))
    (hd : ∀ ξ, ∀ s ∈ Ioo (-T) (2 * T), HasDerivAt (fun s' => h (ξ, s')) (hs (ξ, s)) s)
    {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ Ioo (-T / 2) (3 * T / 2)) :
    HasDerivAt (fun x' => Iminus c h (x', z.2))
      (-(1 / c) * h (z.1 - c * z.2, 0) + (1 / c) * h (z.1, z.2) - (1 / c) * Iminus c hs z) z.1 ∧
    HasDerivAt (fun t' => Iminus c h (z.1, t'))
      (h (z.1 - c * z.2, 0) + Iminus c hs z) z.2 := by
  have hh' : ContinuousOn (fun p : ℝ × ℝ => h (-p.1, p.2)) (univ ×ˢ Ioo (-T) (2 * T)) :=
    hh.comp (by fun_prop) (fun p hp => ⟨trivial, hp.2⟩)
  have hhs' : ContinuousOn (fun p : ℝ × ℝ => hs (-p.1, p.2)) (univ ×ˢ Ioo (-T) (2 * T)) :=
    hhs.comp (by fun_prop) (fun p hp => ⟨trivial, hp.2⟩)
  have hd' : ∀ ξ, ∀ s ∈ Ioo (-T) (2 * T),
      HasDerivAt (fun s' => h (-ξ, s')) (hs (-ξ, s)) s := fun ξ s hs => hd (-ξ) s hs
  have hres := hasDerivAt_Iplus hc hT hh' hhs' hd' (z := (-z.1, z.2)) ⟨trivial, hz.2⟩
  constructor
  · have hcomp := hres.1.comp z.1 (hasDerivAt_id' z.1).neg
    refine hcomp.congr_deriv ?_
    simp only [Iminus, show -(-z.1 + c * z.2) = z.1 - c * z.2 by ring, neg_neg]
    ring
  · refine hres.2.congr_deriv ?_
    simp only [Iminus, show -(-z.1 + c * z.2) = z.1 - c * z.2 by ring]

private theorem duhamel_sol {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {g gx gs gss : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (univ ×ˢ Ioo (-T) (2 * T)))
    (hgx : ContinuousOn gx (univ ×ˢ Ioo (-T) (2 * T)))
    (hgs : ContinuousOn gs (univ ×ˢ Ioo (-T) (2 * T)))
    (hgss : ContinuousOn gss (univ ×ˢ Ioo (-T) (2 * T)))
    (hdx : ∀ ξ, ∀ s ∈ Ioo (-T) (2 * T), HasDerivAt (fun ξ' => g (ξ', s)) (gx (ξ, s)) ξ)
    (hds : ∀ ξ, ∀ s ∈ Ioo (-T) (2 * T), HasDerivAt (fun s' => g (ξ, s')) (gs (ξ, s)) s)
    (hdss : ∀ ξ, ∀ s ∈ Ioo (-T) (2 * T), HasDerivAt (fun s' => gs (ξ, s')) (gss (ξ, s)) s)
    (hodd0 : ∀ y, ∀ s ∈ Ioo (-T) (2 * T), g (-y, s) = -g (y, s))
    (hodd1 : ∀ y, ∀ s ∈ Ioo (-T) (2 * T), g (1 - y, s) = -g (1 + y, s)) :
    let U : Set (ℝ × ℝ) := univ ×ˢ Ioo (-T / 2) (3 * T / 2)
    ∃ (V Vx Vt Vxx Vtt : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 3 V U ∧
      (∀ t ∈ Ioo (-T / 2) (3 * T / 2), V (0, t) = 0 ∧ V (1, t) = 0) ∧
      (∀ x, V (x, 0) = 0 ∧ HasDerivAt (fun t => V (x, t)) 0 0) ∧
      (∀ z ∈ U,
        HasDerivAt (fun x' => V (x', z.2)) (Vx z) z.1 ∧
        HasDerivAt (fun x' => Vx (x', z.2)) (Vxx z) z.1 ∧
        HasDerivAt (fun t' => V (z.1, t')) (Vt z) z.2 ∧
        HasDerivAt (fun t' => Vt (z.1, t')) (Vtt z) z.2 ∧
        Vtt z - c ^ 2 * Vxx z = g z) := by
  intro U
  let G : ℝ × ℝ → ℝ := fun p => ∫ s in (0 : ℝ)..p.2, g (p.1, s)
  let V : ℝ × ℝ → ℝ := fun z => (1 / 2) * (Iplus c G z + Iminus c G z)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hG_cont : ContinuousOn G (univ ×ˢ Ioo (-T) (2 * T)) := by
    rintro ⟨ξ₀, τ₀⟩ ⟨_, hτ0⟩
    apply ContinuousAt.continuousWithinAt
    let r := min ((τ₀ + T) / 2) ((2 * T - τ₀) / 2)
    have hr : 0 < r := lt_min (by linarith [hτ0.1]) (by linarith [hτ0.2])
    have hK : ContinuousOn (fun p : ℝ × ℝ => g (p.2, p.1))
        (Icc (min 0 (τ₀ - r)) (max 0 (τ₀ + r)) ×ˢ Icc (ξ₀ - r) (ξ₀ + r)) := by
      refine hg.comp (by fun_prop) ?_
      rintro ⟨s, ξ⟩ ⟨⟨hs1, hs2⟩, _⟩
      refine ⟨trivial, ?_, ?_⟩
      · have : -T < min 0 (τ₀ - r) := lt_min (by linarith) (by linarith [min_le_left ((τ₀ + T) / 2) ((2 * T - τ₀) / 2)])
        linarith
      · have : max 0 (τ₀ + r) < 2 * T := max_lt (by linarith) (by linarith [min_le_right ((τ₀ + T) / 2) ((2 * T - τ₀) / 2)])
        linarith
    have hF := continuousAt_intervalIntegral_param hr hK
    have hswap : ContinuousAt (fun q : ℝ × ℝ => (q.2, q.1)) (ξ₀, τ₀) := by fun_prop
    exact hF.tendsto.comp hswap.tendsto
  have hG_ds : ∀ ξ, ∀ τ ∈ Ioo (-T) (2 * T), HasDerivAt (fun τ' => G (ξ, τ')) (g (ξ, τ)) τ := by
    intro ξ τ hτ
    have hcont : ContinuousOn (fun s => g (ξ, s)) (Ioo (-T) (2 * T)) :=
      hg.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨trivial, hs⟩)
    have hint : IntervalIntegrable (fun s => g (ξ, s)) MeasureTheory.volume 0 τ :=
      (hcont.mono (fun s hs => by
        rw [Set.uIcc_eq_union] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith, by linarith [hτ.2]⟩
        · exact ⟨by linarith [hτ.1], by linarith⟩)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont τ hτ) (hcont.continuousAt (Ioo_mem_nhds hτ.1 hτ.2))
  have hG0 : ∀ ξ, G (ξ, 0) = 0 := fun _ => intervalIntegral.integral_same
  let Vx : ℝ × ℝ → ℝ := fun z => (1 / (2 * c)) * (Iplus c g z - Iminus c g z)
  let Vt : ℝ × ℝ → ℝ := fun z => (1 / 2) * (Iplus c g z + Iminus c g z)
  let Vxx : ℝ × ℝ → ℝ := fun z => (1 / (2 * c ^ 2)) *
    (g (z.1 + c * z.2, 0) + g (z.1 - c * z.2, 0) - 2 * g z + Iplus c gs z + Iminus c gs z)
  let Vxt : ℝ × ℝ → ℝ := fun z => (1 / (2 * c)) *
    (g (z.1 + c * z.2, 0) - g (z.1 - c * z.2, 0) + Iplus c gs z - Iminus c gs z)
  let Vtt : ℝ × ℝ → ℝ := fun z => (1 / 2) *
    (g (z.1 + c * z.2, 0) + g (z.1 - c * z.2, 0) + Iplus c gs z + Iminus c gs z)
  have hV_dx : ∀ z ∈ U, HasDerivAt (fun x' => V (x', z.2)) (Vx z) z.1 := fun z hz => by
    have h1 := (hasDerivAt_Iplus hc hT hG_cont hg hG_ds hz).1
    have h2 := (hasDerivAt_Iminus hc hT hG_cont hg hG_ds hz).1
    refine ((h1.add h2).const_mul (1 / 2)).congr_deriv ?_
    simp only [Vx, hG0]; field_simp; ring
  have hV_dt : ∀ z ∈ U, HasDerivAt (fun t' => V (z.1, t')) (Vt z) z.2 := fun z hz => by
    have h1 := (hasDerivAt_Iplus hc hT hG_cont hg hG_ds hz).2
    have h2 := (hasDerivAt_Iminus hc hT hG_cont hg hG_ds hz).2
    refine ((h1.add h2).const_mul (1 / 2)).congr_deriv ?_
    simp only [Vt, hG0]; ring
  have hVx_dx : ∀ z ∈ U, HasDerivAt (fun x' => Vx (x', z.2)) (Vxx z) z.1 := fun z hz => by
    have h1 := (hasDerivAt_Iplus hc hT hg hgs hds hz).1
    have h2 := (hasDerivAt_Iminus hc hT hg hgs hds hz).1
    refine ((h1.sub h2).const_mul (1 / (2 * c))).congr_deriv ?_
    simp only [Vxx]; field_simp; ring
  have hVx_dt : ∀ z ∈ U, HasDerivAt (fun t' => Vx (z.1, t')) (Vxt z) z.2 := fun z hz => by
    have h1 := (hasDerivAt_Iplus hc hT hg hgs hds hz).2
    have h2 := (hasDerivAt_Iminus hc hT hg hgs hds hz).2
    refine ((h1.sub h2).const_mul (1 / (2 * c))).congr_deriv ?_
    simp only [Vxt]; ring
  have hVt_dx : ∀ z ∈ U, HasDerivAt (fun x' => Vt (x', z.2)) (Vxt z) z.1 := fun z hz => by
    have h1 := (hasDerivAt_Iplus hc hT hg hgs hds hz).1
    have h2 := (hasDerivAt_Iminus hc hT hg hgs hds hz).1
    refine ((h1.add h2).const_mul (1 / 2)).congr_deriv ?_
    simp only [Vxt]; field_simp; ring
  have hVt_dt : ∀ z ∈ U, HasDerivAt (fun t' => Vt (z.1, t')) (Vtt z) z.2 := fun z hz => by
    have h1 := (hasDerivAt_Iplus hc hT hg hgs hds hz).2
    have h2 := (hasDerivAt_Iminus hc hT hg hgs hds hz).2
    refine ((h1.add h2).const_mul (1 / 2)).congr_deriv ?_
    simp only [Vtt]; ring
  have h0_mem : (0 : ℝ) ∈ Ioo (-T) (2 * T) := ⟨by linarith, by linarith⟩
  have hU_sub : U ⊆ univ ×ˢ Ioo (-T) (2 * T) := prod_mono Subset.rfl (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hB1 : ContDiffOn ℝ (1 : ℕ) (fun z : ℝ × ℝ => g (z.1 + c * z.2, 0)) U :=
    contDiffOn_succ_of_coords (n := 0) hU
      (Fx := fun z => gx (z.1 + c * z.2, 0))
      (Ft := fun z => c * gx (z.1 + c * z.2, 0))
      (fun z _ => by
        simpa [Function.comp_def] using (hdx (z.1 + c * z.2) 0 h0_mem).comp z.1 ((hasDerivAt_id' z.1).add_const (c * z.2)))
      (fun z _ => by
        have ht' : HasDerivAt (fun t' => z.1 + c * t') c z.2 :=
          (((hasDerivAt_id' z.2).const_mul c).congr_deriv (mul_one c)).const_add z.1
        simpa [Function.comp_def, mul_comm] using (hdx (z.1 + c * z.2) 0 h0_mem).comp z.2 ht')
      (contDiffOn_zero.mpr (hgx.comp (by fun_prop) (fun z _ => ⟨trivial, h0_mem⟩)))
      (contDiffOn_zero.mpr (continuousOn_const.mul (hgx.comp (by fun_prop) (fun z _ => ⟨trivial, h0_mem⟩))))
  have hB2 : ContDiffOn ℝ (1 : ℕ) (fun z : ℝ × ℝ => g (z.1 - c * z.2, 0)) U :=
    contDiffOn_succ_of_coords (n := 0) hU
      (Fx := fun z => gx (z.1 - c * z.2, 0))
      (Ft := fun z => -c * gx (z.1 - c * z.2, 0))
      (fun z _ => by
        simpa [Function.comp_def] using (hdx (z.1 - c * z.2) 0 h0_mem).comp z.1 ((hasDerivAt_id' z.1).sub_const (c * z.2)))
      (fun z _ => by
        have ht' : HasDerivAt (fun t' => z.1 - c * t') (-c) z.2 :=
          ((hasDerivAt_const z.2 z.1).sub (((hasDerivAt_id' z.2).const_mul c).congr_deriv (mul_one c))).congr_deriv (by ring)
        have hcomp := (hdx (z.1 - c * z.2) 0 h0_mem).comp z.2 ht'
        simpa [Function.comp_def] using hcomp.congr_deriv (show gx (z.1 - c * z.2, 0) * (-c) = -c * gx (z.1 - c * z.2, 0) by ring))
      (contDiffOn_zero.mpr (hgx.comp (by fun_prop) (fun z _ => ⟨trivial, h0_mem⟩)))
      (contDiffOn_zero.mpr (continuousOn_const.mul (hgx.comp (by fun_prop) (fun z _ => ⟨trivial, h0_mem⟩))))
  have hB3 : ContDiffOn ℝ (1 : ℕ) g U :=
    contDiffOn_succ_of_coords (n := 0) hU
      (fun z hz => hdx z.1 z.2 (hU_sub hz).2)
      (fun z hz => hds z.1 z.2 (hU_sub hz).2)
      (contDiffOn_zero.mpr (hgx.mono hU_sub))
      (contDiffOn_zero.mpr (hgs.mono hU_sub))
  have hB4 : ContDiffOn ℝ (1 : ℕ) (Iplus c gs) U :=
    contDiffOn_succ_of_coords (n := 0) hU
      (fun z hz => (hasDerivAt_Iplus hc hT hgs hgss hdss hz).1)
      (fun z hz => (hasDerivAt_Iplus hc hT hgs hgss hdss hz).2)
      (contDiffOn_zero.mpr (((continuousOn_const.mul (hgs.comp (by fun_prop) (fun z _ => ⟨trivial, h0_mem⟩))).sub
        (continuousOn_const.mul (hgs.mono hU_sub))).add
        (continuousOn_const.mul (continuousOn_Iplus hc hT hgss))))
      (contDiffOn_zero.mpr ((hgs.comp (by fun_prop) (fun z _ => ⟨trivial, h0_mem⟩)).add
        (continuousOn_Iplus hc hT hgss)))
  have hB5 : ContDiffOn ℝ (1 : ℕ) (Iminus c gs) U :=
    contDiffOn_succ_of_coords (n := 0) hU
      (fun z hz => (hasDerivAt_Iminus hc hT hgs hgss hdss hz).1)
      (fun z hz => (hasDerivAt_Iminus hc hT hgs hgss hdss hz).2)
      (contDiffOn_zero.mpr (((continuousOn_const.mul (hgs.comp (by fun_prop) (fun z _ => ⟨trivial, h0_mem⟩))).add
        (continuousOn_const.mul (hgs.mono hU_sub))).sub
        (continuousOn_const.mul (continuousOn_Iminus hc hT hgss))))
      (contDiffOn_zero.mpr ((hgs.comp (by fun_prop) (fun z _ => ⟨trivial, h0_mem⟩)).add
        (continuousOn_Iminus hc hT hgss)))
  have hVxx_cd : ContDiffOn ℝ (1 : ℕ) Vxx U :=
    contDiffOn_const.mul ((((hB1.add hB2).sub (contDiffOn_const.mul hB3)).add hB4).add hB5)
  have hVxt_cd : ContDiffOn ℝ (1 : ℕ) Vxt U :=
    contDiffOn_const.mul (((hB1.sub hB2).add hB4).sub hB5)
  have hVtt_cd : ContDiffOn ℝ (1 : ℕ) Vtt U :=
    contDiffOn_const.mul (((hB1.add hB2).add hB4).add hB5)
  have hVx_cd : ContDiffOn ℝ (2 : ℕ) Vx U :=
    contDiffOn_succ_of_coords (n := 1) hU hVx_dx hVx_dt hVxx_cd hVxt_cd
  have hVt_cd : ContDiffOn ℝ (2 : ℕ) Vt U :=
    contDiffOn_succ_of_coords (n := 1) hU hVt_dx hVt_dt hVxt_cd hVtt_cd
  have hV_cd : ContDiffOn ℝ 3 V U :=
    contDiffOn_succ_of_coords (n := 2) hU hV_dx hV_dt hVx_cd hVt_cd
  have hG_odd0 : ∀ y, ∀ τ ∈ Ioo (-T) (2 * T), G (-y, τ) = -G (y, τ) := by
    intro y τ hτ
    simp only [G, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs_mem : s ∈ Ioo (-T) (2 * T) := by
      rw [Set.uIcc_eq_union] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith, by linarith [hτ.2]⟩
      · exact ⟨by linarith [hτ.1], by linarith⟩
    exact hodd0 y s hs_mem
  have hG_odd1 : ∀ y, ∀ τ ∈ Ioo (-T) (2 * T), G (2 - y, τ) = -G (y, τ) := by
    intro y τ hτ
    simp only [G, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs_mem : s ∈ Ioo (-T) (2 * T) := by
      rw [Set.uIcc_eq_union] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith, by linarith [hτ.2]⟩
      · exact ⟨by linarith [hτ.1], by linarith⟩
    have := hodd1 (y - 1) s hs_mem
    simpa [show 1 - (y - 1) = 2 - y by ring, show 1 + (y - 1) = y by ring] using this
  have hbd : ∀ t ∈ Ioo (-T / 2) (3 * T / 2), V (0, t) = 0 ∧ V (1, t) = 0 := by
    intro t ht
    constructor
    · simp only [V, Iminus, Iplus, neg_zero]
      have hcongr : ∫ ξ in (0 : ℝ)..(0 + c * t), G (-ξ, t - (ξ - 0) / c) =
          -(∫ ξ in (0 : ℝ)..(0 + c * t), G (ξ, t - (ξ - 0) / c)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun ξ hξ => ?_
        have hτ : t - (ξ - 0) / c ∈ Ioo (-T) (2 * T) := by
          rw [Set.uIcc_eq_union] at hξ
          rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hq1 : 0 ≤ (ξ - 0) / c := div_nonneg (by linarith) hc.le
            have hq2 : (ξ - 0) / c ≤ t := (div_le_iff₀ hc).mpr (by linarith)
            exact ⟨by linarith, by linarith [ht.2]⟩
          · have hq1 : t ≤ (ξ - 0) / c := (le_div_iff₀ hc).mpr (by linarith)
            have hq2 : (ξ - 0) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
            exact ⟨by linarith [ht.1], by linarith⟩
        exact hG_odd0 ξ _ hτ
      rw [hcongr]; ring
    · simp only [V, Iminus, Iplus]
      have hshift := intervalIntegral.integral_comp_sub_right
        (f := fun η => G (-η, t - (η - (-1 : ℝ)) / c)) (a := (1 : ℝ)) (b := 1 + c * t) (2 : ℝ)
      have h1 : (1 : ℝ) - 2 = -1 := by ring
      have h2 : 1 + c * t - 2 = -1 + c * t := by ring
      rw [h1, h2] at hshift
      rw [← hshift]
      have hcongr : ∫ ξ in (1 : ℝ)..(1 + c * t), G (-(ξ - 2), t - (ξ - 2 - -1) / c) =
          -(∫ ξ in (1 : ℝ)..(1 + c * t), G (ξ, t - (ξ - 1) / c)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun ξ hξ => ?_
        have hτ : t - (ξ - 1) / c ∈ Ioo (-T) (2 * T) := by
          rw [Set.uIcc_eq_union] at hξ
          rcases hξ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · have hq1 : 0 ≤ (ξ - 1) / c := div_nonneg (by linarith) hc.le
            have hq2 : (ξ - 1) / c ≤ t := (div_le_iff₀ hc).mpr (by linarith)
            exact ⟨by linarith, by linarith [ht.2]⟩
          · have hq1 : t ≤ (ξ - 1) / c := (le_div_iff₀ hc).mpr (by linarith)
            have hq2 : (ξ - 1) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
            exact ⟨by linarith [ht.1], by linarith⟩
        have heq1 : -(ξ - 2) = 2 - ξ := by ring
        have heq2 : ξ - 2 - -1 = ξ - 1 := by ring
        rw [heq1, heq2]
        exact hG_odd1 ξ _ hτ
      rw [hcongr]; ring
  have hic : ∀ x, V (x, 0) = 0 ∧ HasDerivAt (fun t => V (x, t)) 0 0 := fun x => by
    constructor
    · simp [V, Iplus, Iminus]
    · have h0U : (x, (0 : ℝ)) ∈ U := ⟨trivial, by linarith, by linarith⟩
      simpa [Vt, Iplus, Iminus] using hV_dt (x, 0) h0U
  refine ⟨V, Vx, Vt, Vxx, Vtt, hV_cd, hbd, hic, fun z hz => ?_⟩
  refine ⟨hV_dx z hz, hVx_dx z hz, hV_dt z hz, hVt_dt z hz, ?_⟩
  simp only [Vtt, Vxx]
  field_simp; ring

/-!
Part 5: Homogeneous d'Alembert solution and boundary corrector assembly
-/

private lemma free_dalembert {c : ℝ} (hc : 0 < c) {p q : ℝ → ℝ}
    (hp : ContDiffOn ℝ ∞ p (Icc 0 1)) (hq : ContDiffOn ℝ ∞ q (Icc 0 1))
    (hp0 : p 0 = 0) (hp1 : p 1 = 0)
    (hp20 : derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1) 0 = 0)
    (hp21 : derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1) 1 = 0)
    (hq0 : q 0 = 0) (hq1 : q 1 = 0)
    (hq20 : derivWithin (derivWithin q (Icc 0 1)) (Icc 0 1) 0 = 0)
    (hq21 : derivWithin (derivWithin q (Icc 0 1)) (Icc 0 1) 1 = 0) :
    ∃ (v : ℝ × ℝ → ℝ) (vx vt vxx vtt : ℝ × ℝ → ℝ),
      ContDiff ℝ 3 v ∧
      (∀ t, v (0, t) = 0 ∧ v (1, t) = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, v (x, 0) = p x ∧ vt (x, 0) = q x) ∧
      (∀ z : ℝ × ℝ,
        HasDerivAt (fun x' => v (x', z.2)) (vx z) z.1 ∧
        HasDerivAt (fun x' => vx (x', z.2)) (vxx z) z.1 ∧
        HasDerivAt (fun t' => v (z.1, t')) (vt z) z.2 ∧
        HasDerivAt (fun t' => vt (z.1, t')) (vtt z) z.2 ∧
        vtt z - c ^ 2 * vxx z = 0) := by
  let P := oddExt p
  let Q0 := oddExt q
  have hP3 : ContDiff ℝ 3 P := contDiff_three_oddExt hp hp0 hp1 hp20 hp21
  have hQ03 : ContDiff ℝ 3 Q0 := contDiff_three_oddExt hq hq0 hq1 hq20 hq21
  let Q := fun x => ∫ y in (0 : ℝ)..x, Q0 y
  have hDQ : ∀ x, HasDerivAt Q (Q0 x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hQ03.continuous.intervalIntegrable _ _)
      hQ03.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hQ03.continuous.continuousAt
  have hQ3 : ContDiff ℝ 3 Q := by
    have hQ4 : ContDiff ℝ 4 Q := by
      rw [show (4 : WithTop ℕ∞) = (3 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hDQ x).differentiableAt, by simp, ?_⟩
      rwa [show deriv Q = Q0 from funext fun x => (hDQ x).deriv]
    exact hQ4.of_le (by norm_num)
  let A : ℝ → ℝ := fun x => P x / 2 + Q x / (2 * c)
  let B : ℝ → ℝ := fun x => P x / 2 - Q x / (2 * c)
  have hA3 : ContDiff ℝ 3 A := (hP3.div_const 2).add (hQ3.div_const (2 * c))
  have hB3 : ContDiff ℝ 3 B := (hP3.div_const 2).sub (hQ3.div_const (2 * c))
  have hA1 : ContDiff ℝ 2 (deriv A) := by
    have h := (contDiff_succ_iff_deriv (n := 2)).mp hA3
    exact h.2.2
  have hB1 : ContDiff ℝ 2 (deriv B) := by
    have h := (contDiff_succ_iff_deriv (n := 2)).mp hB3
    exact h.2.2
  have hdA : ∀ x, HasDerivAt A (deriv A x) x := fun x => (hA3.differentiable (by norm_num) x).hasDerivAt
  have hdB : ∀ x, HasDerivAt B (deriv B x) x := fun x => (hB3.differentiable (by norm_num) x).hasDerivAt
  have hddA : ∀ x, HasDerivAt (deriv A) (deriv (deriv A) x) x := fun x =>
    (hA1.differentiable (by norm_num) x).hasDerivAt
  have hddB : ∀ x, HasDerivAt (deriv B) (deriv (deriv B) x) x := fun x =>
    (hB1.differentiable (by norm_num) x).hasDerivAt
  -- Symmetry of Q about 0 and 1: Q (a + y) = Q (a - y)
  have hQ_even : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ y : ℝ, Q (a + y) = Q (a - y) := by
    intro a ha y
    let H : ℝ → ℝ := fun z => Q (a + z) - Q (a - z)
    have hH : ∀ z, HasDerivAt H 0 z := fun z => by
      have h1 := (hDQ (a + z)).comp z ((hasDerivAt_id' z).const_add a)
      have h2 := (hDQ (a - z)).comp z ((hasDerivAt_const z a).sub (hasDerivAt_id' z))
      have hodd : Q0 (a - z) = -Q0 (a + z) := by
        rcases ha with rfl | rfl
        · simpa using oddExt_neg hq0 hq1 z
        · exact oddExt_symm_one hq0 hq1 z
      refine (h1.sub h2).congr_deriv ?_
      rw [hodd]; ring
    have he := is_const_of_deriv_eq_zero (fun z => (hH z).differentiableAt)
      (fun z => (hH z).deriv) y 0
    simp only [H, add_zero, sub_zero, sub_self] at he
    linarith
  have hP_odd : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ y : ℝ, P (a + y) + P (a - y) = 0 := by
    intro a ha y
    rcases ha with rfl | rfl
    · simp only [zero_add, zero_sub, P]; linarith [oddExt_neg hp0 hp1 y]
    · simp only [P]; linarith [oddExt_symm_one hp0 hp1 y]
  have hAB_bd : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ y : ℝ, A (a + y) + B (a - y) = 0 := by
    intro a ha y
    simp only [A, B]
    rw [hQ_even a ha y]
    linarith [hP_odd a ha y]
  have hAB_ic : ∀ x ∈ Icc (0 : ℝ) 1,
      A x + B x = p x ∧ deriv A x * c + deriv B x * (-c) = q x := by
    intro x hx
    constructor
    · simp only [A, B]; rw [show P x = p x from oddExt_eq_on_Icc hx]; ring
    · have h1 := (hP3.differentiable (by norm_num) x).hasDerivAt.div_const 2
      have h2 := (hDQ x).div_const (2 * c)
      have hda : deriv A x = deriv P x / 2 + Q0 x / (2 * c) := (h1.add h2).deriv
      have hdb : deriv B x = deriv P x / 2 - Q0 x / (2 * c) := (h1.sub h2).deriv
      rw [hda, hdb, show Q0 x = q x from oddExt_eq_on_Icc hx]
      field_simp; ring
  let v : ℝ × ℝ → ℝ := fun z => A (z.1 + c * z.2) + B (z.1 - c * z.2)
  let vx : ℝ × ℝ → ℝ := fun z => deriv A (z.1 + c * z.2) + deriv B (z.1 - c * z.2)
  let vt : ℝ × ℝ → ℝ := fun z => deriv A (z.1 + c * z.2) * c + deriv B (z.1 - c * z.2) * (-c)
  let vxx : ℝ × ℝ → ℝ := fun z => deriv (deriv A) (z.1 + c * z.2) + deriv (deriv B) (z.1 - c * z.2)
  let vtt : ℝ × ℝ → ℝ := fun z =>
    deriv (deriv A) (z.1 + c * z.2) * c * c + deriv (deriv B) (z.1 - c * z.2) * (-c) * (-c)
  have hv3 : ContDiff ℝ 3 v :=
    (hA3.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))).add
      (hB3.comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd)))
  refine ⟨v, vx, vt, vxx, vtt, hv3,
    fun t => ⟨hAB_bd 0 (.inl rfl) (c * t), hAB_bd 1 (.inr rfl) (c * t)⟩,
    fun x hx => by simpa [v, vt] using hAB_ic x hx, fun ⟨x, t⟩ => ?_⟩
  have hlt : HasDerivAt (fun r => x + c * r) c t :=
    (((hasDerivAt_id' t).const_mul c).congr_deriv (mul_one c)).const_add x
  have hrt : HasDerivAt (fun r => x - c * r) (-c) t :=
    ((hasDerivAt_const t x).sub (((hasDerivAt_id' t).const_mul c).congr_deriv (mul_one c))).congr_deriv (by ring)
  have hlx : HasDerivAt (fun y => y + c * t) 1 x := (hasDerivAt_id' x).add_const (c * t)
  have hrx : HasDerivAt (fun y => y - c * t) 1 x := (hasDerivAt_id' x).sub_const (c * t)
  refine ⟨((hdA _).comp x hlx).add ((hdB _).comp x hrx) |>.congr_deriv (by ring),
    ((hddA _).comp x hlx).add ((hddB _).comp x hrx) |>.congr_deriv (by ring),
    ((hdA _).comp t hlt).add ((hdB _).comp t hrt),
    (((hddA _).comp t hlt).mul_const c).add (((hddB _).comp t hrt).mul_const (-c)), ?_⟩
  simp only [vtt, vxx]; ring

theorem sufficient {ρ E T : ℝ} (hρ : 0 < ρ) (hE : 0 < E) (hT : 0 < T)
    {p q : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hp : ContDiffOn ℝ ∞ p (Icc 0 1))
    (hq : ContDiffOn ℝ ∞ q (Icc 0 1))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 1 ×ˢ Icc 0 T))
    (hp0 : p 0 = 0) (hp1 : p 1 = 0)
    (hcompat : ∀ a : ℝ, a = 0 ∨ a = 1 →
      q a = 0 ∧
      E * derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1) a + f (a, 0) = 0 ∧
      E * derivWithin (derivWithin q (Icc 0 1)) (Icc 0 1) a +
        derivWithin (fun t => f (a, t)) (Icc 0 T) 0 = 0) :
    ∃ u : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 3 u (Icc 0 1 ×ˢ Icc 0 T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, u (0, t) = 0 ∧ u (1, t) = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, u (x, 0) = p x ∧
        derivWithin (fun t => u (x, t)) (Icc 0 T) 0 = q x) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
        ρ * deriv (deriv (fun r => u (x, r))) t -
        E * deriv (deriv (fun y => u (y, t))) x = f (x, t) := by
  set Sx : Set ℝ := Icc 0 1
  set St : Set ℝ := Icc 0 T
  set S : Set (ℝ × ℝ) := Sx ×ˢ St
  have hUSx : UniqueDiffOn ℝ Sx := uniqueDiffOn_Icc (by norm_num)
  have hUSt : UniqueDiffOn ℝ St := uniqueDiffOn_Icc hT
  have h0Sx : (0 : ℝ) ∈ Sx := by simp [Sx]
  have h1Sx : (1 : ℝ) ∈ Sx := by simp [Sx]
  have h0St : (0 : ℝ) ∈ St := ⟨le_rfl, hT.le⟩
  let c : ℝ := Real.sqrt (E / ρ)
  have hc : 0 < c := by unfold c; positivity
  have hE_eq : E = ρ * c ^ 2 := by
    unfold c; rw [Real.sq_sqrt (by positivity)]; field_simp
  -- Step 1: Boundary corrector w
  let φ0 : ℝ → ℝ := fun x => ((1 - x) ^ 3 - (1 - x)) / 6
  let φ1 : ℝ → ℝ := fun x => (x ^ 3 - x) / 6
  let f0 : ℝ → ℝ := fun t => f (0, t)
  let f1 : ℝ → ℝ := fun t => f (1, t)
  have hf0_cd : ContDiffOn ℝ ∞ f0 St :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun t ht => ⟨h0Sx, ht⟩)
  have hf1_cd : ContDiffOn ℝ ∞ f1 St :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun t ht => ⟨h1Sx, ht⟩)
  let f0' := derivWithin f0 St
  let f1' := derivWithin f1 St
  let f0'' := derivWithin f0' St
  let f1'' := derivWithin f1' St
  have hf0'_cd : ContDiffOn ℝ ∞ f0' St := hf0_cd.derivWithin hUSt (by simp)
  have hf1'_cd : ContDiffOn ℝ ∞ f1' St := hf1_cd.derivWithin hUSt (by simp)
  have hf0''_cd : ContDiffOn ℝ ∞ f0'' St := hf0'_cd.derivWithin hUSt (by simp)
  have hf1''_cd : ContDiffOn ℝ ∞ f1'' St := hf1'_cd.derivWithin hUSt (by simp)
  have hφ0_cd : ContDiff ℝ ∞ φ0 := by fun_prop
  have hφ1_cd : ContDiff ℝ ∞ φ1 := by fun_prop
  have hφ0_0 : φ0 0 = 0 := by norm_num [φ0]
  have hφ0_1 : φ0 1 = 0 := by norm_num [φ0]
  have hφ1_0 : φ1 0 = 0 := by norm_num [φ1]
  have hφ1_1 : φ1 1 = 0 := by norm_num [φ1]
  have hφ0_d1 : ∀ x : ℝ, HasDerivAt φ0 (-(3 * (1 - x) ^ 2 - 1) / 6) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
    exact (((h1.pow 3).sub h1).div_const 6).congr_deriv (by ring)
  have hφ0_d2 : ∀ x : ℝ, HasDerivAt (fun y => -(3 * (1 - y) ^ 2 - 1) / 6) (1 - x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
    exact (((((h1.pow 2).const_mul 3).sub (hasDerivAt_const x (1 : ℝ))).neg).div_const 6).congr_deriv (by ring)
  have hφ1_d1 : ∀ x : ℝ, HasDerivAt φ1 ((3 * x ^ 2 - 1) / 6) x := fun x => by
    exact ((((hasDerivAt_id' x).pow 3).sub (hasDerivAt_id' x)).div_const 6).congr_deriv (by ring)
  have hφ1_d2 : ∀ x : ℝ, HasDerivAt (fun y => (3 * y ^ 2 - 1) / 6) x x := fun x => by
    exact (((((hasDerivAt_id' x).pow 2).const_mul 3).sub (hasDerivAt_const x (1 : ℝ))).div_const 6).congr_deriv (by ring)
  let w : ℝ × ℝ → ℝ := fun z => -(φ0 z.1 * f0 z.2 + φ1 z.1 * f1 z.2) / E
  let wt : ℝ × ℝ → ℝ := fun z => -(φ0 z.1 * f0' z.2 + φ1 z.1 * f1' z.2) / E
  let wtt : ℝ × ℝ → ℝ := fun z => -(φ0 z.1 * f0'' z.2 + φ1 z.1 * f1'' z.2) / E
  let wx : ℝ × ℝ → ℝ := fun z => -((-(3 * (1 - z.1) ^ 2 - 1) / 6) * f0 z.2 + ((3 * z.1 ^ 2 - 1) / 6) * f1 z.2) / E
  let wxx : ℝ × ℝ → ℝ := fun z => -((1 - z.1) * f0 z.2 + z.1 * f1 z.2) / E
  have hw_cd : ContDiffOn ℝ ∞ w S :=
    ((((hφ0_cd.comp_contDiffOn contDiffOn_fst).mul
      (hf0_cd.comp contDiffOn_snd (fun z hz => hz.2))).add
      ((hφ1_cd.comp_contDiffOn contDiffOn_fst).mul
      (hf1_cd.comp contDiffOn_snd (fun z hz => hz.2)))).neg).div_const E
  have hwtt_cd : ContDiffOn ℝ ∞ wtt S :=
    ((((hφ0_cd.comp_contDiffOn contDiffOn_fst).mul
      (hf0''_cd.comp contDiffOn_snd (fun z hz => hz.2))).add
      ((hφ1_cd.comp_contDiffOn contDiffOn_fst).mul
      (hf1''_cd.comp contDiffOn_snd (fun z hz => hz.2)))).neg).div_const E
  have hwxx_cd : ContDiffOn ℝ ∞ wxx S :=
    ((((((contDiffOn_const.sub contDiffOn_fst).mul (hf0_cd.comp contDiffOn_snd (fun z hz => hz.2))).add
      (contDiffOn_fst.mul (hf1_cd.comp contDiffOn_snd (fun z hz => hz.2)))).neg)).div_const E)
  have hw_dt : ∀ x, ∀ t ∈ St, HasDerivWithinAt (fun r => w (x, r)) (wt (x, t)) St t := fun x t ht => by
    have hd0 := (hf0_cd.differentiableOn (by simp) t ht).hasDerivWithinAt
    have hd1 := (hf1_cd.differentiableOn (by simp) t ht).hasDerivWithinAt
    exact ((((hd0.const_mul (φ0 x)).add (hd1.const_mul (φ1 x))).neg).div_const E).congr_deriv (by ring)
  have hwt_dt : ∀ x, ∀ t ∈ St, HasDerivWithinAt (fun r => wt (x, r)) (wtt (x, t)) St t := fun x t ht => by
    have hd0 := (hf0'_cd.differentiableOn (by simp) t ht).hasDerivWithinAt
    have hd1 := (hf1'_cd.differentiableOn (by simp) t ht).hasDerivWithinAt
    exact ((((hd0.const_mul (φ0 x)).add (hd1.const_mul (φ1 x))).neg).div_const E).congr_deriv (by ring)
  have hw_dx : ∀ x t, HasDerivAt (fun y => w (y, t)) (wx (x, t)) x := fun x t =>
    (((((hφ0_d1 x).mul_const (f0 t)).add ((hφ1_d1 x).mul_const (f1 t))).neg).div_const E).congr_deriv (by ring)
  have hwx_dx : ∀ x t, HasDerivAt (fun y => wx (y, t)) (wxx (x, t)) x := fun x t =>
    (((((hφ0_d2 x).mul_const (f0 t)).add ((hφ1_d2 x).mul_const (f1 t))).neg).div_const E).congr_deriv (by ring)
  have hwt_dx : ∀ x t, HasDerivAt (fun y => wt (y, t))
      (-((-(3 * (1 - x) ^ 2 - 1) / 6) * f0' t + ((3 * x ^ 2 - 1) / 6) * f1' t) / E) x := fun x t =>
    (((((hφ0_d1 x).mul_const (f0' t)).add ((hφ1_d1 x).mul_const (f1' t))).neg).div_const E).congr_deriv (by ring)
  have hwtx_dx : ∀ x t, HasDerivAt
      (fun y => -((-(3 * (1 - y) ^ 2 - 1) / 6) * f0' t + ((3 * y ^ 2 - 1) / 6) * f1' t) / E)
      (-((1 - x) * f0' t + x * f1' t) / E) x := fun x t =>
    (((((hφ0_d2 x).mul_const (f0' t)).add ((hφ1_d2 x).mul_const (f1' t))).neg).div_const E).congr_deriv (by ring)
  -- Step 2: Reduced initial data p̃, q̃ and reduced forcing F̃
  let ptilde : ℝ → ℝ := fun x => p x - w (x, 0)
  let qtilde : ℝ → ℝ := fun x => q x - wt (x, 0)
  let Ftilde : ℝ × ℝ → ℝ := fun z => (f z - (ρ * wtt z - E * wxx z)) / ρ
  have hpt_cd : ContDiffOn ℝ ∞ ptilde Sx :=
    hp.sub (hw_cd.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x hx => ⟨hx, h0St⟩))
  have hqt_cd : ContDiffOn ℝ ∞ qtilde Sx := by
    have hwt0 : ContDiffOn ℝ ∞ (fun x => wt (x, 0)) Sx :=
      ((((hφ0_cd.contDiffOn.mul (contDiffOn_const (c := f0' 0))).add
        (hφ1_cd.contDiffOn.mul (contDiffOn_const (c := f1' 0)))).neg).div_const E)
    exact hq.sub hwt0
  have hFt_cd : ContDiffOn ℝ ∞ Ftilde S :=
    (hf.sub ((contDiffOn_const.mul hwtt_cd).sub (contDiffOn_const.mul hwxx_cd))).div_const ρ
  have hpt0 : ptilde 0 = 0 := by simp [ptilde, w, hφ0_0, hφ1_0, hp0]
  have hpt1 : ptilde 1 = 0 := by simp [ptilde, w, hφ0_1, hφ1_1, hp1]
  have hqt0 : qtilde 0 = 0 := by simp [qtilde, wt, hφ0_0, hφ1_0, (hcompat 0 (.inl rfl)).1]
  have hqt1 : qtilde 1 = 0 := by simp [qtilde, wt, hφ0_1, hφ1_1, (hcompat 1 (.inr rfl)).1]
  have hpt2 : ∀ a : ℝ, a = 0 ∨ a = 1 →
      derivWithin (derivWithin ptilde Sx) Sx a = 0 := by
    intro a ha
    have haS : a ∈ Sx := by rcases ha with rfl | rfl <;> simp [Sx]
    have hd1 : ∀ x ∈ Sx, derivWithin ptilde Sx x = derivWithin p Sx x - wx (x, 0) := fun x hx => by
      have hp' := (hp.differentiableOn (by simp) x hx).hasDerivWithinAt
      have hw' := (hw_dx x 0).hasDerivWithinAt (s := Sx)
      exact (hp'.sub hw').derivWithin (hUSx x hx)
    have hd2 : derivWithin (derivWithin ptilde Sx) Sx a =
        derivWithin (derivWithin p Sx) Sx a - wxx (a, 0) := by
      rw [derivWithin_congr hd1 (hd1 a haS)]
      have hp'' := ((hp.derivWithin hUSx (m := ∞) (by simp)).differentiableOn (by simp) a haS).hasDerivWithinAt
      have hw'' := (hwx_dx a 0).hasDerivWithinAt (s := Sx)
      exact (hp''.sub hw'').derivWithin (hUSx a haS)
    rw [hd2]
    have hcomp2 := (hcompat a ha).2.1
    rcases ha with rfl | rfl
    · simp only [wxx, f0, f1, sub_zero, one_mul, zero_mul, add_zero]
      have : derivWithin (derivWithin p Sx) Sx 0 = -f (0, 0) / E := by
        rw [eq_div_iff hE.ne']; linarith
      rw [this]; ring
    · simp only [wxx, f0, f1, sub_self, zero_mul, one_mul, zero_add]
      have : derivWithin (derivWithin p Sx) Sx 1 = -f (1, 0) / E := by
        rw [eq_div_iff hE.ne']; linarith
      rw [this]; ring
  have hqt2 : ∀ a : ℝ, a = 0 ∨ a = 1 →
      derivWithin (derivWithin qtilde Sx) Sx a = 0 := by
    intro a ha
    have haS : a ∈ Sx := by rcases ha with rfl | rfl <;> simp [Sx]
    have hd1 : ∀ x ∈ Sx, derivWithin qtilde Sx x = derivWithin q Sx x -
        (-((-(3 * (1 - x) ^ 2 - 1) / 6) * f0' 0 + ((3 * x ^ 2 - 1) / 6) * f1' 0) / E) := fun x hx => by
      have hq' := (hq.differentiableOn (by simp) x hx).hasDerivWithinAt
      have hwt' := (hwt_dx x 0).hasDerivWithinAt (s := Sx)
      exact (hq'.sub hwt').derivWithin (hUSx x hx)
    have hd2 : derivWithin (derivWithin qtilde Sx) Sx a =
        derivWithin (derivWithin q Sx) Sx a - (-((1 - a) * f0' 0 + a * f1' 0) / E) := by
      rw [derivWithin_congr hd1 (hd1 a haS)]
      have hq'' := ((hq.derivWithin hUSx (m := ∞) (by simp)).differentiableOn (by simp) a haS).hasDerivWithinAt
      have hwt'' := (hwtx_dx a 0).hasDerivWithinAt (s := Sx)
      exact (hq''.sub hwt'').derivWithin (hUSx a haS)
    rw [hd2]
    have hcomp3 := (hcompat a ha).2.2
    rcases ha with rfl | rfl
    · simp only [f0', f0, sub_zero, one_mul, zero_mul, add_zero]
      have : derivWithin (derivWithin q Sx) Sx 0 = -derivWithin (fun t => f (0, t)) St 0 / E := by
        rw [eq_div_iff hE.ne']; linarith
      rw [this]; ring
    · simp only [f1', f1, sub_self, zero_mul, one_mul, zero_add]
      have : derivWithin (derivWithin q Sx) Sx 1 = -derivWithin (fun t => f (1, t)) St 0 / E := by
        rw [eq_div_iff hE.ne']; linarith
      rw [this]; ring
  have hFt0 : ∀ t ∈ St, Ftilde (0, t) = 0 := fun t _ => by
    simp only [Ftilde, wtt, wxx, hφ0_0, hφ1_0, f0, f1]
    field_simp; ring
  have hFt1 : ∀ t ∈ St, Ftilde (1, t) = 0 := fun t _ => by
    simp only [Ftilde, wtt, wxx, hφ0_1, hφ1_1, f0, f1]
    field_simp; ring
  -- Step 3: Homogeneous d'Alembert solution vhom
  obtain ⟨vhom, vhx, vht, vhxx, vhtt, hvh3, hvh_bd, hvh_ic, hvh_d⟩ :=
    free_dalembert hc hpt_cd hqt_cd hpt0 hpt1 (hpt2 0 (.inl rfl)) (hpt2 1 (.inr rfl))
      hqt0 hqt1 (hqt2 0 (.inl rfl)) (hqt2 1 (.inr rfl))
  -- Step 4: Extend Ftilde oddly in x and via Hestenes C² in t
  let Fx : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ Ftilde S z (1, 0)
  let Ft : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ Ftilde S z (0, 1)
  let Ftt : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ Ft S z (0, 1)
  have hFx_cd : ContDiffOn ℝ ∞ Fx S := contDiffOn_dir_infty hT hFt_cd (1, 0)
  have hFt_cd1 : ContDiffOn ℝ ∞ Ft S := contDiffOn_dir_infty hT hFt_cd (0, 1)
  have hFtt_cd : ContDiffOn ℝ ∞ Ftt S := contDiffOn_dir_infty hT hFt_cd1 (0, 1)
  have hdFt : DifferentiableOn ℝ Ftilde S := hFt_cd.differentiableOn (by simp)
  have hdFt1 : DifferentiableOn ℝ Ft S := hFt_cd1.differentiableOn (by simp)
  have hFt_bd0 : ∀ t ∈ St, Ft (0, t) = 0 := fun t ht => by
    have h1 := (hasDerivWithinAt_snd hdFt h0Sx ht).derivWithin (hUSt t ht)
    change (fderivWithin ℝ Ftilde S (0, t)) (0, 1) = 0
    rw [← h1]
    have hEq : EqOn (fun r => Ftilde (0, r)) (fun _ => (0 : ℝ)) St := hFt0
    rw [derivWithin_congr hEq (hFt0 t ht)]
    exact (hasDerivWithinAt_const t St (0 : ℝ)).derivWithin (hUSt t ht)
  have hFt_bd1 : ∀ t ∈ St, Ft (1, t) = 0 := fun t ht => by
    have h1 := (hasDerivWithinAt_snd hdFt h1Sx ht).derivWithin (hUSt t ht)
    change (fderivWithin ℝ Ftilde S (1, t)) (0, 1) = 0
    rw [← h1]
    have hEq : EqOn (fun r => Ftilde (1, r)) (fun _ => (0 : ℝ)) St := hFt1
    rw [derivWithin_congr hEq (hFt1 t ht)]
    exact (hasDerivWithinAt_const t St (0 : ℝ)).derivWithin (hUSt t ht)
  have hFtt_bd0 : ∀ t ∈ St, Ftt (0, t) = 0 := fun t ht => by
    have h1 := (hasDerivWithinAt_snd hdFt1 h0Sx ht).derivWithin (hUSt t ht)
    change (fderivWithin ℝ Ft S (0, t)) (0, 1) = 0
    rw [← h1]
    have hEq : EqOn (fun r => Ft (0, r)) (fun _ => (0 : ℝ)) St := hFt_bd0
    rw [derivWithin_congr hEq (hFt_bd0 t ht)]
    exact (hasDerivWithinAt_const t St (0 : ℝ)).derivWithin (hUSt t ht)
  have hFtt_bd1 : ∀ t ∈ St, Ftt (1, t) = 0 := fun t ht => by
    have h1 := (hasDerivWithinAt_snd hdFt1 h1Sx ht).derivWithin (hUSt t ht)
    change (fderivWithin ℝ Ft S (1, t)) (0, 1) = 0
    rw [← h1]
    have hEq : EqOn (fun r => Ft (1, r)) (fun _ => (0 : ℝ)) St := hFt_bd1
    rw [derivWithin_congr hEq (hFt_bd1 t ht)]
    exact (hasDerivWithinAt_const t St (0 : ℝ)).derivWithin (hUSt t ht)
  let oF : ℝ × ℝ → ℝ := fun z => oddExt (fun y => Ftilde (y, z.2)) z.1
  let eFx : ℝ × ℝ → ℝ := fun z => evenExt (fun y => Fx (y, z.2)) z.1
  let oFt : ℝ × ℝ → ℝ := fun z => oddExt (fun y => Ft (y, z.2)) z.1
  let oFtt : ℝ × ℝ → ℝ := fun z => oddExt (fun y => Ftt (y, z.2)) z.1
  have hoF_cont : ContinuousOn oF (univ ×ˢ St) := continuousOn_oddExt_2d hFt_cd.continuousOn hFt0 hFt1
  have heFx_cont : ContinuousOn eFx (univ ×ˢ St) := continuousOn_evenExt_2d hFx_cd.continuousOn
  have hoFt_cont : ContinuousOn oFt (univ ×ˢ St) := continuousOn_oddExt_2d hFt_cd1.continuousOn hFt_bd0 hFt_bd1
  have hoFtt_cont : ContinuousOn oFtt (univ ×ˢ St) := continuousOn_oddExt_2d hFtt_cd.continuousOn hFtt_bd0 hFtt_bd1
  let g : ℝ × ℝ → ℝ := fun z => hestenes T 5 (-20) 16 (fun s => oF (z.1, s)) z.2
  let gx : ℝ × ℝ → ℝ := fun z => hestenes T 5 (-20) 16 (fun s => eFx (z.1, s)) z.2
  let gs : ℝ × ℝ → ℝ := fun z => hestenes T (-5) 10 (-4) (fun s => oFt (z.1, s)) z.2
  let gss : ℝ × ℝ → ℝ := fun z => hestenes T 5 (-5) 1 (fun s => oFtt (z.1, s)) z.2
  have hg_cont : ContinuousOn g (univ ×ˢ Ioo (-T) (2 * T)) :=
    continuousOn_hestenes_2d hT (by norm_num) hoF_cont
  have hgx_cont : ContinuousOn gx (univ ×ˢ Ioo (-T) (2 * T)) :=
    continuousOn_hestenes_2d hT (by norm_num) heFx_cont
  have hgs_cont : ContinuousOn gs (univ ×ˢ Ioo (-T) (2 * T)) :=
    continuousOn_hestenes_2d hT (by norm_num) hoFt_cont
  have hgss_cont : ContinuousOn gss (univ ×ˢ Ioo (-T) (2 * T)) :=
    continuousOn_hestenes_2d hT (by norm_num) hoFtt_cont
  have hoF_dx : ∀ ξ, ∀ s ∈ St, HasDerivAt (fun ξ' => oF (ξ', s)) (eFx (ξ, s)) ξ := fun ξ s hs =>
    hasDerivAt_oddExt (hFt0 s hs) (hFt1 s hs) (fun x hx => hasDerivWithinAt_fst hdFt hx hs) ξ
  have hg_dx : ∀ ξ, ∀ s ∈ Ioo (-T) (2 * T), HasDerivAt (fun ξ' => g (ξ', s)) (gx (ξ, s)) ξ := by
    intro ξ s hs
    simp only [g, gx, hestenes]
    split_ifs with h1 h2
    · have s1 : -s ∈ St := ⟨by linarith, by linarith [hs.1]⟩
      have s2 : -s / 2 ∈ St := ⟨by linarith, by linarith [hs.1]⟩
      have s3 : -s / 4 ∈ St := ⟨by linarith, by linarith [hs.1]⟩
      exact (((hoF_dx ξ (-s) s1).const_mul 5).add ((hoF_dx ξ (-s / 2) s2).const_mul (-20))).add
        ((hoF_dx ξ (-s / 4) s3).const_mul 16)
    · exact hoF_dx ξ s ⟨not_lt.mp h1, h2⟩
    · have s1 : 2 * T - s ∈ St := ⟨by linarith [hs.2], by linarith [not_le.mp h2]⟩
      have s2 : T - (s - T) / 2 ∈ St := ⟨by linarith [hs.2], by linarith [not_le.mp h2]⟩
      have s3 : T - (s - T) / 4 ∈ St := ⟨by linarith [hs.2], by linarith [not_le.mp h2]⟩
      exact (((hoF_dx ξ (2 * T - s) s1).const_mul 5).add
        ((hoF_dx ξ (T - (s - T) / 2) s2).const_mul (-20))).add
        ((hoF_dx ξ (T - (s - T) / 4) s3).const_mul 16)
  have hoF_ds : ∀ ξ, ∀ s ∈ St, HasDerivWithinAt (fun s' => oF (ξ, s')) (oFt (ξ, s)) St s := by
    intro ξ s hs
    simp only [oF, oFt, oddExt]
    split_ifs with h1
    · have hr : ξ - 2 * (⌊ξ / 2⌋ : ℝ) ∈ Sx := ⟨by linarith [Int.floor_le (ξ / 2)], h1⟩
      exact hasDerivWithinAt_snd hdFt hr hs
    · have hr : 2 - (ξ - 2 * (⌊ξ / 2⌋ : ℝ)) ∈ Sx :=
        ⟨by linarith [Int.lt_floor_add_one (ξ / 2)], by linarith⟩
      exact (hasDerivWithinAt_snd hdFt hr hs).neg
  have hoFt_ds : ∀ ξ, ∀ s ∈ St, HasDerivWithinAt (fun s' => oFt (ξ, s')) (oFtt (ξ, s)) St s := by
    intro ξ s hs
    simp only [oFt, oFtt, oddExt]
    split_ifs with h1
    · have hr : ξ - 2 * (⌊ξ / 2⌋ : ℝ) ∈ Sx := ⟨by linarith [Int.floor_le (ξ / 2)], h1⟩
      exact hasDerivWithinAt_snd hdFt1 hr hs
    · have hr : 2 - (ξ - 2 * (⌊ξ / 2⌋ : ℝ)) ∈ Sx :=
        ⟨by linarith [Int.lt_floor_add_one (ξ / 2)], by linarith⟩
      exact (hasDerivWithinAt_snd hdFt1 hr hs).neg
  have hg_ds : ∀ ξ, ∀ s ∈ Ioo (-T) (2 * T), HasDerivAt (fun s' => g (ξ, s')) (gs (ξ, s)) s := by
    intro ξ s hs
    have h := hasDerivAt_hestenes (a1 := 5) (a2 := -20) (a3 := 16) hT (by norm_num) (by norm_num)
      (hoF_ds ξ) hs
    convert h using 2 <;> norm_num
  have hgs_ds : ∀ ξ, ∀ s ∈ Ioo (-T) (2 * T), HasDerivAt (fun s' => gs (ξ, s')) (gss (ξ, s)) s := by
    intro ξ s hs
    have h := hasDerivAt_hestenes (a1 := -5) (a2 := 10) (a3 := -4) hT (by norm_num) (by norm_num)
      (hoFt_ds ξ) hs
    convert h using 2 <;> norm_num
  have hg_odd0 : ∀ y, ∀ s ∈ Ioo (-T) (2 * T), g (-y, s) = -g (y, s) := by
    intro y s hs
    simp only [g, hestenes]
    split_ifs with h1 h2
    · have s1 : -s ∈ St := ⟨by linarith, by linarith [hs.1]⟩
      have s2 : -s / 2 ∈ St := ⟨by linarith, by linarith [hs.1]⟩
      have s3 : -s / 4 ∈ St := ⟨by linarith, by linarith [hs.1]⟩
      simp only [oF]
      rw [oddExt_neg (g := fun x => Ftilde (x, -s)) (hFt0 _ s1) (hFt1 _ s1),
        oddExt_neg (g := fun x => Ftilde (x, -s / 2)) (hFt0 _ s2) (hFt1 _ s2),
        oddExt_neg (g := fun x => Ftilde (x, -s / 4)) (hFt0 _ s3) (hFt1 _ s3)]
      ring
    · have s0 : s ∈ St := ⟨not_lt.mp h1, h2⟩
      exact oddExt_neg (g := fun x => Ftilde (x, s)) (hFt0 _ s0) (hFt1 _ s0) y
    · have s1 : 2 * T - s ∈ St := ⟨by linarith [hs.2], by linarith [not_le.mp h2]⟩
      have s2 : T - (s - T) / 2 ∈ St := ⟨by linarith [hs.2], by linarith [not_le.mp h2]⟩
      have s3 : T - (s - T) / 4 ∈ St := ⟨by linarith [hs.2], by linarith [not_le.mp h2]⟩
      simp only [oF]
      rw [oddExt_neg (g := fun x => Ftilde (x, 2 * T - s)) (hFt0 _ s1) (hFt1 _ s1),
        oddExt_neg (g := fun x => Ftilde (x, T - (s - T) / 2)) (hFt0 _ s2) (hFt1 _ s2),
        oddExt_neg (g := fun x => Ftilde (x, T - (s - T) / 4)) (hFt0 _ s3) (hFt1 _ s3)]
      ring
  have hg_odd1 : ∀ y, ∀ s ∈ Ioo (-T) (2 * T), g (1 - y, s) = -g (1 + y, s) := by
    intro y s hs
    simp only [g, hestenes]
    split_ifs with h1 h2
    · have s1 : -s ∈ St := ⟨by linarith, by linarith [hs.1]⟩
      have s2 : -s / 2 ∈ St := ⟨by linarith, by linarith [hs.1]⟩
      have s3 : -s / 4 ∈ St := ⟨by linarith, by linarith [hs.1]⟩
      simp only [oF]
      rw [oddExt_symm_one (g := fun x => Ftilde (x, -s)) (hFt0 _ s1) (hFt1 _ s1),
        oddExt_symm_one (g := fun x => Ftilde (x, -s / 2)) (hFt0 _ s2) (hFt1 _ s2),
        oddExt_symm_one (g := fun x => Ftilde (x, -s / 4)) (hFt0 _ s3) (hFt1 _ s3)]
      ring
    · have s0 : s ∈ St := ⟨not_lt.mp h1, h2⟩
      exact oddExt_symm_one (g := fun x => Ftilde (x, s)) (hFt0 _ s0) (hFt1 _ s0) y
    · have s1 : 2 * T - s ∈ St := ⟨by linarith [hs.2], by linarith [not_le.mp h2]⟩
      have s2 : T - (s - T) / 2 ∈ St := ⟨by linarith [hs.2], by linarith [not_le.mp h2]⟩
      have s3 : T - (s - T) / 4 ∈ St := ⟨by linarith [hs.2], by linarith [not_le.mp h2]⟩
      simp only [oF]
      rw [oddExt_symm_one (g := fun x => Ftilde (x, 2 * T - s)) (hFt0 _ s1) (hFt1 _ s1),
        oddExt_symm_one (g := fun x => Ftilde (x, T - (s - T) / 2)) (hFt0 _ s2) (hFt1 _ s2),
        oddExt_symm_one (g := fun x => Ftilde (x, T - (s - T) / 4)) (hFt0 _ s3) (hFt1 _ s3)]
      ring
  -- Step 5: Duhamel inhomogeneous solution V
  obtain ⟨V, Vx, Vt, Vxx, Vtt, hV_cd, hV_bd, hV_ic, hV_d⟩ :=
    duhamel_sol hc hT hg_cont hgx_cont hgs_cont hgss_cont hg_dx hg_ds hgs_ds hg_odd0 hg_odd1
  -- Step 6: Assemble u = w + vhom + V
  let u : ℝ × ℝ → ℝ := fun z => w z + vhom z + V z
  have hS_sub : S ⊆ univ ×ˢ Ioo (-T / 2) (3 * T / 2) :=
    fun z hz => ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · -- ContDiffOn ℝ 3 u S
    have hw3 : ContDiffOn ℝ 3 w S := hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)
    exact (hw3.add hvh3.contDiffOn).add (hV_cd.mono hS_sub)
  · -- Boundary conditions u (0, t) = 0 and u (1, t) = 0
    intro t ht
    have htU : t ∈ Ioo (-T / 2) (3 * T / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    constructor
    · simp only [u, w, hφ0_0, hφ1_0, (hvh_bd t).1, (hV_bd t htU).1]; ring
    · simp only [u, w, hφ0_1, hφ1_1, (hvh_bd t).2, (hV_bd t htU).2]; ring
  · -- Initial conditions u (x, 0) = p x and u_t (x, 0) = q x
    intro x hx
    constructor
    · simp only [u, (hvh_ic x hx).1, (hV_ic x).1, ptilde]; ring
    · have h1 := hw_dt x 0 h0St
      have h2 := (hvh_d (x, 0)).2.2.1.hasDerivWithinAt (s := St)
      have h3 := (hV_ic x).2.hasDerivWithinAt (s := St)
      have hsum : HasDerivWithinAt (fun t => u (x, t)) (wt (x, 0) + vht (x, 0) + 0) St 0 :=
        (h1.add h2).add h3
      rw [hsum.derivWithin (hUSt 0 h0St), (hvh_ic x hx).2]
      simp only [qtilde]; ring
  · -- PDE on (0, 1) × (0, T)
    intro x hx t ht
    have hxS : x ∈ Sx := Ioo_subset_Icc_self hx
    have htS : t ∈ St := Ioo_subset_Icc_self ht
    have htU : (x, t) ∈ univ ×ˢ Ioo (-T / 2) (3 * T / 2) := hS_sub ⟨hxS, htS⟩
    -- Time derivatives at (x, t)
    have hdt_all : ∀ r ∈ Ioo (0 : ℝ) T,
        HasDerivAt (fun s => u (x, s)) (wt (x, r) + vht (x, r) + Vt (x, r)) r := fun r hr => by
      have hrS : r ∈ St := Ioo_subset_Icc_self hr
      have hrU : (x, r) ∈ univ ×ˢ Ioo (-T / 2) (3 * T / 2) := hS_sub ⟨hxS, hrS⟩
      have h1 := (hw_dt x r hrS).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      have h2 := (hvh_d (x, r)).2.2.1
      have h3 := (hV_d (x, r) hrU).2.2.1
      exact (h1.add h2).add h3
    have hdtt : deriv (deriv (fun s => u (x, s))) t = wtt (x, t) + vhtt (x, t) + Vtt (x, t) := by
      have hev : deriv (fun s => u (x, s)) =ᶠ[nhds t] fun s => wt (x, s) + vht (x, s) + Vt (x, s) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun r hr => (hdt_all r hr).deriv
      rw [hev.deriv_eq]
      have h1 := (hwt_dt x t htS).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have h2 := (hvh_d (x, t)).2.2.2.1
      have h3 := (hV_d (x, t) htU).2.2.2.1
      exact ((h1.add h2).add h3).deriv
    -- Space derivatives at (x, t)
    have hdx_all : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun z => u (z, t)) (wx (y, t) + vhx (y, t) + Vx (y, t)) y := fun y hy => by
      have hyU : (y, t) ∈ univ ×ˢ Ioo (-T / 2) (3 * T / 2) := ⟨trivial, htU.2⟩
      have h1 := hw_dx y t
      have h2 := (hvh_d (y, t)).1
      have h3 := (hV_d (y, t) hyU).1
      exact (h1.add h2).add h3
    have hdxx : deriv (deriv (fun z => u (z, t))) x = wxx (x, t) + vhxx (x, t) + Vxx (x, t) := by
      have hev : deriv (fun z => u (z, t)) =ᶠ[nhds x] fun z => wx (z, t) + vhx (z, t) + Vx (z, t) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => (hdx_all y hy).deriv
      rw [hev.deriv_eq]
      have h1 := hwx_dx x t
      have h2 := (hvh_d (x, t)).2.1
      have h3 := (hV_d (x, t) htU).2.1
      exact ((h1.add h2).add h3).deriv
    rw [hdtt, hdxx]
    have hvh_pde := (hvh_d (x, t)).2.2.2.2
    have hV_pde := (hV_d (x, t) htU).2.2.2.2
    have hg_eq : g (x, t) = Ftilde (x, t) := by
      simp only [g, hestenes_eq_on_Icc htS, oF, oddExt_eq_on_Icc hxS]
    rw [hg_eq] at hV_pde
    have h1 : ρ * (vhtt (x, t) - c ^ 2 * vhxx (x, t)) = 0 := by rw [hvh_pde, mul_zero]
    have h2 : ρ * (Vtt (x, t) - c ^ 2 * Vxx (x, t)) = f (x, t) - (ρ * wtt (x, t) - E * wxx (x, t)) := by
      rw [hV_pde]; simp only [Ftilde]; field_simp
    rw [hE_eq] at h2 ⊢
    linarith

end OMA.P_mo_323880_c3

theorem OMA.solution : type_of% @OMA.S_mo_323880_c3.main := by
  intro ρ E T hρ hE hT p q f hp hq hf hp0 hp1
  exact ⟨fun ⟨u, hu, hbd, hic, hpde⟩ =>
      OMA.P_mo_323880_c3.necessary hT hf hu hbd hic hpde,
    fun hcompat =>
      OMA.P_mo_323880_c3.sufficient hρ hE hT hp hq hf hp0 hp1 hcompat⟩
