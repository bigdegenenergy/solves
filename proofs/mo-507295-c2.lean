import OMAStatements.S_mo_507295_c2

open OMA.S_mo_507295_c2
open scoped ContDiff
open ContinuousAlternatingMap

private theorem form_inv_zero (S : Space) (n : ℕ) : InvariantForm S.Γ (0 : Form n) := by
  refine ⟨contDiff_const, fun U f hf x hx => ?_⟩
  apply ContinuousAlternatingMap.ext
  intro w
  rfl

private theorem inv_add {S : Space} {n : ℕ} {a b : Form n}
    (ha : InvariantForm S.Γ a) (hb : InvariantForm S.Γ b) : InvariantForm S.Γ (a + b) := by
  refine ⟨ha.1.add hb.1, fun U f hf x hx => ?_⟩
  change ((a (f x) + b (f x)).compContinuousLinearMap _) = a x + b x
  rw [← ha.2 U f hf x hx, ← hb.2 U f hf x hx]
  apply ContinuousAlternatingMap.ext
  intro w
  rfl

private theorem inv_smul {S : Space} {n : ℕ} (r : ℝ) {a : Form n}
    (ha : InvariantForm S.Γ a) : InvariantForm S.Γ (r • a) := by
  refine ⟨ha.1.const_smul r, fun U f hf x hx => ?_⟩
  change ((r • a (f x)).compContinuousLinearMap _) = r • a x
  rw [← ha.2 U f hf x hx]
  apply ContinuousAlternatingMap.ext
  intro w
  rfl

private theorem inv_sub {S : Space} {n : ℕ} {a b : Form n}
    (ha : InvariantForm S.Γ a) (hb : InvariantForm S.Γ b) : InvariantForm S.Γ (a - b) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ b]
  exact inv_add ha (inv_smul (-1) hb)

private theorem dadd {n : ℕ} {a b : Form n} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) : extDeriv (a + b) = extDeriv a + extDeriv b := by
  funext x
  exact extDeriv_add (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)

private theorem dsmul {n : ℕ} (r : ℝ) {a : Form n} (ha : ContDiff ℝ ∞ a) :
    extDeriv (r • a) = r • extDeriv a := by
  funext x
  exact extDeriv_smul r a

private theorem dsub {n : ℕ} {a b : Form n} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) : extDeriv (a - b) = extDeriv a - extDeriv b := by
  have h : ContDiff ℝ ∞ ((-1 : ℝ) • b) := by
    change ContDiff ℝ ∞ (fun y => (-1 : ℝ) • b y)
    exact hb.const_smul (-1 : ℝ)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ b, dadd ha h, dsmul _ hb,
    neg_one_smul, ← sub_eq_add_neg]

private theorem dzero (n : ℕ) : extDeriv (0 : Form n) = 0 := by
  funext x
  simp [extDeriv, ← alternatizeUncurryFinCLM_apply]

private theorem dd {n : ℕ} {a : Form n} (ha : ContDiff ℝ ∞ a) : extDeriv (extDeriv a) = 0 := by
  exact extDeriv_extDeriv ha (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)

private theorem dsmooth {n : ℕ} {a : Form n} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (extDeriv a) := by
  exact (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp (contDiff_infty_iff_fderiv.mp ha).2

private theorem smooth_dual (S : Space) {a : Form 2} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (dual S a) := S.smoothJ.clm_apply ha

private theorem inv_dual {S : Space} {a : Form 2} (ha : InvariantForm S.Γ a) :
    InvariantForm S.Γ (dual S a) := by
  refine ⟨smooth_dual S ha.1, fun U f hf x hx => ?_⟩
  rw [dual, S.natural U f hf x hx, ha.2 U f hf x hx, dual]

private theorem pull_d {n : ℕ} {a : Form n} (ha : ContDiff ℝ ∞ a)
    {U : Set E} {f : E → E} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) :
    extDeriv (fun y => (a (f y)).compContinuousLinearMap (fderiv ℝ f y)) x =
      (extDeriv a (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  exact extDeriv_pullback (ha.differentiable (by simp) _) (hf.contDiffAt (ho.mem_nhds hx))
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)

private theorem inv_d {S : Space} {n : ℕ} {a : Form n} (ha : InvariantForm S.Γ a) :
    InvariantForm S.Γ (extDeriv a) := by
  refine ⟨dsmooth ha.1, fun U f hf x hx => ?_⟩
  rw [← pull_d ha.1 hf.1 hf.2.1 hx]
  exact Filter.EventuallyEq.extDeriv_eq (Filter.mem_of_superset (hf.1.mem_nhds hx) (ha.2 U f hf))

private def exacts (S : Space) : Submodule ℝ (Form 2) where
  carrier := {b | ∃ a : Form 1, InvariantForm S.Γ a ∧ extDeriv a = b}
  zero_mem' := ⟨0, form_inv_zero S 1, dzero 1⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, inv_add ha hb, dadd ha.1 hb.1⟩
  smul_mem' := by
    rintro r _ ⟨a, ha, rfl⟩
    exact ⟨r • a, inv_smul r ha, dsmul r ha.1⟩

private noncomputable def hodgeD (S : Space) (a : Form 1) := dual S (extDeriv a)

private theorem hd_add {S : Space} {a b : Form 1} (ha : InvariantForm S.Γ a)
    (hb : InvariantForm S.Γ b) : hodgeD S (a + b) = hodgeD S a + hodgeD S b := by
  unfold hodgeD
  rw [dadd ha.1 hb.1]
  funext x
  exact map_add (S.J x) _ _

private theorem hd_sub {S : Space} {a b : Form 1} (ha : InvariantForm S.Γ a)
    (hb : InvariantForm S.Γ b) : hodgeD S (a - b) = hodgeD S a - hodgeD S b := by
  unfold hodgeD
  rw [dsub ha.1 hb.1]
  funext x
  exact map_sub (S.J x) _ _

private theorem hd_smul {S : Space} (r : ℝ) {a : Form 1} (ha : InvariantForm S.Γ a) :
    hodgeD S (r • a) = r • hodgeD S a := by
  unfold hodgeD
  rw [dsmul r ha.1]
  funext x
  exact map_smul (S.J x) _ _

private theorem hd_zero (S : Space) : hodgeD S 0 = 0 := by
  unfold hodgeD
  rw [dzero]
  funext x
  exact map_zero (S.J x)

private theorem hd_inv {S : Space} {a : Form 1} (ha : InvariantForm S.Γ a) :
    InvariantForm S.Γ (hodgeD S a) := inv_dual (inv_d ha)

private def sums (S : Space) : Submodule ℝ (Form 2) where
  carrier := {b | ∃ a c : Form 1, InvariantForm S.Γ a ∧ InvariantForm S.Γ c ∧
    extDeriv (hodgeD S c) = 0 ∧ b = extDeriv a + hodgeD S c}
  zero_mem' := ⟨0, 0, form_inv_zero S 1, form_inv_zero S 1, by rw [hd_zero, dzero],
    by rw [hd_zero, dzero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨a, c, ha, hc, hdc, rfl⟩ ⟨b, e, hb, he, hde, rfl⟩
    refine ⟨a + b, c + e, inv_add ha hb, inv_add hc he, ?_, ?_⟩
    · rw [hd_add hc he, dadd (hd_inv hc).1 (hd_inv he).1, hdc, hde, add_zero]
    · rw [dadd ha.1 hb.1, hd_add hc he]
      abel
  smul_mem' := by
    rintro r _ ⟨a, c, ha, hc, hdc, rfl⟩
    refine ⟨r • a, r • c, inv_smul r ha, inv_smul r hc, ?_, ?_⟩
    · rw [hd_smul r hc, dsmul r (hd_inv hc).1, hdc, smul_zero]
    · rw [dsmul r ha.1, hd_smul r hc, smul_add]

private theorem separate (P : Submodule ℝ (Form 2)) {b : Form 2} (hb : b ∉ P) :
    ∃ L : Form 2 →ₗ[ℝ] ℝ, (∀ a ∈ P, L a = 0) ∧ L b ≠ 0 := by
  obtain ⟨L, hn, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
  refine ⟨L, fun a ha => ?_, hn⟩
  have hh : L a ∈ P.map L := ⟨a, ha, rfl⟩
  rwa [hm, Submodule.mem_bot] at hh

private theorem decom_iff (S : Space) : Decomposition S ↔ Sources S ∧ Detects S := by
  constructor
  · intro h
    constructor
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨a, c, ha, hc, he⟩ := h f hf
      change f = extDeriv a + hodgeD S c at he
      refine ⟨c, hc, ?_⟩
      change extDeriv (hodgeD S c) = extDeriv f
      rw [he, dadd (dsmooth ha.1) (hd_inv hc).1, dd ha.1, zero_add]
    · rintro L hL ⟨b, hb, hdb, hLb⟩
      obtain ⟨a, c, ha, hc, he⟩ := h b hb
      change b = extDeriv a + hodgeD S c at he
      rw [he, dadd (dsmooth ha.1) (hd_inv hc).1, dd ha.1, zero_add] at hdb
      rw [he, map_add, hL a ha, zero_add] at hLb
      exact ⟨c, hc, hdb, hLb⟩
  · rintro ⟨hs, ht⟩ f hf
    obtain ⟨c, hc, he⟩ := hs (extDeriv f) ⟨f, hf, rfl⟩
    change extDeriv (hodgeD S c) = _ at he
    let b := f - hodgeD S c
    have hb : InvariantForm S.Γ b := inv_sub hf (hd_inv hc)
    have hdb : extDeriv b = 0 := by dsimp only [b]; rw [dsub hf.1 (hd_inv hc).1, he, sub_self]
    have hm : b ∈ sums S := by
      by_contra hn
      obtain ⟨L, hL, hLb⟩ := separate (sums S) hn
      have hp : Period S L := fun a ha => hL _ ⟨a, 0, ha, form_inv_zero S 1,
        by rw [hd_zero, dzero], by rw [hd_zero, add_zero]⟩
      obtain ⟨e, he, hde, hLe⟩ := ht L hp ⟨b, hb, hdb, hLb⟩
      change L (hodgeD S e) ≠ 0 at hLe
      exact hLe (hL _ ⟨0, e, form_inv_zero S 1, he, hde, by rw [dzero, zero_add]⟩)
    obtain ⟨a, e, ha, he, _, hbe⟩ := hm
    refine ⟨a, e + c, ha, inv_add he hc, ?_⟩
    change f = extDeriv a + hodgeD S (e + c)
    rw [hd_add he hc, ← add_assoc, ← hbe]
    exact (sub_add_cancel f (hodgeD S c)).symm

private theorem unique_iff (S : Space) (P : Form 0 → Prop) : UniqueMod S P ↔
    (∀ a : Form 1, InvariantForm S.Γ a → extDeriv a = 0 → Gauge P a) ∧ Separated S := by
  constructor
  · intro h
    constructor
    · intro a ha hda
      have he : extDeriv a + hodgeD S 0 = extDeriv 0 + hodgeD S 0 := by rw [hda, dzero]
      simpa using (h a 0 0 0 ha (form_inv_zero S 1) (form_inv_zero S 1) (form_inv_zero S 1) he).1
    · intro c hc hdc hn
      have hm : hodgeD S c ∉ exacts S := by
        rintro ⟨a, ha, he⟩
        have he' : extDeriv 0 + hodgeD S c = extDeriv a + hodgeD S 0 := by
          rw [dzero, hd_zero, zero_add, add_zero, he]
        obtain ⟨_, φ, hφ, _, hφc⟩ := h 0 c a 0 (form_inv_zero S 1) hc ha (form_inv_zero S 1) he'
        rw [sub_zero] at hφc
        exact hn (hφc ▸ dd hφ)
      obtain ⟨L, hL, hne⟩ := separate (exacts S) hm
      exact ⟨L, fun a ha => hL _ ⟨a, ha, rfl⟩, hne⟩
  · rintro ⟨hg, hs⟩ a c b e ha hc hb he h
    change extDeriv a + hodgeD S c = extDeriv b + hodgeD S e at h
    have hrel : extDeriv (a - b) + hodgeD S (c - e) = 0 := by
      rw [dsub ha.1 hb.1, hd_sub hc he]
      rw [← sub_eq_zero.mpr h]
      abel
    have hh : hodgeD S (c - e) = -extDeriv (a - b) := eq_neg_of_add_eq_zero_right hrel
    have hz : extDeriv (hodgeD S (c - e)) = 0 := by
      rw [hh, ← neg_one_smul ℝ, dsmul _ (dsmooth (inv_sub ha hb).1), dd (inv_sub ha hb).1, smul_zero]
    have hc0 : extDeriv (c - e) = 0 := by
      by_contra hn
      obtain ⟨L, hp, hne⟩ := hs _ (inv_sub hc he) hz hn
      apply hne
      change L (hodgeD S (c - e)) = 0
      rw [hh, map_neg, hp _ (inv_sub ha hb), neg_zero]
    have ha0 : extDeriv (a - b) = 0 := by
      have hzero : hodgeD S (c - e) = 0 := by
        unfold hodgeD
        rw [hc0]
        funext x
        exact map_zero (S.J x)
      rwa [hzero, add_zero] at hrel
    exact ⟨hg _ (inv_sub ha hb) ha0, hg _ (inv_sub hc he) hc0⟩

private theorem pull_zero_form (φ : Form 0) (f : E → E) :
    (fun y => (φ (f y)).compContinuousLinearMap (fderiv ℝ f y)) = φ ∘ f := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro w
  change φ (f y) _ = φ (f y) _
  exact congrArg (φ (f y)) (Subsingleton.elim _ _)

private theorem shift_iff (S : Space) {φ : Form 0} (hφ : ContDiff ℝ ∞ φ) :
    InvariantForm S.Γ (extDeriv φ) ↔ Shifts S φ := by
  constructor
  · intro h U f hf
    have hd : DifferentiableOn ℝ (φ ∘ f - φ) U :=
      ((hφ.comp_contDiffOn hf.2.1).sub hφ.contDiffOn).differentiableOn (by simp)
    have hh : ∀ x ∈ U, fderiv ℝ (φ ∘ f - φ) x = 0 := by
      intro x hx
      have hfx := hf.2.1.contDiffAt (hf.1.mem_nhds hx)
      have hdf : DifferentiableAt ℝ (φ ∘ f) x :=
        (hφ.contDiffAt.comp x hfx).differentiableAt (by simp)
      have hdp := hφ.differentiable (by simp) x
      have hi := h.2 U f hf x hx
      rw [← pull_d hφ hf.1 hf.2.1 hx, pull_zero_form] at hi
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousAlternatingMap.ext
      intro w
      have hv := congrArg (fun a : Alt 1 => a (fun _ => v)) hi
      have hw : (Fin.tail (fun _ : Fin 1 => v) : Fin 0 → E) = w := Subsingleton.elim _ _
      simp only [extDeriv, alternatizeUncurryFin_apply, Fin.sum_univ_one, Fin.val_zero,
        pow_zero, one_smul, Fin.removeNth_zero] at hv
      have hv' : fderiv ℝ (φ ∘ f) x v (Fin.tail (fun _ : Fin 1 => v)) =
          fderiv ℝ φ x v (Fin.tail (fun _ : Fin 1 => v)) := by simpa using hv
      rw [hw] at hv'
      rw [fderiv_sub hdf hdp]
      simpa using sub_eq_zero.mpr hv'
    obtain ⟨c, hc⟩ := hf.1.exists_is_const_of_fderiv_eq_zero hf.2.2.1 hd hh
    exact ⟨c, fun x hx => by simpa [add_comm] using sub_eq_iff_eq_add.mp (hc x hx)⟩
  · refine fun h => ⟨dsmooth hφ, fun U f hf x hx => ?_⟩
    obtain ⟨c, hc⟩ := h U f hf
    rw [← pull_d hφ hf.1 hf.2.1 hx, pull_zero_form,
      Filter.EventuallyEq.extDeriv_eq (Filter.mem_of_superset (hf.1.mem_nhds hx) hc)]
    change extDeriv (φ + fun _ => c) x = _
    rw [dadd hφ contDiff_const]
    simp [extDeriv, ← alternatizeUncurryFinCLM_apply]

private theorem gauge_fix (S : Space) : GaugeFixing S := by
  intro b φ hφ hb
  have hiff : ∀ ψ : Form 0, ContDiff ℝ ∞ ψ →
      (InvariantForm S.Γ (b + extDeriv ψ) ↔ Shifts S (ψ - φ)) := by
    intro ψ hψ
    have hs := shift_iff S (φ := ψ - φ) (hψ.sub hφ)
    rw [← hs, dsub hψ hφ]
    constructor
    · intro h
      convert inv_sub h hb using 1 <;> abel
    · intro h
      convert inv_add hb h using 1 <;> abel
  refine ⟨hiff, ⟨?_, ?_⟩⟩
  · intro h χ hχ hs
    have hh : χ + φ - φ = χ := add_sub_cancel_right χ φ
    have hshift : Shifts S (χ + φ - φ) := hh.symm ▸ hs
    simpa only [hh] using h (χ + φ) (hχ.add hφ) ((hiff _ (hχ.add hφ)).mpr hshift)
  · intro h ψ hψ hh
    exact h _ (hψ.sub hφ) ((hiff _ hψ).mp hh)

private theorem determined (S : Space) (p : E) (hp : Determines S p)
    (hex : ∃ f : Form 2, InvariantForm S.Γ f ∧ f ≠ 0) :
    Decomposition S ↔ ∃ a : Form 1, InvariantForm S.Γ a ∧ extDeriv a ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, hf, hn⟩ := hex
    obtain ⟨a, c, ha, hc, he⟩ := h f hf
    by_cases hz : extDeriv a = 0
    · refine ⟨c, hc, fun hz' => hn ?_⟩
      rw [he, hz, hz', zero_add]
      funext x
      exact map_zero (S.J x)
    · exact ⟨a, ha, hz⟩
  · rintro ⟨a, ha, hn⟩ f hf
    let u := component S.e p (extDeriv a p) 0 1
    let v := component S.e p (extDeriv a p) 2 3
    let x := component S.e p (f p) 0 1
    let y := component S.e p (f p) 2 3
    have hden : u^2 + v^2 ≠ 0 := by
      intro h
      have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      exact hn (hp _ (inv_d ha) hu hv)
    let r := (x*u + y*v) / (u^2 + v^2)
    let s := (x*v - y*u) / (u^2 + v^2)
    refine ⟨r • a, s • a, inv_smul r ha, inv_smul s ha, ?_⟩
    change f = extDeriv (r • a) + hodgeD S (s • a)
    rw [dsmul r ha.1, hd_smul s ha]
    have h0 := hp (f - (r • extDeriv a + s • hodgeD S a))
      (inv_sub hf (inv_add (inv_smul r (inv_d ha)) (inv_smul s (hd_inv ha))))
    have h1 := (S.hodge p (extDeriv a p)).1
    have h2 := (S.hodge p (extDeriv a p)).2.1
    change component S.e p (hodgeD S a p) 0 1 = v at h1
    change component S.e p (hodgeD S a p) 2 3 = -u at h2
    apply sub_eq_zero.mp
    apply h0
    · change x - (r * u + s * component S.e p (hodgeD S a p) 0 1) = 0
      rw [h1]
      dsimp [r, s]
      field_simp
      <;> ring
    · change y - (r * v + s * component S.e p (hodgeD S a p) 2 3) = 0
      rw [h2]
      dsimp [r, s]
      field_simp
      <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_507295_c2.main := by
  intro S
  exact ⟨decom_iff S, unique_iff S, gauge_fix S, determined S⟩
