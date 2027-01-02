import OMAStatements.S_mo_491598_c2

open OMA.S_mo_491598_c2
open scoped BigOperators

private noncomputable abbrev ev {ι : Type} (x : ι → ℝ) :=
  Finsupp.linearCombination ℝ x

private theorem test_eval {ι : Type} (x : ι → ℝ)
    (P : Finset (Finset ι)) (w : Finset ι → ℝ) :
    ev x (∑ S ∈ P, w S • (∑ j ∈ S, Finsupp.single j (1 : ℝ))) =
      ∑ S ∈ P, w S * ∑ j ∈ S, x j := by
  classical
  simp [ev, map_sum, Finsupp.linearCombination_single, smul_eq_mul]

private theorem ball_test {ι : Type} (R : ι → ι → Prop) (x : ι → ℝ) :
    x ∈ segmentBall R ↔ ∀ u b, blockTest R u b → |ev x u| ≤ b := by
  classical
  constructor
  · intro hx u b h
    obtain ⟨P, w, hP, rfl, rfl⟩ := h
    rw [test_eval]
    have hE := hx P hP
    have hW : 0 ≤ ∑ S ∈ P, w S ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hC : (∑ S ∈ P, w S * ∑ j ∈ S, x j) ^ 2 ≤
        (∑ S ∈ P, w S ^ 2) * (∑ S ∈ P, (∑ j ∈ S, x j) ^ 2) := by
      exact Finset.sum_mul_sq_le_sq_mul_sq P w _
    have hh := mul_le_mul_of_nonneg_left hE hW
    rw [mul_one] at hh
    have hs := Real.sq_sqrt hW
    have ha := sq_abs (∑ S ∈ P, w S * ∑ j ∈ S, x j)
    nlinarith [abs_nonneg (∑ S ∈ P, w S * ∑ j ∈ S, x j),
      Real.sqrt_nonneg (∑ S ∈ P, w S ^ 2)]
  · intro hx P hP
    let w : Finset ι → ℝ := fun S => ∑ j ∈ S, x j
    let E := ∑ S ∈ P, w S ^ 2
    have H := hx _ (Real.sqrt E) ⟨P, w, hP, rfl, rfl⟩
    rw [test_eval] at H
    have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hEq : (∑ S ∈ P, w S * ∑ j ∈ S, x j) = E := by
      simp [E, w, pow_two]
    rw [hEq, abs_of_nonneg hE] at H
    change E ≤ 1
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E]

private theorem ev_single {ι : Type} (x : ι → ℝ) (i : ι) :
    ev x (Finsupp.single i 1) = x i := by
  simp [ev, Finsupp.linearCombination_single]

private theorem ev_add_fun {ι : Type} (x y : ι → ℝ) (u : ι →₀ ℝ) :
    ev (x + y) u = ev x u + ev y u := by
  classical
  simp [ev, Finsupp.linearCombination_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]

private theorem ev_sub_fun {ι : Type} (x y : ι → ℝ) (u : ι →₀ ℝ) :
    ev (x - y) u = ev x u - ev y u := by
  classical
  simp [ev, Finsupp.linearCombination_apply, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]

private theorem ev_of_linear {ι : Type} (f : (ι →₀ ℝ) →ₗ[ℝ] ℝ) (u : ι →₀ ℝ) :
    ev (fun i => f (Finsupp.single i 1)) u = f u := by
  classical
  have h : ev (fun i => f (Finsupp.single i 1)) = f := by
    ext i
    simp [ev, Finsupp.linearCombination_single]
  rw [h]

private theorem singleton_test {ι : Type} (R : ι → ι → Prop)
    (hR : ∀ i j, R i j ∧ R j i ↔ j = i) (i : ι) (c : ℝ) :
    blockTest R (Finsupp.single i c) |c| := by
  classical
  refine ⟨{{i}}, fun _ => c, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [Finset.mem_singleton, forall_eq]
    exact ⟨i, i, (hR i i).2 rfl |>.1, fun j => by simp [hR i j]⟩
  · simp
  · simp
  · simp [Real.sqrt_sq_eq_abs]

private theorem ev_smul_fun {ι : Type} (a : ℝ) (x : ι → ℝ) (u : ι →₀ ℝ) :
    ev (a • x) u = a * ev x u := by
  classical
  simp [ev, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
    mul_left_comm, smul_eq_mul]

private theorem test_neg {ι : Type} {R : ι → ι → Prop} {u : ι →₀ ℝ} {b : ℝ}
    (h : blockTest R u b) : blockTest R (-u) b := by
  obtain ⟨P, w, hP, rfl, rfl⟩ := h
  refine ⟨P, fun S => -w S, hP, ?_, by simp⟩
  simp [neg_smul, Finset.sum_neg_distrib]

private theorem generator {ι : Type} {R : ι → ι → Prop} (x : ι → ℝ)
    {u : ι →₀ ℝ} {b : ℝ} (h : blockTest R u b) :
    (u, b - |ev x u|) ∈ slackCone R x :=
  PointedCone.subset_hull ⟨u, b, h, rfl⟩

private theorem cone_bounds {ι : Type} (R : ι → ι → Prop) (x y : ι → ℝ)
    (hy : ∀ u b, blockTest R u b → |ev y u| ≤ b - |ev x u|) :
    ∀ p ∈ slackCone R x, |ev y p.1| ≤ p.2 := by
  intro p hp
  refine Submodule.span_induction (p := fun p _ => |ev y p.1| ≤ p.2) ?_ ?_ ?_ ?_ hp
  · rintro p ⟨u, b, h, rfl⟩
    exact hy u b h
  · simp
  · intro p q _ _ hp hq
    change |ev y (p.1 + q.1)| ≤ p.2 + q.2
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  · intro c p _ hp
    change |ev y ((c : ℝ) • p.1)| ≤ (c : ℝ) * p.2
    rw [map_smul]; change |(c : ℝ) * ev y p.1| ≤ (c : ℝ) * p.2
    simpa only [abs_mul, abs_of_nonneg c.property] using mul_le_mul_of_nonneg_left hp c.property

private theorem separation {ι : Type} (R : ι → ι → Prop)
    (hR : ∀ i j, R i j ∧ R j i ↔ j = i) {x : ι → ℝ} (hx : x ∈ segmentBall R)
    (i : ι) (ε : ℝ) (hε : 0 < ε)
    (hn : ∀ t, (Finsupp.single i 1, t) ∈ slackCone R x → ε ≤ t) :
    ∃ y : ι → ℝ, y i = ε ∧ ∀ u b, blockTest R u b → |ev y u| ≤ b - |ev x u| := by
  classical
  let C := slackCone R x
  let e := Finsupp.single i (1 : ℝ)
  have hnonneg (u : ι →₀ ℝ) (t : ℝ) (ht : (u, t) ∈ C) : 0 ≤ t := by
    have h := cone_bounds R x 0 (fun v b h => by
      simpa [ev, Finsupp.linearCombination_apply] using
        sub_nonneg.mpr ((ball_test R x).1 hx v b h)) (u, t) ht
    exact (abs_nonneg _).trans h
  have hfull (u : ι →₀ ℝ) : ∃ t, (u, t) ∈ C := by
    induction u using Finsupp.induction with
    | zero => exact ⟨0, C.zero_mem⟩
    | single_add j c u _ _ ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨_, C.add_mem (generator x (singleton_test R hR j c)) ht⟩
  let D := (Submodule.span ℝ {e}).prod (⊤ : Submodule ℝ ℝ)
  let L := (LinearMap.snd ℝ (ι →₀ ℝ) ℝ -
      ε • (Finsupp.lapply i).comp (LinearMap.fst ℝ (ι →₀ ℝ) ℝ)).toPMap D
  have hL (p : D) : L p = p.1.2 - ε * p.1.1 i := rfl
  have hpos (p : D) (hp : p.1 ∈ C) : 0 ≤ L p := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_prod.mp p.2).1
    rw [hL, ← hc]
    have he : (c • e) i = c := by simp [e, Finsupp.smul_apply]
    rw [he]
    by_cases h : 0 < c
    · have hm := C.smul_mem (inv_nonneg.mpr h.le) hp
      have hm' : (c⁻¹ • p.1.1, c⁻¹ * p.1.2) ∈ C := hm
      rw [← hc, smul_smul, inv_mul_cancel₀ h.ne', one_smul] at hm'
      have hh := mul_le_mul_of_nonneg_left (hn _ hm') h.le
      exact sub_nonneg.mpr (by simpa only [← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, mul_comm ε c] using hh)
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hε.le (le_of_not_gt h)).trans
        (hnonneg _ _ hp))
  obtain ⟨g, hg, hgC⟩ := riesz_extension C L hpos (by
    rintro ⟨u, t⟩
    obtain ⟨s, hs⟩ := hfull u
    refine ⟨⟨(0, s - t), Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, trivial⟩⟩, ?_⟩
    simpa using hs)
  let f := -(g.comp (LinearMap.inl ℝ (ι →₀ ℝ) ℝ))
  have hvert (t : ℝ) : g (0, t) = t := by
    simpa [L, D] using hg ⟨(0, t), Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, trivial⟩⟩
  have hup (u : ι →₀ ℝ) (t : ℝ) (ht : (u, t) ∈ C) : f u ≤ t := by
    have hh : g (u, t) = g (u, 0) + t := by
      simpa [hvert] using g.map_add (u, 0) (0, t)
    have := hgC _ ht
    change -g (u, 0) ≤ t
    linarith
  refine ⟨fun j => f (Finsupp.single j 1), ?_, ?_⟩
  · have hh := hg ⟨(e, 0), Submodule.mem_prod.mpr ⟨Submodule.mem_span_singleton_self e, trivial⟩⟩
    change -g (e, 0) = ε
    change g (e, 0) = (0 : ℝ) - ε * e i at hh
    simpa [e] using congrArg Neg.neg hh
  · intro u b h
    rw [ev_of_linear, abs_le]
    refine ⟨?_, hup u _ (generator x h)⟩
    have hh := hup (-u) _ (generator x (test_neg h))
    simp only [map_neg, abs_neg] at hh
    linarith

private theorem convex_segmentBall {ι : Type} (R : ι → ι → Prop) : Convex ℝ (segmentBall R) := by
  intro p hp q hq a b ha hb hab
  refine (ball_test R _).2 fun u t h => ?_
  rw [ev_add_fun, ev_smul_fun, ev_smul_fun]
  calc
    _ ≤ a * |ev p u| + b * |ev q u| := by
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * ev p u) (b * ev q u)
    _ ≤ a * t + b * t := add_le_add
      (mul_le_mul_of_nonneg_left ((ball_test R p).1 hp u t h) ha)
      (mul_le_mul_of_nonneg_left ((ball_test R q).1 hq u t h) hb)
    _ = t := by rw [← add_mul, hab, one_mul]

private theorem criterion {ι : Type} (R : ι → ι → Prop)
    (hR : ∀ i j, R i j ∧ R j i ↔ j = i) :
    (segmentBall R).extremePoints ℝ = {x ∈ segmentBall R | zeroCost R x} := by
  classical
  ext x
  rw [mem_extremePoints_iff_left]
  change (_ ∧ _) ↔ (_ ∧ _)
  constructor
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    intro i ε hε
    by_contra! hn
    obtain ⟨y, hyi, hy⟩ := separation R hR hx i ε hε (fun t ht => le_of_not_gt (fun h => hn t h ht))
    have hp : x + y ∈ segmentBall R := (ball_test R _).2 fun u b h => by
      rw [ev_add_fun]
      linarith [abs_add_le (ev x u) (ev y u), hy u b h]
    have hm : x - y ∈ segmentBall R := (ball_test R _).2 fun u b h => by
      rw [ev_sub_fun, sub_eq_add_neg]
      linarith [abs_add_le (ev x u) (-ev y u), abs_neg (ev y u), hy u b h]
    have hh := congrFun (he (x + y) hp (x - y) hm (mem_openSegment_add_sub x y)) i
    change x i + y i = x i at hh
    linarith
  · rintro ⟨hx, hz⟩
    refine ⟨hx, ?_⟩
    intro p hp q hq hs
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs
    let x := a • p + b • q
    let c := min a b
    let y := c • (p - q)
    have hc : 0 < c := lt_min ha hb
    have hp' : x + y ∈ segmentBall R := by
      convert (convex_segmentBall R hp hq (a := a + c) (b := b - c)
        (by linarith) (sub_nonneg.mpr (min_le_right _ _)) (by linarith)) using 1
      ext i
      change a * p i + b * q i + c * (p i - q i) = _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hm' : x - y ∈ segmentBall R := by
      convert (convex_segmentBall R hp hq (a := a - c) (b := b + c)
        (sub_nonneg.mpr (min_le_left _ _)) (by linarith) (by linarith)) using 1
      ext i
      change a * p i + b * q i - c * (p i - q i) = _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hy (u : ι →₀ ℝ) (t : ℝ) (h : blockTest R u t) : |ev y u| ≤ t - |ev x u| := by
      have h₁ := (ball_test R _).1 hp' u t h
      have h₂ := (ball_test R _).1 hm' u t h
      rw [ev_add_fun, abs_le] at h₁
      rw [ev_sub_fun, abs_le] at h₂
      rcases le_total 0 (ev x u) with h₀ | h₀
      · rw [abs_of_nonneg h₀, abs_le]
        constructor <;> linarith [h₁.2, h₂.2]
      · rw [abs_of_nonpos h₀, abs_le]
        constructor <;> linarith [h₁.1, h₂.1]
    ext i
    have hzero : y i = 0 := by
      by_contra hn
      obtain ⟨t, ht, hm⟩ := hz i |y i| (abs_pos.mpr hn)
      have hh := cone_bounds R x y hy _ hm
      change |ev y (Finsupp.single i 1)| ≤ t at hh
      rw [ev_single] at hh
      linarith
    change c * (p i - q i) = 0 at hzero
    have hh := (mul_eq_zero.mp hzero).resolve_left hc.ne'
    change p i = a * p i + b * q i
    have heq : p i = q i := sub_eq_zero.mp hh
    rw [← heq, ← add_mul, hab, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_491598_c2.main := by
  refine ⟨criterion (· ≤ ·) (by intro i j; omega), criterion List.IsPrefix ?_⟩
  intro i j
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have h₁ := congrArg List.length hu
    have h₂ := congrArg List.length hv
    simp only [List.length_append] at h₁ h₂
    have hz : u.length = 0 := by omega
    simpa [List.length_eq_zero_iff.mp hz] using hu.symm
  · rintro rfl
    exact ⟨⟨[], List.append_nil _⟩, ⟨[], List.append_nil _⟩⟩
