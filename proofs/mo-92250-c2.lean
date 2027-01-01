import OMAStatements.S_mo_92250_c2

open OMA.S_mo_92250_c2

namespace Mo92250

private noncomputable def comp (a : P1) : V :=
  if a.val.1 = 1 then (0, 1) else (-1, 0)

private theorem comp_det (a : P1) : det a.val (comp a) = 1 := by
  rcases a.property with h | ⟨h, k⟩
  · simp [comp, det, h]
  · simp [comp, det, h, k]

private theorem normalized {a b : P1} (h : det a.val b.val = 0) : a = b := by
  apply Subtype.ext
  apply Prod.ext
  all_goals
    rcases a.property with ha | ⟨ha, ha'⟩ <;>
      rcases b.property with hb | ⟨hb, hb'⟩
    all_goals simp [det, ha, hb, *] at h ⊢
    all_goals exact (sub_eq_zero.mp h).symm

private theorem det_self (x : V) : det x x = 0 := by simp [det, mul_comm]

private def form (a b : P1) : Sections :=
  { toFun := fun x =>
      { toFun := fun y => det a.val x * det b.val y
        map_add' := by intro y z; simp [det]; ring
        map_smul' := by intro s y; simp [det]; ring }
    map_add' := by intro x z; apply LinearMap.ext; intro y; change det a.val (x + z) * det b.val y = det a.val x * det b.val y + det a.val z * det b.val y; simp [det]; ring
    map_smul' := by intro s x; apply LinearMap.ext; intro y; change det a.val (s • x) * det b.val y = s * (det a.val x * det b.val y); simp [det]; ring }

private theorem form_apply (a b : P1) (x y : V) :
    form a b x y = det a.val x * det b.val y := rfl

private theorem form_ne (a b : P1) : form a b ≠ 0 := by
  intro h
  have e := congrArg (fun F : Sections => F (comp a) (comp b)) h
  simpa [form_apply, comp_det] using e

private theorem form_sing (a b : P1) (z : Surface) :
    Singular (form a b) z ↔ z = (a, b) := by
  constructor
  · intro h
    have ha := h.1 (comp b)
    have hb := h.2 (comp a)
    exact Prod.ext (normalized (by simpa [form_apply, comp_det] using ha)).symm
      (normalized (by simpa [form_apply, comp_det] using hb)).symm
  · rintro rfl
    constructor <;> intro x <;> simp [form_apply, det_self]

private theorem form_node (a b : P1) : Node (form a b) (a, b) := by
  refine ⟨(form_sing a b _).2 rfl, comp a, comp b, comp_det a, comp_det b,
    1, one_ne_zero, ?_⟩
  intro s t
  have expand (d : P1) (c : ℂ) : det d.val (d.val + c • comp d) = c := by
    calc
      _ = c * det d.val (comp d) := by simp [det]; ring
      _ = c := by rw [comp_det, mul_one]
  simp only [form_apply, expand, one_mul]

private theorem coordinates (a : P1) (x : V) :
    det x (comp a) • a.val + det a.val x • comp a = x := by
  have h := comp_det a
  apply Prod.ext
  · change det x (comp a) * a.val.1 + det a.val x * (comp a).1 = x.1
    calc
      _ = x.1 * det a.val (comp a) := by unfold det; ring
      _ = _ := by rw [h, mul_one]
  · change det x (comp a) * a.val.2 + det a.val x * (comp a).2 = x.2
    calc
      _ = x.2 * det a.val (comp a) := by unfold det; ring
      _ = _ := by rw [h, mul_one]

private theorem singular_form (F : Sections) (r : Surface) (h : Singular F r) :
    F = F (comp r.1) (comp r.2) • form r.1 r.2 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  conv_lhs => rw [← coordinates r.1 x, ← coordinates r.2 y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.1, h.2,
    form_apply, smul_eq_mul, zero_add, mul_zero]
  ring

private theorem line_smul (F : Sections) (c : ℂ) (hc : c ≠ 0) :
    Submodule.span ℂ {c • F} = Submodule.span ℂ {F} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    have h := Submodule.smul_mem (Submodule.span ℂ {c • F}) c⁻¹
      (Submodule.subset_span (Set.mem_singleton (c • F)))
    simpa [smul_smul, hc] using h

private theorem through_form (a b : P1) (z : Surface) :
    Through (form a b) z ↔ a = z.1 ∨ b = z.2 := by
  change det a.val z.1.val * det b.val z.2.val = 0 ↔ _
  rw [mul_eq_zero]
  exact or_congr ⟨normalized, by rintro rfl; exact det_self _⟩
    ⟨normalized, by rintro rfl; exact det_self _⟩

private theorem curve_set (p q : Surface) (hp : p.1 ≠ q.1) (hq : p.2 ≠ q.2) :
    nodalCurves p q = {Submodule.span ℂ {form p.1 q.2}, Submodule.span ℂ {form q.1 p.2}} := by
  ext D
  constructor
  · rintro ⟨F, hF, rfl, hpF, hqF, r, hr, _⟩
    have e := singular_form F r hr.1
    let c := F (comp r.1) (comp r.2)
    change F = c • form r.1 r.2 at e
    have hc : c ≠ 0 := by
      intro h
      exact hF (by rw [e, h, zero_smul])
    have pass (z : Surface) (hz : Through F z) : r.1 = z.1 ∨ r.2 = z.2 := by
      apply (through_form _ _ _).1
      change F z.1.val z.2.val = 0 at hz
      rw [e] at hz
      exact (mul_eq_zero.mp hz).resolve_left hc
    have line : Submodule.span ℂ {F} = Submodule.span ℂ {form r.1 r.2} :=
      (congrArg (fun G : Sections => Submodule.span ℂ {G}) e).trans (line_smul _ _ hc)
    rw [line]
    rcases pass p hpF with h | h <;> rcases pass q hqF with k | k
    · exact (hp (h.symm.trans k)).elim
    · simp [h, k]
    · simp [h, k]
    · exact (hq (h.symm.trans k)).elim
  · have member (a b : P1) (h : a = p.1 ∨ b = p.2) (k : a = q.1 ∨ b = q.2) :
        Submodule.span ℂ {form a b} ∈ nodalCurves p q :=
      ⟨form a b, form_ne a b, rfl, (through_form _ _ _).2 h, (through_form _ _ _).2 k,
        (a, b), form_node a b, fun z hz => (form_sing a b z).1 hz⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact member _ _ (Or.inl rfl) (Or.inr rfl)
    · exact member _ _ (Or.inr rfl) (Or.inl rfl)

private theorem lines_ne (p q : Surface) (hp : p.1 ≠ q.1) (hq : p.2 ≠ q.2) :
    Submodule.span ℂ {form p.1 q.2} ≠ Submodule.span ℂ {form q.1 p.2} := by
  intro e
  have h : form p.1 q.2 ∈ Submodule.span ℂ {form q.1 p.2} :=
    e ▸ Submodule.subset_span (by simp)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have hv := congrArg (fun F : Sections => F q.1.val p.2.val) hc
  change c * (det q.1.val q.1.val * det p.2.val p.2.val) =
    det p.1.val q.1.val * det q.2.val p.2.val at hv
  rw [det_self, det_self, mul_zero, mul_zero] at hv
  rcases mul_eq_zero.mp hv.symm with h | h
  · exact hp (normalized h)
  · exact hq (normalized h).symm

end Mo92250

open Mo92250

theorem OMA.solution : type_of% @OMA.S_mo_92250_c2.main := by
  constructor
  · norm_num [Sections, V, Module.finrank_linearMap, Module.finrank_prod]
  · intro p q hp hq
    rw [curve_set p q hp hq, Set.ncard_pair (lines_ne p q hp hq)]

