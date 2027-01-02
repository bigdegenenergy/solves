import OMAReductions.R_mo_295103_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_295103_R1_H1

open OMA.S_mo_295103 OMA.R_mo_295103_R1 Set Filter Topology
open Complex (I)

-- ============================================================
-- Section 1: Algebraic constants and relations for the heptagon
-- ============================================================

noncomputable def l : ℝ := 2 * Real.cos (Real.pi / 7)
noncomputable def b : ℝ := l ^ 2 - 1
noncomputable def h : Fin 5 → ℝ := ![1, b, b, l, l]
def j : Fin 5 → Fin 5 := ![0, 2, 1, 4, 3]
def kv : Fin 5 → Fin 5 := ![1, 0, 3, 2, 4]
noncomputable def w (i : Fin 5) : ℝ := h (4 - i)

def J : Mat := !![0, -1; 1, 0]
noncomputable def Tmat : Mat := !![1, l; 0, 1]
noncomputable def M : Fin 6 → Mat :=
  ![!![1, l; 0, 1], !![l, b; 1, l], !![b, b; l, b],
    !![b, l; b, b], !![l, 1; b, l], !![1, 0; l, 1]]

lemma hl_bounds : 17 / 10 < l ∧ l < 2 := l_bounds
lemma hl_gt : 17 / 10 < l := hl_bounds.1
lemma hl_lt : l < 2 := hl_bounds.2
lemma hl_pos : 0 < l := by linarith [hl_gt]
lemma hl_gt_one : 1 < l := by linarith [hl_gt]

lemma hb_def : b = l ^ 2 - 1 := rfl
lemma hb_rel : b * b - l * b = 1 := hept_relation
lemma hl_sq : l ^ 2 = b + 1 := by linarith [hb_def]

lemma hb_gt_two : 2 < b := by
  have h1 := hl_gt
  have h2 := hb_rel
  have h3 : b = l ^ 2 - 1 := hb_def
  nlinarith

lemma hb_gt_l : l < b := by linarith [hl_lt, hb_gt_two]
lemma hb_pos : 0 < b := by linarith [hb_gt_two]

lemma hlb : l * b = b + l := by
  have h1 : l * (l * b - b - l) = 0 := by
    have h2 := hb_rel
    have h3 := hl_sq
    linear_combination (b - 1) * h3 + h2
  rcases mul_eq_zero.mp h1 with h4 | h4
  · linarith [hl_pos]
  · linarith

lemma h2b_lt : 2 * b < 2 * l + 1 := by
  have h1 := hb_gt_two
  have h2 := hb_rel
  nlinarith

lemma h_ge_one (i : Fin 5) : 1 ≤ h i := by
  fin_cases i <;> simp [h] <;> linarith [hl_gt_one, hb_gt_two]

lemma h_pos (i : Fin 5) : 0 < h i := by linarith [h_ge_one i]
lemma w_ge_one (i : Fin 5) : 1 ≤ w i := h_ge_one (4 - i)
lemma w_pos (i : Fin 5) : 0 < w i := h_pos (4 - i)

lemma j_j (i : Fin 5) : j (j i) = i := by fin_cases i <;> decide
lemma kv_kv (i : Fin 5) : kv (kv i) = i := by fin_cases i <;> decide
lemma kv_eq (i : Fin 5) : kv i = 4 - j (4 - i) := by fin_cases i <;> decide
lemma four_sub_sub (i : Fin 5) : 4 - (4 - i) = i := by fin_cases i <;> decide

lemma h_j (i : Fin 5) : h (j i) = h i := by fin_cases i <;> rfl
lemma w_kv (i : Fin 5) : w (kv i) = w i := by fin_cases i <;> rfl

lemma lh_eq (i : Fin 5) (hi : i ≠ 0) : l * h i = w i + w (j i) := by
  fin_cases i
  · exact absurd rfl hi
  · change l * b = l + b; linarith [hlb]
  · change l * b = b + l; linarith [hlb]
  · change l * l = b + 1; linarith [hl_sq]
  · change l * l = 1 + b; linarith [hl_sq]

lemma lh_zero : l * h 0 = w 0 := by
  change l * 1 = l; ring

lemma wh_sum_ge (i : Fin 5) : l + 1 ≤ w i + h i := by
  fin_cases i <;> simp [w, h] <;> linarith [hl_gt_one, hb_gt_l]

lemma w_eq_one_iff (i : Fin 5) : w i = 1 ↔ i = 4 := by
  fin_cases i <;> simp [w, h] <;> linarith [hl_gt_one, hb_gt_two]

-- ============================================================
-- Section 2: Compact staircase space X = K / kRel
-- ============================================================

abbrev K : Type :=
  {p : Fin 5 × ℝ × ℝ // 0 ≤ p.2.1 ∧ p.2.1 ≤ w p.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h p.1}

lemma isCompact_K_set :
    IsCompact {p : Fin 5 × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.2.1 ≤ w p.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h p.1} := by
  have heq : {p : Fin 5 × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.2.1 ≤ w p.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h p.1} =
      ⋃ i : Fin 5, ({i} : Set (Fin 5)) ×ˢ (Icc 0 (w i) ×ˢ Icc 0 (h i)) := by
    ext ⟨i, x, y⟩
    simp [mem_Icc, and_assoc]; tauto
  rw [heq]
  exact isCompact_iUnion fun i => isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)

instance : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_K_set

def isCorner (p : K) : Prop :=
  (p.1.2.1 = 0 ∨ p.1.2.1 = w p.1.1) ∧ (p.1.2.2 = 0 ∨ p.1.2.2 = h p.1.1)

def kRel (p q : K) : Prop :=
  p = q ∨
  (isCorner p ∧ isCorner q) ∨
  (p.1.2.1 = w p.1.1 ∧ q.1.1 = j p.1.1 ∧ q.1.2.1 = 0 ∧ q.1.2.2 = p.1.2.2) ∨
  (p.1.2.1 = 0 ∧ q.1.1 = j p.1.1 ∧ q.1.2.1 = w (j p.1.1) ∧ q.1.2.2 = p.1.2.2) ∨
  (p.1.2.2 = h p.1.1 ∧ q.1.1 = kv p.1.1 ∧ q.1.2.2 = 0 ∧ q.1.2.1 = p.1.2.1) ∨
  (p.1.2.2 = 0 ∧ q.1.1 = kv p.1.1 ∧ q.1.2.2 = h (kv p.1.1) ∧ q.1.2.1 = p.1.2.1)

lemma kRel_isCorner_iff {p q : K} (hr : kRel p q) : isCorner p ↔ isCorner q := by
  rcases hr with rfl | ⟨hp, hq⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hpx, hqi, hqx, hqy⟩ |
    ⟨hpy, hqi, hqy, hqx⟩ | ⟨hpy, hqi, hqy, hqx⟩
  · rfl
  · exact ⟨fun _ => hq, fun _ => hp⟩
  · constructor <;> intro hc
    · refine ⟨Or.inl hqx, ?_⟩; rw [hqy, hqi, h_j]; exact hc.2
    · refine ⟨Or.inr hpx, ?_⟩; have := hc.2; rw [hqy, hqi, h_j] at this; exact this
  · constructor <;> intro hc
    · refine ⟨Or.inr (by rw [hqi]; exact hqx), ?_⟩; rw [hqy, hqi, h_j]; exact hc.2
    · refine ⟨Or.inl hpx, ?_⟩; have := hc.2; rw [hqy, hqi, h_j] at this; exact this
  · constructor <;> intro hc
    · refine ⟨?_, Or.inl hqy⟩; rw [hqx, hqi, w_kv]; exact hc.1
    · refine ⟨?_, Or.inr hpy⟩; have := hc.1; rw [hqx, hqi, w_kv] at this; exact this
  · constructor <;> intro hc
    · refine ⟨?_, Or.inr (by rw [hqi]; exact hqy)⟩; rw [hqx, hqi, w_kv]; exact hc.1
    · refine ⟨?_, Or.inl hpy⟩; have := hc.1; rw [hqx, hqi, w_kv] at this; exact this

lemma kRel_refl (p : K) : kRel p p := Or.inl rfl

lemma kRel_symm {p q : K} (hr : kRel p q) : kRel q p := by
  rcases hr with rfl | ⟨hp, hq⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hpx, hqi, hqx, hqy⟩ |
    ⟨hpy, hqi, hqy, hqx⟩ | ⟨hpy, hqi, hqy, hqx⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨hq, hp⟩)
  · right; right; right; left
    exact ⟨hqx, by rw [hqi, j_j], by rw [hqi, j_j]; exact hpx, hqy.symm⟩
  · right; right; left
    exact ⟨by rw [hqi]; exact hqx, by rw [hqi, j_j], hpx, hqy.symm⟩
  · right; right; right; right; right
    exact ⟨hqy, by rw [hqi, kv_kv], by rw [hqi, kv_kv]; exact hpy, hqx.symm⟩
  · right; right; right; right; left
    exact ⟨by rw [hqi]; exact hqy, by rw [hqi, kv_kv], hpy, hqx.symm⟩

lemma K_ext {p q : K} (h1 : p.1.1 = q.1.1) (h2 : p.1.2.1 = q.1.2.1) (h3 : p.1.2.2 = q.1.2.2) :
    p = q := by
  rcases p with ⟨⟨pi, px, py⟩, hp⟩
  rcases q with ⟨⟨qi, qx, qy⟩, hq⟩
  dsimp at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

lemma kRel_trans {p q r : K} (h1 : kRel p q) (h2 : kRel q r) : kRel p r := by
  by_cases hcq : isCorner q
  · exact Or.inr (Or.inl ⟨(kRel_isCorner_iff h1).mpr hcq, (kRel_isCorner_iff h2).mp hcq⟩)
  rcases h1 with rfl | ⟨_, hq⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hpx, hqi, hqx, hqy⟩ |
    ⟨hpy, hqi, hqy, hqx⟩ | ⟨hpy, hqi, hqy, hqx⟩
  · exact h2
  · exact absurd hq hcq
  · rcases h2 with rfl | ⟨hq, _⟩ | ⟨hqx2, hri, hrx, hry⟩ | ⟨hqx2, hri, hrx, hry⟩ |
      ⟨hqy2, _, _, _⟩ | ⟨hqy2, _, _, _⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hpx, hqi, hqx, hqy⟩))
    · exact absurd hq hcq
    · linarith [w_pos q.1.1]
    · exact Or.inl (K_ext (by rw [hri, hqi, j_j]) (by rw [hrx, hqi, j_j]; exact hpx) (by rw [hry, hqy]))
    · exact absurd ⟨Or.inl hqx, Or.inr hqy2⟩ hcq
    · exact absurd ⟨Or.inl hqx, Or.inl hqy2⟩ hcq
  · rcases h2 with rfl | ⟨hq, _⟩ | ⟨hqx2, hri, hrx, hry⟩ | ⟨hqx2, hri, hrx, hry⟩ |
      ⟨hqy2, _, _, _⟩ | ⟨hqy2, _, _, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpx, hqi, hqx, hqy⟩)))
    · exact absurd hq hcq
    · exact Or.inl (K_ext (by rw [hri, hqi, j_j]) (by rw [hrx]; exact hpx) (by rw [hry, hqy]))
    · linarith [w_pos (j p.1.1)]
    · exact absurd ⟨Or.inr (by rw [hqi]; exact hqx), Or.inr hqy2⟩ hcq
    · exact absurd ⟨Or.inr (by rw [hqi]; exact hqx), Or.inl hqy2⟩ hcq
  · rcases h2 with rfl | ⟨hq, _⟩ | ⟨hqx2, _, _, _⟩ | ⟨hqx2, _, _, _⟩ |
      ⟨hqy2, hri, hry, hrx⟩ | ⟨hqy2, hri, hry, hrx⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpy, hqi, hqy, hqx⟩))))
    · exact absurd hq hcq
    · exact absurd ⟨Or.inr hqx2, Or.inl hqy⟩ hcq
    · exact absurd ⟨Or.inl hqx2, Or.inl hqy⟩ hcq
    · linarith [h_pos q.1.1]
    · exact Or.inl (K_ext (by rw [hri, hqi, kv_kv]) (by rw [hrx, hqx]) (by rw [hry, hqi, kv_kv]; exact hpy))
  · rcases h2 with rfl | ⟨hq, _⟩ | ⟨hqx2, _, _, _⟩ | ⟨hqx2, _, _, _⟩ |
      ⟨hqy2, hri, hry, hrx⟩ | ⟨hqy2, hri, hry, hrx⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpy, hqi, hqy, hqx⟩))))
    · exact absurd hq hcq
    · exact absurd ⟨Or.inr hqx2, Or.inr (by rw [hqi]; exact hqy)⟩ hcq
    · exact absurd ⟨Or.inl hqx2, Or.inr (by rw [hqi]; exact hqy)⟩ hcq
    · exact Or.inl (K_ext (by rw [hri, hqi, kv_kv]) (by rw [hrx, hqx]) (by rw [hry]; exact hpy))
    · linarith [h_pos (kv p.1.1)]

def kSetoid : Setoid K where
  r := kRel
  iseqv := ⟨kRel_refl, fun h => kRel_symm h, fun h1 h2 => kRel_trans h1 h2⟩

abbrev X : Type := Quotient kSetoid

abbrev mkX : K → X := Quotient.mk kSetoid

def cornerK (i : Fin 5) : K :=
  ⟨(i, 0, 0), le_rfl, (w_pos i).le, le_rfl, (h_pos i).le⟩

def v0 : X := mkX (cornerK 0)

lemma mkX_eq_iff {p q : K} : mkX p = mkX q ↔ kRel p q := Quotient.eq

lemma mkX_eq_v0_iff (p : K) : mkX p = v0 ↔ isCorner p := by
  rw [v0, mkX_eq_iff]
  have hc0 : isCorner (cornerK 0) := ⟨Or.inl rfl, Or.inl rfl⟩
  exact ⟨fun hr => (kRel_isCorner_iff hr).mpr hc0, fun hp => Or.inr (Or.inl ⟨hp, hc0⟩)⟩

lemma kRel_interior_eq {p q : K} (hx0 : 0 < p.1.2.1) (hxw : p.1.2.1 < w p.1.1)
    (hy0 : 0 < p.1.2.2) (hyh : p.1.2.2 < h p.1.1) (hr : kRel p q) : p = q := by
  rcases hr with rfl | ⟨⟨h1 | h1, _⟩, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · rfl
  all_goals linarith

lemma continuousOn_of_quotient {Y : Type*} [TopologicalSpace Y] {U : Set X} {g : X → Y}
    (hU : IsOpen U) (hg : ContinuousOn (g ∘ mkX) (mkX ⁻¹' U)) :
    ContinuousOn g U := by
  rw [continuousOn_open_iff hU]
  intro V hV
  have hopen : IsOpen (mkX ⁻¹' (U ∩ g ⁻¹' V)) := by
    have hpre : mkX ⁻¹' (U ∩ g ⁻¹' V) = (mkX ⁻¹' U) ∩ (g ∘ mkX) ⁻¹' V := rfl
    rw [hpre]
    exact (continuousOn_open_iff (hU.preimage continuous_quotient_mk')).mp hg V hV
  exact isOpen_coinduced.mpr hopen

lemma isOpen_X_iff {U : Set X} : IsOpen U ↔ IsOpen (mkX ⁻¹' U) := isOpen_coinduced

-- Connectedness of X
lemma connectedSpace_X : ConnectedSpace X := by
  have hpc : IsPathConnected (univ : Set X) := by
    refine ⟨v0, mem_univ _, ?_⟩
    intro x _
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    refine ⟨{
      toFun := fun t => mkX ⟨(p.1.1, (t : ℝ) * p.1.2.1, (t : ℝ) * p.1.2.2),
        mul_nonneg t.2.1 p.2.1,
        by nlinarith [t.2.2, p.2.1, p.2.2.1],
        mul_nonneg t.2.1 p.2.2.2.1,
        by nlinarith [t.2.2, p.2.2.2.1, p.2.2.2.2]⟩
      continuous_toFun := by
        apply continuous_quotient_mk'.comp
        refine Continuous.subtype_mk ?_ _
        exact continuous_const.prodMk
          ((continuous_subtype_val.mul continuous_const).prodMk
           (continuous_subtype_val.mul continuous_const))
      source' := by
        change mkX _ = v0
        rw [mkX_eq_v0_iff]
        exact ⟨Or.inl (by simp), Or.inl (by simp)⟩
      target' := by
        change mkX _ = mkX p
        congr 1; apply K_ext <;> simp
    }, fun _ => mem_univ _⟩
  exact { isPreconnected_univ := hpc.isConnected.isPreconnected, toNonempty := ⟨v0⟩ }

-- Canonical representative in D
def inD (p : Fin 5 × ℝ × ℝ) : Prop :=
  0 ≤ p.2.1 ∧ p.2.1 < w p.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < h p.1 ∧ (p.2.1 ≠ 0 ∨ p.2.2 ≠ 0)

abbrev mkD (p : Fin 5 × ℝ × ℝ) (hp : inD p) : K :=
  ⟨p, hp.1, hp.2.1.le, hp.2.2.1, hp.2.2.2.1.le⟩

lemma mkD_not_corner {p : Fin 5 × ℝ × ℝ} (hp : inD p) : ¬ isCorner (mkD p hp) := by
  rintro ⟨hx | hx, hy | hy⟩
  · exact hp.2.2.2.2.elim (fun h => h hx) (fun h => h hy)
  · linarith [hp.2.2.2.1]
  · linarith [hp.2.1]
  · linarith [hp.2.1]

lemma exists_inD_rep {x : X} (hx : x ≠ v0) :
    ∃ p : Fin 5 × ℝ × ℝ, ∃ hp : inD p, mkX (mkD p hp) = x := by
  obtain ⟨q, rfl⟩ := Quotient.exists_rep x
  have hnc : ¬ isCorner q := fun hc => hx ((mkX_eq_v0_iff q).mpr hc)
  rcases q with ⟨⟨i, u, v⟩, hu0, huw, hv0, hvh⟩
  by_cases hu_eq : u = w i
  · have hv_ne0 : v ≠ 0 := fun h0 => hnc ⟨Or.inr hu_eq, Or.inl h0⟩
    have hv_lt : v < h i := lt_of_le_of_ne hvh (fun hh => hnc ⟨Or.inr hu_eq, Or.inr hh⟩)
    have hp : inD (j i, 0, v) := ⟨le_rfl, w_pos (j i), hv0, by rw [h_j]; exact hv_lt, Or.inr hv_ne0⟩
    refine ⟨(j i, 0, v), hp, ?_⟩
    rw [mkX_eq_iff]
    exact kRel_symm (Or.inr (Or.inr (Or.inl ⟨hu_eq, rfl, rfl, rfl⟩)))
  · have hu_lt : u < w i := lt_of_le_of_ne huw hu_eq
    by_cases hv_eq : v = h i
    · have hu_ne0 : u ≠ 0 := fun h0 => hnc ⟨Or.inl h0, Or.inr hv_eq⟩
      have hp : inD (kv i, u, 0) := ⟨hu0, by rw [w_kv]; exact hu_lt, le_rfl, h_pos (kv i), Or.inl hu_ne0⟩
      refine ⟨(kv i, u, 0), hp, ?_⟩
      rw [mkX_eq_iff]
      exact kRel_symm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv_eq, rfl, rfl, rfl⟩)))))
    · have hv_lt : v < h i := lt_of_le_of_ne hvh hv_eq
      have hne : u ≠ 0 ∨ v ≠ 0 := by
        by_contra h0; push Not at h0
        exact hnc ⟨Or.inl h0.1, Or.inl h0.2⟩
      have hp : inD (i, u, v) := ⟨hu0, hu_lt, hv0, hv_lt, hne⟩
      exact ⟨(i, u, v), hp, rfl⟩

lemma mkD_inj {p q : Fin 5 × ℝ × ℝ} (hp : inD p) (hq : inD q)
    (heq : mkX (mkD p hp) = mkX (mkD q hq)) : p = q := by
  rw [mkX_eq_iff] at heq
  rcases heq with h | ⟨hc, _⟩ | ⟨hpx, _, _, _⟩ | ⟨_, hqi, hqx, _⟩ | ⟨hpy, _, _, _⟩ | ⟨_, hqi, hqy, _⟩
  · exact congrArg Subtype.val h
  · exact absurd hc (mkD_not_corner hp)
  · linarith [hp.2.1]
  · change q.1 = j p.1 at hqi
    change q.2.1 = w (j p.1) at hqx
    rw [← hqi] at hqx; linarith [hq.2.1]
  · linarith [hp.2.2.2.1]
  · change q.1 = kv p.1 at hqi
    change q.2.2 = h (kv p.1) at hqy
    rw [← hqi] at hqy; linarith [hq.2.2.2.1]

-- Connectedness of X \ {v0}
private lemma joinedIn_rect_no_corner (i : Fin 5) {x0 y0 x1 y1 : ℝ}
    (hx0 : 0 ≤ x0) (hx0w : x0 ≤ w i) (hy0 : 0 ≤ y0) (hy0h : y0 ≤ h i)
    (hx1 : 0 < x1) (hx1w : x1 < w i) (hy1 : 0 < y1) (hy1h : y1 < h i)
    (hnc0 : ¬ ((x0 = 0 ∨ x0 = w i) ∧ (y0 = 0 ∨ y0 = h i))) :
    JoinedIn ({v0}ᶜ : Set X)
      (mkX ⟨(i, x0, y0), hx0, hx0w, hy0, hy0h⟩)
      (mkX ⟨(i, x1, y1), hx1.le, hx1w.le, hy1.le, hy1h.le⟩) := by
  refine ⟨{
    toFun := fun t => mkX ⟨(i, (1 - (t : ℝ)) * x0 + (t : ℝ) * x1,
      (1 - (t : ℝ)) * y0 + (t : ℝ) * y1),
      by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2],
      by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
    continuous_toFun := by
      apply continuous_quotient_mk'.comp
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.prodMk
        ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).prodMk
         (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)))
    source' := by change mkX _ = mkX _; congr 1; apply K_ext <;> simp
    target' := by change mkX _ = mkX _; congr 1; apply K_ext <;> simp
  }, ?_⟩
  intro t
  change mkX _ ≠ v0
  rw [ne_eq, mkX_eq_v0_iff]
  by_cases ht0 : (t : ℝ) = 0
  · rw [isCorner]; simp only [ht0, sub_zero, one_mul, zero_mul, add_zero]; exact hnc0
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    rintro ⟨hx | hx, _⟩ <;> dsimp at hx <;> nlinarith [t.2.2]

lemma isPreconnected_compl_v0 : IsPreconnected ({v0}ᶜ : Set X) := by
  let ctr : Fin 5 → X := fun i => mkX ⟨(i, w i / 2, h i / 2),
    by linarith [w_pos i], by linarith [w_pos i], by linarith [h_pos i], by linarith [h_pos i]⟩
  have hctr_mem : ∀ i, ctr i ∈ ({v0}ᶜ : Set X) := by
    intro i; change mkX _ ≠ v0; rw [ne_eq, mkX_eq_v0_iff]
    rintro ⟨hx | hx, _⟩ <;> dsimp at hx <;> linarith [w_pos i]
  have hjoin_ctr : ∀ p : K, ¬ isCorner p → JoinedIn ({v0}ᶜ : Set X) (mkX p) (ctr p.1.1) := by
    intro ⟨⟨i, x, y⟩, hx0, hxw, hy0, hyh⟩ hnc
    exact joinedIn_rect_no_corner i hx0 hxw hy0 hyh
      (by linarith [w_pos i]) (by linarith [w_pos i])
      (by linarith [h_pos i]) (by linarith [h_pos i]) hnc
  have hjoin_kv : ∀ i, JoinedIn ({v0}ᶜ : Set X) (ctr i) (ctr (kv i)) := by
    intro i
    let m1 : K := ⟨(i, w i / 2, h i), by linarith [w_pos i], by linarith [w_pos i], (h_pos i).le, le_rfl⟩
    let m2 : K := ⟨(kv i, w i / 2, 0), by linarith [w_pos i], by rw [w_kv]; linarith [w_pos i], le_rfl, (h_pos (kv i)).le⟩
    have hm : mkX m1 = mkX m2 := (mkX_eq_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
    have h1 := hjoin_ctr m1 (by rintro ⟨hx | hx, _⟩ <;> dsimp [m1] at hx <;> linarith [w_pos i])
    have h2 := hjoin_ctr m2 (by rintro ⟨hx | hx, _⟩ <;> dsimp [m2] at hx <;>
      first | linarith [w_pos i] | (rw [w_kv] at hx; linarith [w_pos i]))
    rw [hm] at h1
    exact h1.symm.trans h2
  have hjoin_j : ∀ i, JoinedIn ({v0}ᶜ : Set X) (ctr i) (ctr (j i)) := by
    intro i
    let m1 : K := ⟨(i, w i, h i / 2), (w_pos i).le, le_rfl, by linarith [h_pos i], by linarith [h_pos i]⟩
    let m2 : K := ⟨(j i, 0, h i / 2), le_rfl, (w_pos (j i)).le, by linarith [h_pos i], by rw [h_j]; linarith [h_pos i]⟩
    have hm : mkX m1 = mkX m2 := (mkX_eq_iff).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
    have h1 := hjoin_ctr m1 (by rintro ⟨_, hy | hy⟩ <;> dsimp [m1] at hy <;> linarith [h_pos i])
    have h2 := hjoin_ctr m2 (by rintro ⟨_, hy | hy⟩ <;> dsimp [m2] at hy <;>
      first | linarith [h_pos i] | (rw [h_j] at hy; linarith [h_pos i]))
    rw [hm] at h1
    exact h1.symm.trans h2
  have hall_ctr : ∀ i : Fin 5, JoinedIn ({v0}ᶜ : Set X) (ctr 0) (ctr i) := by
    intro i; fin_cases i
    · exact JoinedIn.refl (hctr_mem 0)
    · exact hjoin_kv 0
    · exact (hjoin_kv 0).trans (hjoin_j 1)
    · exact ((hjoin_kv 0).trans (hjoin_j 1)).trans (hjoin_kv 2)
    · exact (((hjoin_kv 0).trans (hjoin_j 1)).trans (hjoin_kv 2)).trans (hjoin_j 3)
  have hpc : IsPathConnected ({v0}ᶜ : Set X) := by
    refine ⟨ctr 0, hctr_mem 0, ?_⟩
    intro x hx
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    have hnc : ¬ isCorner p := fun hc => hx ((mkX_eq_v0_iff p).mpr hc)
    exact (hall_ctr p.1.1).trans (hjoin_ctr p hnc).symm
  exact hpc.isConnected.isPreconnected

-- ============================================================
-- Section 3: T2Space X via separating continuous functions
-- ============================================================

private noncomputable def sepV0K (q : K) : ℝ :=
  max (min q.1.2.1 (w q.1.1 - q.1.2.1)) (min q.1.2.2 (h q.1.1 - q.1.2.2))

private lemma sepV0K_respect {p q : K} (hr : kRel p q) : sepV0K p = sepV0K q := by
  have hcorner : ∀ r : K, isCorner r → sepV0K r = 0 := by
    intro r ⟨hx, hy⟩
    unfold sepV0K
    have h1 : min r.1.2.1 (w r.1.1 - r.1.2.1) = 0 := by
      rcases hx with hx | hx
      · rw [hx]; exact min_eq_left (by linarith [w_pos r.1.1])
      · rw [hx, sub_self]; exact min_eq_right (w_pos r.1.1).le
    have h2 : min r.1.2.2 (h r.1.1 - r.1.2.2) = 0 := by
      rcases hy with hy | hy
      · rw [hy]; exact min_eq_left (by linarith [h_pos r.1.1])
      · rw [hy, sub_self]; exact min_eq_right (h_pos r.1.1).le
    rw [h1, h2, max_self]
  rcases hr with rfl | ⟨hp, hq⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hpx, hqi, hqx, hqy⟩ |
    ⟨hpy, hqi, hqy, hqx⟩ | ⟨hpy, hqi, hqy, hqx⟩
  · rfl
  · rw [hcorner p hp, hcorner q hq]
  · unfold sepV0K
    rw [hpx, hqx, hqy, hqi, h_j, sub_self, sub_zero,
      min_eq_right (w_pos p.1.1).le, min_eq_left (w_pos (j p.1.1)).le]
  · unfold sepV0K
    rw [hpx, hqi] at *; rw [hqx, hqy, h_j, sub_self, sub_zero,
      min_eq_left (w_pos p.1.1).le, min_eq_right (w_pos (j p.1.1)).le]
  · unfold sepV0K
    rw [hpy, hqy, hqx, hqi, w_kv, sub_self, sub_zero,
      min_eq_right (h_pos p.1.1).le, min_eq_left (h_pos (kv p.1.1)).le]
  · unfold sepV0K
    rw [hpy, hqi] at *; rw [hqy, hqx, w_kv, sub_self, sub_zero,
      min_eq_left (h_pos p.1.1).le, min_eq_right (h_pos (kv p.1.1)).le]

private lemma sepV0K_cont : Continuous sepV0K := by
  have h1 : Continuous (fun q : K => q.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have h2 : Continuous (fun q : K => q.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have h3 : Continuous (fun q : K => w q.1.1) := (continuous_of_discreteTopology (f := w)).comp (continuous_fst.comp continuous_subtype_val)
  have h4 : Continuous (fun q : K => h q.1.1) := (continuous_of_discreteTopology (f := h)).comp (continuous_fst.comp continuous_subtype_val)
  exact (h1.min (h3.sub h1)).max (h2.min (h4.sub h2))

private lemma sepV0K_pos_iff (q : K) : 0 < sepV0K q ↔ ¬ isCorner q := by
  unfold sepV0K
  simp only [lt_max_iff, lt_min_iff, sub_pos, isCorner, not_and_or, not_or]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.ne', h2.ne⟩
    · exact Or.inr ⟨h1.ne', h2.ne⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨lt_of_le_of_ne q.2.1 (Ne.symm h1), lt_of_le_of_ne q.2.2.1 h2⟩
    · exact Or.inr ⟨lt_of_le_of_ne q.2.2.2.1 (Ne.symm h1), lt_of_le_of_ne q.2.2.2.2 h2⟩

private lemma cont_if_rect {Y : Type*} [TopologicalSpace Y] (i : Fin 5)
    {f g : K → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun q : K => if q.1.1 = i then f q else g q) := by
  have hcl : IsClopen {q : K | q.1.1 = i} :=
    (isClopen_discrete ({i} : Set (Fin 5))).preimage (continuous_fst.comp continuous_subtype_val)
  exact Continuous.if (fun a ha => by rw [hcl.frontier_eq] at ha; exact ha.elim) hf hg

private lemma min3_eq_left {r a b : ℝ} (ha : r ≤ a) (hb : r ≤ b) : min r (min a b) = r :=
  min_eq_left (le_min ha hb)

private lemma min3_of_ge_left {r a b : ℝ} (ha : r ≤ a) : min r (min a b) = min r b := by
  rw [← min_assoc, min_eq_left ha]

private lemma min3_of_ge_right {r a b : ℝ} (hb : r ≤ b) : min r (min a b) = min r a := by
  rw [min_comm a b, ← min_assoc, min_eq_left hb]

private lemma exists_sep_fn (x : X) :
    ∃ f : X → ℝ, Continuous f ∧ f x = 0 ∧ ∀ y, y ≠ x → 0 < f y := by
  by_cases hxv : x = v0
  · subst hxv
    refine ⟨Quotient.lift sepV0K (fun _ _ hr => sepV0K_respect hr),
      sepV0K_cont.quotient_lift _, ?_, ?_⟩
    · change sepV0K (cornerK 0) = 0
      unfold sepV0K cornerK; simp [(w_pos 0).le, (h_pos 0).le]
    · intro y hy
      obtain ⟨q, rfl⟩ := Quotient.exists_rep y
      exact (sepV0K_pos_iff q).mpr (fun hc => hy ((mkX_eq_v0_iff q).mpr hc))
  · obtain ⟨⟨i, x0, y0⟩, hp, rfl⟩ := exists_inD_rep hxv
    rcases hp with ⟨hx0, hx0w, hy0, hy0h, hne⟩
    have hqx : Continuous (fun q : K => q.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
    have hqy : Continuous (fun q : K => q.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
    by_cases hx0_zero : x0 = 0
    · -- Case A: vertical edge (i, 0, y0)
      subst hx0_zero
      have hy0_pos : 0 < y0 := lt_of_le_of_ne hy0 (Ne.symm (hne.resolve_left (not_not.mpr rfl)))
      let r : ℝ := min (min y0 (h i - y0)) (min (w i / 2) (w (j i) / 2))
      have hr_pos : 0 < r := by
        simp only [r, lt_min_iff, sub_pos]
        exact ⟨⟨hy0_pos, by linarith⟩, ⟨by linarith [w_pos i], by linarith [w_pos (j i)]⟩⟩
      have hr_y0 : r ≤ y0 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr_hy : r ≤ h i - y0 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr_wi : r ≤ w i / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr_wj : r ≤ w (j i) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      let g1 : K → ℝ := fun q => if q.1.1 = i then max q.1.2.1 |q.1.2.2 - y0| else r
      let g2 : K → ℝ := fun q => if q.1.1 = j i then max (w (j i) - q.1.2.1) |q.1.2.2 - y0| else r
      let g : K → ℝ := fun q => min r (min (g1 q) (g2 q))
      have hg_cont : Continuous g :=
        continuous_const.min ((cont_if_rect i (hqx.max (hqy.sub continuous_const).abs) continuous_const).min
          (cont_if_rect (j i) ((continuous_const.sub hqx).max (hqy.sub continuous_const).abs) continuous_const))
      have hg_horiz : ∀ q : K, q.1.2.2 = 0 ∨ q.1.2.2 = h q.1.1 → g q = r := by
        intro q hq
        apply min3_eq_left
        · unfold g1; split_ifs with h1
          · refine le_trans ?_ (le_max_right _ _)
            rcases hq with h0 | hh
            · rw [h0, zero_sub, abs_neg, abs_of_pos hy0_pos]; exact hr_y0
            · rw [hh, h1, abs_of_pos (by linarith)]; exact hr_hy
          · exact le_rfl
        · unfold g2; split_ifs with h1
          · refine le_trans ?_ (le_max_right _ _)
            rcases hq with h0 | hh
            · rw [h0, zero_sub, abs_neg, abs_of_pos hy0_pos]; exact hr_y0
            · rw [hh, h1, h_j, abs_of_pos (by linarith)]; exact hr_hy
          · exact le_rfl
      have hg_right : ∀ q : K, q.1.2.1 = w q.1.1 → g q = if q.1.1 = j i then min r |q.1.2.2 - y0| else r := by
        intro q hqx_eq
        have hg1 : r ≤ g1 q := by
          unfold g1; split_ifs with h1
          · refine le_trans ?_ (le_max_left _ _); rw [hqx_eq, h1]; linarith [w_pos i]
          · exact le_rfl
        rw [show g q = min r (g2 q) from min3_of_ge_left hg1]
        unfold g2; split_ifs with h1
        · rw [hqx_eq, h1, sub_self, max_eq_right (abs_nonneg _)]
        · exact min_self r
      have hg_left : ∀ q : K, q.1.2.1 = 0 → g q = if q.1.1 = i then min r |q.1.2.2 - y0| else r := by
        intro q hqx_eq
        have hg2 : r ≤ g2 q := by
          unfold g2; split_ifs with h1
          · refine le_trans ?_ (le_max_left _ _); rw [hqx_eq, sub_zero]; linarith [w_pos (j i)]
          · exact le_rfl
        rw [show g q = min r (g1 q) from min3_of_ge_right hg2]
        unfold g1; split_ifs with h1
        · rw [hqx_eq, max_eq_right (abs_nonneg _)]
        · exact min_self r
      have hg_resp : ∀ p q : K, kRel p q → g p = g q := by
        intro p q hr
        rcases hr with rfl | ⟨hp', hq'⟩ | ⟨hpx, hqi, hqx', hqy'⟩ | ⟨hpx, hqi, hqx', hqy'⟩ |
          ⟨hpy, hqi, hqy', _⟩ | ⟨hpy, hqi, hqy', _⟩
        · rfl
        · rw [hg_horiz p hp'.2, hg_horiz q hq'.2]
        · rw [hg_right p hpx, hg_left q hqx', hqy', hqi]
          have hiff : p.1.1 = j i ↔ j p.1.1 = i := ⟨fun h => by rw [h, j_j], fun h => by rw [← h, j_j]⟩
          simp [hiff]
        · rw [hg_left p hpx, hg_right q (by rw [hqi]; exact hqx'), hqy', hqi]
          have hiff : p.1.1 = i ↔ j p.1.1 = j i := ⟨fun h => by rw [h], fun h => by rw [← j_j p.1.1, ← j_j i, h]⟩
          simp [hiff]
        · rw [hg_horiz p (Or.inr hpy), hg_horiz q (Or.inl hqy')]
        · rw [hg_horiz p (Or.inl hpy), hg_horiz q (Or.inr (by rw [hqi]; exact hqy'))]
      refine ⟨Quotient.lift g hg_resp, hg_cont.quotient_lift _, ?_, ?_⟩
      · change g (mkD (i, 0, y0) _) = 0
        rw [hg_left _ rfl]; simp [hr_pos.le]
      · intro y hy
        obtain ⟨q, rfl⟩ := Quotient.exists_rep y
        change 0 < g q
        simp only [g, lt_min_iff]
        refine ⟨hr_pos, ?_, ?_⟩
        · unfold g1; split_ifs with h1
          · by_contra hle; push Not at hle
            have hqx0 : q.1.2.1 = 0 := le_antisymm (le_trans (le_max_left _ _) hle) q.2.1
            have hqy0 : q.1.2.2 = y0 := sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_right _ _) hle))
            exact hy (congrArg mkX (K_ext h1 hqx0 hqy0))
          · exact hr_pos
        · unfold g2; split_ifs with h1
          · by_contra hle; push Not at hle
            have hqxw : q.1.2.1 = w (j i) := by
              have := le_trans (le_max_left _ _) hle; have := q.2.2.1; rw [h1] at this; linarith
            have hqy0 : q.1.2.2 = y0 := sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_right _ _) hle))
            have hrel : kRel q (mkD (i, 0, y0) ⟨le_rfl, w_pos i, hy0, hy0h, Or.inr hy0_pos.ne'⟩) :=
              Or.inr (Or.inr (Or.inl ⟨by rw [h1]; exact hqxw, by rw [h1, j_j], rfl, hqy0.symm⟩))
            exact hy (mkX_eq_iff.mpr hrel)
          · exact hr_pos
    · have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0 (Ne.symm hx0_zero)
      by_cases hy0_zero : y0 = 0
      · -- Case B: horizontal edge (i, x0, 0)
        subst hy0_zero
        let r : ℝ := min (min x0 (w i - x0)) (min (h i / 2) (h (kv i) / 2))
        have hr_pos : 0 < r := by
          simp only [r, lt_min_iff, sub_pos]
          exact ⟨⟨hx0_pos, by linarith⟩, ⟨by linarith [h_pos i], by linarith [h_pos (kv i)]⟩⟩
        have hr_x0 : r ≤ x0 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hr_wx : r ≤ w i - x0 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hr_hi : r ≤ h i / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr_hk : r ≤ h (kv i) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        let g1 : K → ℝ := fun q => if q.1.1 = i then max |q.1.2.1 - x0| q.1.2.2 else r
        let g2 : K → ℝ := fun q => if q.1.1 = kv i then max |q.1.2.1 - x0| (h (kv i) - q.1.2.2) else r
        let g : K → ℝ := fun q => min r (min (g1 q) (g2 q))
        have hg_cont : Continuous g :=
          continuous_const.min ((cont_if_rect i ((hqx.sub continuous_const).abs.max hqy) continuous_const).min
            (cont_if_rect (kv i) ((hqx.sub continuous_const).abs.max (continuous_const.sub hqy)) continuous_const))
        have hg_vert : ∀ q : K, q.1.2.1 = 0 ∨ q.1.2.1 = w q.1.1 → g q = r := by
          intro q hq
          apply min3_eq_left
          · unfold g1; split_ifs with h1
            · refine le_trans ?_ (le_max_left _ _)
              rcases hq with h0 | hh
              · rw [h0, zero_sub, abs_neg, abs_of_pos hx0_pos]; exact hr_x0
              · rw [hh, h1, abs_of_pos (by linarith)]; exact hr_wx
            · exact le_rfl
          · unfold g2; split_ifs with h1
            · refine le_trans ?_ (le_max_left _ _)
              rcases hq with h0 | hh
              · rw [h0, zero_sub, abs_neg, abs_of_pos hx0_pos]; exact hr_x0
              · rw [hh, h1, w_kv, abs_of_pos (by linarith)]; exact hr_wx
            · exact le_rfl
        have hg_top : ∀ q : K, q.1.2.2 = h q.1.1 → g q = if q.1.1 = kv i then min r |q.1.2.1 - x0| else r := by
          intro q hqy_eq
          have hg1 : r ≤ g1 q := by
            unfold g1; split_ifs with h1
            · refine le_trans ?_ (le_max_right _ _); rw [hqy_eq, h1]; linarith [h_pos i]
            · exact le_rfl
          rw [show g q = min r (g2 q) from min3_of_ge_left hg1]
          unfold g2; split_ifs with h1
          · rw [hqy_eq, h1, sub_self, max_eq_left (abs_nonneg _)]
          · exact min_self r
        have hg_bot : ∀ q : K, q.1.2.2 = 0 → g q = if q.1.1 = i then min r |q.1.2.1 - x0| else r := by
          intro q hqy_eq
          have hg2 : r ≤ g2 q := by
            unfold g2; split_ifs with h1
            · refine le_trans ?_ (le_max_right _ _); rw [hqy_eq, sub_zero]; linarith [h_pos (kv i)]
            · exact le_rfl
          rw [show g q = min r (g1 q) from min3_of_ge_right hg2]
          unfold g1; split_ifs with h1
          · rw [hqy_eq, max_eq_left (abs_nonneg _)]
          · exact min_self r
        have hg_resp : ∀ p q : K, kRel p q → g p = g q := by
          intro p q hr
          rcases hr with rfl | ⟨hp', hq'⟩ | ⟨hpx, hqi, hqx', _⟩ | ⟨hpx, hqi, hqx', _⟩ |
            ⟨hpy, hqi, hqy', hqx'⟩ | ⟨hpy, hqi, hqy', hqx'⟩
          · rfl
          · rw [hg_vert p hp'.1, hg_vert q hq'.1]
          · rw [hg_vert p (Or.inr hpx), hg_vert q (Or.inl hqx')]
          · rw [hg_vert p (Or.inl hpx), hg_vert q (Or.inr (by rw [hqi]; exact hqx'))]
          · rw [hg_top p hpy, hg_bot q hqy', hqx', hqi]
            have hiff : p.1.1 = kv i ↔ kv p.1.1 = i := ⟨fun h => by rw [h, kv_kv], fun h => by rw [← h, kv_kv]⟩
            simp [hiff]
          · rw [hg_bot p hpy, hg_top q (by rw [hqi]; exact hqy'), hqx', hqi]
            have hiff : p.1.1 = i ↔ kv p.1.1 = kv i := ⟨fun h => by rw [h], fun h => by rw [← kv_kv p.1.1, ← kv_kv i, h]⟩
            simp [hiff]
        refine ⟨Quotient.lift g hg_resp, hg_cont.quotient_lift _, ?_, ?_⟩
        · change g (mkD (i, x0, 0) _) = 0
          rw [hg_bot _ rfl]; simp [hr_pos.le]
        · intro y hy
          obtain ⟨q, rfl⟩ := Quotient.exists_rep y
          change 0 < g q
          simp only [g, lt_min_iff]
          refine ⟨hr_pos, ?_, ?_⟩
          · unfold g1; split_ifs with h1
            · by_contra hle; push Not at hle
              have hqx0 : q.1.2.1 = x0 := sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_left _ _) hle))
              have hqy0 : q.1.2.2 = 0 := le_antisymm (le_trans (le_max_right _ _) hle) q.2.2.2.1
              exact hy (congrArg mkX (K_ext h1 hqx0 hqy0))
            · exact hr_pos
          · unfold g2; split_ifs with h1
            · by_contra hle; push Not at hle
              have hqx0 : q.1.2.1 = x0 := sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_left _ _) hle))
              have hqyh : q.1.2.2 = h (kv i) := by
                have := le_trans (le_max_right _ _) hle; have := q.2.2.2.2; rw [h1] at this; linarith
              have hrel : kRel q (mkD (i, x0, 0) ⟨hx0, hx0w, le_rfl, h_pos i, Or.inl hx0_pos.ne'⟩) :=
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h1]; exact hqyh, by rw [h1, kv_kv], rfl, hqx0.symm⟩))))
              exact hy (mkX_eq_iff.mpr hrel)
            · exact hr_pos
      · -- Case C: interior point (i, x0, y0)
        have hy0_pos : 0 < y0 := lt_of_le_of_ne hy0 (Ne.symm hy0_zero)
        let r : ℝ := min (min x0 (w i - x0)) (min y0 (h i - y0))
        have hr_pos : 0 < r := by
          simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hx0_pos, by linarith⟩, ⟨hy0_pos, by linarith⟩⟩
        have hr_x0 : r ≤ x0 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hr_wx : r ≤ w i - x0 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hr_y0 : r ≤ y0 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr_hy : r ≤ h i - y0 := le_trans (min_le_right _ _) (min_le_right _ _)
        let g : K → ℝ := fun q =>
          if q.1.1 = i then min r (max |q.1.2.1 - x0| |q.1.2.2 - y0|) else r
        have hg_cont : Continuous g :=
          cont_if_rect i (continuous_const.min ((hqx.sub continuous_const).abs.max (hqy.sub continuous_const).abs))
            continuous_const
        have hg_bdry : ∀ q : K, q.1.2.1 = 0 ∨ q.1.2.1 = w q.1.1 ∨ q.1.2.2 = 0 ∨ q.1.2.2 = h q.1.1 → g q = r := by
          intro q hq
          unfold g; split_ifs with h1
          · rw [min_eq_left_iff]
            rcases hq with h0 | hw | h0 | hh
            · exact le_trans hr_x0 (le_trans (by rw [h0, zero_sub, abs_neg, abs_of_pos hx0_pos]) (le_max_left _ _))
            · exact le_trans hr_wx (le_trans (by rw [hw, h1, abs_of_pos (by linarith)]) (le_max_left _ _))
            · exact le_trans hr_y0 (le_trans (by rw [h0, zero_sub, abs_neg, abs_of_pos hy0_pos]) (le_max_right _ _))
            · exact le_trans hr_hy (le_trans (by rw [hh, h1, abs_of_pos (by linarith)]) (le_max_right _ _))
          · rfl
        have hg_resp : ∀ p q : K, kRel p q → g p = g q := by
          intro p q hr
          rcases hr with rfl | ⟨hp', hq'⟩ | ⟨hpx, _, hqx', _⟩ | ⟨hpx, hqi, hqx', _⟩ |
            ⟨hpy, _, hqy', _⟩ | ⟨hpy, hqi, hqy', _⟩
          · rfl
          · rw [hg_bdry p (hp'.1.elim Or.inl (Or.inr ∘ Or.inl)), hg_bdry q (hq'.1.elim Or.inl (Or.inr ∘ Or.inl))]
          · rw [hg_bdry p (Or.inr (Or.inl hpx)), hg_bdry q (Or.inl hqx')]
          · rw [hg_bdry p (Or.inl hpx), hg_bdry q (Or.inr (Or.inl (by rw [hqi]; exact hqx')))]
          · rw [hg_bdry p (Or.inr (Or.inr (Or.inr hpy))), hg_bdry q (Or.inr (Or.inr (Or.inl hqy')))]
          · rw [hg_bdry p (Or.inr (Or.inr (Or.inl hpy))), hg_bdry q (Or.inr (Or.inr (Or.inr (by rw [hqi]; exact hqy'))))]
        refine ⟨Quotient.lift g hg_resp, hg_cont.quotient_lift _, ?_, ?_⟩
        · change g (mkD (i, x0, y0) _) = 0
          simp [g, hr_pos.le]
        · intro y hy
          obtain ⟨q, rfl⟩ := Quotient.exists_rep y
          change 0 < g q
          unfold g; split_ifs with h1
          · rw [lt_min_iff]; refine ⟨hr_pos, ?_⟩
            by_contra hle; push Not at hle
            have hqx0 : q.1.2.1 = x0 := sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_left _ _) hle))
            have hqy0 : q.1.2.2 = y0 := sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_right _ _) hle))
            exact hy (congrArg mkX (K_ext h1 hqx0 hqy0))
          · exact hr_pos

instance : T2Space X where
  t2 x y hxy := by
    obtain ⟨f, hf, hfx, hfy⟩ := exists_sep_fn x
    have hpos : 0 < f y := hfy y hxy.symm
    refine ⟨{z | f z < f y / 2}, {z | f y / 2 < f z},
      isOpen_lt hf continuous_const, isOpen_lt continuous_const hf,
      by simp [hfx, hpos], by simp; linarith, ?_⟩
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [mem_setOf_eq] at hz1 hz2
    linarith

-- ============================================================
-- Section 4: Unmarked translation atlas c0 and restriction to S
-- ============================================================

-- Helper: clamp to [0, a]
private def clamp0 (a x : ℝ) : ℝ := max 0 (min a x)

private lemma clamp0_mem {a x : ℝ} (ha : 0 ≤ a) : 0 ≤ clamp0 a x ∧ clamp0 a x ≤ a := by
  unfold clamp0
  exact ⟨le_max_left _ _, max_le ha (min_le_left _ _)⟩

private lemma clamp0_eq {a x : ℝ} (h0 : 0 ≤ x) (ha : x ≤ a) : clamp0 a x = x := by
  unfold clamp0; rw [min_eq_right ha, max_eq_right h0]

private lemma continuous_clamp0 (a : ℝ) : Continuous (clamp0 a) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma continuous_mkC {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => (⟨f a, g a⟩ : ℂ)) := by
  have heq : (fun a => (⟨f a, g a⟩ : ℂ)) = fun a => (f a : ℂ) + (g a : ℂ) * I := by
    funext a; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp hf).add ((Complex.continuous_ofReal.comp hg).mul continuous_const)

-- Helper: OpenPartialHomeomorph restricted to an open subset of source (keeps toFun!)
def restrOpenChart (e : OpenPartialHomeomorph X ℂ) (U : Set X) (hU : IsOpen U) :
    OpenPartialHomeomorph X ℂ where
  toFun := e.toFun
  invFun := e.invFun
  source := e.source ∩ U
  target := e.target ∩ e.invFun ⁻¹' U
  map_source' := fun x ⟨hx1, hx2⟩ =>
    ⟨e.map_source hx1, by change e.symm (e x) ∈ U; rw [e.left_inv hx1]; exact hx2⟩
  map_target' := fun z ⟨hz1, hz2⟩ => ⟨e.map_target hz1, hz2⟩
  left_inv' := fun x ⟨hx1, _⟩ => e.left_inv hx1
  right_inv' := fun z ⟨hz1, _⟩ => e.right_inv hz1
  open_source := e.open_source.inter hU
  open_target := e.continuousOn_invFun.isOpen_inter_preimage e.open_target hU
  continuousOn_toFun := e.continuousOn_toFun.mono inter_subset_left
  continuousOn_invFun := e.continuousOn_invFun.mono inter_subset_left

-- Unified flatness property for charts
def IsFlatChart (ch : OpenPartialHomeomorph X ℂ) (deg : ℕ) : Prop :=
  ∀ q : K, mkX q ∈ ch.source → ¬ isCorner q →
    ∃ δ > 0, ∀ q' : K, q'.1.1 = q.1.1 → |q'.1.2.1 - q.1.2.1| < δ → |q'.1.2.2 - q.1.2.2| < δ →
      (ch (mkX q')) ^ deg = (ch (mkX q)) ^ deg + ⟨q'.1.2.1 - q.1.2.1, q'.1.2.2 - q.1.2.2⟩

-- 4A. Interior chart at (i, x0, y0)
private noncomputable def chartInt (i : Fin 5) (x0 y0 : ℝ)
    (hx0 : 0 < x0) (hxw : x0 < w i) (hy0 : 0 < y0) (hyh : y0 < h i) :
    OpenPartialHomeomorph X ℂ :=
  let r : ℝ := min (min x0 (w i - x0)) (min y0 (h i - y0))
  have hr : 0 < r := by simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hx0, by linarith⟩, ⟨hy0, by linarith⟩⟩
  have hr_x0 : r ≤ x0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_wx : r ≤ w i - x0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_y0 : r ≤ y0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_hy : r ≤ h i - y0 := le_trans (min_le_right _ _) (min_le_right _ _)
  let U_K : Set K := {q : K | q.1.1 = i ∧ |q.1.2.1 - x0| < r ∧ |q.1.2.2 - y0| < r}
  have hUK_int : ∀ q ∈ U_K, 0 < q.1.2.1 ∧ q.1.2.1 < w q.1.1 ∧ 0 < q.1.2.2 ∧ q.1.2.2 < h q.1.1 := by
    intro q ⟨hqi, hqx, hqy⟩
    rw [abs_lt] at hqx hqy; rw [hqi]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hUK_sat : mkX ⁻¹' (mkX '' U_K) = U_K := by
    ext q; constructor
    · rintro ⟨q', hq', hqq'⟩
      have h := kRel_interior_eq (hUK_int q' hq').1 (hUK_int q' hq').2.1
        (hUK_int q' hq').2.2.1 (hUK_int q' hq').2.2.2 (mkX_eq_iff.mp hqq')
      rwa [← h]
    · intro hq; exact ⟨q, hq, rfl⟩
  have hUK_open : IsOpen U_K := by
    have hq1 : Continuous (fun q : K => q.1.1) := continuous_fst.comp continuous_subtype_val
    have hqx : Continuous (fun q : K => q.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
    have hqy : Continuous (fun q : K => q.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
    have h1 : IsOpen {q : K | q.1.1 = i} := (isOpen_discrete {i}).preimage hq1
    have h2 : IsOpen {q : K | |q.1.2.1 - x0| < r} := isOpen_lt (hqx.sub continuous_const).abs continuous_const
    have h3 : IsOpen {q : K | |q.1.2.2 - y0| < r} := isOpen_lt (hqy.sub continuous_const).abs continuous_const
    exact h1.inter (h2.inter h3)
  let toF : X → ℂ := fun y =>
    let q := Quotient.out y
    if q.1.1 = i then ⟨q.1.2.1 - x0, q.1.2.2 - y0⟩ else 0
  have htoF_on : ∀ q ∈ U_K, toF (mkX q) = ⟨q.1.2.1 - x0, q.1.2.2 - y0⟩ := by
    intro q hq
    have hrel : kRel q (Quotient.out (mkX q)) := mkX_eq_iff.mp (Quotient.out_eq (mkX q)).symm
    have heq := kRel_interior_eq (hUK_int q hq).1 (hUK_int q hq).2.1
      (hUK_int q hq).2.2.1 (hUK_int q hq).2.2.2 hrel
    simp [toF, ← heq, hq.1]
  let invF : ℂ → X := fun z =>
    mkX ⟨(i, clamp0 (w i) (x0 + z.re), clamp0 (h i) (y0 + z.im)),
      (clamp0_mem (w_pos i).le).1, (clamp0_mem (w_pos i).le).2,
      (clamp0_mem (h_pos i).le).1, (clamp0_mem (h_pos i).le).2⟩
  { toFun := toF
    invFun := invF
    source := mkX '' U_K
    target := {z : ℂ | |z.re| < r ∧ |z.im| < r}
    map_source' := by
      rintro _ ⟨q, hq, rfl⟩
      rw [htoF_on q hq]; exact ⟨hq.2.1, hq.2.2⟩
    map_target' := by
      intro z ⟨hz1, hz2⟩
      rw [abs_lt] at hz1 hz2
      refine ⟨⟨(i, clamp0 (w i) (x0 + z.re), clamp0 (h i) (y0 + z.im)), _⟩, ?_, rfl⟩
      have hc1 : clamp0 (w i) (x0 + z.re) = x0 + z.re := clamp0_eq (by linarith) (by linarith)
      have hc2 : clamp0 (h i) (y0 + z.im) = y0 + z.im := clamp0_eq (by linarith) (by linarith)
      refine ⟨rfl, ?_, ?_⟩ <;> simp [hc1, hc2, abs_lt] <;> constructor <;> linarith
    left_inv' := by
      rintro _ ⟨q, hq, rfl⟩
      rw [htoF_on q hq]
      have hqi := hq.1
      have ⟨h1, h2, h3, h4⟩ := hUK_int q hq
      rw [hqi] at h2 h4
      change mkX _ = mkX q
      congr 1; apply K_ext hqi.symm
      · simp [clamp0_eq h1.le h2.le]
      · simp [clamp0_eq h3.le h4.le]
    right_inv' := by
      intro z ⟨hz1, hz2⟩
      rw [abs_lt] at hz1 hz2
      have hc1 : clamp0 (w i) (x0 + z.re) = x0 + z.re := clamp0_eq (by linarith) (by linarith)
      have hc2 : clamp0 (h i) (y0 + z.im) = y0 + z.im := clamp0_eq (by linarith) (by linarith)
      let q : K := ⟨(i, clamp0 (w i) (x0 + z.re), clamp0 (h i) (y0 + z.im)),
        (clamp0_mem (w_pos i).le).1, (clamp0_mem (w_pos i).le).2,
        (clamp0_mem (h_pos i).le).1, (clamp0_mem (h_pos i).le).2⟩
      have hq : q ∈ U_K := by
        refine ⟨rfl, ?_, ?_⟩ <;> simp [q, hc1, hc2, abs_lt] <;> constructor <;> linarith
      change toF (mkX q) = z
      rw [htoF_on q hq]
      apply Complex.ext <;> simp [q, hc1, hc2]
    open_source := isOpen_X_iff.mpr (by rw [hUK_sat]; exact hUK_open)
    open_target := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
    continuousOn_toFun := by
      apply continuousOn_of_quotient (isOpen_X_iff.mpr (by rw [hUK_sat]; exact hUK_open))
      rw [hUK_sat]
      have hcont : Continuous (fun q : K => (⟨q.1.2.1 - x0, q.1.2.2 - y0⟩ : ℂ)) :=
        continuous_mkC
          (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).sub continuous_const)
          (((continuous_snd.comp continuous_snd).comp continuous_subtype_val).sub continuous_const)
      exact hcont.continuousOn.congr fun q hq => htoF_on q hq
    continuousOn_invFun := by
      apply Continuous.continuousOn
      apply continuous_quotient_mk'.comp
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.prodMk
        (((continuous_clamp0 (w i)).comp (continuous_const.add Complex.continuous_re)).prodMk
         ((continuous_clamp0 (h i)).comp (continuous_const.add Complex.continuous_im))) }

-- 4B. Vertical edge chart at (i, 0, y0)
private noncomputable def chartVert (i : Fin 5) (y0 : ℝ) (hy0 : 0 < y0) (hyh : y0 < h i) :
    OpenPartialHomeomorph X ℂ :=
  let r : ℝ := min (min y0 (h i - y0)) (min (w i / 2) (w (j i) / 2))
  have hr : 0 < r := by
    simp only [r, lt_min_iff, sub_pos]
    exact ⟨⟨hy0, by linarith⟩, ⟨by linarith [w_pos i], by linarith [w_pos (j i)]⟩⟩
  have hr_y0 : r ≤ y0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_hy : r ≤ h i - y0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_wi : r ≤ w i / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_wj : r ≤ w (j i) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let U1 : Set K := {q : K | q.1.1 = i ∧ q.1.2.1 < r ∧ |q.1.2.2 - y0| < r}
  let U2 : Set K := {q : K | q.1.1 = j i ∧ w (j i) - r < q.1.2.1 ∧ |q.1.2.2 - y0| < r}
  let U_K : Set K := U1 ∪ U2
  have hdisj : Disjoint U1 U2 := by
    rw [Set.disjoint_left]; rintro q ⟨h1, h2, _⟩ ⟨h3, h4, _⟩
    have hqi : i = j i := h1.symm.trans h3
    rw [← hqi] at h4; linarith [h2, h4, hr_wi]
  have hU1_open : IsOpen U1 := by
    have hq1 : Continuous (fun q : K => q.1.1) := continuous_fst.comp continuous_subtype_val
    have hqx : Continuous (fun q : K => q.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
    have hqy : Continuous (fun q : K => q.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
    exact ((isOpen_discrete {i}).preimage hq1).inter
      ((isOpen_lt hqx continuous_const).inter (isOpen_lt (hqy.sub continuous_const).abs continuous_const))
  have hU2_open : IsOpen U2 := by
    have hq1 : Continuous (fun q : K => q.1.1) := continuous_fst.comp continuous_subtype_val
    have hqx : Continuous (fun q : K => q.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
    have hqy : Continuous (fun q : K => q.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
    exact ((isOpen_discrete {j i}).preimage hq1).inter
      ((isOpen_lt continuous_const hqx).inter (isOpen_lt (hqy.sub continuous_const).abs continuous_const))
  have hUK_sat : mkX ⁻¹' (mkX '' U_K) = U_K := by
    ext q; constructor
    · rintro ⟨q', hq', hqq'⟩
      have hrel := mkX_eq_iff.mp hqq'
      rcases hq' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [abs_lt] at h3
        have hy_int : 0 < q'.1.2.2 ∧ q'.1.2.2 < h q'.1.1 := by rw [h1]; exact ⟨by linarith, by linarith⟩
        have hxw : q'.1.2.1 < w q'.1.1 := by rw [h1]; linarith [w_pos i]
        rcases hrel with rfl | ⟨⟨_, hy | hy⟩, _⟩ | ⟨hx, _⟩ | ⟨_, hqi, hqx, hqy⟩ | ⟨hy, _⟩ | ⟨hy, _⟩
        · exact Or.inl ⟨h1, h2, abs_lt.mpr h3⟩
        · linarith [hy_int.1]
        · linarith [hy_int.2]
        · linarith
        · right; refine ⟨by rw [hqi, h1], ?_, ?_⟩
          · rw [hqx, h1]; linarith
          · rw [hqy]; exact abs_lt.mpr h3
        · linarith [hy_int.2]
        · linarith [hy_int.1]
      · rw [abs_lt] at h3
        have hy_int : 0 < q'.1.2.2 ∧ q'.1.2.2 < h q'.1.1 := by rw [h1, h_j]; exact ⟨by linarith, by linarith⟩
        have hx0 : 0 < q'.1.2.1 := by linarith [w_pos (j i)]
        rcases hrel with rfl | ⟨⟨_, hy | hy⟩, _⟩ | ⟨_, hqi, hqx, hqy⟩ | ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩
        · exact Or.inr ⟨h1, h2, abs_lt.mpr h3⟩
        · linarith [hy_int.1]
        · linarith [hy_int.2]
        · left; refine ⟨by rw [hqi, h1, j_j], ?_, ?_⟩
          · rw [hqx]; exact hr
          · rw [hqy]; exact abs_lt.mpr h3
        · linarith
        · linarith [hy_int.2]
        · linarith [hy_int.1]
    · intro hq; exact ⟨q, hq, rfl⟩
  let fK : K → ℂ := fun q =>
    if q.1.1 = i ∧ q.1.2.1 < r then ⟨q.1.2.1, q.1.2.2 - y0⟩
    else if q.1.1 = j i ∧ w (j i) - r < q.1.2.1 then ⟨q.1.2.1 - w (j i), q.1.2.2 - y0⟩
    else 0
  have hfK_U1 : ∀ q ∈ U1, fK q = ⟨q.1.2.1, q.1.2.2 - y0⟩ := fun q ⟨h1, h2, _⟩ => by simp [fK, h1, h2]
  have hfK_U2 : ∀ q ∈ U2, fK q = ⟨q.1.2.1 - w (j i), q.1.2.2 - y0⟩ := fun q hq => by
    have hnot : ¬ (q.1.1 = i ∧ q.1.2.1 < r) := fun h =>
      Set.disjoint_left.mp hdisj ⟨h.1, h.2, hq.2.2⟩ hq
    unfold fK; rw [if_neg hnot, if_pos ⟨hq.1, hq.2.1⟩]
  have hfK_resp : ∀ p q : K, p ∈ U_K → kRel p q → fK p = fK q := by
    intro p q hp hrel
    have hq : q ∈ U_K := by rw [← hUK_sat]; exact ⟨p, hp, mkX_eq_iff.mpr hrel⟩
    rcases hp with hp1 | hp2
    · rw [hfK_U1 p hp1]
      rcases hq with hq1 | hq2
      · rw [hfK_U1 q hq1]
        have hy_int : 0 < p.1.2.2 ∧ p.1.2.2 < h p.1.1 := by
          have := abs_lt.mp hp1.2.2; rw [hp1.1]; exact ⟨by linarith, by linarith⟩
        rcases hrel with rfl | ⟨⟨_, hy | hy⟩, _⟩ | ⟨hx, _⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hy, _⟩ | ⟨hy, _⟩
        · rfl
        · linarith [hy_int.1]
        · linarith [hy_int.2]
        · rw [hp1.1] at hx; linarith [hp1.2.1, w_pos i]
        · exfalso; exact Set.disjoint_left.mp hdisj hq1
            ⟨by rw [hqi, hp1.1], by rw [hqx, hp1.1]; linarith, by rw [hqy]; exact hp1.2.2⟩
        · linarith [hy_int.2]
        · linarith [hy_int.1]
      · rw [hfK_U2 q hq2]
        have hy_int : 0 < p.1.2.2 ∧ p.1.2.2 < h p.1.1 := by
          have := abs_lt.mp hp1.2.2; rw [hp1.1]; exact ⟨by linarith, by linarith⟩
        rcases hrel with rfl | ⟨⟨_, hy | hy⟩, _⟩ | ⟨hx, _⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hy, _⟩ | ⟨hy, _⟩
        · exact absurd hq2 (Set.disjoint_left.mp hdisj hp1)
        · linarith [hy_int.1]
        · linarith [hy_int.2]
        · rw [hp1.1] at hx; linarith [hp1.2.1, w_pos i]
        · apply Complex.ext <;> simp [hpx, hqx, hp1.1, hqy]
        · linarith [hy_int.2]
        · linarith [hy_int.1]
    · rw [hfK_U2 p hp2]
      rcases hq with hq1 | hq2
      · rw [hfK_U1 q hq1]
        have hy_int : 0 < p.1.2.2 ∧ p.1.2.2 < h p.1.1 := by
          have := abs_lt.mp hp2.2.2; rw [hp2.1, h_j]; exact ⟨by linarith, by linarith⟩
        rcases hrel with rfl | ⟨⟨_, hy | hy⟩, _⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩
        · exact absurd hp2 (Set.disjoint_left.mp hdisj hq1)
        · linarith [hy_int.1]
        · linarith [hy_int.2]
        · apply Complex.ext <;> simp [hpx, hqx, hp2.1, hqy]
        · linarith [hp2.2.1, w_pos (j i)]
        · linarith [hy_int.2]
        · linarith [hy_int.1]
      · rw [hfK_U2 q hq2]
        have hy_int : 0 < p.1.2.2 ∧ p.1.2.2 < h p.1.1 := by
          have := abs_lt.mp hp2.2.2; rw [hp2.1, h_j]; exact ⟨by linarith, by linarith⟩
        rcases hrel with rfl | ⟨⟨_, hy | hy⟩, _⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩
        · rfl
        · linarith [hy_int.1]
        · linarith [hy_int.2]
        · exfalso; exact Set.disjoint_left.mp hdisj
            ⟨by rw [hqi, hp2.1, j_j], by rw [hqx]; exact hr, by rw [hqy]; exact hp2.2.2⟩ hq2
        · linarith [hp2.2.1, w_pos (j i)]
        · linarith [hy_int.2]
        · linarith [hy_int.1]
  let toF : X → ℂ := fun y => fK (Quotient.out y)
  have htoF_on : ∀ q ∈ U_K, toF (mkX q) = fK q := fun q hq =>
    (hfK_resp q (Quotient.out (mkX q)) hq (mkX_eq_iff.mp (Quotient.out_eq (mkX q)).symm)).symm
  let invF : ℂ → X := fun z =>
    if 0 ≤ z.re then
      mkX ⟨(i, clamp0 (w i) z.re, clamp0 (h i) (y0 + z.im)),
        (clamp0_mem (w_pos i).le).1, (clamp0_mem (w_pos i).le).2,
        (clamp0_mem (h_pos i).le).1, (clamp0_mem (h_pos i).le).2⟩
    else
      mkX ⟨(j i, clamp0 (w (j i)) (w (j i) + z.re), clamp0 (h (j i)) (y0 + z.im)),
        (clamp0_mem (w_pos (j i)).le).1, (clamp0_mem (w_pos (j i)).le).2,
        (clamp0_mem (h_pos (j i)).le).1, (clamp0_mem (h_pos (j i)).le).2⟩
  { toFun := toF
    invFun := invF
    source := mkX '' U_K
    target := {z : ℂ | |z.re| < r ∧ |z.im| < r}
    map_source' := by
      rintro _ ⟨q, hq | hq, rfl⟩
      · rw [htoF_on q (Or.inl hq), hfK_U1 q hq]
        exact ⟨by simp [abs_of_nonneg q.2.1, hq.2.1], hq.2.2⟩
      · rw [htoF_on q (Or.inr hq), hfK_U2 q hq]
        have hle : q.1.2.1 ≤ w (j i) := by rw [← hq.1]; exact q.2.2.1
        exact ⟨by simp [abs_lt]; exact ⟨by linarith [hq.2.1], by linarith⟩, hq.2.2⟩
    map_target' := by
      intro z ⟨hz1, hz2⟩
      rw [abs_lt] at hz1 hz2
      unfold invF; split_ifs with hz
      · have hc1 : clamp0 (w i) z.re = z.re := clamp0_eq hz (by linarith)
        have hc2 : clamp0 (h i) (y0 + z.im) = y0 + z.im := clamp0_eq (by linarith) (by linarith)
        refine ⟨_, Or.inl ⟨rfl, ?_, ?_⟩, rfl⟩
        · simp [hc1, hz1.2]
        · simp [hc2, abs_lt, hz2]
      · push Not at hz
        have hc1 : clamp0 (w (j i)) (w (j i) + z.re) = w (j i) + z.re := clamp0_eq (by linarith) (by linarith)
        have hc2 : clamp0 (h (j i)) (y0 + z.im) = y0 + z.im := clamp0_eq (by linarith) (by rw [h_j]; linarith)
        refine ⟨_, Or.inr ⟨rfl, ?_, ?_⟩, rfl⟩
        · simp [hc1]; linarith
        · simp [hc2, abs_lt, hz2]
    left_inv' := by
      rintro _ ⟨q, hq | hq, rfl⟩
      · rw [htoF_on q (Or.inl hq), hfK_U1 q hq]
        have h1 : 0 ≤ q.1.2.1 := q.2.1
        have h2 : q.1.2.1 ≤ w i := by rw [← hq.1]; exact q.2.2.1
        have h3 : 0 ≤ q.1.2.2 := q.2.2.2.1
        have h4 : q.1.2.2 ≤ h i := by rw [← hq.1]; exact q.2.2.2.2
        simp only [invF, h1, if_true]
        congr 1; apply K_ext hq.1.symm
        · exact clamp0_eq h1 h2
        · simp [clamp0_eq h3 h4]
      · rw [htoF_on q (Or.inr hq), hfK_U2 q hq]
        have h2 : q.1.2.1 ≤ w (j i) := by rw [← hq.1]; exact q.2.2.1
        have h3 : 0 ≤ q.1.2.2 := q.2.2.2.1
        have h4 : q.1.2.2 ≤ h (j i) := by rw [← hq.1]; exact q.2.2.2.2
        unfold invF; dsimp
        split_ifs with hz
        · have hqx : q.1.2.1 = w (j i) := by linarith
          have hc1 : clamp0 (w i) (q.1.2.1 - w (j i)) = 0 := by rw [hqx, sub_self]; exact clamp0_eq le_rfl (w_pos i).le
          have hc2 : clamp0 (h i) (y0 + (q.1.2.2 - y0)) = q.1.2.2 := by rw [add_sub_cancel]; exact clamp0_eq h3 (by rw [← h_j]; exact h4)
          rw [mkX_eq_iff]
          exact kRel_symm (Or.inr (Or.inr (Or.inl ⟨by rw [hq.1]; exact hqx, by rw [hq.1, j_j], hc1, hc2⟩)))
        · congr 1; apply K_ext hq.1.symm
          · simp [clamp0_eq q.2.1 h2]
          · simp [clamp0_eq h3 h4]
    right_inv' := by
      intro z ⟨hz1, hz2⟩
      rw [abs_lt] at hz1 hz2
      unfold invF; split_ifs with hz
      · have hc1 : clamp0 (w i) z.re = z.re := clamp0_eq hz (by linarith)
        have hc2 : clamp0 (h i) (y0 + z.im) = y0 + z.im := clamp0_eq (by linarith) (by linarith)
        let q : K := ⟨(i, clamp0 (w i) z.re, clamp0 (h i) (y0 + z.im)),
          (clamp0_mem (w_pos i).le).1, (clamp0_mem (w_pos i).le).2,
          (clamp0_mem (h_pos i).le).1, (clamp0_mem (h_pos i).le).2⟩
        have hq : q ∈ U1 := ⟨rfl, by simp [q, hc1, hz1.2], by simp [q, hc2, abs_lt, hz2]⟩
        change toF (mkX q) = z
        rw [htoF_on q (Or.inl hq), hfK_U1 q hq]
        apply Complex.ext <;> simp [q, hc1, hc2]
      · push Not at hz
        have hc1 : clamp0 (w (j i)) (w (j i) + z.re) = w (j i) + z.re := clamp0_eq (by linarith) (by linarith)
        have hc2 : clamp0 (h (j i)) (y0 + z.im) = y0 + z.im := clamp0_eq (by linarith) (by rw [h_j]; linarith)
        let q : K := ⟨(j i, clamp0 (w (j i)) (w (j i) + z.re), clamp0 (h (j i)) (y0 + z.im)),
          (clamp0_mem (w_pos (j i)).le).1, (clamp0_mem (w_pos (j i)).le).2,
          (clamp0_mem (h_pos (j i)).le).1, (clamp0_mem (h_pos (j i)).le).2⟩
        have hq : q ∈ U2 := ⟨rfl, by simp [q, hc1]; linarith, by simp [q, hc2, abs_lt, hz2]⟩
        change toF (mkX q) = z
        rw [htoF_on q (Or.inr hq), hfK_U2 q hq]
        apply Complex.ext <;> simp [q, hc1, hc2]
    open_source := isOpen_X_iff.mpr (by rw [hUK_sat]; exact hU1_open.union hU2_open)
    open_target := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
    continuousOn_toFun := by
      apply continuousOn_of_quotient (isOpen_X_iff.mpr (by rw [hUK_sat]; exact hU1_open.union hU2_open))
      rw [hUK_sat]
      have h1 : ContinuousOn (toF ∘ mkX) U1 := by
        have hc : Continuous (fun q : K => (⟨q.1.2.1, q.1.2.2 - y0⟩ : ℂ)) :=
          continuous_mkC
            ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)
            (((continuous_snd.comp continuous_snd).comp continuous_subtype_val).sub continuous_const)
        exact hc.continuousOn.congr fun q hq => by rw [Function.comp_apply, htoF_on q (Or.inl hq), hfK_U1 q hq]
      have h2 : ContinuousOn (toF ∘ mkX) U2 := by
        have hc : Continuous (fun q : K => (⟨q.1.2.1 - w (j i), q.1.2.2 - y0⟩ : ℂ)) :=
          continuous_mkC
            (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).sub continuous_const)
            (((continuous_snd.comp continuous_snd).comp continuous_subtype_val).sub continuous_const)
        exact hc.continuousOn.congr fun q hq => by rw [Function.comp_apply, htoF_on q (Or.inr hq), hfK_U2 q hq]
      exact h1.union_of_isOpen h2 hU1_open hU2_open
    continuousOn_invFun := by
      let f1 : ℂ → X := fun z => mkX ⟨(i, clamp0 (w i) z.re, clamp0 (h i) (y0 + z.im)),
        (clamp0_mem (w_pos i).le).1, (clamp0_mem (w_pos i).le).2,
        (clamp0_mem (h_pos i).le).1, (clamp0_mem (h_pos i).le).2⟩
      let f2 : ℂ → X := fun z => mkX ⟨(j i, clamp0 (w (j i)) (w (j i) + z.re), clamp0 (h (j i)) (y0 + z.im)),
        (clamp0_mem (w_pos (j i)).le).1, (clamp0_mem (w_pos (j i)).le).2,
        (clamp0_mem (h_pos (j i)).le).1, (clamp0_mem (h_pos (j i)).le).2⟩
      have hf1 : Continuous f1 := by
        apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
        exact continuous_const.prodMk
          (((continuous_clamp0 (w i)).comp Complex.continuous_re).prodMk
           ((continuous_clamp0 (h i)).comp (continuous_const.add Complex.continuous_im)))
      have hf2 : Continuous f2 := by
        apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
        exact continuous_const.prodMk
          (((continuous_clamp0 (w (j i))).comp (continuous_const.add Complex.continuous_re)).prodMk
           ((continuous_clamp0 (h (j i))).comp (continuous_const.add Complex.continuous_im)))
      have hcont : Continuous invF := by
        refine Continuous.if (fun z hz => ?_) hf1 hf2
        have hzr : z.re = 0 := by
          have hfr : frontier {w : ℂ | 0 ≤ w.re} ⊆ {w : ℂ | w.re = 0} := by
            intro w hw
            have h1 : 0 ≤ w.re := (isClosed_le continuous_const Complex.continuous_re).closure_subset hw.1
            have h2 : ¬ (0 < w.re) := fun hlt =>
              hw.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hlt)
                (fun (b : ℂ) (hu : 0 < b.re) => (le_of_lt hu : 0 ≤ b.re))))
            exact le_antisymm (not_lt.mp h2) h1
          exact hfr hz
        change mkX _ = mkX _
        rw [mkX_eq_iff]
        have hc1 : clamp0 (w i) z.re = 0 := by rw [hzr]; exact clamp0_eq le_rfl (w_pos i).le
        have hc2 : clamp0 (w (j i)) (w (j i) + z.re) = w (j i) := by rw [hzr, add_zero]; exact clamp0_eq (w_pos (j i)).le le_rfl
        have hc3 : clamp0 (h (j i)) (y0 + z.im) = clamp0 (h i) (y0 + z.im) := by rw [h_j]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, rfl, hc2, hc3⟩)))
      exact hcont.continuousOn }

-- 4C. Horizontal edge chart at (i, x0, 0)
private noncomputable def chartHoriz (i : Fin 5) (x0 : ℝ) (hx0 : 0 < x0) (hxw : x0 < w i) :
    OpenPartialHomeomorph X ℂ :=
  let r : ℝ := min (min x0 (w i - x0)) (min (h i / 2) (h (kv i) / 2))
  have hr : 0 < r := by
    simp only [r, lt_min_iff, sub_pos]
    exact ⟨⟨hx0, by linarith⟩, ⟨by linarith [h_pos i], by linarith [h_pos (kv i)]⟩⟩
  have hr_x0 : r ≤ x0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_wx : r ≤ w i - x0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_hi : r ≤ h i / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_hk : r ≤ h (kv i) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let U1 : Set K := {q : K | q.1.1 = i ∧ |q.1.2.1 - x0| < r ∧ q.1.2.2 < r}
  let U2 : Set K := {q : K | q.1.1 = kv i ∧ |q.1.2.1 - x0| < r ∧ h (kv i) - r < q.1.2.2}
  let U_K : Set K := U1 ∪ U2
  have hdisj : Disjoint U1 U2 := by
    rw [Set.disjoint_left]; rintro q ⟨h1, _, h2⟩ ⟨h3, _, h4⟩
    have hqi : i = kv i := h1.symm.trans h3
    rw [← hqi] at h4; linarith [h2, h4, hr_hi]
  have hU1_open : IsOpen U1 := by
    have hq1 : Continuous (fun q : K => q.1.1) := continuous_fst.comp continuous_subtype_val
    have hqx : Continuous (fun q : K => q.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
    have hqy : Continuous (fun q : K => q.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
    exact ((isOpen_discrete {i}).preimage hq1).inter
      ((isOpen_lt (hqx.sub continuous_const).abs continuous_const).inter (isOpen_lt hqy continuous_const))
  have hU2_open : IsOpen U2 := by
    have hq1 : Continuous (fun q : K => q.1.1) := continuous_fst.comp continuous_subtype_val
    have hqx : Continuous (fun q : K => q.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
    have hqy : Continuous (fun q : K => q.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
    exact ((isOpen_discrete {kv i}).preimage hq1).inter
      ((isOpen_lt (hqx.sub continuous_const).abs continuous_const).inter (isOpen_lt continuous_const hqy))
  have hUK_sat : mkX ⁻¹' (mkX '' U_K) = U_K := by
    ext q; constructor
    · rintro ⟨q', hq', hqq'⟩
      have hrel := mkX_eq_iff.mp hqq'
      rcases hq' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [abs_lt] at h2
        have hx_int : 0 < q'.1.2.1 ∧ q'.1.2.1 < w q'.1.1 := by rw [h1]; exact ⟨by linarith, by linarith⟩
        have hyh' : q'.1.2.2 < h q'.1.1 := by rw [h1]; linarith [h_pos i]
        rcases hrel with rfl | ⟨⟨hx | hx, _⟩, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨_, hqi, hqy, hqx⟩
        · exact Or.inl ⟨h1, abs_lt.mpr h2, h3⟩
        · linarith [hx_int.1]
        · linarith [hx_int.2]
        · linarith [hx_int.2]
        · linarith [hx_int.1]
        · linarith
        · right; refine ⟨by rw [hqi, h1], by rw [hqx]; exact abs_lt.mpr h2, by rw [hqy, h1]; linarith⟩
      · rw [abs_lt] at h2
        have hx_int : 0 < q'.1.2.1 ∧ q'.1.2.1 < w q'.1.1 := by rw [h1, w_kv]; exact ⟨by linarith, by linarith⟩
        have hy0' : 0 < q'.1.2.2 := by linarith [h_pos (kv i)]
        rcases hrel with rfl | ⟨⟨hx | hx, _⟩, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, hqi, hqy, hqx⟩ | ⟨hy, _⟩
        · exact Or.inr ⟨h1, abs_lt.mpr h2, h3⟩
        · linarith [hx_int.1]
        · linarith [hx_int.2]
        · linarith [hx_int.2]
        · linarith [hx_int.1]
        · left; refine ⟨by rw [hqi, h1, kv_kv], by rw [hqx]; exact abs_lt.mpr h2, by rw [hqy]; exact hr⟩
        · linarith
    · intro hq; exact ⟨q, hq, rfl⟩
  let fK : K → ℂ := fun q =>
    if q.1.1 = i ∧ q.1.2.2 < r then ⟨q.1.2.1 - x0, q.1.2.2⟩
    else if q.1.1 = kv i ∧ h (kv i) - r < q.1.2.2 then ⟨q.1.2.1 - x0, q.1.2.2 - h (kv i)⟩
    else 0
  have hfK_U1 : ∀ q ∈ U1, fK q = ⟨q.1.2.1 - x0, q.1.2.2⟩ := fun q ⟨h1, _, h3⟩ => by simp [fK, h1, h3]
  have hfK_U2 : ∀ q ∈ U2, fK q = ⟨q.1.2.1 - x0, q.1.2.2 - h (kv i)⟩ := fun q hq => by
    have hnot : ¬ (q.1.1 = i ∧ q.1.2.2 < r) := fun h =>
      Set.disjoint_left.mp hdisj ⟨h.1, hq.2.1, h.2⟩ hq
    unfold fK; rw [if_neg hnot, if_pos ⟨hq.1, hq.2.2⟩]
  have hfK_resp : ∀ p q : K, p ∈ U_K → kRel p q → fK p = fK q := by
    intro p q hp hrel
    have hq : q ∈ U_K := by rw [← hUK_sat]; exact ⟨p, hp, mkX_eq_iff.mpr hrel⟩
    rcases hp with hp1 | hp2
    · rw [hfK_U1 p hp1]
      rcases hq with hq1 | hq2
      · rw [hfK_U1 q hq1]
        have hx_int : 0 < p.1.2.1 ∧ p.1.2.1 < w p.1.1 := by
          have := abs_lt.mp hp1.2.1; rw [hp1.1]; exact ⟨by linarith, by linarith⟩
        rcases hrel with rfl | ⟨⟨hx | hx, _⟩, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨hpy, hqi, hqy, hqx⟩
        · rfl
        · linarith [hx_int.1]
        · linarith [hx_int.2]
        · linarith [hx_int.2]
        · linarith [hx_int.1]
        · rw [hp1.1] at hy; linarith [hp1.2.2, h_pos i]
        · exfalso; exact Set.disjoint_left.mp hdisj hq1
            ⟨by rw [hqi, hp1.1], by rw [hqx]; exact hp1.2.1, by rw [hqy, hp1.1]; linarith⟩
      · rw [hfK_U2 q hq2]
        have hx_int : 0 < p.1.2.1 ∧ p.1.2.1 < w p.1.1 := by
          have := abs_lt.mp hp1.2.1; rw [hp1.1]; exact ⟨by linarith, by linarith⟩
        rcases hrel with rfl | ⟨⟨hx | hx, _⟩, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨hpy, hqi, hqy, hqx⟩
        · exact absurd hq2 (Set.disjoint_left.mp hdisj hp1)
        · linarith [hx_int.1]
        · linarith [hx_int.2]
        · linarith [hx_int.2]
        · linarith [hx_int.1]
        · rw [hp1.1] at hy; linarith [hp1.2.2, h_pos i]
        · apply Complex.ext <;> simp [hpy, hqy, hp1.1, hqx]
    · rw [hfK_U2 p hp2]
      rcases hq with hq1 | hq2
      · rw [hfK_U1 q hq1]
        have hx_int : 0 < p.1.2.1 ∧ p.1.2.1 < w p.1.1 := by
          have := abs_lt.mp hp2.2.1; rw [hp2.1, w_kv]; exact ⟨by linarith, by linarith⟩
        rcases hrel with rfl | ⟨⟨hx | hx, _⟩, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hpy, hqi, hqy, hqx⟩ | ⟨hy, _⟩
        · exact absurd hp2 (Set.disjoint_left.mp hdisj hq1)
        · linarith [hx_int.1]
        · linarith [hx_int.2]
        · linarith [hx_int.2]
        · linarith [hx_int.1]
        · apply Complex.ext <;> simp [hpy, hqy, hp2.1, hqx]
        · linarith [hp2.2.2, h_pos (kv i)]
      · rw [hfK_U2 q hq2]
        have hx_int : 0 < p.1.2.1 ∧ p.1.2.1 < w p.1.1 := by
          have := abs_lt.mp hp2.2.1; rw [hp2.1, w_kv]; exact ⟨by linarith, by linarith⟩
        rcases hrel with rfl | ⟨⟨hx | hx, _⟩, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hpy, hqi, hqy, hqx⟩ | ⟨hy, _⟩
        · rfl
        · linarith [hx_int.1]
        · linarith [hx_int.2]
        · linarith [hx_int.2]
        · linarith [hx_int.1]
        · exfalso; exact Set.disjoint_left.mp hdisj
            ⟨by rw [hqi, hp2.1, kv_kv], by rw [hqx]; exact hp2.2.1, by rw [hqy]; exact hr⟩ hq2
        · linarith [hp2.2.2, h_pos (kv i)]
  let toF : X → ℂ := fun y => fK (Quotient.out y)
  have htoF_on : ∀ q ∈ U_K, toF (mkX q) = fK q := fun q hq =>
    (hfK_resp q (Quotient.out (mkX q)) hq (mkX_eq_iff.mp (Quotient.out_eq (mkX q)).symm)).symm
  let invF : ℂ → X := fun z =>
    if 0 ≤ z.im then
      mkX ⟨(i, clamp0 (w i) (x0 + z.re), clamp0 (h i) z.im),
        (clamp0_mem (w_pos i).le).1, (clamp0_mem (w_pos i).le).2,
        (clamp0_mem (h_pos i).le).1, (clamp0_mem (h_pos i).le).2⟩
    else
      mkX ⟨(kv i, clamp0 (w (kv i)) (x0 + z.re), clamp0 (h (kv i)) (h (kv i) + z.im)),
        (clamp0_mem (w_pos (kv i)).le).1, (clamp0_mem (w_pos (kv i)).le).2,
        (clamp0_mem (h_pos (kv i)).le).1, (clamp0_mem (h_pos (kv i)).le).2⟩
  { toFun := toF
    invFun := invF
    source := mkX '' U_K
    target := {z : ℂ | |z.re| < r ∧ |z.im| < r}
    map_source' := by
      rintro _ ⟨q, hq | hq, rfl⟩
      · rw [htoF_on q (Or.inl hq), hfK_U1 q hq]
        exact ⟨hq.2.1, by simp [abs_of_nonneg q.2.2.2.1, hq.2.2]⟩
      · rw [htoF_on q (Or.inr hq), hfK_U2 q hq]
        have hle : q.1.2.2 ≤ h (kv i) := by rw [← hq.1]; exact q.2.2.2.2
        exact ⟨hq.2.1, by simp [abs_lt]; exact ⟨by linarith [hq.2.2], by linarith⟩⟩
    map_target' := by
      intro z ⟨hz1, hz2⟩
      rw [abs_lt] at hz1 hz2
      unfold invF; split_ifs with hz
      · have hc1 : clamp0 (w i) (x0 + z.re) = x0 + z.re := clamp0_eq (by linarith) (by linarith)
        have hc2 : clamp0 (h i) z.im = z.im := clamp0_eq hz (by linarith)
        refine ⟨_, Or.inl ⟨rfl, ?_, ?_⟩, rfl⟩
        · simp [hc1, abs_lt, hz1]
        · simp [hc2, hz2.2]
      · push Not at hz
        have hc1 : clamp0 (w (kv i)) (x0 + z.re) = x0 + z.re := clamp0_eq (by linarith) (by rw [w_kv]; linarith)
        have hc2 : clamp0 (h (kv i)) (h (kv i) + z.im) = h (kv i) + z.im := clamp0_eq (by linarith) (by linarith)
        refine ⟨_, Or.inr ⟨rfl, ?_, ?_⟩, rfl⟩
        · simp [hc1, abs_lt, hz1]
        · simp [hc2]; linarith
    left_inv' := by
      rintro _ ⟨q, hq | hq, rfl⟩
      · rw [htoF_on q (Or.inl hq), hfK_U1 q hq]
        have h1 : 0 ≤ q.1.2.1 := q.2.1
        have h2 : q.1.2.1 ≤ w i := by rw [← hq.1]; exact q.2.2.1
        have h3 : 0 ≤ q.1.2.2 := q.2.2.2.1
        have h4 : q.1.2.2 ≤ h i := by rw [← hq.1]; exact q.2.2.2.2
        simp only [invF, h3, if_true]
        congr 1; apply K_ext hq.1.symm
        · simp [clamp0_eq h1 h2]
        · exact clamp0_eq h3 h4
      · rw [htoF_on q (Or.inr hq), hfK_U2 q hq]
        have h1 : 0 ≤ q.1.2.1 := q.2.1
        have h2 : q.1.2.1 ≤ w (kv i) := by rw [← hq.1]; exact q.2.2.1
        have h4 : q.1.2.2 ≤ h (kv i) := by rw [← hq.1]; exact q.2.2.2.2
        unfold invF; dsimp
        split_ifs with hz
        · have hqy : q.1.2.2 = h (kv i) := by linarith
          have hc1 : clamp0 (w i) (x0 + (q.1.2.1 - x0)) = q.1.2.1 := by rw [add_sub_cancel]; exact clamp0_eq h1 (by rw [← w_kv]; exact h2)
          have hc2 : clamp0 (h i) (q.1.2.2 - h (kv i)) = 0 := by rw [hqy, sub_self]; exact clamp0_eq le_rfl (h_pos i).le
          rw [mkX_eq_iff]
          exact kRel_symm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hq.1]; exact hqy, by rw [hq.1, kv_kv], hc2, hc1⟩)))))
        · congr 1; apply K_ext hq.1.symm
          · simp [clamp0_eq h1 h2]
          · simp [clamp0_eq q.2.2.2.1 h4]
    right_inv' := by
      intro z ⟨hz1, hz2⟩
      rw [abs_lt] at hz1 hz2
      unfold invF; split_ifs with hz
      · have hc1 : clamp0 (w i) (x0 + z.re) = x0 + z.re := clamp0_eq (by linarith) (by linarith)
        have hc2 : clamp0 (h i) z.im = z.im := clamp0_eq hz (by linarith)
        let q : K := ⟨(i, clamp0 (w i) (x0 + z.re), clamp0 (h i) z.im),
          (clamp0_mem (w_pos i).le).1, (clamp0_mem (w_pos i).le).2,
          (clamp0_mem (h_pos i).le).1, (clamp0_mem (h_pos i).le).2⟩
        have hq : q ∈ U1 := ⟨rfl, by simp [q, hc1, abs_lt, hz1], by simp [q, hc2, hz2.2]⟩
        change toF (mkX q) = z
        rw [htoF_on q (Or.inl hq), hfK_U1 q hq]
        apply Complex.ext <;> simp [q, hc1, hc2]
      · push Not at hz
        have hc1 : clamp0 (w (kv i)) (x0 + z.re) = x0 + z.re := clamp0_eq (by linarith) (by rw [w_kv]; linarith)
        have hc2 : clamp0 (h (kv i)) (h (kv i) + z.im) = h (kv i) + z.im := clamp0_eq (by linarith) (by linarith)
        let q : K := ⟨(kv i, clamp0 (w (kv i)) (x0 + z.re), clamp0 (h (kv i)) (h (kv i) + z.im)),
          (clamp0_mem (w_pos (kv i)).le).1, (clamp0_mem (w_pos (kv i)).le).2,
          (clamp0_mem (h_pos (kv i)).le).1, (clamp0_mem (h_pos (kv i)).le).2⟩
        have hq : q ∈ U2 := ⟨rfl, by simp [q, hc1, abs_lt, hz1], by simp [q, hc2]; linarith⟩
        change toF (mkX q) = z
        rw [htoF_on q (Or.inr hq), hfK_U2 q hq]
        apply Complex.ext <;> simp [q, hc1, hc2]
    open_source := isOpen_X_iff.mpr (by rw [hUK_sat]; exact hU1_open.union hU2_open)
    open_target := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
    continuousOn_toFun := by
      apply continuousOn_of_quotient (isOpen_X_iff.mpr (by rw [hUK_sat]; exact hU1_open.union hU2_open))
      rw [hUK_sat]
      have h1 : ContinuousOn (toF ∘ mkX) U1 := by
        have hc : Continuous (fun q : K => (⟨q.1.2.1 - x0, q.1.2.2⟩ : ℂ)) :=
          continuous_mkC
            (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).sub continuous_const)
            ((continuous_snd.comp continuous_snd).comp continuous_subtype_val)
        exact hc.continuousOn.congr fun q hq => by rw [Function.comp_apply, htoF_on q (Or.inl hq), hfK_U1 q hq]
      have h2 : ContinuousOn (toF ∘ mkX) U2 := by
        have hc : Continuous (fun q : K => (⟨q.1.2.1 - x0, q.1.2.2 - h (kv i)⟩ : ℂ)) :=
          continuous_mkC
            (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).sub continuous_const)
            (((continuous_snd.comp continuous_snd).comp continuous_subtype_val).sub continuous_const)
        exact hc.continuousOn.congr fun q hq => by rw [Function.comp_apply, htoF_on q (Or.inr hq), hfK_U2 q hq]
      exact h1.union_of_isOpen h2 hU1_open hU2_open
    continuousOn_invFun := by
      let f1 : ℂ → X := fun z => mkX ⟨(i, clamp0 (w i) (x0 + z.re), clamp0 (h i) z.im),
        (clamp0_mem (w_pos i).le).1, (clamp0_mem (w_pos i).le).2,
        (clamp0_mem (h_pos i).le).1, (clamp0_mem (h_pos i).le).2⟩
      let f2 : ℂ → X := fun z => mkX ⟨(kv i, clamp0 (w (kv i)) (x0 + z.re), clamp0 (h (kv i)) (h (kv i) + z.im)),
        (clamp0_mem (w_pos (kv i)).le).1, (clamp0_mem (w_pos (kv i)).le).2,
        (clamp0_mem (h_pos (kv i)).le).1, (clamp0_mem (h_pos (kv i)).le).2⟩
      have hf1 : Continuous f1 := by
        apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
        exact continuous_const.prodMk
          (((continuous_clamp0 (w i)).comp (continuous_const.add Complex.continuous_re)).prodMk
           ((continuous_clamp0 (h i)).comp Complex.continuous_im))
      have hf2 : Continuous f2 := by
        apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
        exact continuous_const.prodMk
          (((continuous_clamp0 (w (kv i))).comp (continuous_const.add Complex.continuous_re)).prodMk
           ((continuous_clamp0 (h (kv i))).comp (continuous_const.add Complex.continuous_im)))
      have hcont : Continuous invF := by
        refine Continuous.if (fun z hz => ?_) hf1 hf2
        have hzi : z.im = 0 := by
          have hfr : frontier {w : ℂ | 0 ≤ w.im} ⊆ {w : ℂ | w.im = 0} := by
            intro w hw
            have h1 : 0 ≤ w.im := (isClosed_le continuous_const Complex.continuous_im).closure_subset hw.1
            have h2 : ¬ (0 < w.im) := fun hlt =>
              hw.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hlt)
                (fun (b : ℂ) (hu : 0 < b.im) => (le_of_lt hu : 0 ≤ b.im))))
            exact le_antisymm (not_lt.mp h2) h1
          exact hfr hz
        change mkX _ = mkX _
        rw [mkX_eq_iff]
        have hc1 : clamp0 (h i) z.im = 0 := by rw [hzi]; exact clamp0_eq le_rfl (h_pos i).le
        have hc2 : clamp0 (h (kv i)) (h (kv i) + z.im) = h (kv i) := by rw [hzi, add_zero]; exact clamp0_eq (h_pos (kv i)).le le_rfl
        have hc3 : clamp0 (w (kv i)) (x0 + z.re) = clamp0 (w i) (x0 + z.re) := by rw [w_kv]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc1, rfl, hc2, hc3⟩))))
      exact hcont.continuousOn }

-- ============================================================
-- Section 4D: Vertex chart chartV0 and full unmarked atlas c0
-- ============================================================

def rectSeq : Fin 20 → Fin 5 :=
  ![0, 0, 1, 2, 3, 4, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 4, 3, 2, 1]

noncomputable def cornerX (q : Fin 20) : ℝ :=
  if q.val % 4 = 1 ∨ q.val % 4 = 2 then w (rectSeq q) else 0

noncomputable def cornerY (q : Fin 20) : ℝ :=
  if q.val % 4 = 2 ∨ q.val % 4 = 3 then h (rectSeq q) else 0

lemma rectSeq_succ_0 (q : Fin 20) (hq : q.val % 4 = 0) : rectSeq (q + 1) = j (rectSeq q) := by
  fin_cases q <;> simp_all [rectSeq, j]

lemma rectSeq_succ_1 (q : Fin 20) (hq : q.val % 4 = 1) : rectSeq (q + 1) = kv (rectSeq q) := by
  fin_cases q <;> simp_all [rectSeq, kv]

lemma rectSeq_succ_2 (q : Fin 20) (hq : q.val % 4 = 2) : rectSeq (q + 1) = j (rectSeq q) := by
  fin_cases q <;> simp_all [rectSeq, j]

lemma rectSeq_succ_3 (q : Fin 20) (hq : q.val % 4 = 3) : rectSeq (q + 1) = kv (rectSeq q) := by
  fin_cases q <;> simp_all [rectSeq, kv]

lemma rectSeq_corner_inj {q1 q2 : Fin 20} (hr : rectSeq q1 = rectSeq q2)
    (hm : q1.val % 4 = q2.val % 4) : q1 = q2 := by
  fin_cases q1 <;> fin_cases q2 <;> simp_all [rectSeq]

lemma exists_corner_q (i : Fin 5) (t : Fin 4) :
    ∃ q : Fin 20, rectSeq q = i ∧ q.val % 4 = t.val := by
  fin_cases i <;> fin_cases t <;> decide

noncomputable def ω (k : ℕ) : ℂ :=
  Complex.exp (((k : ℝ) * (Real.pi / 10) : ℝ) * I)

lemma ω_add (a b : ℕ) : ω (a + b) = ω a * ω b := by
  unfold ω; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ω_zero : ω 0 = 1 := by simp [ω]

private lemma abs_re_lt_of_norm_mk {a b r : ℝ} (h : ‖(⟨a, b⟩ : ℂ)‖ < r) : |a| < r :=
  lt_of_le_of_lt (Complex.abs_re_le_norm ⟨a, b⟩) h

private lemma abs_im_lt_of_norm_mk {a b r : ℝ} (h : ‖(⟨a, b⟩ : ℂ)‖ < r) : |b| < r :=
  lt_of_le_of_lt (Complex.abs_im_le_norm ⟨a, b⟩) h

lemma ω_twenty : ω 20 = 1 := by
  unfold ω
  have : (((20 : ℕ) : ℝ) * (Real.pi / 10) : ℝ) = 2 * Real.pi := by push_cast; ring
  rw [this]; push_cast; exact Complex.exp_two_pi_mul_I

lemma ω_mul_comp {k : ℕ} (hk : k ≤ 20) : ω k * ω (20 - k) = 1 := by
  rw [← ω_add, Nat.add_sub_of_le hk, ω_twenty]

lemma ω_comp_mul {k : ℕ} (hk : k ≤ 20) : ω (20 - k) * ω k = 1 := by
  rw [mul_comm, ω_mul_comp hk]

lemma ω_norm (k : ℕ) : ‖ω k‖ = 1 := by
  unfold ω; exact Complex.norm_exp_ofReal_mul_I _

lemma ω_ne_zero (k : ℕ) : ω k ≠ 0 := Complex.exp_ne_zero _

lemma ω_pow_five (k : ℕ) : (ω k) ^ 5 = I ^ k := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h1 : (5 : ℕ) * (((k : ℝ) * (Real.pi / 10) : ℝ) * I) = (k : ℕ) * ((Real.pi : ℂ) / 2 * I) := by
    push_cast; ring
  rw [h1, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

lemma ω_nineteen : ω 19 = Complex.exp (((-(Real.pi / 10) : ℝ) : ℂ) * I) := by
  have h1 : ω 19 * ω 1 = 1 := ω_mul_comp (by decide)
  have h2 : Complex.exp (((-(Real.pi / 10) : ℝ) : ℂ) * I) * ω 1 = 1 := by
    unfold ω; rw [← Complex.exp_add]; push_cast; simp
  exact mul_right_cancel₀ (ω_ne_zero 1) (h1.trans h2.symm)

lemma negI_pow_eq (q : Fin 20) : (-I) ^ q.val = I ^ (20 - q.val) := by
  have h1 : I ^ q.val * (-I) ^ q.val = 1 := by rw [← mul_pow]; simp
  have h2 : I ^ q.val * I ^ (20 - q.val) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt q.isLt)]
    have : I ^ 20 = (I ^ 4) ^ 5 := by ring
    rw [this]; simp
  exact mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) (h1.trans h2.symm)

noncomputable def root5Q1 (u : ℂ) : ℂ :=
  ((‖u‖ ^ (1 / 5 : ℝ) : ℝ) : ℂ) * Complex.exp (((u.arg / 5 : ℝ) : ℂ) * I)

lemma root5Q1_zero : root5Q1 0 = 0 := by
  simp [root5Q1, Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0)]

lemma root5Q1_norm (u : ℂ) : ‖root5Q1 u‖ = ‖u‖ ^ (1 / 5 : ℝ) := by
  unfold root5Q1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _),
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma root5Q1_pow_five (u : ℂ) : (root5Q1 u) ^ 5 = u := by
  by_cases hu : u = 0
  · subst hu; simp [root5Q1_zero]
  · unfold root5Q1
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg u)]
    norm_num
    rw [← Complex.exp_nat_mul]
    have h1 : (5 : ℕ) * ((u.arg : ℂ) / 5 * I) = (u.arg : ℂ) * I := by push_cast; ring
    rw [h1]
    exact Complex.norm_mul_exp_arg_mul_I u

lemma continuousOn_root5Q1 : ContinuousOn root5Q1 {u : ℂ | 0 ≤ u.re ∧ 0 ≤ u.im} := by
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    rw [ContinuousWithinAt, root5Q1_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont : Continuous (fun z : ℂ => ‖z‖ ^ (1 / 5 : ℝ)) :=
      (continuous_norm).rpow_const (fun _ => Or.inr (by norm_num))
    have ht : Tendsto (fun z : ℂ => ‖z‖ ^ (1 / 5 : ℝ)) (𝓝 (0 : ℂ)) (𝓝 0) := by
      have h0 : (‖(0 : ℂ)‖ : ℝ) ^ (1 / 5 : ℝ) = 0 := by simp [Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0)]
      simpa [h0] using (hcont.continuousAt (x := (0 : ℂ))).tendsto
    have hmem := (tendsto_nhdsWithin_of_tendsto_nhds (s := {u : ℂ | 0 ≤ u.re ∧ 0 ≤ u.im}) ht).eventually (gt_mem_nhds hε)
    filter_upwards [hmem] with z hz
    rw [dist_zero_right, root5Q1_norm]
    exact hz
  · have hslit : u ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases hre : u.re = 0
      · right; intro him; exact hu0 (Complex.ext hre him)
      · left; exact lt_of_le_of_ne hu.1 (Ne.symm hre)
    have hc1 : ContinuousAt (fun z : ℂ => ((‖z‖ ^ (1 / 5 : ℝ) : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuous_norm.rpow_const (fun _ => Or.inr (by norm_num))).continuousAt)
    have hc2 : ContinuousAt (fun z : ℂ => Complex.exp (((z.arg / 5 : ℝ) : ℂ) * I)) u :=
      Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp
          ((Complex.continuousAt_arg hslit).div_const 5)).mul continuousAt_const)
    exact (hc1.mul hc2).continuousWithinAt

def sector (q : Fin 20) : Set ℂ :=
  {z : ℂ | 0 ≤ (z * ω (20 - q.val)).im ∧ (z * ω (20 - (q.val + 1))).im ≤ 0}

lemma isClosed_sector (q : Fin 20) : IsClosed (sector q) :=
  (isClosed_le continuous_const (Complex.continuous_im.comp (continuous_id.mul continuous_const))).inter
    (isClosed_le (Complex.continuous_im.comp (continuous_id.mul continuous_const)) continuous_const)

lemma sector_zero_arg {u : ℂ} (hu : u ≠ 0) (hmem : u ∈ sector 0) :
    0 ≤ u.arg ∧ u.arg ≤ Real.pi / 10 := by
  have h1 : 0 ≤ u.im := by simpa [sector, ω_twenty] using hmem.1
  have h2 : (u * ω 19).im ≤ 0 := by simpa [sector] using hmem.2
  have harg0 : 0 ≤ u.arg := Complex.arg_nonneg_iff.mpr h1
  refine ⟨harg0, ?_⟩
  by_contra hgt; push Not at hgt
  have hlt_pi : u.arg - Real.pi / 10 < Real.pi := by linarith [Complex.arg_le_pi u, Real.pi_pos]
  have hpos_diff : 0 < u.arg - Real.pi / 10 := by linarith
  have hsin : 0 < Real.sin (u.arg - Real.pi / 10) := Real.sin_pos_of_pos_of_lt_pi hpos_diff hlt_pi
  have him : (u * ω 19).im = ‖u‖ * Real.sin (u.arg - Real.pi / 10) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    rw [ω_nineteen, mul_assoc, ← Complex.exp_add]
    have hadd : (u.arg : ℂ) * I + ((-(Real.pi / 10) : ℝ) : ℂ) * I = ((u.arg - Real.pi / 10 : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hadd, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  rw [him] at h2
  have hmul : 0 < ‖u‖ * Real.sin (u.arg - Real.pi / 10) := mul_pos (norm_pos_iff.mpr hu) hsin
  linarith

lemma sector_zero_pow5 {u : ℂ} (hmem : u ∈ sector 0) :
    0 ≤ (u ^ 5).re ∧ 0 ≤ (u ^ 5).im := by
  by_cases hu : u = 0
  · subst hu; simp
  · obtain ⟨h0, h1⟩ := sector_zero_arg hu hmem
    have hpow : u ^ 5 = ((‖u‖ ^ 5 : ℝ) : ℂ) * Complex.exp (((5 * u.arg : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hpow, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, zero_mul, add_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hc : 0 ≤ Real.cos (5 * u.arg) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hs : 0 ≤ Real.sin (5 * u.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    exact ⟨mul_nonneg (pow_nonneg (norm_nonneg u) 5) hc, mul_nonneg (pow_nonneg (norm_nonneg u) 5) hs⟩

lemma root5Q1_pow5_of_sector_zero {u : ℂ} (hmem : u ∈ sector 0) : root5Q1 (u ^ 5) = u := by
  by_cases hu : u = 0
  · subst hu; simp [root5Q1_zero]
  · obtain ⟨h0, h1⟩ := sector_zero_arg hu hmem
    have hpow : u ^ 5 = ((‖u‖ ^ 5 : ℝ) : ℂ) * Complex.exp (((5 * u.arg : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have harg : (u ^ 5).arg = 5 * u.arg := by
      rw [hpow, Complex.arg_real_mul _ (pow_pos (norm_pos_iff.mpr hu) 5)]
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I (θ := 5 * u.arg) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    unfold root5Q1
    rw [harg, norm_pow, ← Real.rpow_natCast ‖u‖ 5, ← Real.rpow_mul (norm_nonneg u)]
    have hmul5 : ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 := by norm_num
    rw [hmul5, Real.rpow_one]
    have hdiv : ((5 * u.arg / 5 : ℝ) : ℂ) = (u.arg : ℂ) := by congr 1; ring
    rw [hdiv]
    exact Complex.norm_mul_exp_arg_mul_I u

lemma mul_ω_mem_sector_zero {q : Fin 20} {z : ℂ} (hz : z ∈ sector q) :
    z * ω (20 - q.val) ∈ sector 0 := by
  refine ⟨by simpa [ω_twenty] using hz.1, ?_⟩
  have heq : z * ω (20 - q.val) * ω 19 = z * ω (20 - (q.val + 1)) := by
    rw [mul_assoc, ← ω_add]
    have hle : q.val + 1 ≤ 20 := q.isLt
    have hsum : 20 - q.val + 19 = 20 + (20 - (q.val + 1)) := by omega
    rw [hsum, ω_add, ω_twenty, one_mul]
  change (z * ω (20 - q.val) * ω 19).im ≤ 0
  rw [heq]; exact hz.2

lemma sector_negI_pow5 {q : Fin 20} {z : ℂ} (hz : z ∈ sector q) :
    0 ≤ ((-I) ^ q.val * z ^ 5).re ∧ 0 ≤ ((-I) ^ q.val * z ^ 5).im := by
  have h := sector_zero_pow5 (mul_ω_mem_sector_zero hz)
  have heq : (z * ω (20 - q.val)) ^ 5 = (-I) ^ q.val * z ^ 5 := by
    rw [mul_pow, ω_pow_five, ← negI_pow_eq q, mul_comm]
  rwa [heq] at h

lemma sector_quad_bounds {q : Fin 20} {z : ℂ} (hz : z ∈ sector q) (hnorm : ‖z‖ < 1 / 2) :
    0 ≤ cornerX q + (z ^ 5).re ∧ cornerX q + (z ^ 5).re ≤ w (rectSeq q) ∧
    0 ≤ cornerY q + (z ^ 5).im ∧ cornerY q + (z ^ 5).im ≤ h (rectSeq q) := by
  have hq := sector_negI_pow5 hz
  have hnorm5 : ‖z ^ 5‖ < 1 / 32 := by
    rw [norm_pow]; calc ‖z‖ ^ 5 < (1 / 2 : ℝ) ^ 5 := pow_lt_pow_left₀ hnorm (norm_nonneg z) (by norm_num)
      _ = 1 / 32 := by norm_num
  have hre_abs : |(z ^ 5).re| < 1 / 32 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm5
  have him_abs : |(z ^ 5).im| < 1 / 32 := lt_of_le_of_lt (Complex.abs_im_le_norm _) hnorm5
  rw [abs_lt] at hre_abs him_abs
  have hw := w_ge_one (rectSeq q)
  have hh := h_ge_one (rectSeq q)
  have hmod : q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 := by omega
  have hpow_mod : (-I) ^ q.val = (-I) ^ (q.val % 4) := by
    have h4 : (-I) ^ 4 = (1 : ℂ) := by ring_nf; simp [Complex.I_sq]
    conv_lhs => rw [← Nat.div_add_mod q.val 4]
    rw [pow_add, pow_mul, h4, one_pow, one_mul]
  rw [hpow_mod] at hq
  rcases hmod with hm | hm | hm | hm
  · simp [cornerX, cornerY, hm] at hq ⊢; exact ⟨hq.1, by linarith, hq.2, by linarith⟩
  · simp [cornerX, cornerY, hm] at hq ⊢
    -- (-I) * w = (w.im) + I * (-w.re), wait: (-I) * (a + b I) = b - a I, so re = b ≥ 0, im = -a ≥ 0 -> a ≤ 0
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp [cornerX, cornerY, hm] at hq ⊢
    -- (-I)^2 = -1, so re = -a ≥ 0, im = -b ≥ 0
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp [cornerX, cornerY, hm] at hq ⊢
    -- (-I)^3 = I, so I * (a + b I) = -b + a I, re = -b ≥ 0, im = a ≥ 0
    have h3 : (-I) ^ 3 = I := by ring_nf; simp [Complex.I_sq]
    rw [h3] at hq; simp at hq
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- Cleaner: direct helper for k ≤ 20
lemma im_mul_ω_comp {z : ℂ} {θ : ℝ} {k : ℕ} (hk : k ≤ 20)
    (hz : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) :
    (z * ω (20 - k)).im = ‖z‖ * Real.sin (θ - (k : ℝ) * (Real.pi / 10)) := by
  conv_lhs => rw [hz]
  rw [mul_assoc]
  unfold ω
  rw [← Complex.exp_add]
  have hcast : ((20 - k : ℕ) : ℝ) = 20 - (k : ℝ) := Nat.cast_sub hk
  have hadd : (θ : ℂ) * I + (((((20 - k : ℕ) : ℝ) * (Real.pi / 10) : ℝ) : ℂ) * I) =
      (((θ - (k : ℝ) * (Real.pi / 10) + 2 * Real.pi : ℝ) : ℂ) * I) := by
    rw [hcast]; push_cast; ring
  rw [hadd, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im, Real.sin_add_two_pi]

lemma exists_sector (z : ℂ) : ∃ q : Fin 20, z ∈ sector q := by
  by_cases hz : z = 0
  · subst hz; exact ⟨0, by simp [sector]⟩
  · let θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have hθ_lo : 0 ≤ θ := by
      unfold θ; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z]
    have hθ_hi : θ < 2 * Real.pi := by
      unfold θ; split_ifs with h
      · linarith [Complex.arg_le_pi z, Real.pi_pos]
      · push Not at h; linarith
    have hz_eq : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      unfold θ; split_ifs with h
      · exact (Complex.norm_mul_exp_arg_mul_I z).symm
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I := by push_cast; ring
        rw [this, Complex.exp_two_pi_mul_I, mul_one]
        exact (Complex.norm_mul_exp_arg_mul_I z).symm
    have hdiv_nonneg : 0 ≤ 10 * θ / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
    have hdiv_lt : 10 * θ / Real.pi < 20 := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith
    let n : ℕ := Nat.floor (10 * θ / Real.pi)
    have hn_lt : n < 20 := (Nat.floor_lt hdiv_nonneg).mpr hdiv_lt
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
    · rw [im_mul_ω_comp (le_of_lt hn_lt) hz_eq]
      have h1 : (n : ℝ) ≤ 10 * θ / Real.pi := Nat.floor_le hdiv_nonneg
      have h2 : 10 * θ / Real.pi < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlo : (n : ℝ) * (Real.pi / 10) ≤ θ := by
        have := (le_div_iff₀ Real.pi_pos).mp h1; linarith
      have hhi : θ - (n : ℝ) * (Real.pi / 10) ≤ Real.pi := by
        have := (div_lt_iff₀ Real.pi_pos).mp h2; linarith [Real.pi_pos]
      exact mul_nonneg (norm_nonneg z) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hhi)
    · rw [im_mul_ω_comp hn_lt hz_eq]
      have h1 : (n : ℝ) ≤ 10 * θ / Real.pi := Nat.floor_le hdiv_nonneg
      have h2 : 10 * θ / Real.pi < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hhi : θ ≤ ((n + 1 : ℕ) : ℝ) * (Real.pi / 10) := by
        have := (div_lt_iff₀ Real.pi_pos).mp h2; push_cast; linarith
      have hlo : -Real.pi ≤ θ - ((n + 1 : ℕ) : ℝ) * (Real.pi / 10) := by
        have := (le_div_iff₀ Real.pi_pos).mp h1; push_cast; linarith [Real.pi_pos]
      have hsin : Real.sin (θ - ((n + 1 : ℕ) : ℝ) * (Real.pi / 10)) ≤ 0 := by
        rw [← neg_nonneg, ← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) hsin

lemma sector_overlap_ray {q1 q2 : Fin 20} {z : ℂ} (hz : z ≠ 0) (hne : q1 ≠ q2)
    (h1 : z ∈ sector q1) (h2 : z ∈ sector q2) :
    (q2 = q1 + 1 ∧ z = ((‖z‖ : ℝ) : ℂ) * ω (q1.val + 1)) ∨
    (q1 = q2 + 1 ∧ z = ((‖z‖ : ℝ) : ℂ) * ω (q2.val + 1)) := by
  have hu1 := sector_zero_arg (mul_ne_zero hz (ω_ne_zero _)) (mul_ω_mem_sector_zero h1)
  have hu2 := sector_zero_arg (mul_ne_zero hz (ω_ne_zero _)) (mul_ω_mem_sector_zero h2)
  set a1 := (z * ω (20 - q1.val)).arg
  set a2 := (z * ω (20 - q2.val)).arg
  have hrel : z * ω (20 - q1.val) = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((a1 : ℂ) * I) := by
    have := (Complex.norm_mul_exp_arg_mul_I (z * ω (20 - q1.val))).symm
    rwa [norm_mul, ω_norm, mul_one] at this
  have hrel2 : z * ω (20 - q2.val) = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((a2 : ℂ) * I) := by
    have := (Complex.norm_mul_exp_arg_mul_I (z * ω (20 - q2.val))).symm
    rwa [norm_mul, ω_norm, mul_one] at this
  have hz1 : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp (((a1 + (q1.val : ℝ) * (Real.pi / 10) : ℝ) : ℂ) * I) := by
    have := congrArg (· * ω q1.val) hrel
    rw [mul_assoc, ω_comp_mul (le_of_lt q1.isLt), mul_one, mul_assoc] at this
    unfold ω at this; rw [← Complex.exp_add] at this
    convert this using 3; push_cast; ring
  have hz2 : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp (((a2 + (q2.val : ℝ) * (Real.pi / 10) : ℝ) : ℂ) * I) := by
    have := congrArg (· * ω q2.val) hrel2
    rw [mul_assoc, ω_comp_mul (le_of_lt q2.isLt), mul_one, mul_assoc] at this
    unfold ω at this; rw [← Complex.exp_add] at this
    convert this using 3; push_cast; ring
  have hexp : Complex.exp (((a1 + (q1.val : ℝ) * (Real.pi / 10) : ℝ) : ℂ) * I) =
      Complex.exp (((a2 + (q2.val : ℝ) * (Real.pi / 10) : ℝ) : ℂ) * I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne') (hz1.symm.trans hz2)
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have hm_re : a1 + (q1.val : ℝ) * (Real.pi / 10) =
      a2 + (q2.val : ℝ) * (Real.pi / 10) + (m : ℝ) * (2 * Real.pi) := by
    have := congrArg (fun c : ℂ => c.im) hm
    simp at this; linarith
  have hdiff : ((q1.val : ℤ) - (q2.val : ℤ) - 20 * m : ℝ) * (Real.pi / 10) = a2 - a1 := by
    push_cast; linarith
  have habs : |((q1.val : ℤ) - (q2.val : ℤ) - 20 * m : ℝ)| ≤ 1 := by
    have h1' : -(Real.pi / 10) ≤ a2 - a1 ∧ a2 - a1 ≤ Real.pi / 10 := ⟨by linarith [hu1.2, hu2.1], by linarith [hu1.1, hu2.2]⟩
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_pos]
  have hint : |(q1.val : ℤ) - (q2.val : ℤ) - 20 * m| ≤ 1 := by exact_mod_cast habs
  have hint' := abs_le.mp hint
  have hcases : (q1.val : ℤ) - (q2.val : ℤ) - 20 * m = 0 ∨
      (q1.val : ℤ) - (q2.val : ℤ) - 20 * m = 1 ∨
      (q1.val : ℤ) - (q2.val : ℤ) - 20 * m = -1 := by omega
  have hq1lt := q1.isLt
  have hq2lt := q2.isLt
  rcases hcases with h0 | hpos | hneg
  · exfalso; apply hne; apply Fin.ext; omega
  · right
    have hq1 : q1 = q2 + 1 := by
      apply Fin.ext; rw [Fin.val_add]; change q1.val = (q2.val + 1) % 20; omega
    have ha2 : a2 = Real.pi / 10 := by
      have hpos' : ((q1.val : ℤ) - (q2.val : ℤ) - 20 * m : ℝ) = 1 := by exact_mod_cast hpos
      have : a2 - a1 = Real.pi / 10 := by rw [← hdiff, hpos']; norm_num
      linarith [hu1.1, hu2.2]
    refine ⟨hq1, ?_⟩
    conv_lhs => rw [hz2, ha2]
    unfold ω; congr 1; congr 1; push_cast; ring
  · left
    have hq2 : q2 = q1 + 1 := by
      apply Fin.ext; rw [Fin.val_add]; change q2.val = (q1.val + 1) % 20; omega
    have ha1 : a1 = Real.pi / 10 := by
      have hneg' : ((q1.val : ℤ) - (q2.val : ℤ) - 20 * m : ℝ) = -1 := by exact_mod_cast hneg
      have : a2 - a1 = -(Real.pi / 10) := by rw [← hdiff, hneg']; norm_num
      linarith [hu2.1, hu1.2]
    refine ⟨hq2, ?_⟩
    conv_lhs => rw [hz1, ha1]
    unfold ω; congr 1; congr 1; push_cast; ring

noncomputable def invV0Piece (q : Fin 20) (z : ℂ) : X :=
  mkX ⟨(rectSeq q, clamp0 (w (rectSeq q)) (cornerX q + (z ^ 5).re),
    clamp0 (h (rectSeq q)) (cornerY q + (z ^ 5).im)),
    (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
    (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩

lemma continuous_invV0Piece (q : Fin 20) : Continuous (invV0Piece q) := by
  apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
  exact continuous_const.prodMk
    (((continuous_clamp0 _).comp (continuous_const.add (Complex.continuous_re.comp (continuous_pow 5)))).prodMk
     ((continuous_clamp0 _).comp (continuous_const.add (Complex.continuous_im.comp (continuous_pow 5)))))

lemma invV0Piece_zero (q : Fin 20) : invV0Piece q 0 = v0 := by
  unfold invV0Piece
  rw [mkX_eq_v0_iff]
  have hcx : clamp0 (w (rectSeq q)) (cornerX q + ((0 : ℂ) ^ 5).re) = cornerX q := by
    simp only [zero_pow (by norm_num : 5 ≠ 0), Complex.zero_re, add_zero]
    unfold cornerX; split_ifs
    · exact clamp0_eq (w_pos _).le le_rfl
    · exact clamp0_eq le_rfl (w_pos _).le
  have hcy : clamp0 (h (rectSeq q)) (cornerY q + ((0 : ℂ) ^ 5).im) = cornerY q := by
    simp only [zero_pow (by norm_num : 5 ≠ 0), Complex.zero_im, add_zero]
    unfold cornerY; split_ifs
    · exact clamp0_eq (h_pos _).le le_rfl
    · exact clamp0_eq le_rfl (h_pos _).le
  refine ⟨?_, ?_⟩
  · change clamp0 (w (rectSeq q)) (cornerX q + ((0 : ℂ) ^ 5).re) = 0 ∨
      clamp0 (w (rectSeq q)) (cornerX q + ((0 : ℂ) ^ 5).re) = w (rectSeq q)
    rw [hcx]; unfold cornerX; split_ifs <;> simp
  · change clamp0 (h (rectSeq q)) (cornerY q + ((0 : ℂ) ^ 5).im) = 0 ∨
      clamp0 (h (rectSeq q)) (cornerY q + ((0 : ℂ) ^ 5).im) = h (rectSeq q)
    rw [hcy]; unfold cornerY; split_ifs <;> simp

lemma invV0Piece_succ_ray (q : Fin 20) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    invV0Piece q (((r : ℝ) : ℂ) * ω (q.val + 1)) = invV0Piece (q + 1) (((r : ℝ) : ℂ) * ω (q.val + 1)) := by
  set z : ℂ := ((r : ℝ) : ℂ) * ω (q.val + 1)
  have hz5 : z ^ 5 = ((r ^ 5 : ℝ) : ℂ) * I ^ (q.val + 1) := by
    simp only [z, mul_pow, ← Complex.ofReal_pow, ω_pow_five]
  have hr5_pos : 0 < r ^ 5 := pow_pos hr0 5
  have hr5_lt : r ^ 5 < 1 / 32 := by
    calc r ^ 5 < (1 / 2 : ℝ) ^ 5 := pow_lt_pow_left₀ hr hr0.le (by norm_num)
      _ = 1 / 32 := by norm_num
  have hmod : q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 := by omega
  have hmod_succ : (q + 1).val % 4 = (q.val + 1) % 4 := by
    change ((q.val + 1) % 20) % 4 = (q.val + 1) % 4; omega
  have hImod : I ^ (q.val + 1) = I ^ ((q.val + 1) % 4) := by
    conv_lhs => rw [← Nat.div_add_mod (q.val + 1) 4]
    rw [pow_add, pow_mul]; simp [Complex.I_sq]
  rw [hImod] at hz5
  unfold invV0Piece; rw [mkX_eq_iff]
  have hw := w_ge_one (rectSeq q)
  have hh := h_ge_one (rectSeq q)
  have hw' := w_ge_one (rectSeq (q + 1))
  have hh' := h_ge_one (rectSeq (q + 1))
  rcases hmod with hm | hm | hm | hm
  · have hm1 : (q.val + 1) % 4 = 1 := by omega
    have hm1' : (q + 1).val % 4 = 1 := by omega
    have hrs : rectSeq (q + 1) = j (rectSeq q) := rectSeq_succ_0 q hm
    rw [hm1, pow_one] at hz5
    have hre : (z ^ 5).re = 0 := by rw [hz5, Complex.mul_re]; simp [← Complex.ofReal_pow]
    have him : (z ^ 5).im = r ^ 5 := by rw [hz5, Complex.mul_im]; simp [← Complex.ofReal_pow]
    have hcx1 : cornerX q = 0 := by simp [cornerX, hm]
    have hcy1 : cornerY q = 0 := by simp [cornerY, hm]
    have hcx2 : cornerX (q + 1) = w (rectSeq (q + 1)) := by simp [cornerX, hm1']
    have hcy2 : cornerY (q + 1) = 0 := by simp [cornerY, hm1']
    right; right; right; left
    refine ⟨?_, hrs, ?_, ?_⟩
    · change clamp0 _ (cornerX q + (z ^ 5).re) = 0
      rw [hcx1, hre, add_zero]; exact clamp0_eq le_rfl (w_pos _).le
    · change clamp0 _ (cornerX (q + 1) + (z ^ 5).re) = w (j (rectSeq q))
      rw [hcx2, hre, add_zero, hrs]; exact clamp0_eq (w_pos _).le le_rfl
    · change clamp0 _ (cornerY (q + 1) + (z ^ 5).im) = clamp0 _ (cornerY q + (z ^ 5).im)
      rw [hcy1, hcy2, him, zero_add, hrs, h_j]
  · have hm1 : (q.val + 1) % 4 = 2 := by omega
    have hm1' : (q + 1).val % 4 = 2 := by omega
    have hrs : rectSeq (q + 1) = kv (rectSeq q) := rectSeq_succ_1 q hm
    rw [hm1, Complex.I_sq] at hz5
    have hre : (z ^ 5).re = -(r ^ 5) := by rw [hz5, Complex.mul_re]; simp [← Complex.ofReal_pow]
    have him : (z ^ 5).im = 0 := by rw [hz5, Complex.mul_im]; simp [← Complex.ofReal_pow]
    have hcx1 : cornerX q = w (rectSeq q) := by simp [cornerX, hm]
    have hcy1 : cornerY q = 0 := by simp [cornerY, hm]
    have hcx2 : cornerX (q + 1) = w (rectSeq (q + 1)) := by simp [cornerX, hm1']
    have hcy2 : cornerY (q + 1) = h (rectSeq (q + 1)) := by simp [cornerY, hm1']
    right; right; right; right; right
    refine ⟨?_, hrs, ?_, ?_⟩
    · change clamp0 _ (cornerY q + (z ^ 5).im) = 0
      rw [hcy1, him, add_zero]; exact clamp0_eq le_rfl (h_pos _).le
    · change clamp0 _ (cornerY (q + 1) + (z ^ 5).im) = h (kv (rectSeq q))
      rw [hcy2, him, add_zero, hrs]; exact clamp0_eq (h_pos _).le le_rfl
    · change clamp0 _ (cornerX (q + 1) + (z ^ 5).re) = clamp0 _ (cornerX q + (z ^ 5).re)
      rw [hcx1, hcx2, hre, hrs, w_kv]
  · have hm1 : (q.val + 1) % 4 = 3 := by omega
    have hm1' : (q + 1).val % 4 = 3 := by omega
    have hrs : rectSeq (q + 1) = j (rectSeq q) := rectSeq_succ_2 q hm
    have hI3 : I ^ 3 = -I := by ring_nf; simp [Complex.I_sq]
    rw [hm1, hI3] at hz5
    have hre : (z ^ 5).re = 0 := by rw [hz5, Complex.mul_re]; simp [← Complex.ofReal_pow]
    have him : (z ^ 5).im = -(r ^ 5) := by rw [hz5, Complex.mul_im]; simp [← Complex.ofReal_pow]
    have hcx1 : cornerX q = w (rectSeq q) := by simp [cornerX, hm]
    have hcy1 : cornerY q = h (rectSeq q) := by simp [cornerY, hm]
    have hcx2 : cornerX (q + 1) = 0 := by simp [cornerX, hm1']
    have hcy2 : cornerY (q + 1) = h (rectSeq (q + 1)) := by simp [cornerY, hm1']
    right; right; left
    refine ⟨?_, hrs, ?_, ?_⟩
    · change clamp0 _ (cornerX q + (z ^ 5).re) = w (rectSeq q)
      rw [hcx1, hre, add_zero]; exact clamp0_eq (w_pos _).le le_rfl
    · change clamp0 _ (cornerX (q + 1) + (z ^ 5).re) = 0
      rw [hcx2, hre, add_zero]; exact clamp0_eq le_rfl (w_pos _).le
    · change clamp0 _ (cornerY (q + 1) + (z ^ 5).im) = clamp0 _ (cornerY q + (z ^ 5).im)
      rw [hcy1, hcy2, him, hrs, h_j]
  · have hm1 : (q.val + 1) % 4 = 0 := by omega
    have hm1' : (q + 1).val % 4 = 0 := by omega
    have hrs : rectSeq (q + 1) = kv (rectSeq q) := rectSeq_succ_3 q hm
    rw [hm1, pow_zero, mul_one] at hz5
    have hre : (z ^ 5).re = r ^ 5 := by rw [hz5]; simp [← Complex.ofReal_pow]
    have him : (z ^ 5).im = 0 := by rw [hz5]; simp [← Complex.ofReal_pow]
    have hcx1 : cornerX q = 0 := by simp [cornerX, hm]
    have hcy1 : cornerY q = h (rectSeq q) := by simp [cornerY, hm]
    have hcx2 : cornerX (q + 1) = 0 := by simp [cornerX, hm1']
    have hcy2 : cornerY (q + 1) = 0 := by simp [cornerY, hm1']
    right; right; right; right; left
    refine ⟨?_, hrs, ?_, ?_⟩
    · change clamp0 _ (cornerY q + (z ^ 5).im) = h (rectSeq q)
      rw [hcy1, him, add_zero]; exact clamp0_eq (h_pos _).le le_rfl
    · change clamp0 _ (cornerY (q + 1) + (z ^ 5).im) = 0
      rw [hcy2, him, add_zero]; exact clamp0_eq le_rfl (h_pos _).le
    · change clamp0 _ (cornerX (q + 1) + (z ^ 5).re) = clamp0 _ (cornerX q + (z ^ 5).re)
      rw [hcx1, hcx2, hre, hrs, w_kv]

lemma invV0Piece_agree {q1 q2 : Fin 20} {z : ℂ} (hnorm : ‖z‖ < 1 / 2)
    (h1 : z ∈ sector q1) (h2 : z ∈ sector q2) :
    invV0Piece q1 z = invV0Piece q2 z := by
  by_cases hz : z = 0
  · subst hz; rw [invV0Piece_zero, invV0Piece_zero]
  · by_cases hq : q1 = q2
    · subst hq; rfl
    · rcases sector_overlap_ray hz hq h1 h2 with ⟨rfl, hzr⟩ | ⟨rfl, hzr⟩
      · rw [hzr]; exact invV0Piece_succ_ray q1 (norm_pos_iff.mpr hz) hnorm
      · rw [hzr]; exact (invV0Piece_succ_ray q2 (norm_pos_iff.mpr hz) hnorm).symm

noncomputable def invV0 (z : ℂ) : X :=
  invV0Piece (Classical.choose (exists_sector z)) z

lemma invV0_eq_piece {q : Fin 20} {z : ℂ} (hnorm : ‖z‖ < 1 / 2) (hq : z ∈ sector q) :
    invV0 z = invV0Piece q z :=
  invV0Piece_agree hnorm (Classical.choose_spec (exists_sector z)) hq

lemma continuousOn_of_finite_closed_cover {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Fintype ι] {S : Set α} {C : ι → Set α} {f : α → β} {g : ι → α → β}
    (hC : ∀ i, IsClosed (C i)) (hcov : S ⊆ ⋃ i, C i)
    (hg : ∀ i, Continuous (g i))
    (heq : ∀ i, ∀ a ∈ C i ∩ S, f a = g i a) :
    ContinuousOn f S := by
  rw [continuousOn_iff_continuous_restrict, continuous_iff_isClosed]
  intro F hF
  have hpre : (S.restrict f) ⁻¹' F =
      ⋃ i : ι, ((Subtype.val : S → α) ⁻¹' (C i ∩ g i ⁻¹' F)) := by
    ext ⟨a, ha⟩
    simp only [mem_preimage, Set.restrict_apply, mem_iUnion, mem_inter_iff]
    constructor
    · intro hfa
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ha)
      exact ⟨i, hi, by rw [← heq i a ⟨hi, ha⟩]; exact hfa⟩
    · rintro ⟨i, hi, hga⟩
      change f a ∈ F
      rw [heq i a ⟨hi, ha⟩]; exact hga
  change IsClosed ((S.restrict f) ⁻¹' F)
  rw [hpre]
  exact isClosed_iUnion_of_finite fun i =>
    ((hC i).inter (hF.preimage (hg i))).preimage continuous_subtype_val

lemma continuousOn_invV0 : ContinuousOn invV0 (Metric.ball (0 : ℂ) (1 / 2)) := by
  refine continuousOn_of_finite_closed_cover isClosed_sector ?_ continuous_invV0Piece ?_
  · intro z _; exact mem_iUnion.mpr (exists_sector z)
  · intro q z ⟨hzs, hzb⟩
    rw [Metric.mem_ball, dist_zero_right] at hzb
    exact invV0_eq_piece hzb hzs

-- Pieces of K around the 20 corners for chartV0
def pieceV0 (q : Fin 20) : Set K :=
  {p : K | p.1.1 = rectSeq q ∧ ‖(⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ)‖ < 1 / 32}

lemma pieceV0_open (q : Fin 20) : IsOpen (pieceV0 q) := by
  have hq1 : Continuous (fun p : K => p.1.1) := continuous_fst.comp continuous_subtype_val
  have hqx : Continuous (fun p : K => p.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have hqy : Continuous (fun p : K => p.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hc : Continuous (fun p : K => ‖(⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ)‖) :=
    continuous_norm.comp (continuous_mkC (hqx.sub continuous_const) (hqy.sub continuous_const))
  exact ((isOpen_discrete {rectSeq q}).preimage hq1).inter (isOpen_lt hc continuous_const)

lemma pieceV0_disjoint {q1 q2 : Fin 20} (hne : q1 ≠ q2) : Disjoint (pieceV0 q1) (pieceV0 q2) := by
  rw [Set.disjoint_left]; intro p ⟨hr1, hn1⟩ ⟨hr2, hn2⟩
  have hreq : rectSeq q1 = rectSeq q2 := hr1.symm.trans hr2
  have hmne : q1.val % 4 ≠ q2.val % 4 := fun hm => hne (rectSeq_corner_inj hreq hm)
  have hre1 : |p.1.2.1 - cornerX q1| < 1 / 32 := abs_re_lt_of_norm_mk hn1
  have him1 : |p.1.2.2 - cornerY q1| < 1 / 32 := abs_im_lt_of_norm_mk hn1
  have hre2 : |p.1.2.1 - cornerX q2| < 1 / 32 := abs_re_lt_of_norm_mk hn2
  have him2 : |p.1.2.2 - cornerY q2| < 1 / 32 := abs_im_lt_of_norm_mk hn2
  have hdx : |cornerX q1 - cornerX q2| < 1 / 16 := by
    rw [abs_lt] at hre1 hre2 ⊢; constructor <;> linarith
  have hdy : |cornerY q1 - cornerY q2| < 1 / 16 := by
    rw [abs_lt] at him1 him2 ⊢; constructor <;> linarith
  have hw := w_ge_one (rectSeq q1)
  have hh := h_ge_one (rectSeq q1)
  have h1 : q1.val % 4 = 0 ∨ q1.val % 4 = 1 ∨ q1.val % 4 = 2 ∨ q1.val % 4 = 3 := by omega
  have h2 : q2.val % 4 = 0 ∨ q2.val % 4 = 1 ∨ q2.val % 4 = 2 ∨ q2.val % 4 = 3 := by omega
  rw [hreq] at hw hh
  obtain ⟨hdx1, hdx2⟩ := abs_lt.mp hdx
  obtain ⟨hdy1, hdy2⟩ := abs_lt.mp hdy
  rcases h1 with m1 | m1 | m1 | m1 <;> rcases h2 with m2 | m2 | m2 | m2
  all_goals first
    | exact hmne (m1.trans m2.symm)
    | (simp [cornerX, cornerY, m1, m2, hreq] at hdx1 hdx2 hdy1 hdy2; linarith)

noncomputable def toV0Piece (q : Fin 20) (p : K) : ℂ :=
  ω q.val * root5Q1 ((-I) ^ q.val * (⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ))

lemma toV0Piece_pow_five (q : Fin 20) (p : K) :
    (toV0Piece q p) ^ 5 = (⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ) := by
  unfold toV0Piece
  rw [mul_pow, ω_pow_five, root5Q1_pow_five, ← mul_assoc, ← mul_pow]
  simp

lemma toV0Piece_norm_lt {q : Fin 20} {p : K} (hp : p ∈ pieceV0 q) : ‖toV0Piece q p‖ < 1 / 2 := by
  unfold toV0Piece
  rw [norm_mul, ω_norm, one_mul, root5Q1_norm, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  have h5 : (1 / 32 : ℝ) ^ (1 / 5 : ℝ) = 1 / 2 := by
    rw [show (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ (5 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [← h5]
  exact Real.rpow_lt_rpow (norm_nonneg _) hp.2 (by norm_num)

lemma toV0Piece_in_Q1 {q : Fin 20} {p : K} (hr : p.1.1 = rectSeq q) :
    0 ≤ ((-I) ^ q.val * (⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ)).re ∧
    0 ≤ ((-I) ^ q.val * (⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ)).im := by
  have hx0 := p.2.1; have hxw := p.2.2.1; have hy0 := p.2.2.2.1; have hyh := p.2.2.2.2
  rw [hr] at hxw hyh
  have hpow_mod : (-I) ^ q.val = (-I) ^ (q.val % 4) := by
    have h4 : (-I) ^ 4 = (1 : ℂ) := by ring_nf; simp [Complex.I_sq]
    conv_lhs => rw [← Nat.div_add_mod q.val 4]
    rw [pow_add, pow_mul, h4, one_pow, one_mul]
  rw [hpow_mod]
  have hmod : q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · simp [cornerX, cornerY, hm]; exact ⟨hx0, hy0⟩
  · simp [cornerX, cornerY, hm]; exact ⟨hy0, by linarith⟩
  · simp [cornerX, cornerY, hm]; exact ⟨by linarith, by linarith⟩
  · have h3 : (-I) ^ 3 = I := by ring_nf; simp [Complex.I_sq]
    simp [cornerX, cornerY, hm, h3]; exact ⟨by linarith, hx0⟩

lemma toV0Piece_mem_sector {q : Fin 20} {p : K} (hr : p.1.1 = rectSeq q) :
    toV0Piece q p ∈ sector q := by
  have hQ1 := toV0Piece_in_Q1 hr
  set u : ℂ := (-I) ^ q.val * (⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ)
  have harg0 : 0 ≤ u.arg := Complex.arg_nonneg_iff.mpr hQ1.2
  have harg_le : u.arg ≤ Real.pi / 2 := by
    by_cases hu : u = 0
    · rw [hu, Complex.arg_zero]; linarith [Real.pi_pos]
    · by_contra hgt; push Not at hgt
      have hcos : Real.cos u.arg < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt (lt_of_le_of_lt (Complex.arg_le_pi u) (by linarith [Real.pi_pos]))
      rw [Complex.cos_arg hu] at hcos
      have : 0 ≤ u.re / ‖u‖ := div_nonneg hQ1.1 (norm_nonneg u)
      linarith
  have hr5_s0 : root5Q1 u ∈ sector 0 := by
    unfold root5Q1
    refine ⟨?_, ?_⟩
    · change 0 ≤ (_ * ω 20).im
      rw [ω_twenty, mul_one, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
    · change (_ * ω 19).im ≤ 0
      rw [ω_nineteen, mul_assoc, ← Complex.exp_add]
      have hadd : (((u.arg / 5 : ℝ) : ℂ) * I) + (((-(Real.pi / 10) : ℝ) : ℂ) * I) =
          (((u.arg / 5 - Real.pi / 10 : ℝ) : ℂ) * I) := by push_cast; ring
      rw [hadd, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      have hsin : Real.sin (u.arg / 5 - Real.pi / 10) ≤ 0 := by
        rw [← neg_nonneg, ← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg u) _) hsin
  refine ⟨?_, ?_⟩
  · have h1 : toV0Piece q p * ω (20 - q.val) = root5Q1 u := by
      unfold toV0Piece; rw [mul_comm (ω q.val), mul_assoc, ω_mul_comp (le_of_lt q.isLt), mul_one]
    rw [h1]; simpa [sector, ω_twenty] using hr5_s0.1
  · have h2 : toV0Piece q p * ω (20 - (q.val + 1)) = root5Q1 u * ω 19 := by
      unfold toV0Piece
      have hmul : ω q.val * ω (20 - (q.val + 1)) = ω 19 := by
        rw [← ω_add]; congr 1; have := q.isLt; omega
      calc ω q.val * root5Q1 u * ω (20 - (q.val + 1))
          = root5Q1 u * (ω q.val * ω (20 - (q.val + 1))) := by ring
        _ = root5Q1 u * ω 19 := by rw [hmul]
    rw [h2]; exact hr5_s0.2

lemma invV0_toV0Piece {q : Fin 20} {p : K} (hp : p ∈ pieceV0 q) :
    invV0 (toV0Piece q p) = mkX p := by
  rw [invV0_eq_piece (toV0Piece_norm_lt hp) (toV0Piece_mem_sector hp.1)]
  unfold invV0Piece
  congr 1; apply K_ext hp.1.symm
  · dsimp; rw [toV0Piece_pow_five]; dsimp; rw [add_sub_cancel]; exact clamp0_eq p.2.1 (by have := p.2.2.1; rw [hp.1] at this; exact this)
  · dsimp; rw [toV0Piece_pow_five]; dsimp; rw [add_sub_cancel]; exact clamp0_eq p.2.2.2.1 (by have := p.2.2.2.2; rw [hp.1] at this; exact this)

lemma toV0Piece_invV0Piece {q : Fin 20} {z : ℂ} (hz : z ∈ sector q) (hnorm : ‖z‖ < 1 / 2) :
    let p : K := ⟨(rectSeq q, clamp0 (w (rectSeq q)) (cornerX q + (z ^ 5).re),
      clamp0 (h (rectSeq q)) (cornerY q + (z ^ 5).im)),
      (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
      (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩
    p ∈ pieceV0 q ∧ toV0Piece q p = z := by
  intro p
  obtain ⟨hx0, hxw, hy0, hyh⟩ := sector_quad_bounds hz hnorm
  have hcx : clamp0 (w (rectSeq q)) (cornerX q + (z ^ 5).re) = cornerX q + (z ^ 5).re := clamp0_eq hx0 hxw
  have hcy : clamp0 (h (rectSeq q)) (cornerY q + (z ^ 5).im) = cornerY q + (z ^ 5).im := clamp0_eq hy0 hyh
  have hvec : (⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ) = z ^ 5 := by
    apply Complex.ext <;> simp [p, hcx, hcy]
  constructor
  · refine ⟨rfl, ?_⟩
    rw [hvec, norm_pow]
    calc ‖z‖ ^ 5 < (1 / 2 : ℝ) ^ 5 := pow_lt_pow_left₀ hnorm (norm_nonneg z) (by norm_num)
      _ = 1 / 32 := by norm_num
  · unfold toV0Piece
    rw [hvec]
    have hpow : (-I) ^ q.val * z ^ 5 = (z * ω (20 - q.val)) ^ 5 := by
      rw [mul_pow, ω_pow_five, ← negI_pow_eq q, mul_comm]
    rw [hpow, root5Q1_pow5_of_sector_zero (mul_ω_mem_sector_zero hz)]
    calc ω q.val * (z * ω (20 - q.val)) = z * (ω q.val * ω (20 - q.val)) := by ring
      _ = z := by rw [ω_mul_comp (le_of_lt q.isLt), mul_one]

lemma pieceV0_sat : mkX ⁻¹' (invV0 '' Metric.ball (0 : ℂ) (1 / 2)) = ⋃ q : Fin 20, pieceV0 q := by
  ext p; constructor
  · rintro ⟨z, hzb, hzeq⟩
    rw [Metric.mem_ball, dist_zero_right] at hzb
    obtain ⟨q, hqs⟩ := exists_sector z
    rw [invV0_eq_piece hzb hqs] at hzeq
    have hrel := mkX_eq_iff.mp hzeq.symm
    obtain ⟨hx0, hxw, hy0, hyh⟩ := sector_quad_bounds hqs hzb
    have hcx : clamp0 (w (rectSeq q)) (cornerX q + (z ^ 5).re) = cornerX q + (z ^ 5).re := clamp0_eq hx0 hxw
    have hcy : clamp0 (h (rectSeq q)) (cornerY q + (z ^ 5).im) = cornerY q + (z ^ 5).im := clamp0_eq hy0 hyh
    have hz5lt : ‖z ^ 5‖ < 1 / 32 := by
      rw [norm_pow]; calc ‖z‖ ^ 5 < (1 / 2 : ℝ) ^ 5 := pow_lt_pow_left₀ hzb (norm_nonneg z) (by norm_num)
        _ = 1 / 32 := by norm_num
    set p0 : K := ⟨(rectSeq q, cornerX q + (z ^ 5).re, cornerY q + (z ^ 5).im), hx0, hxw, hy0, hyh⟩
    have hp0_eq : kRel p p0 := by
      have hpe : p0 = ⟨(rectSeq q, clamp0 (w (rectSeq q)) (cornerX q + (z ^ 5).re),
          clamp0 (h (rectSeq q)) (cornerY q + (z ^ 5).im)),
          (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
          (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ :=
        K_ext rfl hcx.symm hcy.symm
      rwa [hpe]
    have hp0_in : p0 ∈ pieceV0 q := by
      refine ⟨rfl, ?_⟩; convert hz5lt using 2; apply Complex.ext <;> simp [p0]
    by_cases hc : isCorner p
    · have ht : ∃ t : Fin 4,
          (t.val = 0 ∧ p.1.2.1 = 0 ∧ p.1.2.2 = 0) ∨
          (t.val = 1 ∧ p.1.2.1 = w p.1.1 ∧ p.1.2.2 = 0) ∨
          (t.val = 2 ∧ p.1.2.1 = w p.1.1 ∧ p.1.2.2 = h p.1.1) ∨
          (t.val = 3 ∧ p.1.2.1 = 0 ∧ p.1.2.2 = h p.1.1) := by
        rcases hc with ⟨hx | hx, hy | hy⟩
        · exact ⟨0, Or.inl ⟨rfl, hx, hy⟩⟩
        · exact ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, hx, hy⟩))⟩
        · exact ⟨1, Or.inr (Or.inl ⟨rfl, hx, hy⟩)⟩
        · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, hx, hy⟩))⟩
      obtain ⟨t, ht⟩ := ht
      obtain ⟨qp, hqp1, hqp2⟩ := exists_corner_q p.1.1 t
      refine mem_iUnion.mpr ⟨qp, hqp1.symm, ?_⟩
      have hsub0 : (⟨p.1.2.1 - cornerX qp, p.1.2.2 - cornerY qp⟩ : ℂ) = 0 := by
        rcases ht with ⟨ht', hx, hy⟩ | ⟨ht', hx, hy⟩ | ⟨ht', hx, hy⟩ | ⟨ht', hx, hy⟩ <;>
          (apply Complex.ext <;> simp [cornerX, cornerY, hqp1, hqp2, ht', hx, hy])
      rw [hsub0, norm_zero]; norm_num
    · have hnorm_sub : ∀ (a b : ℝ), ‖(⟨a, b⟩ : ℂ)‖ = ‖(⟨-a, b⟩ : ℂ)‖ := fun a b => by
        rw [Complex.norm_def, Complex.norm_def]; congr 1; simp [Complex.normSq_apply]
      rcases hp0_eq with rfl | ⟨hp', _⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hpx, hqi, hqx, hqy⟩ |
        ⟨hpy, hqi, hqy, hqx⟩ | ⟨hpy, hqi, hqy, hqx⟩
      · exact mem_iUnion.mpr ⟨q, hp0_in⟩
      · exact absurd hp' hc
      · -- p.x = w p.i, p0.i = j p.i, p0.x = 0, p0.y = p.y
        change rectSeq q = j p.1.1 at hqi
        have hre : |p0.1.2.1 - cornerX q| < 1 / 32 := abs_re_lt_of_norm_mk hp0_in.2
        have hcx0 : cornerX q = 0 := by
          unfold cornerX; split_ifs with hm
          · have hcr : cornerX q = w (rectSeq q) := by simp [cornerX, hm]
            rw [hqx, hcr, zero_sub, abs_neg, abs_of_pos (w_pos _)] at hre; linarith [w_ge_one (rectSeq q)]
          · rfl
        have hmod : q.val % 4 = 0 ∨ q.val % 4 = 3 := by
          unfold cornerX at hcx0; split_ifs at hcx0 with hm
          · linarith [w_pos (rectSeq q)]
          · omega
        rcases hmod with hm | hm
        · -- q is BL of rectSeq q = j p.i -> p is BR of p.i, which is q + 1!
          have hrp : rectSeq (q + 1) = p.1.1 := by rw [rectSeq_succ_0 q hm, hqi, j_j]
          refine mem_iUnion.mpr ⟨q + 1, hrp.symm, ?_⟩
          have hm1 : (q + 1).val % 4 = 1 := by change (q.val + 1) % 20 % 4 = 1; omega
          have h1 : cornerX (q + 1) = w p.1.1 := by simp [cornerX, hm1, hrp]
          have h2 : cornerY (q + 1) = cornerY q := by simp [cornerY, hm, hm1]
          have : (⟨p.1.2.1 - cornerX (q + 1), p.1.2.2 - cornerY (q + 1)⟩ : ℂ) =
              ⟨p0.1.2.1 - cornerX q, p0.1.2.2 - cornerY q⟩ := by
            apply Complex.ext <;> simp [h1, h2, hpx, hqx, hcx0, hqy]
          rw [this]; exact hp0_in.2
        · -- q is TL of rectSeq q = j p.i -> p is TR of p.i, which is q - 1!
          have hq0 : 0 < q.val := by omega
          have hm2 : (q - 1).val % 4 = 2 := by rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hq0.ne')]; omega
          have hrs : rectSeq q = j (rectSeq (q - 1)) := by
            have htmp := rectSeq_succ_2 (q - 1) hm2; rwa [sub_add_cancel] at htmp
          have hrp : rectSeq (q - 1) = p.1.1 := by rw [← j_j (rectSeq (q - 1)), ← hrs, hqi, j_j]
          refine mem_iUnion.mpr ⟨q - 1, hrp.symm, ?_⟩
          have h1 : cornerX (q - 1) = w p.1.1 := by simp [cornerX, hm2, hrp]
          have h2 : cornerY (q - 1) = cornerY q := by simp [cornerY, hm, hm2, hrs, h_j]
          have : (⟨p.1.2.1 - cornerX (q - 1), p.1.2.2 - cornerY (q - 1)⟩ : ℂ) =
              ⟨p0.1.2.1 - cornerX q, p0.1.2.2 - cornerY q⟩ := by
            apply Complex.ext <;> simp [h1, h2, hpx, hqx, hcx0, hqy]
          rw [this]; exact hp0_in.2
      · -- p.x = 0, p0.i = j p.i, p0.x = w (j p.i), p0.y = p.y
        change rectSeq q = j p.1.1 at hqi
        have hre : |p0.1.2.1 - cornerX q| < 1 / 32 := abs_re_lt_of_norm_mk hp0_in.2
        have hcxw : cornerX q = w (rectSeq q) := by
          unfold cornerX; split_ifs with hm
          · rfl
          · have hcr : cornerX q = 0 := by simp [cornerX, hm]
            rw [hqx, hcr, sub_zero, abs_of_pos (w_pos _)] at hre; linarith [w_ge_one (j p.1.1)]
        have hmod : q.val % 4 = 1 ∨ q.val % 4 = 2 := by
          unfold cornerX at hcxw; split_ifs at hcxw with hm
          · exact hm
          · linarith [w_pos (rectSeq q)]
        rcases hmod with hm | hm
        · -- q is BR of j p.i -> p is BL of p.i, which is q - 1!
          have hq0 : 0 < q.val := by omega
          have hm0 : (q - 1).val % 4 = 0 := by rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hq0.ne')]; omega
          have hrs : rectSeq q = j (rectSeq (q - 1)) := by
            have htmp := rectSeq_succ_0 (q - 1) hm0; rwa [sub_add_cancel] at htmp
          have hrp : rectSeq (q - 1) = p.1.1 := by rw [← j_j (rectSeq (q - 1)), ← hrs, hqi, j_j]
          refine mem_iUnion.mpr ⟨q - 1, hrp.symm, ?_⟩
          have h1 : cornerX (q - 1) = 0 := by simp [cornerX, hm0]
          have h2 : cornerY (q - 1) = cornerY q := by simp [cornerY, hm, hm0]
          have : (⟨p.1.2.1 - cornerX (q - 1), p.1.2.2 - cornerY (q - 1)⟩ : ℂ) =
              ⟨p0.1.2.1 - cornerX q, p0.1.2.2 - cornerY q⟩ := by
            apply Complex.ext <;> simp [h1, h2, hpx, hqx, hcxw, hqi, hqy]
          rw [this]; exact hp0_in.2
        · -- q is TR of j p.i -> p is TL of p.i, which is q + 1!
          have hm3 : (q + 1).val % 4 = 3 := by change (q.val + 1) % 20 % 4 = 3; omega
          have hrs : rectSeq (q + 1) = j (rectSeq q) := rectSeq_succ_2 q hm
          have hrp : rectSeq (q + 1) = p.1.1 := by rw [hrs, hqi, j_j]
          refine mem_iUnion.mpr ⟨q + 1, hrp.symm, ?_⟩
          have h1 : cornerX (q + 1) = 0 := by simp [cornerX, hm3]
          have h2 : cornerY (q + 1) = cornerY q := by simp [cornerY, hm, hm3, hrs, h_j]
          have : (⟨p.1.2.1 - cornerX (q + 1), p.1.2.2 - cornerY (q + 1)⟩ : ℂ) =
              ⟨p0.1.2.1 - cornerX q, p0.1.2.2 - cornerY q⟩ := by
            apply Complex.ext <;> simp [h1, h2, hpx, hqx, hcxw, hqi, hqy]
          rw [this]; exact hp0_in.2
      · -- p.y = h p.i, p0.i = kv p.i, p0.y = 0, p0.x = p.x
        change rectSeq q = kv p.1.1 at hqi
        have him : |p0.1.2.2 - cornerY q| < 1 / 32 := abs_im_lt_of_norm_mk hp0_in.2
        have hcy0 : cornerY q = 0 := by
          unfold cornerY; split_ifs with hm
          · have hcr : cornerY q = h (rectSeq q) := by simp [cornerY, hm]
            rw [hqy, hcr, zero_sub, abs_neg, abs_of_pos (h_pos _)] at him; linarith [h_ge_one (rectSeq q)]
          · rfl
        have hmod : q.val % 4 = 0 ∨ q.val % 4 = 1 := by
          unfold cornerY at hcy0; split_ifs at hcy0 with hm
          · linarith [h_pos (rectSeq q)]
          · omega
        rcases hmod with hm | hm
        · -- q is BL of kv p.i -> p is TL of p.i, which is q - 1!
          have hm3 : (q - 1).val % 4 = 3 := by
            by_cases hq0 : q = 0
            · subst hq0; decide
            · rw [Fin.val_sub_one_of_ne_zero hq0]; omega
          have hrs : rectSeq q = kv (rectSeq (q - 1)) := by
            have htmp := rectSeq_succ_3 (q - 1) hm3; rwa [sub_add_cancel] at htmp
          have hrp : rectSeq (q - 1) = p.1.1 := by rw [← kv_kv (rectSeq (q - 1)), ← hrs, hqi, kv_kv]
          refine mem_iUnion.mpr ⟨q - 1, hrp.symm, ?_⟩
          have h1 : cornerX (q - 1) = cornerX q := by simp [cornerX, hm, hm3]
          have h2 : cornerY (q - 1) = h p.1.1 := by simp [cornerY, hm3, hrp]
          have : (⟨p.1.2.1 - cornerX (q - 1), p.1.2.2 - cornerY (q - 1)⟩ : ℂ) =
              ⟨p0.1.2.1 - cornerX q, p0.1.2.2 - cornerY q⟩ := by
            apply Complex.ext <;> simp [h1, h2, hpy, hqy, hcy0, hqx]
          rw [this]; exact hp0_in.2
        · -- q is BR of kv p.i -> p is TR of p.i, which is q + 1!
          have hm2 : (q + 1).val % 4 = 2 := by change (q.val + 1) % 20 % 4 = 2; omega
          have hrs : rectSeq (q + 1) = kv (rectSeq q) := rectSeq_succ_1 q hm
          have hrp : rectSeq (q + 1) = p.1.1 := by rw [hrs, hqi, kv_kv]
          refine mem_iUnion.mpr ⟨q + 1, hrp.symm, ?_⟩
          have h1 : cornerX (q + 1) = cornerX q := by simp [cornerX, hm, hm2, hrs, w_kv]
          have h2 : cornerY (q + 1) = h p.1.1 := by simp [cornerY, hm2, hrp]
          have : (⟨p.1.2.1 - cornerX (q + 1), p.1.2.2 - cornerY (q + 1)⟩ : ℂ) =
              ⟨p0.1.2.1 - cornerX q, p0.1.2.2 - cornerY q⟩ := by
            apply Complex.ext <;> simp [h1, h2, hpy, hqy, hcy0, hqx]
          rw [this]; exact hp0_in.2
      · -- p.y = 0, p0.i = kv p.i, p0.y = h (kv p.i), p0.x = p.x
        change rectSeq q = kv p.1.1 at hqi
        have him : |p0.1.2.2 - cornerY q| < 1 / 32 := abs_im_lt_of_norm_mk hp0_in.2
        have hcyh : cornerY q = h (rectSeq q) := by
          unfold cornerY; split_ifs with hm
          · rfl
          · have hcr : cornerY q = 0 := by simp [cornerY, hm]
            rw [hqy, hcr, sub_zero, abs_of_pos (h_pos _)] at him; linarith [h_ge_one (kv p.1.1)]
        have hmod : q.val % 4 = 2 ∨ q.val % 4 = 3 := by
          unfold cornerY at hcyh; split_ifs at hcyh with hm
          · exact hm
          · linarith [h_pos (rectSeq q)]
        rcases hmod with hm | hm
        · -- q is TR of kv p.i -> p is BR of p.i, which is q - 1!
          have hq0 : 0 < q.val := by omega
          have hm1 : (q - 1).val % 4 = 1 := by rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hq0.ne')]; omega
          have hrs : rectSeq q = kv (rectSeq (q - 1)) := by
            have htmp := rectSeq_succ_1 (q - 1) hm1; rwa [sub_add_cancel] at htmp
          have hrp : rectSeq (q - 1) = p.1.1 := by rw [← kv_kv (rectSeq (q - 1)), ← hrs, hqi, kv_kv]
          refine mem_iUnion.mpr ⟨q - 1, hrp.symm, ?_⟩
          have h1 : cornerX (q - 1) = cornerX q := by simp [cornerX, hm, hm1, hrs, w_kv]
          have h2 : cornerY (q - 1) = 0 := by simp [cornerY, hm1]
          have : (⟨p.1.2.1 - cornerX (q - 1), p.1.2.2 - cornerY (q - 1)⟩ : ℂ) =
              ⟨p0.1.2.1 - cornerX q, p0.1.2.2 - cornerY q⟩ := by
            apply Complex.ext <;> simp [h1, h2, hpy, hqy, hcyh, hqi, hqx]
          rw [this]; exact hp0_in.2
        · -- q is TL of kv p.i -> p is BL of p.i, which is q + 1!
          have hm0 : (q + 1).val % 4 = 0 := by change (q.val + 1) % 20 % 4 = 0; omega
          have hrs : rectSeq (q + 1) = kv (rectSeq q) := rectSeq_succ_3 q hm
          have hrp : rectSeq (q + 1) = p.1.1 := by rw [hrs, hqi, kv_kv]
          refine mem_iUnion.mpr ⟨q + 1, hrp.symm, ?_⟩
          have h1 : cornerX (q + 1) = cornerX q := by simp [cornerX, hm, hm0]
          have h2 : cornerY (q + 1) = 0 := by simp [cornerY, hm0]
          have : (⟨p.1.2.1 - cornerX (q + 1), p.1.2.2 - cornerY (q + 1)⟩ : ℂ) =
              ⟨p0.1.2.1 - cornerX q, p0.1.2.2 - cornerY q⟩ := by
            apply Complex.ext <;> simp [h1, h2, hpy, hqy, hcyh, hqi, hqx]
          rw [this]; exact hp0_in.2
  · intro hp
    obtain ⟨q, hq⟩ := mem_iUnion.mp hp
    exact ⟨toV0Piece q p, by rw [Metric.mem_ball, dist_zero_right]; exact toV0Piece_norm_lt hq, invV0_toV0Piece hq⟩

lemma ω_succ_fin (q : Fin 20) : ω (q + 1).val = ω (q.val + 1) := by
  by_cases hq : q.val = 19
  · have h1 : (q + 1).val = 0 := by change (q.val + 1) % 20 = 0; omega
    rw [h1, hq]; norm_num [ω_zero, ω_twenty]
  · have h1 : (q + 1).val = q.val + 1 := by change (q.val + 1) % 20 = q.val + 1; have := q.isLt; omega
    rw [h1]

lemma root5Q1_of_nonneg_real {t : ℝ} (ht : 0 ≤ t) :
    root5Q1 (t : ℂ) = ((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) := by
  unfold root5Q1
  rw [Complex.norm_real, Real.norm_of_nonneg ht, Complex.arg_ofReal_of_nonneg ht]
  simp

lemma root5Q1_of_pos_mul_I {t : ℝ} (ht : 0 < t) :
    root5Q1 ((t : ℂ) * I) = ((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * ω 1 := by
  unfold root5Q1 ω
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_I, mul_one,
    Complex.arg_real_mul I ht, Complex.arg_I]
  congr 2; push_cast; ring

lemma toV0Piece_corner_zero {q : Fin 20} {p : K} (hp : p ∈ pieceV0 q) (hc : isCorner p) :
    toV0Piece q p = 0 := by
  have hre : |p.1.2.1 - cornerX q| < 1 / 32 := abs_re_lt_of_norm_mk hp.2
  have him : |p.1.2.2 - cornerY q| < 1 / 32 := abs_im_lt_of_norm_mk hp.2
  rw [abs_lt] at hre him
  have hw := w_ge_one (rectSeq q); have hh := h_ge_one (rectSeq q)
  have hsub : (⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ) = 0 := by
    rcases hc with ⟨hx | hx, hy | hy⟩
    all_goals
      try rw [hp.1] at hx
      try rw [hp.1] at hy
      apply Complex.ext
      · change p.1.2.1 - cornerX q = 0
        rw [hx]; unfold cornerX; split_ifs with hm <;> (simp [cornerX, hm, hx] at hre; linarith)
      · change p.1.2.2 - cornerY q = 0
        rw [hy]; unfold cornerY; split_ifs with hm <;> (simp [cornerY, hm, hy] at him; linarith)
  simp [toV0Piece, hsub, root5Q1_zero]

lemma toV0Piece_succ_eq {q : Fin 20} {p1 p2 : K}
    (hp1 : p1 ∈ pieceV0 q) (hp2 : p2 ∈ pieceV0 (q + 1)) (hrel : kRel p1 p2) :
    toV0Piece q p1 = toV0Piece (q + 1) p2 := by
  by_cases hc : isCorner p1
  · rw [toV0Piece_corner_zero hp1 hc, toV0Piece_corner_zero hp2 ((kRel_isCorner_iff hrel).mp hc)]
  have hmod : q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 := by omega
  have hms : (q + 1).val % 4 = (q.val + 1) % 4 := by change (q.val + 1) % 20 % 4 = (q.val + 1) % 4; omega
  have hpow : ∀ k : ℕ, (-I) ^ k = (-I) ^ (k % 4) := fun k => by
    have h4 : (-I) ^ 4 = (1 : ℂ) := by ring_nf; simp [Complex.I_sq]
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, h4, one_pow, one_mul]
  have hI3 : (-I) ^ 3 = I := by ring_nf; simp [Complex.I_sq]
  have hre1 : |p1.1.2.1 - cornerX q| < 1 / 32 := abs_re_lt_of_norm_mk hp1.2
  have him1 : |p1.1.2.2 - cornerY q| < 1 / 32 := abs_im_lt_of_norm_mk hp1.2
  have hre2 : |p2.1.2.1 - cornerX (q + 1)| < 1 / 32 := abs_re_lt_of_norm_mk hp2.2
  have him2 : |p2.1.2.2 - cornerY (q + 1)| < 1 / 32 := abs_im_lt_of_norm_mk hp2.2
  rw [abs_lt] at hre1 him1 hre2 him2
  have hw1 := w_ge_one (rectSeq q); have hh1 := h_ge_one (rectSeq q)
  have hw2 := w_ge_one (rectSeq (q + 1)); have hh2 := h_ge_one (rectSeq (q + 1))
  have hne : q ≠ q + 1 := by intro h; have := congrArg Fin.val h; change q.val = (q.val + 1) % 20 at this; omega
  rcases hrel with rfl | ⟨h1, _⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hpx, hqi, hqx, hqy⟩ |
    ⟨hpy, hqi, hqy, hqx⟩ | ⟨hpy, hqi, hqy, hqx⟩
  · exact absurd hp2 (Set.disjoint_left.mp (pieceV0_disjoint hne) hp1)
  · exact absurd h1 hc
  · -- p1.x = w, p2.x = 0, p2.y = p1.y -> must have q % 4 = 2!
    rcases hmod with hm | hm | hm | hm
    · simp [cornerX, hp1.1, hm] at hpx hre1; linarith
    · have hm2 : (q + 1).val % 4 = 2 := by omega
      simp [cornerX, hm2, hqx] at hre2; linarith
    · have hm3 : (q + 1).val % 4 = 3 := by omega
      have hy_lt : p1.1.2.2 < h (rectSeq q) :=
        lt_of_le_of_ne (by rw [← hp1.1]; exact p1.2.2.2.2) (fun hh => hc ⟨Or.inr hpx, Or.inr (by rw [hp1.1]; exact hh)⟩)
      have ht : 0 < h (rectSeq q) - p1.1.2.2 := sub_pos.mpr hy_lt
      have hrs : rectSeq (q + 1) = j (rectSeq q) := rectSeq_succ_2 q hm
      unfold toV0Piece
      rw [hpow q.val, hpow (q + 1).val, hm, hm3, hI3]
      have h1 : (-I) ^ 2 * (⟨p1.1.2.1 - cornerX q, p1.1.2.2 - cornerY q⟩ : ℂ) =
          ((h (rectSeq q) - p1.1.2.2 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [cornerX, cornerY, hm, hp1.1, hpx]
      have h2 : I * (⟨p2.1.2.1 - cornerX (q + 1), p2.1.2.2 - cornerY (q + 1)⟩ : ℂ) =
          ((h (rectSeq q) - p1.1.2.2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [cornerX, cornerY, hm3, hqx, hqy, hrs, h_j]
      rw [h1, h2, root5Q1_of_pos_mul_I ht, root5Q1_of_nonneg_real ht.le, ω_succ_fin, ω_add]
      ring
    · simp [cornerX, hp1.1, hm] at hpx hre1; linarith
  · -- p1.x = 0, p2.x = w, p2.y = p1.y -> must have q % 4 = 0!
    rcases hmod with hm | hm | hm | hm
    · have hm1 : (q + 1).val % 4 = 1 := by omega
      have hy_pos : 0 < p1.1.2.2 :=
        lt_of_le_of_ne p1.2.2.2.1 (Ne.symm fun hh => hc ⟨Or.inl hpx, Or.inl hh⟩)
      have hrs : rectSeq (q + 1) = j (rectSeq q) := rectSeq_succ_0 q hm
      unfold toV0Piece
      rw [hpow q.val, hpow (q + 1).val, hm, hm1]
      have h1 : (-I) ^ 0 * (⟨p1.1.2.1 - cornerX q, p1.1.2.2 - cornerY q⟩ : ℂ) =
          ((p1.1.2.2 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [cornerX, cornerY, hm, hpx]
      have h2 : (-I) ^ 1 * (⟨p2.1.2.1 - cornerX (q + 1), p2.1.2.2 - cornerY (q + 1)⟩ : ℂ) =
          ((p1.1.2.2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [cornerX, cornerY, hm1, hqx, hqy, hp1.1, hrs]
      rw [h1, h2, root5Q1_of_pos_mul_I hy_pos, root5Q1_of_nonneg_real hy_pos.le, ω_succ_fin, ω_add]
      ring
    · simp [cornerX, hm, hpx] at hre1; linarith
    · simp [cornerX, hm, hpx] at hre1; linarith
    · have hm0 : (q + 1).val % 4 = 0 := by omega
      simp [cornerX, hm0, hqx, hp1.1] at hre2; linarith [w_ge_one (j (rectSeq q))]
  · -- p1.y = h, p2.y = 0, p2.x = p1.x -> must have q % 4 = 3!
    rcases hmod with hm | hm | hm | hm
    · simp [cornerY, hp1.1, hm] at hpy him1; linarith
    · simp [cornerY, hp1.1, hm] at hpy him1; linarith
    · have hm3 : (q + 1).val % 4 = 3 := by omega
      simp [cornerY, hm3, hqy] at him2; linarith
    · have hm0 : (q + 1).val % 4 = 0 := by omega
      have hx_pos : 0 < p1.1.2.1 :=
        lt_of_le_of_ne p1.2.1 (Ne.symm fun hh => hc ⟨Or.inl hh, Or.inr hpy⟩)
      unfold toV0Piece
      rw [hpow q.val, hpow (q + 1).val, hm, hm0, hI3]
      have h1 : I * (⟨p1.1.2.1 - cornerX q, p1.1.2.2 - cornerY q⟩ : ℂ) =
          ((p1.1.2.1 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [cornerX, cornerY, hm, hp1.1, hpy]
      have h2 : (-I) ^ 0 * (⟨p2.1.2.1 - cornerX (q + 1), p2.1.2.2 - cornerY (q + 1)⟩ : ℂ) =
          ((p1.1.2.1 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [cornerX, cornerY, hm0, hqy, hqx]
      rw [h1, h2, root5Q1_of_pos_mul_I hx_pos, root5Q1_of_nonneg_real hx_pos.le, ω_succ_fin, ω_add]
      ring
  · -- p1.y = 0, p2.y = h, p2.x = p1.x -> must have q % 4 = 1!
    rcases hmod with hm | hm | hm | hm
    · have hm1 : (q + 1).val % 4 = 1 := by omega
      simp [cornerY, hm1, hqy] at him2; linarith [h_ge_one (kv p1.1.1)]
    · have hm2 : (q + 1).val % 4 = 2 := by omega
      have hx_lt : p1.1.2.1 < w (rectSeq q) :=
        lt_of_le_of_ne (by rw [← hp1.1]; exact p1.2.2.1) (fun hh => hc ⟨Or.inr (by rw [hp1.1]; exact hh), Or.inl hpy⟩)
      have ht : 0 < w (rectSeq q) - p1.1.2.1 := sub_pos.mpr hx_lt
      have hrs : rectSeq (q + 1) = kv (rectSeq q) := rectSeq_succ_1 q hm
      unfold toV0Piece
      rw [hpow q.val, hpow (q + 1).val, hm, hm2]
      have h1 : (-I) ^ 1 * (⟨p1.1.2.1 - cornerX q, p1.1.2.2 - cornerY q⟩ : ℂ) =
          ((w (rectSeq q) - p1.1.2.1 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [cornerX, cornerY, hm, hpy]
      have h2 : (-I) ^ 2 * (⟨p2.1.2.1 - cornerX (q + 1), p2.1.2.2 - cornerY (q + 1)⟩ : ℂ) =
          ((w (rectSeq q) - p1.1.2.1 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [cornerX, cornerY, hm2, hqy, hqx, hp1.1, hrs, w_kv]
      rw [h1, h2, root5Q1_of_pos_mul_I ht, root5Q1_of_nonneg_real ht.le, ω_succ_fin, ω_add]
      ring
    · simp [cornerY, hm, hpy] at him1; linarith
    · simp [cornerY, hm, hpy] at him1; linarith

lemma toV0Piece_respect_kRel {q1 q2 : Fin 20} {p1 p2 : K}
    (hp1 : p1 ∈ pieceV0 q1) (hp2 : p2 ∈ pieceV0 q2) (hrel : kRel p1 p2) :
    toV0Piece q1 p1 = toV0Piece q2 p2 := by
  by_cases hc : isCorner p1
  · rw [toV0Piece_corner_zero hp1 hc, toV0Piece_corner_zero hp2 ((kRel_isCorner_iff hrel).mp hc)]
  by_cases hqeq : q1 = q2
  · subst hqeq
    have hre1 : |p1.1.2.1 - cornerX q1| < 1 / 32 := abs_re_lt_of_norm_mk hp1.2
    have him1 : |p1.1.2.2 - cornerY q1| < 1 / 32 := abs_im_lt_of_norm_mk hp1.2
    have hre2 : |p2.1.2.1 - cornerX q1| < 1 / 32 := abs_re_lt_of_norm_mk hp2.2
    have him2 : |p2.1.2.2 - cornerY q1| < 1 / 32 := abs_im_lt_of_norm_mk hp2.2
    rw [abs_lt] at hre1 him1 hre2 him2
    have hw := w_ge_one (rectSeq q1); have hh := h_ge_one (rectSeq q1)
    rcases hrel with rfl | ⟨h1, _⟩ | ⟨hpx, _, hqx, _⟩ | ⟨hpx, hqi, hqx, _⟩ |
      ⟨hpy, _, hqy, _⟩ | ⟨hpy, hqi, hqy, _⟩
    · rfl
    · exact absurd h1 hc
    · rw [hp1.1] at hpx; linarith
    · rw [← hqi, hp2.1] at hqx; linarith
    · rw [hp1.1] at hpy; linarith
    · rw [← hqi, hp2.1] at hqy; linarith
  · -- Edge gluing: determine whether q2 = q1 + 1 or q1 = q2 + 1!
    have hre1 : |p1.1.2.1 - cornerX q1| < 1 / 32 := abs_re_lt_of_norm_mk hp1.2
    have him1 : |p1.1.2.2 - cornerY q1| < 1 / 32 := abs_im_lt_of_norm_mk hp1.2
    have hre2 : |p2.1.2.1 - cornerX q2| < 1 / 32 := abs_re_lt_of_norm_mk hp2.2
    have him2 : |p2.1.2.2 - cornerY q2| < 1 / 32 := abs_im_lt_of_norm_mk hp2.2
    rw [abs_lt] at hre1 him1 hre2 him2
    have hw1 := w_ge_one (rectSeq q1); have hh1 := h_ge_one (rectSeq q1)
    have hw2 := w_ge_one (rectSeq q2); have hh2 := h_ge_one (rectSeq q2)
    have hmod1 : q1.val % 4 = 0 ∨ q1.val % 4 = 1 ∨ q1.val % 4 = 2 ∨ q1.val % 4 = 3 := by omega
    have hmod2 : q2.val % 4 = 0 ∨ q2.val % 4 = 1 ∨ q2.val % 4 = 2 ∨ q2.val % 4 = 3 := by omega
    rcases hrel with rfl | ⟨h1, _⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hpx, hqi, hqx, hqy⟩ |
      ⟨hpy, hqi, hqy, hqx⟩ | ⟨hpy, hqi, hqy, hqx⟩
    · exact absurd hp2 (Set.disjoint_left.mp (pieceV0_disjoint hqeq) hp1)
    · exact absurd h1 hc
    · -- p1.x = w, p2.x = 0, p2.i = j p1.i, p2.y = p1.y
      rcases hmod1 with m1 | m1 | m1 | m1 <;> rcases hmod2 with m2 | m2 | m2 | m2
      all_goals try (simp [cornerX, hp1.1, m1] at hpx hre1; linarith)
      all_goals try (simp [cornerX, m2, hqx] at hre2; linarith)
      · -- m1 = 1 (BR), m2 = 0 (BL) -> q1 = q2 + 1!
        have hq : q1 = q2 + 1 := by
          apply rectSeq_corner_inj
          · rw [rectSeq_succ_0 q2 m2, ← hp2.1, hqi, hp1.1, j_j]
          · change q1.val % 4 = (q2.val + 1) % 20 % 4; omega
        subst hq; exact (toV0Piece_succ_eq hp2 hp1 (kRel_symm (Or.inr (Or.inr (Or.inl ⟨hpx, hqi, hqx, hqy⟩))))).symm
      · -- m1 = 1 (BR), m2 = 3 (TL) -> y near 0 and y near h, impossible!
        simp [cornerY, m1, m2, hqy] at him1 him2; linarith
      · -- m1 = 2 (TR), m2 = 0 (BL) -> impossible!
        simp [cornerY, m1, m2, hqy] at him1 him2; linarith
      · -- m1 = 2 (TR), m2 = 3 (TL) -> q2 = q1 + 1!
        have hq : q2 = q1 + 1 := by
          apply rectSeq_corner_inj
          · rw [rectSeq_succ_2 q1 m1, ← hp1.1, ← hqi, hp2.1]
          · change q2.val % 4 = (q1.val + 1) % 20 % 4; omega
        subst hq; exact toV0Piece_succ_eq hp1 hp2 (Or.inr (Or.inr (Or.inl ⟨hpx, hqi, hqx, hqy⟩)))
    · -- p1.x = 0, p2.x = w, p2.i = j p1.i, p2.y = p1.y
      have hwj : 1 ≤ w (j (rectSeq q1)) := w_ge_one (j (rectSeq q1))
      rcases hmod1 with m1 | m1 | m1 | m1 <;> rcases hmod2 with m2 | m2 | m2 | m2
      all_goals try (simp [cornerX, m1, hpx] at hre1; linarith)
      all_goals try (simp [cornerX, hp1.1, m2, hqx] at hre2; linarith)
      · -- m1 = 0 (BL), m2 = 1 (BR) -> q2 = q1 + 1
        have hq : q2 = q1 + 1 := by
          apply rectSeq_corner_inj
          · rw [rectSeq_succ_0 q1 m1, ← hp1.1, ← hqi, hp2.1]
          · change q2.val % 4 = (q1.val + 1) % 20 % 4; omega
        subst hq; exact toV0Piece_succ_eq hp1 hp2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpx, hqi, hqx, hqy⟩))))
      · simp [cornerY, m1, m2, hqy] at him1 him2; linarith
      · simp [cornerY, m1, m2, hqy] at him1 him2; linarith
      · -- m1 = 3 (TL), m2 = 2 (TR) -> q1 = q2 + 1
        have hq : q1 = q2 + 1 := by
          apply rectSeq_corner_inj
          · rw [rectSeq_succ_2 q2 m2, ← hp2.1, hqi, hp1.1, j_j]
          · change q1.val % 4 = (q2.val + 1) % 20 % 4; omega
        subst hq; exact (toV0Piece_succ_eq hp2 hp1 (kRel_symm (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpx, hqi, hqx, hqy⟩)))))).symm
    · -- p1.y = h, p2.y = 0, p2.i = kv p1.i, p2.x = p1.x
      rcases hmod1 with m1 | m1 | m1 | m1 <;> rcases hmod2 with m2 | m2 | m2 | m2
      all_goals try (simp [cornerY, hp1.1, m1] at hpy him1; linarith)
      all_goals try (simp [cornerY, m2, hqy] at him2; linarith)
      · simp [cornerX, m1, m2, hqx] at hre1 hre2; linarith
      · -- m1 = 2 (TR), m2 = 1 (BR) -> q1 = q2 + 1
        have hq : q1 = q2 + 1 := by
          apply rectSeq_corner_inj
          · rw [rectSeq_succ_1 q2 m2, ← hp2.1, hqi, hp1.1, kv_kv]
          · change q1.val % 4 = (q2.val + 1) % 20 % 4; omega
        subst hq; exact (toV0Piece_succ_eq hp2 hp1 (kRel_symm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpy, hqi, hqy, hqx⟩))))))).symm
      · -- m1 = 3 (TL), m2 = 0 (BL) -> q2 = q1 + 1
        have hq : q2 = q1 + 1 := by
          apply rectSeq_corner_inj
          · rw [rectSeq_succ_3 q1 m1, ← hp1.1, ← hqi, hp2.1]
          · change q2.val % 4 = (q1.val + 1) % 20 % 4; omega
        subst hq; exact toV0Piece_succ_eq hp1 hp2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpy, hqi, hqy, hqx⟩)))))
      · simp [cornerX, m1, m2, hqx] at hre1 hre2; linarith
    · -- p1.y = 0, p2.y = h, p2.i = kv p1.i, p2.x = p1.x
      have hhk : 1 ≤ h (kv (rectSeq q1)) := h_ge_one (kv (rectSeq q1))
      rcases hmod1 with m1 | m1 | m1 | m1 <;> rcases hmod2 with m2 | m2 | m2 | m2
      all_goals try (simp [cornerY, m1, hpy] at him1; linarith)
      all_goals try (simp [cornerY, hp1.1, m2, hqy] at him2; linarith)
      · simp [cornerX, m1, m2, hqx] at hre1 hre2; linarith
      · -- m1 = 0 (BL), m2 = 3 (TL) -> q1 = q2 + 1
        have hq : q1 = q2 + 1 := by
          apply rectSeq_corner_inj
          · rw [rectSeq_succ_3 q2 m2, ← hp2.1, hqi, hp1.1, kv_kv]
          · change q1.val % 4 = (q2.val + 1) % 20 % 4; omega
        subst hq; exact (toV0Piece_succ_eq hp2 hp1 (kRel_symm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpy, hqi, hqy, hqx⟩))))))).symm
      · -- m1 = 1 (BR), m2 = 2 (TR) -> q2 = q1 + 1
        have hq : q2 = q1 + 1 := by
          apply rectSeq_corner_inj
          · rw [rectSeq_succ_1 q1 m1, ← hp1.1, ← hqi, hp2.1]
          · change q2.val % 4 = (q1.val + 1) % 20 % 4; omega
        subst hq; exact toV0Piece_succ_eq hp1 hp2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpy, hqi, hqy, hqx⟩)))))
      · simp [cornerX, m1, m2, hqx] at hre1 hre2; linarith

open Classical in
noncomputable def toV0K (p : K) : ℂ :=
  if h : ∃ q : Fin 20, p ∈ pieceV0 q then toV0Piece (Classical.choose h) p else 0

lemma toV0K_on_piece {q : Fin 20} {p : K} (hp : p ∈ pieceV0 q) :
    toV0K p = toV0Piece q p := by
  classical
  have hex : ∃ q' : Fin 20, p ∈ pieceV0 q' := ⟨q, hp⟩
  rw [toV0K, dif_pos hex]
  have hq' := Classical.choose_spec hex
  have heq : Classical.choose hex = q := by
    by_contra hne; exact Set.disjoint_left.mp (pieceV0_disjoint hne) hq' hp
  rw [heq]

lemma mkX_out (x : X) : mkX (Quotient.out x) = x := Quotient.out_eq x

noncomputable def chartV0 : OpenPartialHomeomorph X ℂ :=
  let toF : X → ℂ := fun x => toV0K (Quotient.out x)
  have htoF_on : ∀ (q : Fin 20) (p : K), p ∈ pieceV0 q → toF (mkX p) = toV0Piece q p := by
    intro q p hp
    have hmem : Quotient.out (mkX p) ∈ ⋃ q' : Fin 20, pieceV0 q' := by
      rw [← pieceV0_sat, mem_preimage, mkX_out]
      exact ⟨toV0Piece q p, by rw [Metric.mem_ball, dist_zero_right]; exact toV0Piece_norm_lt hp, invV0_toV0Piece hp⟩
    obtain ⟨q', hq'⟩ := mem_iUnion.mp hmem
    change toV0K (Quotient.out (mkX p)) = toV0Piece q p
    rw [toV0K_on_piece hq']
    exact toV0Piece_respect_kRel hq' hp (mkX_eq_iff.mp (mkX_out (mkX p)))
  have hopen_src : IsOpen (invV0 '' Metric.ball (0 : ℂ) (1 / 2)) :=
    isOpen_X_iff.mpr (by rw [pieceV0_sat]; exact isOpen_iUnion pieceV0_open)
  { toFun := toF
    invFun := invV0
    source := invV0 '' Metric.ball (0 : ℂ) (1 / 2)
    target := Metric.ball (0 : ℂ) (1 / 2)
    map_source' := by
      intro x hx
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      have hp : p ∈ ⋃ q : Fin 20, pieceV0 q := by rwa [← pieceV0_sat]
      obtain ⟨q, hq⟩ := mem_iUnion.mp hp
      rw [htoF_on q p hq, Metric.mem_ball, dist_zero_right]
      exact toV0Piece_norm_lt hq
    map_target' := fun z hz => ⟨z, hz, rfl⟩
    left_inv' := by
      intro x hx
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      have hp : p ∈ ⋃ q : Fin 20, pieceV0 q := by rwa [← pieceV0_sat]
      obtain ⟨q, hq⟩ := mem_iUnion.mp hp
      rw [htoF_on q p hq]
      exact invV0_toV0Piece hq
    right_inv' := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      obtain ⟨q, hq⟩ := exists_sector z
      rw [invV0_eq_piece hz hq]
      obtain ⟨hp, ht⟩ := toV0Piece_invV0Piece hq hz
      exact (htoF_on q _ hp).trans ht
    open_source := hopen_src
    open_target := Metric.isOpen_ball
    continuousOn_toFun := by
      apply continuousOn_of_quotient hopen_src
      rw [pieceV0_sat]
      rw [continuousOn_iff_continuous_restrict]
      -- Continuous on union of open sets pieceV0 q
      rw [← continuousOn_iff_continuous_restrict]
      intro p hp
      obtain ⟨q, hq⟩ := mem_iUnion.mp hp
      have hcont_q : ContinuousOn (toV0Piece q) (pieceV0 q) := by
        have hqx : Continuous (fun r : K => r.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
        have hqy : Continuous (fun r : K => r.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
        have hvec : Continuous (fun r : K => (-I) ^ q.val * (⟨r.1.2.1 - cornerX q, r.1.2.2 - cornerY q⟩ : ℂ)) :=
          continuous_const.mul (continuous_mkC (hqx.sub continuous_const) (hqy.sub continuous_const))
        have hmaps : MapsTo (fun r : K => (-I) ^ q.val * (⟨r.1.2.1 - cornerX q, r.1.2.2 - cornerY q⟩ : ℂ))
            (pieceV0 q) {u : ℂ | 0 ≤ u.re ∧ 0 ≤ u.im} :=
          fun r hr => toV0Piece_in_Q1 hr.1
        exact continuousOn_const.mul (continuousOn_root5Q1.comp hvec.continuousOn hmaps)
      have hcw := hcont_q.continuousAt ((pieceV0_open q).mem_nhds hq)
      have hcongr : (toF ∘ mkX) =ᶠ[𝓝 p] toV0Piece q :=
        Filter.mem_of_superset ((pieceV0_open q).mem_nhds hq) fun r hr => htoF_on q r hr
      exact (hcw.congr hcongr.symm).continuousWithinAt
    continuousOn_invFun := continuousOn_invV0 }

lemma chartV0_mem_source : v0 ∈ chartV0.source :=
  ⟨0, by simp [Metric.mem_ball], by rw [invV0_eq_piece (q := 0) (by norm_num) (by simp [sector]), invV0Piece_zero]⟩

lemma chartV0_apply_v0 : chartV0 v0 = 0 := by
  have h : chartV0 (invV0 0) = 0 := chartV0.right_inv (by change (0 : ℂ) ∈ Metric.ball 0 (1 / 2); simp [Metric.mem_ball])
  rwa [invV0_eq_piece (q := 0) (by norm_num) (by simp [sector]), invV0Piece_zero] at h

-- ============================================================
-- Section 4E: Flatness of all charts and full TranslationAtlas
-- ============================================================

lemma chartV0_isFlat : IsFlatChart chartV0 5 := by
  intro p hp _
  have hmem : p ∈ ⋃ q : Fin 20, pieceV0 q := by rwa [← pieceV0_sat]
  obtain ⟨q, hq⟩ := mem_iUnion.mp hmem
  have hdist : ‖(⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ)‖ < 1 / 32 := hq.2
  let δ : ℝ := (1 / 32 - ‖(⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ)‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨δ, hδ, fun p' hp'i hdx hdy => ?_⟩
  have hp' : p' ∈ pieceV0 q := by
    refine ⟨hp'i.trans hq.1, ?_⟩
    have hsub : (⟨p'.1.2.1 - cornerX q, p'.1.2.2 - cornerY q⟩ : ℂ) =
        (⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ) + ⟨p'.1.2.1 - p.1.2.1, p'.1.2.2 - p.1.2.2⟩ := by
      apply Complex.ext <;> simp
    have hnorm_diff : ‖(⟨p'.1.2.1 - p.1.2.1, p'.1.2.2 - p.1.2.2⟩ : ℂ)‖ ≤ |p'.1.2.1 - p.1.2.1| + |p'.1.2.2 - p.1.2.2| := by
      have heq : (⟨p'.1.2.1 - p.1.2.1, p'.1.2.2 - p.1.2.2⟩ : ℂ) =
          ((p'.1.2.1 - p.1.2.1 : ℝ) : ℂ) + ((p'.1.2.2 - p.1.2.2 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [heq]
      calc ‖((p'.1.2.1 - p.1.2.1 : ℝ) : ℂ) + ((p'.1.2.2 - p.1.2.2 : ℝ) : ℂ) * I‖
          ≤ ‖((p'.1.2.1 - p.1.2.1 : ℝ) : ℂ)‖ + ‖((p'.1.2.2 - p.1.2.2 : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = |p'.1.2.1 - p.1.2.1| + |p'.1.2.2 - p.1.2.2| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hsub]
    calc ‖(⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ) + ⟨p'.1.2.1 - p.1.2.1, p'.1.2.2 - p.1.2.2⟩‖
        ≤ ‖(⟨p.1.2.1 - cornerX q, p.1.2.2 - cornerY q⟩ : ℂ)‖ + ‖(⟨p'.1.2.1 - p.1.2.1, p'.1.2.2 - p.1.2.2⟩ : ℂ)‖ := norm_add_le _ _
      _ < 1 / 32 := by dsimp [δ] at hdx hdy; linarith
  have hval : ∀ r ∈ pieceV0 q, (chartV0 (mkX r)) ^ 5 = ⟨r.1.2.1 - cornerX q, r.1.2.2 - cornerY q⟩ := by
    intro r hr
    have hr1 : chartV0 (invV0 (toV0Piece q r)) = toV0Piece q r :=
      chartV0.right_inv (by change toV0Piece q r ∈ Metric.ball 0 (1 / 2); rw [Metric.mem_ball, dist_zero_right]; exact toV0Piece_norm_lt hr)
    rw [invV0_toV0Piece hr] at hr1
    rw [hr1, toV0Piece_pow_five]
  rw [hval p' hp', hval p hq]
  apply Complex.ext <;> simp

-- Regular chart selection c0_raw for x ≠ v0, plus IsFlatChart for all 3 regular charts
private lemma chartInt_isFlat (i : Fin 5) (x0 y0 : ℝ)
    (hx0 : 0 < x0) (hxw : x0 < w i) (hy0 : 0 < y0) (hyh : y0 < h i) :
    IsFlatChart (chartInt i x0 y0 hx0 hxw hy0 hyh) 1 := by
  intro q hq _
  set ch := chartInt i x0 y0 hx0 hxw hy0 hyh
  have htarget := ch.map_source hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ch.open_target (ch (mkX q)) htarget
  -- Actually easier: use ch.symm directly!
  let z0 := ch (mkX q)
  have hz0 : ch.symm z0 = mkX q := ch.left_inv hq
  -- q is strictly inside rect i, so z0 = ⟨q.x - x0, q.y - y0⟩
  have hr : 0 < min (min x0 (w i - x0)) (min y0 (h i - y0)) := by
    simp only [lt_min_iff, sub_pos]; exact ⟨⟨hx0, by linarith⟩, ⟨hy0, by linarith⟩⟩
  have hq_mem : q.1.1 = i ∧ |q.1.2.1 - x0| < min (min x0 (w i - x0)) (min y0 (h i - y0)) ∧
      |q.1.2.2 - y0| < min (min x0 (w i - x0)) (min y0 (h i - y0)) := by
    rcases hq with ⟨q', hq', hqq'⟩
    have h1 : 0 < q'.1.2.1 ∧ q'.1.2.1 < w q'.1.1 ∧ 0 < q'.1.2.2 ∧ q'.1.2.2 < h q'.1.1 := by
      have ha := abs_lt.mp hq'.2.1; have hb := abs_lt.mp hq'.2.2
      have := min_le_left (min x0 (w i - x0)) (min y0 (h i - y0))
      have := min_le_right (min x0 (w i - x0)) (min y0 (h i - y0))
      have := min_le_left x0 (w i - x0); have := min_le_right x0 (w i - x0)
      have := min_le_left y0 (h i - y0); have := min_le_right y0 (h i - y0)
      rw [hq'.1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have heq := kRel_interior_eq h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 (mkX_eq_iff.mp hqq')
    rwa [← heq]
  have hz0_eq : z0 = ⟨q.1.2.1 - x0, q.1.2.2 - y0⟩ := by
    have hsymm : ch.symm ⟨q.1.2.1 - x0, q.1.2.2 - y0⟩ = mkX q := by
      change mkX _ = mkX q; congr 1; apply K_ext hq_mem.1.symm
      · dsimp; rw [add_sub_cancel]; exact clamp0_eq q.2.1 (by have := q.2.2.1; rw [hq_mem.1] at this; exact this)
      · dsimp; rw [add_sub_cancel]; exact clamp0_eq q.2.2.2.1 (by have := q.2.2.2.2; rw [hq_mem.1] at this; exact this)
    have h := ch.right_inv (show (⟨q.1.2.1 - x0, q.1.2.2 - y0⟩ : ℂ) ∈ ch.target from ⟨hq_mem.2.1, hq_mem.2.2⟩)
    dsimp [z0]; rw [← hsymm]; exact h
  let r := min (min x0 (w i - x0)) (min y0 (h i - y0))
  let δ := min (r - |q.1.2.1 - x0|) (r - |q.1.2.2 - y0|)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hq_mem.2.1) (sub_pos.mpr hq_mem.2.2)
  refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
  have hq'_t : (⟨q'.1.2.1 - x0, q'.1.2.2 - y0⟩ : ℂ) ∈ ch.target := by
    refine ⟨?_, ?_⟩
    · have : |q'.1.2.1 - x0| ≤ |q'.1.2.1 - q.1.2.1| + |q.1.2.1 - x0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (q'.1.2.1 - q.1.2.1) (q.1.2.1 - x0)
      linarith [min_le_left (r - |q.1.2.1 - x0|) (r - |q.1.2.2 - y0|)]
    · have : |q'.1.2.2 - y0| ≤ |q'.1.2.2 - q.1.2.2| + |q.1.2.2 - y0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (q'.1.2.2 - q.1.2.2) (q.1.2.2 - y0)
      linarith [min_le_right (r - |q.1.2.1 - x0|) (r - |q.1.2.2 - y0|)]
  have hsymm' : ch.symm ⟨q'.1.2.1 - x0, q'.1.2.2 - y0⟩ = mkX q' := by
    change mkX _ = mkX q'; congr 1; apply K_ext (hq'i.trans hq_mem.1).symm
    · dsimp; rw [add_sub_cancel]; exact clamp0_eq q'.2.1 (by have := q'.2.2.1; rw [hq'i.trans hq_mem.1] at this; exact this)
    · dsimp; rw [add_sub_cancel]; exact clamp0_eq q'.2.2.2.1 (by have := q'.2.2.2.2; rw [hq'i.trans hq_mem.1] at this; exact this)
  have hq'_eq : ch (mkX q') = ⟨q'.1.2.1 - x0, q'.1.2.2 - y0⟩ := by
    rw [← hsymm']; exact ch.right_inv hq'_t
  simp only [pow_one, hq'_eq, show ch (mkX q) = z0 from rfl, hz0_eq]
  apply Complex.ext <;> simp

private lemma chartVert_isFlat (i : Fin 5) (y0 : ℝ) (hy0 : 0 < y0) (hyh : y0 < h i) :
    IsFlatChart (chartVert i y0 hy0 hyh) 1 := by
  intro q hq _
  set ch := chartVert i y0 hy0 hyh
  let r := min (min y0 (h i - y0)) (min (w i / 2) (w (j i) / 2))
  have hr : 0 < r := by
    simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hy0, by linarith⟩, ⟨by linarith [w_pos i], by linarith [w_pos (j i)]⟩⟩
  have hr_wi : r ≤ w i / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_wj : r ≤ w (j i) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr_y0 : r ≤ y0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_hy : r ≤ h i - y0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hq_mem : (q.1.1 = i ∧ q.1.2.1 < r ∧ |q.1.2.2 - y0| < r) ∨
      (q.1.1 = j i ∧ w (j i) - r < q.1.2.1 ∧ |q.1.2.2 - y0| < r) := by
    -- Follows from hq ∈ ch.source and saturation!
    rcases hq with ⟨q', hq' | hq', hqq'⟩
    · have hrel := mkX_eq_iff.mp hqq'
      have hy_int : 0 < q'.1.2.2 ∧ q'.1.2.2 < h q'.1.1 := by
        have := abs_lt.mp hq'.2.2; rw [hq'.1]; exact ⟨by linarith, by linarith⟩
      rcases hrel with rfl | ⟨⟨_, hy | hy⟩, _⟩ | ⟨hx, _⟩ | ⟨_, hqi, hqx, hqy⟩ | ⟨hy, _⟩ | ⟨hy, _⟩
      · exact Or.inl hq'
      · linarith [hy_int.1]
      · linarith [hy_int.2]
      · rw [hq'.1] at hx; linarith [show q'.1.2.1 < r from hq'.2.1, hr_wi, w_pos i]
      · exact Or.inr ⟨by rw [hqi, hq'.1], by rw [hqx, hq'.1]; linarith [hr_wj, w_pos (j i)], by rw [hqy]; exact hq'.2.2⟩
      · linarith [hy_int.2]
      · linarith [hy_int.1]
    · have hrel := mkX_eq_iff.mp hqq'
      have hy_int : 0 < q'.1.2.2 ∧ q'.1.2.2 < h q'.1.1 := by
        have := abs_lt.mp hq'.2.2; rw [hq'.1, h_j]; exact ⟨by linarith, by linarith⟩
      rcases hrel with rfl | ⟨⟨_, hy | hy⟩, _⟩ | ⟨_, hqi, hqx, hqy⟩ | ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩
      · exact Or.inr hq'
      · linarith [hy_int.1]
      · linarith [hy_int.2]
      · exact Or.inl ⟨by rw [hqi, hq'.1, j_j], by rw [hqx]; linarith [show w (j i) - r < q'.1.2.1 from hq'.2.1, hr_wi, w_pos i, hr_wj, w_pos (j i)], by rw [hqy]; exact hq'.2.2⟩
      · linarith [show w (j i) - r < q'.1.2.1 from hq'.2.1, hr_wj, w_pos (j i)]
      · linarith [hy_int.2]
      · linarith [hy_int.1]
  rcases hq_mem with ⟨hqi, hqx, hqy⟩ | ⟨hqi, hqx, hqy⟩
  · let δ := min (r - q.1.2.1) (r - |q.1.2.2 - y0|)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hqx) (sub_pos.mpr hqy)
    have hval : ∀ p : K, p.1.1 = i → p.1.2.1 < r → |p.1.2.2 - y0| < r →
        ch (mkX p) = ⟨p.1.2.1, p.1.2.2 - y0⟩ := by
      intro p hpi hpx hpy
      have ht : (⟨p.1.2.1, p.1.2.2 - y0⟩ : ℂ) ∈ ch.target :=
        ⟨by change |p.1.2.1| < r; rw [abs_of_nonneg p.2.1]; exact hpx, hpy⟩
      have hsymm : ch.symm ⟨p.1.2.1, p.1.2.2 - y0⟩ = mkX p := by
        change (if 0 ≤ p.1.2.1 then _ else _) = mkX p
        rw [if_pos p.2.1]; congr 1; apply K_ext hpi.symm
        · exact clamp0_eq p.2.1 (by have := p.2.2.1; rw [hpi] at this; exact this)
        · dsimp; rw [add_sub_cancel]; exact clamp0_eq p.2.2.2.1 (by have := p.2.2.2.2; rw [hpi] at this; exact this)
      rw [← hsymm]; exact ch.right_inv ht
    refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
    have hqx' : q'.1.2.1 < r := by
      have := (abs_lt.mp hdx).2; linarith [min_le_left (r - q.1.2.1) (r - |q.1.2.2 - y0|)]
    have hqy' : |q'.1.2.2 - y0| < r := by
      have : |q'.1.2.2 - y0| ≤ |q'.1.2.2 - q.1.2.2| + |q.1.2.2 - y0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (q'.1.2.2 - q.1.2.2) (q.1.2.2 - y0)
      linarith [min_le_right (r - q.1.2.1) (r - |q.1.2.2 - y0|)]
    simp only [pow_one, hval q' (hq'i.trans hqi) hqx' hqy', hval q hqi hqx hqy]
    apply Complex.ext <;> simp
  · let δ := min (q.1.2.1 - (w (j i) - r)) (r - |q.1.2.2 - y0|)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hqx) (sub_pos.mpr hqy)
    have hval : ∀ p : K, p.1.1 = j i → w (j i) - r < p.1.2.1 → |p.1.2.2 - y0| < r →
        ch (mkX p) = ⟨p.1.2.1 - w (j i), p.1.2.2 - y0⟩ := by
      intro p hpi hpx hpy
      have hpw : p.1.2.1 ≤ w (j i) := by have := p.2.2.1; rw [hpi] at this; exact this
      have ht : (⟨p.1.2.1 - w (j i), p.1.2.2 - y0⟩ : ℂ) ∈ ch.target :=
        ⟨by change |p.1.2.1 - w (j i)| < r; rw [abs_lt]; exact ⟨by linarith, by linarith [hr_wj, w_pos (j i)]⟩, hpy⟩
      have hsymm : ch.symm ⟨p.1.2.1 - w (j i), p.1.2.2 - y0⟩ = mkX p := by
        change (if 0 ≤ p.1.2.1 - w (j i) then _ else _) = mkX p
        split_ifs with h0
        · have hpeq : p.1.2.1 = w (j i) := by linarith
          have hc1 : clamp0 (w i) (p.1.2.1 - w (j i)) = 0 := by rw [hpeq, sub_self]; exact clamp0_eq le_rfl (w_pos i).le
          have hc2 : clamp0 (h i) (y0 + (p.1.2.2 - y0)) = p.1.2.2 := by
            rw [add_sub_cancel]; exact clamp0_eq p.2.2.2.1 (by have := p.2.2.2.2; rw [hpi, h_j] at this; exact this)
          rw [mkX_eq_iff]
          exact kRel_symm (Or.inr (Or.inr (Or.inl ⟨by rw [hpi]; exact hpeq, by rw [hpi, j_j], hc1, hc2⟩)))
        · congr 1; apply K_ext hpi.symm
          · dsimp; rw [add_sub_cancel]; exact clamp0_eq p.2.1 hpw
          · dsimp; rw [add_sub_cancel]; exact clamp0_eq p.2.2.2.1 (by have := p.2.2.2.2; rw [hpi] at this; exact this)
      rw [← hsymm]; exact ch.right_inv ht
    refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
    have hqx' : w (j i) - r < q'.1.2.1 := by
      have := (abs_lt.mp hdx).1; linarith [min_le_left (q.1.2.1 - (w (j i) - r)) (r - |q.1.2.2 - y0|)]
    have hqy' : |q'.1.2.2 - y0| < r := by
      have : |q'.1.2.2 - y0| ≤ |q'.1.2.2 - q.1.2.2| + |q.1.2.2 - y0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (q'.1.2.2 - q.1.2.2) (q.1.2.2 - y0)
      linarith [min_le_right (q.1.2.1 - (w (j i) - r)) (r - |q.1.2.2 - y0|)]
    simp only [pow_one, hval q' (hq'i.trans hqi) hqx' hqy', hval q hqi hqx hqy]
    apply Complex.ext <;> simp

private lemma chartHoriz_isFlat (i : Fin 5) (x0 : ℝ) (hx0 : 0 < x0) (hxw : x0 < w i) :
    IsFlatChart (chartHoriz i x0 hx0 hxw) 1 := by
  intro q hq _
  set ch := chartHoriz i x0 hx0 hxw
  let r := min (min x0 (w i - x0)) (min (h i / 2) (h (kv i) / 2))
  have hr : 0 < r := by
    simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hx0, by linarith⟩, ⟨by linarith [h_pos i], by linarith [h_pos (kv i)]⟩⟩
  have hr_hi : r ≤ h i / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_hk : r ≤ h (kv i) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr_x0 : r ≤ x0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_wx : r ≤ w i - x0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hq_mem : (q.1.1 = i ∧ |q.1.2.1 - x0| < r ∧ q.1.2.2 < r) ∨
      (q.1.1 = kv i ∧ |q.1.2.1 - x0| < r ∧ h (kv i) - r < q.1.2.2) := by
    rcases hq with ⟨q', hq' | hq', hqq'⟩
    · have hrel := mkX_eq_iff.mp hqq'
      have hx_int : 0 < q'.1.2.1 ∧ q'.1.2.1 < w q'.1.1 := by
        have := abs_lt.mp hq'.2.1; rw [hq'.1]; exact ⟨by linarith, by linarith⟩
      rcases hrel with rfl | ⟨⟨hx | hx, _⟩, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨_, hqi, hqy, hqx⟩
      · exact Or.inl hq'
      · linarith [hx_int.1]
      · linarith [hx_int.2]
      · linarith [hx_int.2]
      · linarith [hx_int.1]
      · rw [hq'.1] at hy; linarith [show q'.1.2.2 < r from hq'.2.2, hr_hi, h_pos i]
      · exact Or.inr ⟨by rw [hqi, hq'.1], by rw [hqx]; exact hq'.2.1, by rw [hqy, hq'.1]; linarith [hr_hk, h_pos (kv i)]⟩
    · have hrel := mkX_eq_iff.mp hqq'
      have hx_int : 0 < q'.1.2.1 ∧ q'.1.2.1 < w q'.1.1 := by
        have := abs_lt.mp hq'.2.1; rw [hq'.1, w_kv]; exact ⟨by linarith, by linarith⟩
      rcases hrel with rfl | ⟨⟨hx | hx, _⟩, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, hqi, hqy, hqx⟩ | ⟨hy, _⟩
      · exact Or.inr hq'
      · linarith [hx_int.1]
      · linarith [hx_int.2]
      · linarith [hx_int.2]
      · linarith [hx_int.1]
      · exact Or.inl ⟨by rw [hqi, hq'.1, kv_kv], by rw [hqx]; exact hq'.2.1, by rw [hqy]; linarith [show h (kv i) - r < q'.1.2.2 from hq'.2.2, hr_hi, h_pos i, hr_hk, h_pos (kv i)]⟩
      · linarith [show h (kv i) - r < q'.1.2.2 from hq'.2.2, hr_hk, h_pos (kv i)]
  rcases hq_mem with ⟨hqi, hqx, hqy⟩ | ⟨hqi, hqx, hqy⟩
  · let δ := min (r - |q.1.2.1 - x0|) (r - q.1.2.2)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hqx) (sub_pos.mpr hqy)
    have hval : ∀ p : K, p.1.1 = i → |p.1.2.1 - x0| < r → p.1.2.2 < r →
        ch (mkX p) = ⟨p.1.2.1 - x0, p.1.2.2⟩ := by
      intro p hpi hpx hpy
      have ht : (⟨p.1.2.1 - x0, p.1.2.2⟩ : ℂ) ∈ ch.target :=
        ⟨hpx, by change |p.1.2.2| < r; rw [abs_of_nonneg p.2.2.2.1]; exact hpy⟩
      have hsymm : ch.symm ⟨p.1.2.1 - x0, p.1.2.2⟩ = mkX p := by
        change (if 0 ≤ p.1.2.2 then _ else _) = mkX p
        rw [if_pos p.2.2.2.1]; congr 1; apply K_ext hpi.symm
        · dsimp; rw [add_sub_cancel]; exact clamp0_eq p.2.1 (by have := p.2.2.1; rw [hpi] at this; exact this)
        · exact clamp0_eq p.2.2.2.1 (by have := p.2.2.2.2; rw [hpi] at this; exact this)
      rw [← hsymm]; exact ch.right_inv ht
    refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
    have hqx' : |q'.1.2.1 - x0| < r := by
      have : |q'.1.2.1 - x0| ≤ |q'.1.2.1 - q.1.2.1| + |q.1.2.1 - x0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (q'.1.2.1 - q.1.2.1) (q.1.2.1 - x0)
      linarith [min_le_left (r - |q.1.2.1 - x0|) (r - q.1.2.2)]
    have hqy' : q'.1.2.2 < r := by
      have := (abs_lt.mp hdy).2; linarith [min_le_right (r - |q.1.2.1 - x0|) (r - q.1.2.2)]
    simp only [pow_one, hval q' (hq'i.trans hqi) hqx' hqy', hval q hqi hqx hqy]
    apply Complex.ext <;> simp
  · let δ := min (r - |q.1.2.1 - x0|) (q.1.2.2 - (h (kv i) - r))
    have hδ : 0 < δ := lt_min (sub_pos.mpr hqx) (sub_pos.mpr hqy)
    have hval : ∀ p : K, p.1.1 = kv i → |p.1.2.1 - x0| < r → h (kv i) - r < p.1.2.2 →
        ch (mkX p) = ⟨p.1.2.1 - x0, p.1.2.2 - h (kv i)⟩ := by
      intro p hpi hpx hpy
      have hph : p.1.2.2 ≤ h (kv i) := by have := p.2.2.2.2; rw [hpi] at this; exact this
      have ht : (⟨p.1.2.1 - x0, p.1.2.2 - h (kv i)⟩ : ℂ) ∈ ch.target :=
        ⟨hpx, by change |p.1.2.2 - h (kv i)| < r; rw [abs_lt]; exact ⟨by linarith, by linarith [hr_hk, h_pos (kv i)]⟩⟩
      have hsymm : ch.symm ⟨p.1.2.1 - x0, p.1.2.2 - h (kv i)⟩ = mkX p := by
        change (if 0 ≤ p.1.2.2 - h (kv i) then _ else _) = mkX p
        split_ifs with h0
        · have hpeq : p.1.2.2 = h (kv i) := by linarith
          have hc1 : clamp0 (w i) (x0 + (p.1.2.1 - x0)) = p.1.2.1 := by
            rw [add_sub_cancel]; exact clamp0_eq p.2.1 (by have := p.2.2.1; rw [hpi, w_kv] at this; exact this)
          have hc2 : clamp0 (h i) (p.1.2.2 - h (kv i)) = 0 := by rw [hpeq, sub_self]; exact clamp0_eq le_rfl (h_pos i).le
          rw [mkX_eq_iff]
          exact kRel_symm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hpi]; exact hpeq, by rw [hpi, kv_kv], hc2, hc1⟩)))))
        · congr 1; apply K_ext hpi.symm
          · dsimp; rw [add_sub_cancel]; exact clamp0_eq p.2.1 (by have := p.2.2.1; rw [hpi] at this; exact this)
          · dsimp; rw [add_sub_cancel]; exact clamp0_eq p.2.2.2.1 hph
      rw [← hsymm]; exact ch.right_inv ht
    refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
    have hqx' : |q'.1.2.1 - x0| < r := by
      have : |q'.1.2.1 - x0| ≤ |q'.1.2.1 - q.1.2.1| + |q.1.2.1 - x0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (q'.1.2.1 - q.1.2.1) (q.1.2.1 - x0)
      linarith [min_le_left (r - |q.1.2.1 - x0|) (q.1.2.2 - (h (kv i) - r))]
    have hqy' : h (kv i) - r < q'.1.2.2 := by
      have := (abs_lt.mp hdy).1; linarith [min_le_right (r - |q.1.2.1 - x0|) (q.1.2.2 - (h (kv i) - r))]
    simp only [pow_one, hval q' (hq'i.trans hqi) hqx' hqy', hval q hqi hqx hqy]
    apply Complex.ext <;> simp

-- Assemble the unmarked atlas c0 and degree e0
open Classical in
noncomputable def e0 (x : X) : ℕ := if x = v0 then 5 else 1

private noncomputable def chartOfD (p : Fin 5 × ℝ × ℝ) (hp : inD p) : OpenPartialHomeomorph X ℂ :=
  if hx : p.2.1 = 0 then
    chartVert p.1 p.2.2 (lt_of_le_of_ne hp.2.2.1 (Ne.symm (hp.2.2.2.2.resolve_left (not_not.mpr hx)))) hp.2.2.2.1
  else if hy : p.2.2 = 0 then
    chartHoriz p.1 p.2.1 (lt_of_le_of_ne hp.1 (Ne.symm hx)) hp.2.1
  else
    chartInt p.1 p.2.1 p.2.2
      (lt_of_le_of_ne hp.1 (Ne.symm hx)) hp.2.1
      (lt_of_le_of_ne hp.2.2.1 (Ne.symm hy)) hp.2.2.2.1

open Classical in
noncomputable def c0 (x : X) : OpenPartialHomeomorph X ℂ :=
  if hx : x = v0 then chartV0
  else
    let h := exists_inD_rep hx
    chartOfD (Classical.choose h) (Classical.choose (Classical.choose_spec h))

lemma c0_v0 : c0 v0 = chartV0 := by classical exact dif_pos rfl

lemma c0_self (x : X) : x ∈ (c0 x).source ∧ c0 x x = 0 := by
  classical
  by_cases hx : x = v0
  · subst hx; rw [c0_v0]; exact ⟨chartV0_mem_source, chartV0_apply_v0⟩
  · have hc0x : c0 x = chartOfD (Classical.choose (exists_inD_rep hx))
        (Classical.choose (Classical.choose_spec (exists_inD_rep hx))) := by
      unfold c0; rw [dif_neg hx]
    rw [hc0x]
    set p := Classical.choose (exists_inD_rep hx)
    set hp := Classical.choose (Classical.choose_spec (exists_inD_rep hx))
    have hpx : mkX (mkD p hp) = x := Classical.choose_spec (Classical.choose_spec (exists_inD_rep hx))
    suffices h : mkX (mkD p hp) ∈ (chartOfD p hp).source ∧ (chartOfD p hp) (mkX (mkD p hp)) = 0 by
      rwa [hpx] at h
    unfold chartOfD
    split_ifs with hx0 hy0
    · have hy_pos : 0 < p.2.2 := lt_of_le_of_ne hp.2.2.1 (Ne.symm (hp.2.2.2.2.resolve_left (not_not.mpr hx0)))
      have hr : 0 < min (min p.2.2 (h p.1 - p.2.2)) (min (w p.1 / 2) (w (j p.1) / 2)) := by
        simp only [lt_min_iff, sub_pos]; exact ⟨⟨hy_pos, by linarith [hp.2.2.2.1]⟩, ⟨by linarith [w_pos p.1], by linarith [w_pos (j p.1)]⟩⟩
      have hsymm : (chartVert p.1 p.2.2 hy_pos hp.2.2.2.1).symm 0 = mkX (mkD p hp) := by
        change (if (0 : ℝ) ≤ 0 then _ else _) = mkX (mkD p hp)
        rw [if_pos le_rfl]; congr 1; refine K_ext rfl ?_ ?_
        · simp [hx0, clamp0_eq le_rfl (w_pos p.1).le]
        · simp only [Complex.zero_im, add_zero]; exact clamp0_eq hp.2.2.1 hp.2.2.2.1.le
      have h0t : (0 : ℂ) ∈ (chartVert p.1 p.2.2 hy_pos hp.2.2.2.1).target :=
        ⟨by simpa using hr, by simpa using hr⟩
      exact ⟨hsymm ▸ (chartVert p.1 p.2.2 hy_pos hp.2.2.2.1).map_target h0t,
        by rw [← hsymm]; exact (chartVert p.1 p.2.2 hy_pos hp.2.2.2.1).right_inv h0t⟩
    · have hx_pos : 0 < p.2.1 := lt_of_le_of_ne hp.1 (Ne.symm hx0)
      have hr : 0 < min (min p.2.1 (w p.1 - p.2.1)) (min (h p.1 / 2) (h (kv p.1) / 2)) := by
        simp only [lt_min_iff, sub_pos]; exact ⟨⟨hx_pos, by linarith [hp.2.1]⟩, ⟨by linarith [h_pos p.1], by linarith [h_pos (kv p.1)]⟩⟩
      have hsymm : (chartHoriz p.1 p.2.1 hx_pos hp.2.1).symm 0 = mkX (mkD p hp) := by
        change (if (0 : ℝ) ≤ 0 then _ else _) = mkX (mkD p hp)
        rw [if_pos le_rfl]; congr 1; refine K_ext rfl ?_ ?_
        · simp only [Complex.zero_re, add_zero]; exact clamp0_eq hp.1 hp.2.1.le
        · simp [hy0, clamp0_eq le_rfl (h_pos p.1).le]
      have h0t : (0 : ℂ) ∈ (chartHoriz p.1 p.2.1 hx_pos hp.2.1).target :=
        ⟨by simpa using hr, by simpa using hr⟩
      exact ⟨hsymm ▸ (chartHoriz p.1 p.2.1 hx_pos hp.2.1).map_target h0t,
        by rw [← hsymm]; exact (chartHoriz p.1 p.2.1 hx_pos hp.2.1).right_inv h0t⟩
    · have hx_pos : 0 < p.2.1 := lt_of_le_of_ne hp.1 (Ne.symm hx0)
      have hy_pos : 0 < p.2.2 := lt_of_le_of_ne hp.2.2.1 (Ne.symm hy0)
      have hr : 0 < min (min p.2.1 (w p.1 - p.2.1)) (min p.2.2 (h p.1 - p.2.2)) := by
        simp only [lt_min_iff, sub_pos]; exact ⟨⟨hx_pos, by linarith [hp.2.1]⟩, ⟨hy_pos, by linarith [hp.2.2.2.1]⟩⟩
      have hsymm : (chartInt p.1 p.2.1 p.2.2 hx_pos hp.2.1 hy_pos hp.2.2.2.1).symm 0 = mkX (mkD p hp) := by
        change mkX _ = mkX (mkD p hp); congr 1; refine K_ext rfl ?_ ?_
        · simp only [Complex.zero_re, add_zero]; exact clamp0_eq hp.1 hp.2.1.le
        · simp only [Complex.zero_im, add_zero]; exact clamp0_eq hp.2.2.1 hp.2.2.2.1.le
      have h0t : (0 : ℂ) ∈ (chartInt p.1 p.2.1 p.2.2 hx_pos hp.2.1 hy_pos hp.2.2.2.1).target :=
        ⟨by simpa using hr, by simpa using hr⟩
      exact ⟨hsymm ▸ (chartInt p.1 p.2.1 p.2.2 hx_pos hp.2.1 hy_pos hp.2.2.2.1).map_target h0t,
        by rw [← hsymm]; exact (chartInt p.1 p.2.1 p.2.2 hx_pos hp.2.1 hy_pos hp.2.2.2.1).right_inv h0t⟩

lemma c0_isFlat (x : X) : IsFlatChart (c0 x) (e0 x) := by
  classical
  by_cases hx : x = v0
  · subst hx; simp only [c0_v0, e0, if_true]; exact chartV0_isFlat
  · simp only [c0, e0, dif_neg hx, if_neg hx]
    unfold chartOfD; split_ifs
    · exact chartVert_isFlat _ _ _ _
    · exact chartHoriz_isFlat _ _ _ _
    · exact chartInt_isFlat _ _ _ _ _ _ _

lemma c0_compat (x y : X) (hy : y ∈ (c0 x).source) (hyv : y ≠ v0) :
    ∀ᶠ z in 𝓝 y, (c0 x z) ^ e0 x = c0 y z + (c0 x y) ^ e0 x := by
  classical
  have hflat := c0_isFlat x
  have hc0y : c0 y = chartOfD (Classical.choose (exists_inD_rep hyv))
      (Classical.choose (Classical.choose_spec (exists_inD_rep hyv))) := by
    unfold c0; rw [dif_neg hyv]
  rw [hc0y]
  set p := Classical.choose (exists_inD_rep hyv)
  set hp := Classical.choose (Classical.choose_spec (exists_inD_rep hyv))
  have hpx : mkX (mkD p hp) = y := Classical.choose_spec (Classical.choose_spec (exists_inD_rep hyv))
  have hnhds : ∀ᶠ z in 𝓝 y, z ∈ (chartOfD p hp).source ∧
      (c0 x z) ^ e0 x = (chartOfD p hp) z + (c0 x y) ^ e0 x := by
    have hself := c0_self y
    rw [hc0y] at hself
    set cy := chartOfD p hp
    have hmap : Tendsto cy (𝓝 y) (𝓝 0) := by
      have hc : Tendsto cy (𝓝 y) (𝓝 (cy y)) := (cy.continuousOn_toFun.continuousAt (cy.open_source.mem_nhds hself.1)).tendsto
      rwa [hself.2] at hc
    -- It suffices to find δ > 0 so that for |ζ.re| < δ, |ζ.im| < δ, ζ ∈ cy.target and
    -- (c0 x (cy.symm ζ)) ^ e0 x = ζ + (c0 x y) ^ e0 x!
    have hmain : ∃ δ > 0, ∀ ζ : ℂ, |ζ.re| < δ → |ζ.im| < δ →
        ζ ∈ cy.target ∧ (c0 x (cy.symm ζ)) ^ e0 x = ζ + (c0 x y) ^ e0 x := by
      unfold cy chartOfD at *
      split_ifs with hx0 hy0
      · have hy_pos : 0 < p.2.2 := lt_of_le_of_ne hp.2.2.1 (Ne.symm (hp.2.2.2.2.resolve_left (not_not.mpr hx0)))
        set q1 : K := mkD p hp
        set q2 : K := ⟨(j p.1, w (j p.1), p.2.2), (w_pos _).le, le_rfl, hp.2.2.1, by rw [h_j]; exact hp.2.2.2.1.le⟩
        have hq1y : mkX q1 = y := hpx
        have hq2y : mkX q2 = y := by
          rw [← hpx, mkX_eq_iff]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, (j_j p.1).symm, hx0, rfl⟩))
        obtain ⟨δ1, hδ1, hf1⟩ := hflat q1 (hq1y.symm ▸ hy) (mkD_not_corner hp)
        obtain ⟨δ2, hδ2, hf2⟩ := hflat q2 (hq2y.symm ▸ hy) (fun hc => mkD_not_corner hp ((kRel_isCorner_iff (mkX_eq_iff.mp (hq2y.trans hq1y.symm))).mp hc))
        let r := min (min p.2.2 (h p.1 - p.2.2)) (min (w p.1 / 2) (w (j p.1) / 2))
        have hr : 0 < r := by simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hy_pos, by linarith [hp.2.2.2.1]⟩, ⟨by linarith [w_pos p.1], by linarith [w_pos (j p.1)]⟩⟩
        let δ := min r (min δ1 δ2)
        have hδ : 0 < δ := lt_min hr (lt_min hδ1 hδ2)
        refine ⟨δ, hδ, fun ζ hre him => ?_⟩
        have hre_r : |ζ.re| < r := lt_of_lt_of_le hre (min_le_left _ _)
        have him_r : |ζ.im| < r := lt_of_lt_of_le him (min_le_left _ _)
        refine ⟨⟨hre_r, him_r⟩, ?_⟩
        have hr_y0 : r ≤ p.2.2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hr_hy : r ≤ h p.1 - p.2.2 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hr_wi : r ≤ w p.1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr_wj : r ≤ w (j p.1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        rw [abs_lt] at hre_r him_r
        change (c0 x (if 0 ≤ ζ.re then _ else _)) ^ e0 x = ζ + (c0 x y) ^ e0 x
        split_ifs with hζ
        · have hc1 : clamp0 (w p.1) ζ.re = ζ.re := clamp0_eq hζ (by linarith [w_pos p.1])
          have hc2 : clamp0 (h p.1) (p.2.2 + ζ.im) = p.2.2 + ζ.im := clamp0_eq (by linarith) (by linarith)
          have h := hf1 ⟨(p.1, clamp0 (w p.1) ζ.re, clamp0 (h p.1) (p.2.2 + ζ.im)),
            (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
            (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
            (by simp [q1, mkD, hx0, hc1]; exact lt_of_lt_of_le hre (le_trans (min_le_right _ _) (min_le_left _ _)))
            (by simp [q1, mkD, hc2]; exact lt_of_lt_of_le him (le_trans (min_le_right _ _) (min_le_left _ _)))
          rw [h, hq1y, add_comm]; congr 1; apply Complex.ext <;> simp [q1, mkD, hx0, hc1, hc2]
        · push Not at hζ
          have hc1 : clamp0 (w (j p.1)) (w (j p.1) + ζ.re) = w (j p.1) + ζ.re := clamp0_eq (by linarith [w_pos (j p.1)]) (by linarith)
          have hc2 : clamp0 (h (j p.1)) (p.2.2 + ζ.im) = p.2.2 + ζ.im := clamp0_eq (by linarith) (by rw [h_j]; linarith)
          have h := hf2 ⟨(j p.1, clamp0 (w (j p.1)) (w (j p.1) + ζ.re), clamp0 (h (j p.1)) (p.2.2 + ζ.im)),
            (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
            (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
            (by simp [q2, hc1]; exact lt_of_lt_of_le hre (le_trans (min_le_right _ _) (min_le_right _ _)))
            (by simp [q2, hc2]; exact lt_of_lt_of_le him (le_trans (min_le_right _ _) (min_le_right _ _)))
          rw [h, hq2y, add_comm]; congr 1; apply Complex.ext <;> simp [q2, hc1, hc2]
      · have hx_pos : 0 < p.2.1 := lt_of_le_of_ne hp.1 (Ne.symm hx0)
        set q1 : K := mkD p hp
        set q2 : K := ⟨(kv p.1, p.2.1, h (kv p.1)), hp.1, by rw [w_kv]; exact hp.2.1.le, (h_pos _).le, le_rfl⟩
        have hq1y : mkX q1 = y := hpx
        have hq2y : mkX q2 = y := by
          rw [← hpx, mkX_eq_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (kv_kv p.1).symm, hy0, rfl⟩))))
        obtain ⟨δ1, hδ1, hf1⟩ := hflat q1 (hq1y.symm ▸ hy) (mkD_not_corner hp)
        obtain ⟨δ2, hδ2, hf2⟩ := hflat q2 (hq2y.symm ▸ hy) (fun hc => mkD_not_corner hp ((kRel_isCorner_iff (mkX_eq_iff.mp (hq2y.trans hq1y.symm))).mp hc))
        let r := min (min p.2.1 (w p.1 - p.2.1)) (min (h p.1 / 2) (h (kv p.1) / 2))
        have hr : 0 < r := by simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hx_pos, by linarith [hp.2.1]⟩, ⟨by linarith [h_pos p.1], by linarith [h_pos (kv p.1)]⟩⟩
        let δ := min r (min δ1 δ2)
        have hδ : 0 < δ := lt_min hr (lt_min hδ1 hδ2)
        refine ⟨δ, hδ, fun ζ hre him => ?_⟩
        have hre_r : |ζ.re| < r := lt_of_lt_of_le hre (min_le_left _ _)
        have him_r : |ζ.im| < r := lt_of_lt_of_le him (min_le_left _ _)
        refine ⟨⟨hre_r, him_r⟩, ?_⟩
        have hr_x0 : r ≤ p.2.1 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hr_wx : r ≤ w p.1 - p.2.1 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hr_hi : r ≤ h p.1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr_hk : r ≤ h (kv p.1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        rw [abs_lt] at hre_r him_r
        change (c0 x (if 0 ≤ ζ.im then _ else _)) ^ e0 x = ζ + (c0 x y) ^ e0 x
        split_ifs with hζ
        · have hc1 : clamp0 (w p.1) (p.2.1 + ζ.re) = p.2.1 + ζ.re := clamp0_eq (by linarith) (by linarith)
          have hc2 : clamp0 (h p.1) ζ.im = ζ.im := clamp0_eq hζ (by linarith [h_pos p.1])
          have h := hf1 ⟨(p.1, clamp0 (w p.1) (p.2.1 + ζ.re), clamp0 (h p.1) ζ.im),
            (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
            (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
            (by simp [q1, mkD, hc1]; exact lt_of_lt_of_le hre (le_trans (min_le_right _ _) (min_le_left _ _)))
            (by simp [q1, mkD, hy0, hc2]; exact lt_of_lt_of_le him (le_trans (min_le_right _ _) (min_le_left _ _)))
          rw [h, hq1y, add_comm]; congr 1; apply Complex.ext <;> simp [q1, mkD, hy0, hc1, hc2]
        · push Not at hζ
          have hc1 : clamp0 (w (kv p.1)) (p.2.1 + ζ.re) = p.2.1 + ζ.re := clamp0_eq (by linarith) (by rw [w_kv]; linarith)
          have hc2 : clamp0 (h (kv p.1)) (h (kv p.1) + ζ.im) = h (kv p.1) + ζ.im := clamp0_eq (by linarith [h_pos (kv p.1)]) (by linarith)
          have h := hf2 ⟨(kv p.1, clamp0 (w (kv p.1)) (p.2.1 + ζ.re), clamp0 (h (kv p.1)) (h (kv p.1) + ζ.im)),
            (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
            (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
            (by simp [q2, hc1]; exact lt_of_lt_of_le hre (le_trans (min_le_right _ _) (min_le_right _ _)))
            (by simp [q2, hc2]; exact lt_of_lt_of_le him (le_trans (min_le_right _ _) (min_le_right _ _)))
          rw [h, hq2y, add_comm]; congr 1; apply Complex.ext <;> simp [q2, hc1, hc2]
      · have hx_pos : 0 < p.2.1 := lt_of_le_of_ne hp.1 (Ne.symm hx0)
        have hy_pos : 0 < p.2.2 := lt_of_le_of_ne hp.2.2.1 (Ne.symm hy0)
        set q1 : K := mkD p hp
        obtain ⟨δ1, hδ1, hf1⟩ := hflat q1 (hpx.symm ▸ hy) (mkD_not_corner hp)
        let r := min (min p.2.1 (w p.1 - p.2.1)) (min p.2.2 (h p.1 - p.2.2))
        have hr : 0 < r := by simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hx_pos, by linarith [hp.2.1]⟩, ⟨hy_pos, by linarith [hp.2.2.2.1]⟩⟩
        let δ := min r δ1
        have hδ : 0 < δ := lt_min hr hδ1
        refine ⟨δ, hδ, fun ζ hre him => ?_⟩
        have hre_r : |ζ.re| < r := lt_of_lt_of_le hre (min_le_left _ _)
        have him_r : |ζ.im| < r := lt_of_lt_of_le him (min_le_left _ _)
        refine ⟨⟨hre_r, him_r⟩, ?_⟩
        have hr_x0 : r ≤ p.2.1 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hr_wx : r ≤ w p.1 - p.2.1 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hr_y0 : r ≤ p.2.2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr_hy : r ≤ h p.1 - p.2.2 := le_trans (min_le_right _ _) (min_le_right _ _)
        rw [abs_lt] at hre_r him_r
        have hc1 : clamp0 (w p.1) (p.2.1 + ζ.re) = p.2.1 + ζ.re := clamp0_eq (by linarith) (by linarith)
        have hc2 : clamp0 (h p.1) (p.2.2 + ζ.im) = p.2.2 + ζ.im := clamp0_eq (by linarith) (by linarith)
        have h := hf1 ⟨(p.1, clamp0 (w p.1) (p.2.1 + ζ.re), clamp0 (h p.1) (p.2.2 + ζ.im)),
          (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
          (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
          (by simp [q1, mkD, hc1]; exact lt_of_lt_of_le hre (min_le_right _ _))
          (by simp [q1, mkD, hc2]; exact lt_of_lt_of_le him (min_le_right _ _))
        change (c0 x (mkX _)) ^ e0 x = ζ + (c0 x y) ^ e0 x
        rw [h, hpx, add_comm]; congr 1; apply Complex.ext <;> simp [q1, mkD, hc1, hc2]
    obtain ⟨δ, hδ, hmain⟩ := hmain
    have hopen : IsOpen {ζ : ℂ | |ζ.re| < δ ∧ |ζ.im| < δ} :=
      (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
    have h0mem : (0 : ℂ) ∈ {ζ : ℂ | |ζ.re| < δ ∧ |ζ.im| < δ} := by simp [hδ]
    filter_upwards [cy.open_source.mem_nhds hself.1, hmap.eventually (hopen.mem_nhds h0mem)] with z hz1 hz2
    refine ⟨hz1, ?_⟩
    have h := (hmain (cy z) hz2.1 hz2.2).2
    rwa [cy.left_inv hz1] at h
  filter_upwards [hnhds] with z hz
  exact hz.2

-- Given any finite set S containing v0 with Sᶜ nonempty, build the restricted TranslationAtlas
noncomputable def cOfS (S : Set X) (hS : S.Finite) (x : X) : OpenPartialHomeomorph X ℂ :=
  restrOpenChart (c0 x) ((S \ {x})ᶜ) (hS.diff.isClosed.isOpen_compl)

lemma cOfS_apply (S : Set X) (hS : S.Finite) (x z : X) : cOfS S hS x z = c0 x z := rfl

lemma translationAtlas_cOfS (S : Set X) (hS : S.Finite) (hv0 : v0 ∈ S) (hcomp : (Sᶜ : Set X).Nonempty) :
    TranslationAtlas S e0 (cOfS S hS) := by
  classical
  refine ⟨hS, hcomp, ?_, ?_, ?_⟩
  · intro x; unfold e0; split_ifs with hx
    · exact ⟨by norm_num, fun hns => absurd (hx ▸ hv0) hns⟩
    · exact ⟨by norm_num, fun _ => rfl⟩
  · intro x
    refine ⟨⟨(c0_self x).1, fun h => h.2 rfl⟩, (c0_self x).2, fun y hy hyS => ?_⟩
    by_contra hne
    exact hy.2 ⟨hyS, hne⟩
  · intro x y hy hyS
    have hyv : y ≠ v0 := fun h => hyS (h ▸ hv0)
    exact c0_compat x y hy.1 hyv

-- ============================================================
-- Section 5: Affine homeomorphisms R_hom, T_hom, F_hom, and shears
-- ============================================================

noncomputable def Rmap : Fin 5 × ℝ × ℝ → Fin 5 × ℝ × ℝ := fun (i, x, y) =>
  if y = 0 then (j (4 - i), 0, x) else (4 - i, h i - y, x)

noncomputable def Tmap : Fin 5 × ℝ × ℝ → Fin 5 × ℝ × ℝ := fun (i, x, y) =>
  let z := x + l * y
  if z < w i then (i, z, y) else
  if z < l * h i then (j i, z - w i, y) else (i, z - l * h i, y)

noncomputable def Fmap : Fin 6 → (Fin 5 × ℝ × ℝ → Fin 5 × ℝ × ℝ) :=
  fun k => (Tmap ∘ Rmap)^[k.val + 1] ∘ Rmap^[3]

lemma actPlane_add (A : Mat) (u v : ℂ) :
    actPlane A (u + v) = actPlane A u + actPlane A v := by
  apply Complex.ext <;> simp [actPlane] <;> ring

lemma actPlane_sub (A : Mat) (u v : ℂ) :
    actPlane A (u - v) = actPlane A u - actPlane A v := by
  apply Complex.ext <;> simp [actPlane] <;> ring

lemma actPlane_smul_real (A : Mat) (t : ℝ) (u : ℂ) :
    actPlane A ((t : ℂ) * u) = (t : ℂ) * actPlane A u := by
  apply Complex.ext <;> simp [actPlane] <;> ring

lemma actPlane_one (z : ℂ) : actPlane (1 : Mat) z = z := by
  apply Complex.ext <;> simp [actPlane]

lemma actPlane_mul (A B : Mat) (z : ℂ) : actPlane (A * B) z = actPlane A (actPlane B z) := by
  apply Complex.ext <;> simp [actPlane, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma actPlane_J (z : ℂ) : actPlane J z = ⟨-z.im, z.re⟩ := by
  apply Complex.ext <;> simp [actPlane, J]

lemma actPlane_Tmat (z : ℂ) : actPlane Tmat z = ⟨z.re + l * z.im, z.im⟩ := by
  apply Complex.ext <;> simp [actPlane, Tmat]

lemma J_det : J.det = 1 := by simp [J, Matrix.det_fin_two]
lemma Tmat_det : Tmat.det = 1 := by simp [Tmat, Matrix.det_fin_two]

lemma J_sq : J * J = -1 := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

lemma J_pow_four : J ^ 4 = 1 := by
  have h : J ^ 4 = (J * J) * (J * J) := by simp [pow_succ, mul_assoc]
  rw [h, J_sq]; simp

lemma J_mul_J3 : J * J ^ 3 = 1 := by
  have : J * J ^ 3 = J ^ 4 := by simp [pow_succ, mul_assoc]
  rw [this, J_pow_four]

lemma J3_mul_J : J ^ 3 * J = 1 := by
  have : J ^ 3 * J = J ^ 4 := by simp [pow_succ, mul_assoc]
  rw [this, J_pow_four]

lemma F_mat_eq (k : Fin 6) : (Tmat * J) ^ (k.val + 1) * J ^ 3 = M k := by
  have hTJ : Tmat * J = !![l, -1; 1, 0] := by
    ext i r; fin_cases i <;> fin_cases r <;> simp [Tmat, J, Matrix.mul_apply, Fin.sum_univ_two]
  have hJ3 : J ^ 3 = !![0, 1; -1, 0] := by
    have : J ^ 3 = (J * J) * J := by simp [pow_succ, mul_assoc]
    rw [this, J_sq]; ext i r; fin_cases i <;> fin_cases r <;> simp [J]
  have hsq := hl_sq
  have hlb' := hlb
  have hbrel := hb_rel
  have hp1 : (Tmat * J) ^ 1 = !![l, -1; 1, 0] := by rw [pow_one, hTJ]
  have hp2 : (Tmat * J) ^ 2 = !![b, -l; l, -1] := by
    rw [pow_succ, hp1, hTJ]; ext i r; fin_cases i <;> fin_cases r <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hsq]
  have hp3 : (Tmat * J) ^ 3 = !![b, -b; b, -l] := by
    rw [pow_succ, hp2, hTJ]; ext i r; fin_cases i <;> fin_cases r <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hsq, hlb']
  have hp4 : (Tmat * J) ^ 4 = !![l, -b; b, -b] := by
    rw [pow_succ, hp3, hTJ]; ext i r; fin_cases i <;> fin_cases r <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hsq, hlb', hbrel]
  have hp5 : (Tmat * J) ^ 5 = !![1, -l; l, -b] := by
    rw [pow_succ, hp4, hTJ]; ext i r; fin_cases i <;> fin_cases r <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hsq, hlb', hbrel]
  have hp6 : (Tmat * J) ^ 6 = !![0, -1; 1, -l] := by
    rw [pow_succ, hp5, hTJ]; ext i r; fin_cases i <;> fin_cases r <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hsq, hlb', hbrel]
  fin_cases k
  · change (Tmat * J) ^ 1 * J ^ 3 = M 0; rw [hp1, hJ3]
    ext i r; fin_cases i <;> fin_cases r <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  · change (Tmat * J) ^ 2 * J ^ 3 = M 1; rw [hp2, hJ3]
    ext i r; fin_cases i <;> fin_cases r <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  · change (Tmat * J) ^ 3 * J ^ 3 = M 2; rw [hp3, hJ3]
    ext i r; fin_cases i <;> fin_cases r <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  · change (Tmat * J) ^ 4 * J ^ 3 = M 3; rw [hp4, hJ3]
    ext i r; fin_cases i <;> fin_cases r <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  · change (Tmat * J) ^ 5 * J ^ 3 = M 4; rw [hp5, hJ3]
    ext i r; fin_cases i <;> fin_cases r <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  · change (Tmat * J) ^ 6 * J ^ 3 = M 5; rw [hp6, hJ3]
    ext i r; fin_cases i <;> fin_cases r <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]

-- General local-to-chart derivative lemma
lemma c0_deriv_of_local (A : Mat) (f : X → X) (x : X) (hx : x ≠ v0) (hfx : f x ≠ v0)
    (hloc : ∀ q : K, mkX q = x → ∃ δ > 0, ∀ q' : K, q'.1.1 = q.1.1 →
      |q'.1.2.1 - q.1.2.1| < δ → |q'.1.2.2 - q.1.2.2| < δ →
      c0 (f x) (f (mkX q')) = actPlane A ⟨q'.1.2.1 - q.1.2.1, q'.1.2.2 - q.1.2.2⟩) :
    ∀ᶠ z in 𝓝 x, c0 (f x) (f z) = actPlane A (c0 x z) := by
  classical
  have hc0x : c0 x = chartOfD (Classical.choose (exists_inD_rep hx))
      (Classical.choose (Classical.choose_spec (exists_inD_rep hx))) := by
    unfold c0; rw [dif_neg hx]
  rw [hc0x]
  set p := Classical.choose (exists_inD_rep hx)
  set hp := Classical.choose (Classical.choose_spec (exists_inD_rep hx))
  have hpx : mkX (mkD p hp) = x := Classical.choose_spec (Classical.choose_spec (exists_inD_rep hx))
  set cx := chartOfD p hp
  have hself := c0_self x
  rw [hc0x] at hself
  have hmap : Tendsto cx (𝓝 x) (𝓝 0) := by
    have hc : Tendsto cx (𝓝 x) (𝓝 (cx x)) := (cx.continuousOn_toFun.continuousAt (cx.open_source.mem_nhds hself.1)).tendsto
    rwa [hself.2] at hc
  have hmain : ∃ δ > 0, ∀ ζ : ℂ, |ζ.re| < δ → |ζ.im| < δ →
      c0 (f x) (f (cx.symm ζ)) = actPlane A ζ := by
    unfold cx chartOfD at *
    split_ifs with hx0 hy0
    · have hy_pos : 0 < p.2.2 := lt_of_le_of_ne hp.2.2.1 (Ne.symm (hp.2.2.2.2.resolve_left (not_not.mpr hx0)))
      set q1 : K := mkD p hp
      set q2 : K := ⟨(j p.1, w (j p.1), p.2.2), (w_pos _).le, le_rfl, hp.2.2.1, by rw [h_j]; exact hp.2.2.2.1.le⟩
      have hq1x : mkX q1 = x := hpx
      have hq2x : mkX q2 = x := by
        rw [← hpx, mkX_eq_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, (j_j p.1).symm, hx0, rfl⟩))
      obtain ⟨δ1, hδ1, hl1⟩ := hloc q1 hq1x
      obtain ⟨δ2, hδ2, hl2⟩ := hloc q2 hq2x
      let r := min (min p.2.2 (h p.1 - p.2.2)) (min (w p.1 / 2) (w (j p.1) / 2))
      have hr : 0 < r := by simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hy_pos, by linarith [hp.2.2.2.1]⟩, ⟨by linarith [w_pos p.1], by linarith [w_pos (j p.1)]⟩⟩
      let δ := min r (min δ1 δ2)
      refine ⟨δ, lt_min hr (lt_min hδ1 hδ2), fun ζ hre him => ?_⟩
      have hre_r : |ζ.re| < r := lt_of_lt_of_le hre (min_le_left _ _)
      have him_r : |ζ.im| < r := lt_of_lt_of_le him (min_le_left _ _)
      have hr_y0 : r ≤ p.2.2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr_hy : r ≤ h p.1 - p.2.2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr_wi : r ≤ w p.1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr_wj : r ≤ w (j p.1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      rw [abs_lt] at hre_r him_r
      change c0 (f x) (f (if 0 ≤ ζ.re then _ else _)) = actPlane A ζ
      split_ifs with hζ
      · have hc1 : clamp0 (w p.1) ζ.re = ζ.re := clamp0_eq hζ (by linarith [w_pos p.1])
        have hc2 : clamp0 (h p.1) (p.2.2 + ζ.im) = p.2.2 + ζ.im := clamp0_eq (by linarith) (by linarith)
        have h := hl1 ⟨(p.1, clamp0 (w p.1) ζ.re, clamp0 (h p.1) (p.2.2 + ζ.im)),
          (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
          (by simp [q1, hx0, hc1]; exact lt_of_lt_of_le hre (le_trans (min_le_right _ _) (min_le_left _ _)))
          (by simp [q1, hc2]; exact lt_of_lt_of_le him (le_trans (min_le_right _ _) (min_le_left _ _)))
        rw [h]; congr 1; apply Complex.ext <;> simp [q1, hx0, hc1, hc2]
      · push Not at hζ
        have hc1 : clamp0 (w (j p.1)) (w (j p.1) + ζ.re) = w (j p.1) + ζ.re := clamp0_eq (by linarith [w_pos (j p.1)]) (by linarith)
        have hc2 : clamp0 (h (j p.1)) (p.2.2 + ζ.im) = p.2.2 + ζ.im := clamp0_eq (by linarith) (by rw [h_j]; linarith)
        have h := hl2 ⟨(j p.1, clamp0 (w (j p.1)) (w (j p.1) + ζ.re), clamp0 (h (j p.1)) (p.2.2 + ζ.im)),
          (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
          (by simp [q2, hc1]; exact lt_of_lt_of_le hre (le_trans (min_le_right _ _) (min_le_right _ _)))
          (by simp [q2, hc2]; exact lt_of_lt_of_le him (le_trans (min_le_right _ _) (min_le_right _ _)))
        rw [h]; congr 1; apply Complex.ext <;> simp [q2, hc1, hc2]
    · have hx_pos : 0 < p.2.1 := lt_of_le_of_ne hp.1 (Ne.symm hx0)
      set q1 : K := mkD p hp
      set q2 : K := ⟨(kv p.1, p.2.1, h (kv p.1)), hp.1, by rw [w_kv]; exact hp.2.1.le, (h_pos _).le, le_rfl⟩
      have hq1x : mkX q1 = x := hpx
      have hq2x : mkX q2 = x := by
        rw [← hpx, mkX_eq_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (kv_kv p.1).symm, hy0, rfl⟩))))
      obtain ⟨δ1, hδ1, hl1⟩ := hloc q1 hq1x
      obtain ⟨δ2, hδ2, hl2⟩ := hloc q2 hq2x
      let r := min (min p.2.1 (w p.1 - p.2.1)) (min (h p.1 / 2) (h (kv p.1) / 2))
      have hr : 0 < r := by simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hx_pos, by linarith [hp.2.1]⟩, ⟨by linarith [h_pos p.1], by linarith [h_pos (kv p.1)]⟩⟩
      let δ := min r (min δ1 δ2)
      refine ⟨δ, lt_min hr (lt_min hδ1 hδ2), fun ζ hre him => ?_⟩
      have hre_r : |ζ.re| < r := lt_of_lt_of_le hre (min_le_left _ _)
      have him_r : |ζ.im| < r := lt_of_lt_of_le him (min_le_left _ _)
      have hr_x0 : r ≤ p.2.1 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr_wx : r ≤ w p.1 - p.2.1 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr_hi : r ≤ h p.1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr_hk : r ≤ h (kv p.1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      rw [abs_lt] at hre_r him_r
      change c0 (f x) (f (if 0 ≤ ζ.im then _ else _)) = actPlane A ζ
      split_ifs with hζ
      · have hc1 : clamp0 (w p.1) (p.2.1 + ζ.re) = p.2.1 + ζ.re := clamp0_eq (by linarith) (by linarith)
        have hc2 : clamp0 (h p.1) ζ.im = ζ.im := clamp0_eq hζ (by linarith [h_pos p.1])
        have h := hl1 ⟨(p.1, clamp0 (w p.1) (p.2.1 + ζ.re), clamp0 (h p.1) ζ.im),
          (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
          (by simp [q1, hc1]; exact lt_of_lt_of_le hre (le_trans (min_le_right _ _) (min_le_left _ _)))
          (by simp [q1, hy0, hc2]; exact lt_of_lt_of_le him (le_trans (min_le_right _ _) (min_le_left _ _)))
        rw [h]; congr 1; apply Complex.ext <;> simp [q1, hy0, hc1, hc2]
      · push Not at hζ
        have hc1 : clamp0 (w (kv p.1)) (p.2.1 + ζ.re) = p.2.1 + ζ.re := clamp0_eq (by linarith) (by rw [w_kv]; linarith)
        have hc2 : clamp0 (h (kv p.1)) (h (kv p.1) + ζ.im) = h (kv p.1) + ζ.im := clamp0_eq (by linarith [h_pos (kv p.1)]) (by linarith)
        have h := hl2 ⟨(kv p.1, clamp0 (w (kv p.1)) (p.2.1 + ζ.re), clamp0 (h (kv p.1)) (h (kv p.1) + ζ.im)),
          (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
          (by simp [q2, hc1]; exact lt_of_lt_of_le hre (le_trans (min_le_right _ _) (min_le_right _ _)))
          (by simp [q2, hc2]; exact lt_of_lt_of_le him (le_trans (min_le_right _ _) (min_le_right _ _)))
        rw [h]; congr 1; apply Complex.ext <;> simp [q2, hc1, hc2]
    · have hx_pos : 0 < p.2.1 := lt_of_le_of_ne hp.1 (Ne.symm hx0)
      have hy_pos : 0 < p.2.2 := lt_of_le_of_ne hp.2.2.1 (Ne.symm hy0)
      set q1 : K := mkD p hp
      obtain ⟨δ1, hδ1, hl1⟩ := hloc q1 hpx
      let r := min (min p.2.1 (w p.1 - p.2.1)) (min p.2.2 (h p.1 - p.2.2))
      have hr : 0 < r := by simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hx_pos, by linarith [hp.2.1]⟩, ⟨hy_pos, by linarith [hp.2.2.2.1]⟩⟩
      let δ := min r δ1
      refine ⟨δ, lt_min hr hδ1, fun ζ hre him => ?_⟩
      have hre_r : |ζ.re| < r := lt_of_lt_of_le hre (min_le_left _ _)
      have him_r : |ζ.im| < r := lt_of_lt_of_le him (min_le_left _ _)
      have hr_x0 : r ≤ p.2.1 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr_wx : r ≤ w p.1 - p.2.1 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr_y0 : r ≤ p.2.2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr_hy : r ≤ h p.1 - p.2.2 := le_trans (min_le_right _ _) (min_le_right _ _)
      rw [abs_lt] at hre_r him_r
      have hc1 : clamp0 (w p.1) (p.2.1 + ζ.re) = p.2.1 + ζ.re := clamp0_eq (by linarith) (by linarith)
      have hc2 : clamp0 (h p.1) (p.2.2 + ζ.im) = p.2.2 + ζ.im := clamp0_eq (by linarith) (by linarith)
      have h := hl1 ⟨(p.1, clamp0 (w p.1) (p.2.1 + ζ.re), clamp0 (h p.1) (p.2.2 + ζ.im)),
        (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
        (by simp [q1, hc1]; exact lt_of_lt_of_le hre (min_le_right _ _))
        (by simp [q1, hc2]; exact lt_of_lt_of_le him (min_le_right _ _))
      change c0 (f x) (f (mkX _)) = actPlane A ζ
      rw [h]; congr 1; apply Complex.ext <;> simp [q1, hc1, hc2]
  obtain ⟨δ, hδ, hmain⟩ := hmain
  have hopen : IsOpen {ζ : ℂ | |ζ.re| < δ ∧ |ζ.im| < δ} :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  filter_upwards [cx.open_source.mem_nhds hself.1, hmap.eventually (hopen.mem_nhds (by simp [hδ]))] with z hz1 hz2
  have h := hmain (cx z) hz2.1 hz2.2
  rwa [cx.left_inv hz1] at h

-- Unmarked affine homeomorphism predicate
def IsAff0 (A : Mat) (f : X ≃ₜ X) : Prop :=
  A.det = 1 ∧ f v0 = v0 ∧ ∀ x ≠ v0, ∀ᶠ z in 𝓝 x, c0 (f x) (f z) = actPlane A (c0 x z)

lemma IsAff0_id : IsAff0 1 (Homeomorph.refl X) := by
  refine ⟨Matrix.det_one, rfl, fun x _ => Eventually.of_forall fun z => ?_⟩
  exact (actPlane_one _).symm

lemma IsAff0_comp {A B : Mat} {f g : X ≃ₜ X} (hf : IsAff0 A f) (hg : IsAff0 B g) :
    IsAff0 (A * B) (g.trans f) := by
  refine ⟨by rw [Matrix.det_mul, hf.1, hg.1, one_mul], by change f (g v0) = v0; rw [hg.2.1, hf.2.1], ?_⟩
  intro x hx
  have hgx : g x ≠ v0 := fun h => hx (g.injective (h.trans hg.2.1.symm))
  filter_upwards [hg.2.2 x hx, (g.continuous.tendsto x).eventually (hf.2.2 (g x) hgx)] with z hz1 hz2
  change c0 (f (g x)) (f (g z)) = actPlane (A * B) (c0 x z)
  rw [hz2, hz1, actPlane_mul]

lemma IsAff0_symm {A : Mat} {f : X ≃ₜ X} (hf : IsAff0 A f) :
    IsAff0 !![A 1 1, -A 0 1; -A 1 0, A 0 0] f.symm := by
  let Ainv : Mat := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hf.1
  have hmul : Ainv * A = 1 := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [Ainv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hinv_det : Ainv.det = 1 := by simp [Ainv, Matrix.det_fin_two]; linarith
  have hfv0 : f.symm v0 = v0 := f.injective (by rw [f.apply_symm_apply, hf.2.1])
  refine ⟨hinv_det, hfv0, fun x hx => ?_⟩
  have hfx : f.symm x ≠ v0 := fun h => hx (f.symm.injective (h.trans hfv0.symm))
  filter_upwards [(f.symm.continuous.tendsto x).eventually (hf.2.2 (f.symm x) hfx)] with z hz
  rw [f.apply_symm_apply, f.apply_symm_apply] at hz
  have h := congrArg (actPlane Ainv) hz
  rw [← actPlane_mul, hmul, actPlane_one] at h
  exact h.symm

-- 5A. Quarter-turn R_hom
noncomputable def R_K (p : K) : K :=
  ⟨(4 - p.1.1, h p.1.1 - p.1.2.2, p.1.2.1),
    sub_nonneg.mpr p.2.2.2.2,
    by rw [w, four_sub_sub]; linarith [p.2.2.2.1],
    p.2.1,
    p.2.2.1⟩

lemma continuous_R_K : Continuous R_K := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun p : K => 4 - p.1.1) := (continuous_of_discreteTopology (f := fun i : Fin 5 => 4 - i)).comp (continuous_fst.comp continuous_subtype_val)
  have h2 : Continuous (fun p : K => h p.1.1) := (continuous_of_discreteTopology (f := h)).comp (continuous_fst.comp continuous_subtype_val)
  have h3 : Continuous (fun p : K => p.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have h4 : Continuous (fun p : K => p.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  exact h1.prodMk ((h2.sub h4).prodMk h3)

lemma R_K_isCorner {p : K} (hc : isCorner p) : isCorner (R_K p) := by
  refine ⟨?_, ?_⟩
  · change h p.1.1 - p.1.2.2 = 0 ∨ h p.1.1 - p.1.2.2 = w (4 - p.1.1)
    rw [w, four_sub_sub]
    rcases hc.2 with h0 | hh
    · right; linarith
    · left; linarith
  · change p.1.2.1 = 0 ∨ p.1.2.1 = h (4 - p.1.1)
    exact hc.1

lemma kv_four_sub (i : Fin 5) : kv (4 - i) = 4 - j i := by fin_cases i <;> decide
lemma j_four_sub (i : Fin 5) : j (4 - i) = 4 - kv i := by fin_cases i <;> decide

lemma R_K_resp {p q : K} (hr : kRel p q) : kRel (R_K p) (R_K q) := by
  rcases hr with rfl | ⟨hp, hq⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hpx, hqi, hqx, hqy⟩ |
    ⟨hpy, hqi, hqy, hqx⟩ | ⟨hpy, hqi, hqy, hqx⟩
  · exact kRel_refl _
  · exact Or.inr (Or.inl ⟨R_K_isCorner hp, R_K_isCorner hq⟩)
  · right; right; right; right; left
    refine ⟨hpx, ?_, hqx, ?_⟩
    · change 4 - q.1.1 = kv (4 - p.1.1); rw [hqi, kv_four_sub]
    · change h q.1.1 - q.1.2.2 = h p.1.1 - p.1.2.2; rw [hqi, h_j, hqy]
  · right; right; right; right; right
    refine ⟨hpx, ?_, ?_, ?_⟩
    · change 4 - q.1.1 = kv (4 - p.1.1); rw [hqi, kv_four_sub]
    · change q.1.2.1 = h (kv (4 - p.1.1)); rw [kv_four_sub]; exact hqx
    · change h q.1.1 - q.1.2.2 = h p.1.1 - p.1.2.2; rw [hqi, h_j, hqy]
  · right; right; right; left
    refine ⟨by change h p.1.1 - p.1.2.2 = 0; linarith, ?_, ?_, hqx⟩
    · change 4 - q.1.1 = j (4 - p.1.1); rw [hqi, j_four_sub]
    · change h q.1.1 - q.1.2.2 = w (j (4 - p.1.1)); rw [j_four_sub, w, four_sub_sub, hqi, hqy, sub_zero]
  · right; right; left
    refine ⟨by change h p.1.1 - p.1.2.2 = w (4 - p.1.1); rw [w, four_sub_sub]; linarith, ?_, ?_, hqx⟩
    · change 4 - q.1.1 = j (4 - p.1.1); rw [hqi, j_four_sub]
    · change h q.1.1 - q.1.2.2 = 0; rw [hqi, hqy, sub_self]

lemma R_K_four (p : K) : R_K (R_K (R_K (R_K p))) = p := by
  apply K_ext
  · change 4 - (4 - (4 - (4 - p.1.1))) = p.1.1; simp [four_sub_sub]
  · change h (4 - (4 - (4 - p.1.1))) - (h (4 - p.1.1) - p.1.2.1) = p.1.2.1
    simp [four_sub_sub]
  · change h (4 - (4 - p.1.1)) - (h p.1.1 - p.1.2.2) = p.1.2.2
    simp [four_sub_sub]

noncomputable def R_fun : X → X :=
  Quotient.lift (fun p => mkX (R_K p)) (fun _ _ hr => mkX_eq_iff.mpr (R_K_resp hr))

lemma continuous_R_fun : Continuous R_fun :=
  (continuous_quotient_mk'.comp continuous_R_K).quotient_lift _

lemma R_fun_four (x : X) : R_fun (R_fun (R_fun (R_fun x))) = x := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  exact congrArg mkX (R_K_four p)

noncomputable def R_hom : X ≃ₜ X where
  toFun := R_fun
  invFun := fun x => R_fun (R_fun (R_fun x))
  left_inv := R_fun_four
  right_inv := R_fun_four
  continuous_toFun := continuous_R_fun
  continuous_invFun := continuous_R_fun.comp (continuous_R_fun.comp continuous_R_fun)

lemma R_hom_v0 : R_hom v0 = v0 := by
  change mkX (R_K (cornerK 0)) = v0
  rw [mkX_eq_v0_iff]
  exact R_K_isCorner ⟨Or.inl rfl, Or.inl rfl⟩

lemma Rmap_inD {p : Fin 5 × ℝ × ℝ} (hp : inD p) : inD (Rmap p) := by
  rcases p with ⟨i, x, y⟩
  rcases hp with ⟨hx0, hxw, hy0, hyh, hne⟩
  unfold Rmap; dsimp; split_ifs with hy
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm (hne.resolve_right (not_not.mpr hy)))
    refine ⟨le_rfl, w_pos _, hx0, ?_, Or.inr hxpos.ne'⟩
    rw [h_j]; exact hxw
  · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
    refine ⟨by linarith, by rw [w, four_sub_sub]; linarith, hx0, hxw, Or.inl (by linarith)⟩

lemma R_hom_mkD {p : Fin 5 × ℝ × ℝ} (hp : inD p) :
    R_hom (mkX (mkD p hp)) = mkX (mkD (Rmap p) (Rmap_inD hp)) := by
  rcases p with ⟨i, x, y⟩
  change mkX (R_K (mkD (i, x, y) hp)) = mkX (mkD (Rmap (i, x, y)) (Rmap_inD hp))
  rw [mkX_eq_iff]
  unfold Rmap; dsimp; split_ifs with hy
  · right; right; left
    refine ⟨?_, rfl, rfl, rfl⟩
    change h i - y = w (4 - i); rw [w, four_sub_sub, hy, sub_zero]
  · exact kRel_refl _

lemma IsAff0_R : IsAff0 J R_hom := by
  refine ⟨J_det, R_hom_v0, fun x hx => ?_⟩
  have hRx : R_hom x ≠ v0 := fun h => hx (R_hom.injective (h.trans R_hom_v0.symm))
  apply c0_deriv_of_local J R_hom x hx hRx
  intro q hqx
  have hnc : ¬ isCorner (R_K q) := fun hc => hRx (by rw [← hqx]; exact (mkX_eq_v0_iff (R_K q)).mpr hc)
  have hflat := c0_isFlat (R_hom x) (R_K q) (by change mkX (R_K q) ∈ _; rw [show mkX (R_K q) = R_hom x from hqx ▸ rfl]; exact (c0_self _).1) hnc
  obtain ⟨δ, hδ, hf⟩ := hflat
  refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
  have h1 := hf (R_K q') (by change 4 - q'.1.1 = 4 - q.1.1; rw [hq'i])
    (by change |(h q'.1.1 - q'.1.2.2) - (h q.1.1 - q.1.2.2)| < δ
        rw [hq'i]; simpa [abs_sub_comm] using hdy)
    (by change |q'.1.2.1 - q.1.2.1| < δ; exact hdx)
  have he0 : e0 (R_hom x) = 1 := by classical unfold e0; exact if_neg hRx
  have hself0 : c0 (R_hom x) (mkX (R_K q)) = 0 := by
    have : mkX (R_K q) = R_hom x := hqx ▸ rfl
    rw [this]; exact (c0_self _).2
  rw [he0, pow_one, pow_one, hself0, zero_add] at h1
  change c0 (R_hom x) (mkX (R_K q')) = _
  rw [h1, actPlane_J]
  apply Complex.ext <;> simp [R_K, hq'i]

-- 5B. Horizontal Dehn twist T_hom
private noncomputable def T_piece0 (p : K) : X :=
  mkX ⟨(p.1.1, clamp0 (w p.1.1) (p.1.2.1 + l * p.1.2.2), p.1.2.2),
    (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, p.2.2.2.1, p.2.2.2.2⟩

private noncomputable def T_piece1 (p : K) : X :=
  mkX ⟨(j p.1.1, clamp0 (w (j p.1.1)) (p.1.2.1 + l * p.1.2.2 - w p.1.1), p.1.2.2),
    (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, p.2.2.2.1, by rw [h_j]; exact p.2.2.2.2⟩

private noncomputable def T_piece2 (p : K) : X :=
  mkX ⟨(p.1.1, clamp0 (w p.1.1) (p.1.2.1 + l * p.1.2.2 - l * h p.1.1), p.1.2.2),
    (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, p.2.2.2.1, p.2.2.2.2⟩

private noncomputable def T_fwdK (p : K) : X :=
  let z := p.1.2.1 + l * p.1.2.2
  if z ≤ w p.1.1 then T_piece0 p
  else if z ≤ l * h p.1.1 then T_piece1 p
  else T_piece2 p

private noncomputable def Tinv_piece0 (p : K) : X :=
  mkX ⟨(p.1.1, clamp0 (w p.1.1) (p.1.2.1 - l * p.1.2.2), p.1.2.2),
    (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, p.2.2.2.1, p.2.2.2.2⟩

private noncomputable def Tinv_piece1 (p : K) : X :=
  mkX ⟨(j p.1.1, clamp0 (w (j p.1.1)) (p.1.2.1 - l * p.1.2.2 + w (j p.1.1)), p.1.2.2),
    (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, p.2.2.2.1, by rw [h_j]; exact p.2.2.2.2⟩

private noncomputable def Tinv_piece2 (p : K) : X :=
  mkX ⟨(p.1.1, clamp0 (w p.1.1) (p.1.2.1 - l * p.1.2.2 + l * h p.1.1), p.1.2.2),
    (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, p.2.2.2.1, p.2.2.2.2⟩

private noncomputable def T_invK (p : K) : X :=
  let z := p.1.2.1 - l * p.1.2.2
  if 0 ≤ z then Tinv_piece0 p
  else if -(w (j p.1.1)) ≤ z then Tinv_piece1 p
  else Tinv_piece2 p

private lemma lh_ge_w (i : Fin 5) : w i ≤ l * h i := by
  by_cases hi : i = 0
  · subst hi; rw [lh_zero]
  · rw [lh_eq i hi]; linarith [w_pos (j i)]

private lemma continuous_T_piece0 : Continuous T_piece0 := by
  apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
  have hi : Continuous (fun p : K => p.1.1) := continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun p : K => p.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have hy : Continuous (fun p : K => p.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hw : Continuous (fun p : K => w p.1.1) := (continuous_of_discreteTopology (f := w)).comp hi
  exact hi.prodMk (((continuous_const.max (hw.min (hx.add (continuous_const.mul hy))))).prodMk hy)

private lemma continuous_T_piece1 : Continuous T_piece1 := by
  apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
  have hi : Continuous (fun p : K => j p.1.1) := (continuous_of_discreteTopology (f := j)).comp (continuous_fst.comp continuous_subtype_val)
  have hx : Continuous (fun p : K => p.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have hy : Continuous (fun p : K => p.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hw : Continuous (fun p : K => w p.1.1) := (continuous_of_discreteTopology (f := w)).comp (continuous_fst.comp continuous_subtype_val)
  have hwj : Continuous (fun p : K => w (j p.1.1)) := (continuous_of_discreteTopology (f := fun i => w (j i))).comp (continuous_fst.comp continuous_subtype_val)
  exact hi.prodMk (((continuous_const.max (hwj.min ((hx.add (continuous_const.mul hy)).sub hw)))).prodMk hy)

private lemma continuous_T_piece2 : Continuous T_piece2 := by
  apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
  have hi : Continuous (fun p : K => p.1.1) := continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun p : K => p.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have hy : Continuous (fun p : K => p.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hw : Continuous (fun p : K => w p.1.1) := (continuous_of_discreteTopology (f := w)).comp hi
  have hh : Continuous (fun p : K => h p.1.1) := (continuous_of_discreteTopology (f := h)).comp hi
  exact hi.prodMk (((continuous_const.max (hw.min ((hx.add (continuous_const.mul hy)).sub (continuous_const.mul hh))))).prodMk hy)

private lemma continuous_Tinv_piece0 : Continuous Tinv_piece0 := by
  apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
  have hi : Continuous (fun p : K => p.1.1) := continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun p : K => p.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have hy : Continuous (fun p : K => p.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hw : Continuous (fun p : K => w p.1.1) := (continuous_of_discreteTopology (f := w)).comp hi
  exact hi.prodMk (((continuous_const.max (hw.min (hx.sub (continuous_const.mul hy))))).prodMk hy)

private lemma continuous_Tinv_piece1 : Continuous Tinv_piece1 := by
  apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
  have hi : Continuous (fun p : K => j p.1.1) := (continuous_of_discreteTopology (f := j)).comp (continuous_fst.comp continuous_subtype_val)
  have hx : Continuous (fun p : K => p.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have hy : Continuous (fun p : K => p.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hwj : Continuous (fun p : K => w (j p.1.1)) := (continuous_of_discreteTopology (f := fun i => w (j i))).comp (continuous_fst.comp continuous_subtype_val)
  exact hi.prodMk (((continuous_const.max (hwj.min ((hx.sub (continuous_const.mul hy)).add hwj)))).prodMk hy)

private lemma continuous_Tinv_piece2 : Continuous Tinv_piece2 := by
  apply continuous_quotient_mk'.comp; refine Continuous.subtype_mk ?_ _
  have hi : Continuous (fun p : K => p.1.1) := continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun p : K => p.1.2.1) := (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  have hy : Continuous (fun p : K => p.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hw : Continuous (fun p : K => w p.1.1) := (continuous_of_discreteTopology (f := w)).comp hi
  have hh : Continuous (fun p : K => h p.1.1) := (continuous_of_discreteTopology (f := h)).comp hi
  exact hi.prodMk (((continuous_const.max (hw.min ((hx.sub (continuous_const.mul hy)).add (continuous_const.mul hh))))).prodMk hy)

private lemma T_fwdK_eq_piece0 {p : K} (hz : p.1.2.1 + l * p.1.2.2 ≤ w p.1.1) :
    T_fwdK p = T_piece0 p := if_pos hz

private lemma T_fwdK_eq_piece1 {p : K} (hz1 : w p.1.1 ≤ p.1.2.1 + l * p.1.2.2)
    (hz2 : p.1.2.1 + l * p.1.2.2 ≤ l * h p.1.1) : T_fwdK p = T_piece1 p := by
  unfold T_fwdK; dsimp
  by_cases h1 : p.1.2.1 + l * p.1.2.2 ≤ w p.1.1
  · rw [if_pos h1]
    have heq : p.1.2.1 + l * p.1.2.2 = w p.1.1 := le_antisymm h1 hz1
    unfold T_piece0 T_piece1; rw [mkX_eq_iff]
    right; right; left
    refine ⟨by change clamp0 (w p.1.1) _ = w p.1.1; rw [heq]; exact clamp0_eq (w_pos _).le le_rfl,
      rfl, by change clamp0 (w (j p.1.1)) _ = 0; rw [heq, sub_self]; exact clamp0_eq le_rfl (w_pos _).le, rfl⟩
  · rw [if_neg h1, if_pos hz2]

private lemma T_fwdK_eq_piece2 {p : K} (hz : l * h p.1.1 ≤ p.1.2.1 + l * p.1.2.2) :
    T_fwdK p = T_piece2 p := by
  unfold T_fwdK; dsimp
  by_cases h1 : p.1.2.1 + l * p.1.2.2 ≤ w p.1.1
  · rw [if_pos h1]
    have hw_eq : w p.1.1 = l * h p.1.1 := le_antisymm (lh_ge_w p.1.1) (le_trans hz h1)
    have heq : p.1.2.1 + l * p.1.2.2 = w p.1.1 := le_antisymm h1 (le_trans (lh_ge_w p.1.1) hz)
    have hi0 : p.1.1 = 0 := by
      by_contra hne; have := lh_eq p.1.1 hne; linarith [w_pos (j p.1.1)]
    unfold T_piece0 T_piece2; rw [mkX_eq_iff]
    right; right; left
    refine ⟨by change clamp0 (w p.1.1) _ = w p.1.1; rw [heq]; exact clamp0_eq (w_pos _).le le_rfl,
      by rw [hi0]; rfl,
      by
        change clamp0 (w p.1.1) _ = 0
        have h0 : p.1.2.1 + l * p.1.2.2 - l * h p.1.1 = 0 := by linarith
        rw [h0]; exact clamp0_eq le_rfl (w_pos _).le, rfl⟩
  · rw [if_neg h1]
    by_cases h2 : p.1.2.1 + l * p.1.2.2 ≤ l * h p.1.1
    · rw [if_pos h2]
      have heq : p.1.2.1 + l * p.1.2.2 = l * h p.1.1 := le_antisymm h2 hz
      have hne : p.1.1 ≠ 0 := by
        intro h0; have hw0 : w p.1.1 = l * h p.1.1 := by rw [h0, lh_zero]
        exact h1 (by linarith)
      have hlh := lh_eq p.1.1 hne
      unfold T_piece1 T_piece2; rw [mkX_eq_iff]
      right; right; left
      refine ⟨by change clamp0 (w (j p.1.1)) _ = w (j p.1.1)
                 rw [heq, show l * h p.1.1 - w p.1.1 = w (j p.1.1) by linarith]
                 exact clamp0_eq (w_pos _).le le_rfl,
        (j_j p.1.1).symm,
        by change clamp0 (w p.1.1) _ = 0; rw [heq, sub_self]; exact clamp0_eq le_rfl (w_pos _).le, rfl⟩
    · rw [if_neg h2]

private lemma continuous_T_fwdK : Continuous T_fwdK := by
  rw [← continuousOn_univ]
  let C : Fin 3 → Set K := ![
    {p : K | p.1.2.1 + l * p.1.2.2 ≤ w p.1.1},
    {p : K | w p.1.1 ≤ p.1.2.1 + l * p.1.2.2 ∧ p.1.2.1 + l * p.1.2.2 ≤ l * h p.1.1},
    {p : K | l * h p.1.1 ≤ p.1.2.1 + l * p.1.2.2}]
  let G : Fin 3 → K → X := ![T_piece0, T_piece1, T_piece2]
  have hhi : Continuous (fun p : K => p.1.1) := continuous_fst.comp continuous_subtype_val
  have hhz : Continuous (fun p : K => p.1.2.1 + l * p.1.2.2) :=
    ((continuous_fst.comp continuous_snd).comp continuous_subtype_val).add
      (continuous_const.mul ((continuous_snd.comp continuous_snd).comp continuous_subtype_val))
  have hhw : Continuous (fun p : K => w p.1.1) := (continuous_of_discreteTopology (f := w)).comp hhi
  have hhlh : Continuous (fun p : K => l * h p.1.1) := continuous_const.mul ((continuous_of_discreteTopology (f := h)).comp hhi)
  refine continuousOn_of_finite_closed_cover (C := C) (g := G) ?_ ?_ ?_ ?_
  · intro m; fin_cases m
    · exact isClosed_le hhz hhw
    · exact (isClosed_le hhw hhz).inter (isClosed_le hhz hhlh)
    · exact isClosed_le hhlh hhz
  · intro p _
    by_cases h1 : p.1.2.1 + l * p.1.2.2 ≤ w p.1.1
    · exact mem_iUnion.mpr ⟨0, h1⟩
    · by_cases h2 : p.1.2.1 + l * p.1.2.2 ≤ l * h p.1.1
      · exact mem_iUnion.mpr ⟨1, (le_of_not_ge h1), h2⟩
      · exact mem_iUnion.mpr ⟨2, le_of_not_ge h2⟩
  · intro m; fin_cases m
    · exact continuous_T_piece0
    · exact continuous_T_piece1
    · exact continuous_T_piece2
  · intro m p ⟨hp, _⟩; fin_cases m
    · exact T_fwdK_eq_piece0 hp
    · exact T_fwdK_eq_piece1 hp.1 hp.2
    · exact T_fwdK_eq_piece2 hp

private lemma T_invK_eq_piece0 {p : K} (hz : 0 ≤ p.1.2.1 - l * p.1.2.2) :
    T_invK p = Tinv_piece0 p := if_pos hz

private lemma T_invK_eq_piece1 {p : K} (hz1 : -(w (j p.1.1)) ≤ p.1.2.1 - l * p.1.2.2)
    (hz2 : p.1.2.1 - l * p.1.2.2 ≤ 0) : T_invK p = Tinv_piece1 p := by
  unfold T_invK; dsimp
  by_cases h1 : 0 ≤ p.1.2.1 - l * p.1.2.2
  · rw [if_pos h1]
    have heq : p.1.2.1 - l * p.1.2.2 = 0 := le_antisymm hz2 h1
    unfold Tinv_piece0 Tinv_piece1; rw [mkX_eq_iff]
    right; right; right; left
    refine ⟨by change clamp0 (w p.1.1) _ = 0; rw [heq]; exact clamp0_eq le_rfl (w_pos _).le,
      rfl, by change clamp0 (w (j p.1.1)) _ = w (j p.1.1); rw [heq, zero_add]; exact clamp0_eq (w_pos _).le le_rfl, rfl⟩
  · rw [if_neg h1, if_pos hz1]

private lemma T_invK_eq_piece2 {p : K} (hz : p.1.2.1 - l * p.1.2.2 ≤ -(w (j p.1.1))) :
    T_invK p = Tinv_piece2 p := by
  unfold T_invK; dsimp
  by_cases h1 : 0 ≤ p.1.2.1 - l * p.1.2.2
  · linarith [w_pos (j p.1.1)]
  · rw [if_neg h1]
    by_cases h2 : -(w (j p.1.1)) ≤ p.1.2.1 - l * p.1.2.2
    · rw [if_pos h2]
      have heq : p.1.2.1 - l * p.1.2.2 = -(w (j p.1.1)) := le_antisymm hz h2
      by_cases hi0 : p.1.1 = 0
      · unfold Tinv_piece1 Tinv_piece2
        congr 1; refine K_ext (by change j p.1.1 = p.1.1; rw [hi0]; rfl) ?_ rfl
        change clamp0 (w (j p.1.1)) (p.1.2.1 - l * p.1.2.2 + w (j p.1.1)) = clamp0 (w p.1.1) (p.1.2.1 - l * p.1.2.2 + l * h p.1.1)
        rw [hi0, lh_zero]; rfl
      · have hlh := lh_eq p.1.1 hi0
        unfold Tinv_piece1 Tinv_piece2; rw [mkX_eq_iff]
        right; right; right; left
        refine ⟨by change clamp0 (w (j p.1.1)) _ = 0; rw [heq, neg_add_cancel]; exact clamp0_eq le_rfl (w_pos _).le,
          (j_j p.1.1).symm,
          by change clamp0 (w p.1.1) _ = w (j (j p.1.1))
             rw [j_j, heq, show -(w (j p.1.1)) + l * h p.1.1 = w p.1.1 by linarith]
             exact clamp0_eq (w_pos _).le le_rfl, rfl⟩
    · rw [if_neg h2]

private lemma continuous_T_invK : Continuous T_invK := by
  rw [← continuousOn_univ]
  let C : Fin 3 → Set K := ![
    {p : K | 0 ≤ p.1.2.1 - l * p.1.2.2},
    {p : K | -(w (j p.1.1)) ≤ p.1.2.1 - l * p.1.2.2 ∧ p.1.2.1 - l * p.1.2.2 ≤ 0},
    {p : K | p.1.2.1 - l * p.1.2.2 ≤ -(w (j p.1.1))}]
  let G : Fin 3 → K → X := ![Tinv_piece0, Tinv_piece1, Tinv_piece2]
  have hhi : Continuous (fun p : K => p.1.1) := continuous_fst.comp continuous_subtype_val
  have hhz : Continuous (fun p : K => p.1.2.1 - l * p.1.2.2) :=
    ((continuous_fst.comp continuous_snd).comp continuous_subtype_val).sub
      (continuous_const.mul ((continuous_snd.comp continuous_snd).comp continuous_subtype_val))
  have hhwj : Continuous (fun p : K => -(w (j p.1.1))) :=
    ((continuous_of_discreteTopology (f := fun i => w (j i))).comp hhi).neg
  refine continuousOn_of_finite_closed_cover (C := C) (g := G) ?_ ?_ ?_ ?_
  · intro m; fin_cases m
    · exact isClosed_le continuous_const hhz
    · exact (isClosed_le hhwj hhz).inter (isClosed_le hhz continuous_const)
    · exact isClosed_le hhz hhwj
  · intro p _
    by_cases h1 : 0 ≤ p.1.2.1 - l * p.1.2.2
    · exact mem_iUnion.mpr ⟨0, h1⟩
    · by_cases h2 : -(w (j p.1.1)) ≤ p.1.2.1 - l * p.1.2.2
      · exact mem_iUnion.mpr ⟨1, h2, le_of_not_ge h1⟩
      · exact mem_iUnion.mpr ⟨2, le_of_not_ge h2⟩
  · intro m; fin_cases m
    · exact continuous_Tinv_piece0
    · exact continuous_Tinv_piece1
    · exact continuous_Tinv_piece2
  · intro m p ⟨hp, _⟩; fin_cases m
    · exact T_invK_eq_piece0 hp
    · exact T_invK_eq_piece1 hp.1 hp.2
    · exact T_invK_eq_piece2 hp

-- Helper: T_fwdK and T_invK fix horizontal edges pointwise, and respect vertical gluing!
private lemma T_fwdK_of_y_zero {p : K} (hy : p.1.2.2 = 0) : T_fwdK p = mkX p := by
  rw [T_fwdK_eq_piece0 (by rw [hy, mul_zero, add_zero]; exact p.2.2.1)]
  unfold T_piece0; congr 1; refine K_ext rfl ?_ rfl
  dsimp; rw [hy, mul_zero, add_zero]; exact clamp0_eq p.2.1 p.2.2.1

private lemma T_fwdK_of_y_top {p : K} (hy : p.1.2.2 = h p.1.1) : T_fwdK p = mkX p := by
  rw [T_fwdK_eq_piece2 (by rw [hy]; linarith [p.2.1])]
  unfold T_piece2; congr 1; refine K_ext rfl ?_ rfl
  dsimp; rw [hy, add_sub_cancel_right]; exact clamp0_eq p.2.1 p.2.2.1

private lemma T_invK_of_y_zero {p : K} (hy : p.1.2.2 = 0) : T_invK p = mkX p := by
  rw [T_invK_eq_piece0 (by rw [hy, mul_zero, sub_zero]; exact p.2.1)]
  unfold Tinv_piece0; congr 1; refine K_ext rfl ?_ rfl
  dsimp; rw [hy, mul_zero, sub_zero]; exact clamp0_eq p.2.1 p.2.2.1

private lemma T_invK_of_y_top {p : K} (hy : p.1.2.2 = h p.1.1) : T_invK p = mkX p := by
  by_cases hi0 : p.1.1 = 0
  · have hpxw : p.1.2.1 ≤ w 0 := by have := p.2.2.1; rwa [hi0] at this
    by_cases hpx : p.1.2.1 = w p.1.1
    · rw [T_invK_eq_piece0 (by rw [hpx, hy, hi0, lh_zero, sub_self])]
      unfold Tinv_piece0; rw [mkX_eq_iff]; right; right; right; left
      refine ⟨by change clamp0 (w p.1.1) _ = 0; rw [hpx, hy, hi0, lh_zero, sub_self]; exact clamp0_eq le_rfl (w_pos _).le,
        by change p.1.1 = j p.1.1; rw [hi0]; rfl,
        by change p.1.2.1 = w (j p.1.1); rw [hpx, hi0]; rfl, rfl⟩
    · rw [T_invK_eq_piece1 (by rw [hy, hi0, lh_zero]; change -(w 0) ≤ p.1.2.1 - w 0; linarith [p.2.1])
        (by rw [hy, hi0, lh_zero]; linarith)]
      unfold Tinv_piece1; congr 1; refine K_ext (by change j p.1.1 = p.1.1; rw [hi0]; rfl) ?_ rfl
      change clamp0 (w (j p.1.1)) (p.1.2.1 - l * p.1.2.2 + w (j p.1.1)) = p.1.2.1
      rw [hy, hi0, lh_zero]; change clamp0 (w 0) (p.1.2.1 - w 0 + w 0) = p.1.2.1
      rw [sub_add_cancel]; exact clamp0_eq p.2.1 hpxw
  · have hlh := lh_eq p.1.1 hi0
    rw [T_invK_eq_piece2 (by rw [hy]; linarith [p.2.2.1])]
    unfold Tinv_piece2; congr 1; refine K_ext rfl ?_ rfl
    dsimp; rw [hy, sub_add_cancel]; exact clamp0_eq p.2.1 p.2.2.1

private lemma T_fwdK_vert {p q : K} (hpx : p.1.2.1 = w p.1.1) (hqi : q.1.1 = j p.1.1)
    (hqx : q.1.2.1 = 0) (hqy : q.1.2.2 = p.1.2.2) : T_fwdK p = T_fwdK q := by
  by_cases hi0 : p.1.1 = 0
  · have hq0 : q.1.1 = 0 := by rw [hqi, hi0]; rfl
    have hly : l * p.1.2.2 ≤ w 0 := by rw [← lh_zero]; exact mul_le_mul_of_nonneg_left (by have := p.2.2.2.2; rwa [hi0] at this) hl_pos.le
    rw [T_fwdK_eq_piece2 (by rw [hpx, hi0, lh_zero]; linarith [mul_nonneg hl_pos.le p.2.2.2.1]),
      T_fwdK_eq_piece0 (by rw [hqx, hqy, hq0, zero_add]; exact hly)]
    unfold T_piece2 T_piece0; congr 1; refine K_ext (hi0.trans hq0.symm) ?_ hqy.symm
    change clamp0 (w p.1.1) (p.1.2.1 + l * p.1.2.2 - l * h p.1.1) = clamp0 (w q.1.1) (q.1.2.1 + l * q.1.2.2)
    rw [hpx, hqx, hqy, hi0, hq0, lh_zero, zero_add, add_sub_cancel_left]
  · have hlh := lh_eq p.1.1 hi0
    by_cases h1 : l * p.1.2.2 ≤ w (j p.1.1)
    · rw [T_fwdK_eq_piece1 (by rw [hpx]; linarith [mul_nonneg hl_pos.le p.2.2.2.1]) (by rw [hpx, hlh]; linarith),
        T_fwdK_eq_piece0 (by rw [hqx, hqy, hqi, zero_add]; exact h1)]
      unfold T_piece1 T_piece0; congr 1; refine K_ext hqi.symm ?_ hqy.symm
      change clamp0 (w (j p.1.1)) (p.1.2.1 + l * p.1.2.2 - w p.1.1) = clamp0 (w q.1.1) (q.1.2.1 + l * q.1.2.2)
      rw [hpx, hqx, hqy, hqi, zero_add, add_sub_cancel_left]
    · push Not at h1
      have h2 : l * p.1.2.2 ≤ l * h p.1.1 := mul_le_mul_of_nonneg_left p.2.2.2.2 hl_pos.le
      rw [T_fwdK_eq_piece2 (by rw [hpx, hlh]; linarith),
        T_fwdK_eq_piece1 (by rw [hqx, hqy, hqi, zero_add]; exact h1.le) (by rw [hqx, hqy, hqi, h_j, zero_add]; exact h2)]
      unfold T_piece2 T_piece1; congr 1; refine K_ext (by change p.1.1 = j q.1.1; rw [hqi, j_j]) ?_ hqy.symm
      change clamp0 (w p.1.1) (p.1.2.1 + l * p.1.2.2 - l * h p.1.1) = clamp0 (w (j q.1.1)) (q.1.2.1 + l * q.1.2.2 - w q.1.1)
      rw [hpx, hqx, hqy, hqi, j_j, zero_add, hlh]; congr 1; ring

private lemma T_fwdK_resp {p q : K} (hr : kRel p q) : T_fwdK p = T_fwdK q := by
  rcases hr with rfl | ⟨hp, hq⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hpx, hqi, hqx, hqy⟩ |
    ⟨hpy, hqi, hqy, hqx⟩ | ⟨hpy, hqi, hqy, hqx⟩
  · rfl
  · have hpv : T_fwdK p = mkX p := hp.2.elim T_fwdK_of_y_zero T_fwdK_of_y_top
    have hqv : T_fwdK q = mkX q := hq.2.elim T_fwdK_of_y_zero T_fwdK_of_y_top
    rw [hpv, hqv, mkX_eq_iff]; exact Or.inr (Or.inl ⟨hp, hq⟩)
  · exact T_fwdK_vert hpx hqi hqx hqy
  · exact (T_fwdK_vert (by rw [hqi]; exact hqx) (by rw [hqi, j_j]) hpx hqy.symm).symm
  · rw [T_fwdK_of_y_top hpy, T_fwdK_of_y_zero hqy, mkX_eq_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpy, hqi, hqy, hqx⟩))))
  · rw [T_fwdK_of_y_zero hpy, T_fwdK_of_y_top (by rw [hqi]; exact hqy), mkX_eq_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpy, hqi, hqy, hqx⟩))))

private lemma T_invK_vert {p q : K} (hpx : p.1.2.1 = w p.1.1) (hqi : q.1.1 = j p.1.1)
    (hqx : q.1.2.1 = 0) (hqy : q.1.2.2 = p.1.2.2) : T_invK p = T_invK q := by
  by_cases hi0 : p.1.1 = 0
  · have hq0 : q.1.1 = 0 := by rw [hqi, hi0]; rfl
    have hly : l * p.1.2.2 ≤ w 0 := by rw [← lh_zero]; exact mul_le_mul_of_nonneg_left (by have := p.2.2.2.2; rwa [hi0] at this) hl_pos.le
    rw [T_invK_eq_piece0 (by rw [hpx, hi0]; linarith),
      T_invK_eq_piece1 (by rw [hqx, hqy, hq0]; change -(w 0) ≤ 0 - l * p.1.2.2; linarith)
        (by rw [hqx, hqy, zero_sub]; linarith [mul_nonneg hl_pos.le p.2.2.2.1])]
    unfold Tinv_piece0 Tinv_piece1; congr 1; refine K_ext (by change p.1.1 = j q.1.1; rw [hi0, hq0]; rfl) ?_ hqy.symm
    change clamp0 (w p.1.1) (p.1.2.1 - l * p.1.2.2) = clamp0 (w (j q.1.1)) (q.1.2.1 - l * q.1.2.2 + w (j q.1.1))
    rw [hpx, hqx, hqy, hi0, hq0]; change clamp0 (w 0) (w 0 - l * p.1.2.2) = clamp0 (w 0) (0 - l * p.1.2.2 + w 0)
    congr 1; ring
  · have hlh := lh_eq p.1.1 hi0
    by_cases h1 : l * p.1.2.2 ≤ w p.1.1
    · rw [T_invK_eq_piece0 (by rw [hpx]; linarith),
        T_invK_eq_piece1 (by rw [hqx, hqy, hqi, j_j]; linarith)
          (by rw [hqx, hqy, zero_sub]; linarith [mul_nonneg hl_pos.le p.2.2.2.1])]
      unfold Tinv_piece0 Tinv_piece1; congr 1; refine K_ext (by change p.1.1 = j q.1.1; rw [hqi, j_j]) ?_ hqy.symm
      change clamp0 (w p.1.1) (p.1.2.1 - l * p.1.2.2) = clamp0 (w (j q.1.1)) (q.1.2.1 - l * q.1.2.2 + w (j q.1.1))
      rw [hpx, hqx, hqy, hqi, j_j]; congr 1; ring
    · push Not at h1
      have h2 : l * p.1.2.2 ≤ l * h p.1.1 := mul_le_mul_of_nonneg_left p.2.2.2.2 hl_pos.le
      rw [T_invK_eq_piece1 (by rw [hpx]; linarith) (by rw [hpx]; linarith),
        T_invK_eq_piece2 (by rw [hqx, hqy, hqi, j_j]; linarith)]
      unfold Tinv_piece1 Tinv_piece2; congr 1; refine K_ext hqi.symm ?_ hqy.symm
      change clamp0 (w (j p.1.1)) (p.1.2.1 - l * p.1.2.2 + w (j p.1.1)) = clamp0 (w q.1.1) (q.1.2.1 - l * q.1.2.2 + l * h q.1.1)
      rw [hpx, hqx, hqy, hqi, h_j, hlh]; congr 1; ring

private lemma T_invK_resp {p q : K} (hr : kRel p q) : T_invK p = T_invK q := by
  rcases hr with rfl | ⟨hp, hq⟩ | ⟨hpx, hqi, hqx, hqy⟩ | ⟨hpx, hqi, hqx, hqy⟩ |
    ⟨hpy, hqi, hqy, hqx⟩ | ⟨hpy, hqi, hqy, hqx⟩
  · rfl
  · have hpv : T_invK p = mkX p := hp.2.elim T_invK_of_y_zero T_invK_of_y_top
    have hqv : T_invK q = mkX q := hq.2.elim T_invK_of_y_zero T_invK_of_y_top
    rw [hpv, hqv, mkX_eq_iff]; exact Or.inr (Or.inl ⟨hp, hq⟩)
  · exact T_invK_vert hpx hqi hqx hqy
  · exact (T_invK_vert (by rw [hqi]; exact hqx) (by rw [hqi, j_j]) hpx hqy.symm).symm
  · rw [T_invK_of_y_top hpy, T_invK_of_y_zero hqy, mkX_eq_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpy, hqi, hqy, hqx⟩))))
  · rw [T_invK_of_y_zero hpy, T_invK_of_y_top (by rw [hqi]; exact hqy), mkX_eq_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpy, hqi, hqy, hqx⟩))))

noncomputable def T_fun : X → X := Quotient.lift T_fwdK (fun _ _ hr => T_fwdK_resp hr)
noncomputable def T_inv : X → X := Quotient.lift T_invK (fun _ _ hr => T_invK_resp hr)

lemma T_inv_T_fun (x : X) : T_inv (T_fun x) = x := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  change T_inv (T_fwdK p) = mkX p
  have hly0 : 0 ≤ l * p.1.2.2 := mul_nonneg hl_pos.le p.2.2.2.1
  have hlyh : l * p.1.2.2 ≤ l * h p.1.1 := mul_le_mul_of_nonneg_left p.2.2.2.2 hl_pos.le
  by_cases h1 : p.1.2.1 + l * p.1.2.2 ≤ w p.1.1
  · rw [T_fwdK_eq_piece0 h1]; unfold T_piece0
    have hc : clamp0 (w p.1.1) (p.1.2.1 + l * p.1.2.2) = p.1.2.1 + l * p.1.2.2 := clamp0_eq (by linarith [p.2.1]) h1
    change T_invK _ = mkX p
    rw [T_invK_eq_piece0 (by dsimp; rw [hc]; linarith [p.2.1])]
    unfold Tinv_piece0; congr 1; refine K_ext rfl ?_ rfl
    dsimp; rw [hc, add_sub_cancel_right]; exact clamp0_eq p.2.1 p.2.2.1
  · by_cases h2 : p.1.2.1 + l * p.1.2.2 ≤ l * h p.1.1
    · have hi0 : p.1.1 ≠ 0 := by intro h0; have hw0 : w p.1.1 = l * h p.1.1 := (by rw [h0, lh_zero]); exact h1 (by linarith)
      have hlh := lh_eq p.1.1 hi0
      rw [T_fwdK_eq_piece1 (le_of_not_ge h1) h2]; unfold T_piece1
      have hc : clamp0 (w (j p.1.1)) (p.1.2.1 + l * p.1.2.2 - w p.1.1) = p.1.2.1 + l * p.1.2.2 - w p.1.1 :=
        clamp0_eq (by linarith) (by linarith)
      change T_invK _ = mkX p
      rw [T_invK_eq_piece1 (by dsimp; rw [hc, j_j]; linarith [p.2.1]) (by dsimp; rw [hc]; linarith [p.2.2.1])]
      unfold Tinv_piece1; congr 1; refine K_ext (j_j p.1.1) ?_ rfl
      dsimp; rw [hc, j_j]; rw [show p.1.2.1 + l * p.1.2.2 - w p.1.1 - l * p.1.2.2 + w p.1.1 = p.1.2.1 by ring]
      exact clamp0_eq p.2.1 p.2.2.1
    · rw [T_fwdK_eq_piece2 (le_of_not_ge h2)]; unfold T_piece2
      have hc : clamp0 (w p.1.1) (p.1.2.1 + l * p.1.2.2 - l * h p.1.1) = p.1.2.1 + l * p.1.2.2 - l * h p.1.1 :=
        clamp0_eq (by linarith) (by linarith [p.2.2.1])
      change T_invK _ = mkX p
      by_cases hi0 : p.1.1 = 0
      · have hpxw : p.1.2.1 ≤ w 0 := by have := p.2.2.1; rwa [hi0] at this
        have hly0' : l * p.1.2.2 ≤ w 0 := by rw [← lh_zero]; exact mul_le_mul_of_nonneg_left (by have := p.2.2.2.2; rwa [hi0] at this) hl_pos.le
        rw [T_invK_eq_piece1 (by dsimp; rw [hc, hi0, lh_zero]; change -(w 0) ≤ _; linarith [p.2.1])
          (by dsimp; rw [hc, hi0, lh_zero]; linarith)]
        unfold Tinv_piece1; congr 1; refine K_ext (by change j p.1.1 = p.1.1; rw [hi0]; rfl) ?_ rfl
        change clamp0 (w (j p.1.1)) (clamp0 (w p.1.1) (p.1.2.1 + l * p.1.2.2 - l * h p.1.1) - l * p.1.2.2 + w (j p.1.1)) = p.1.2.1
        rw [hc, hi0, lh_zero]; change clamp0 (w 0) (p.1.2.1 + l * p.1.2.2 - w 0 - l * p.1.2.2 + w 0) = p.1.2.1
        rw [show p.1.2.1 + l * p.1.2.2 - w 0 - l * p.1.2.2 + w 0 = p.1.2.1 by ring]
        exact clamp0_eq p.2.1 hpxw
      · have hlh := lh_eq p.1.1 hi0
        rw [T_invK_eq_piece2 (by dsimp; rw [hc]; linarith [p.2.2.1])]
        unfold Tinv_piece2; congr 1; refine K_ext rfl ?_ rfl
        dsimp; rw [hc, show p.1.2.1 + l * p.1.2.2 - l * h p.1.1 - l * p.1.2.2 + l * h p.1.1 = p.1.2.1 by ring]
        exact clamp0_eq p.2.1 p.2.2.1

lemma T_fun_T_inv (x : X) : T_fun (T_inv x) = x := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  change T_fun (T_invK p) = mkX p
  have hly0 : 0 ≤ l * p.1.2.2 := mul_nonneg hl_pos.le p.2.2.2.1
  have hlyh : l * p.1.2.2 ≤ l * h p.1.1 := mul_le_mul_of_nonneg_left p.2.2.2.2 hl_pos.le
  by_cases h1 : 0 ≤ p.1.2.1 - l * p.1.2.2
  · rw [T_invK_eq_piece0 h1]; unfold Tinv_piece0
    have hc : clamp0 (w p.1.1) (p.1.2.1 - l * p.1.2.2) = p.1.2.1 - l * p.1.2.2 := clamp0_eq h1 (by linarith [p.2.2.1])
    change T_fwdK _ = mkX p
    rw [T_fwdK_eq_piece0 (by dsimp; rw [hc]; linarith [p.2.2.1])]
    unfold T_piece0; congr 1; refine K_ext rfl ?_ rfl
    dsimp; rw [hc, sub_add_cancel]; exact clamp0_eq p.2.1 p.2.2.1
  · by_cases h2 : -(w (j p.1.1)) ≤ p.1.2.1 - l * p.1.2.2
    · rw [T_invK_eq_piece1 h2 (le_of_not_ge h1)]; unfold Tinv_piece1
      have hc : clamp0 (w (j p.1.1)) (p.1.2.1 - l * p.1.2.2 + w (j p.1.1)) = p.1.2.1 - l * p.1.2.2 + w (j p.1.1) :=
        clamp0_eq (by linarith) (by linarith)
      change T_fwdK _ = mkX p
      by_cases hi0 : p.1.1 = 0
      · have hpxw : p.1.2.1 ≤ w 0 := by have := p.2.2.1; rwa [hi0] at this
        have hj0 : j 0 = 0 := rfl
        rw [T_fwdK_eq_piece2 (by dsimp; rw [hc, hi0, hj0, lh_zero]; linarith [p.2.1])]
        unfold T_piece2; congr 1; refine K_ext (by change j p.1.1 = p.1.1; rw [hi0]; rfl) ?_ rfl
        change clamp0 (w (j p.1.1)) (clamp0 (w (j p.1.1)) (p.1.2.1 - l * p.1.2.2 + w (j p.1.1)) + l * p.1.2.2 - l * h (j p.1.1)) = p.1.2.1
        rw [hc, hi0, hj0, lh_zero]
        rw [show p.1.2.1 - l * p.1.2.2 + w 0 + l * p.1.2.2 - w 0 = p.1.2.1 by ring]
        exact clamp0_eq p.2.1 hpxw
      · have hlh := lh_eq p.1.1 hi0
        rw [T_fwdK_eq_piece1 (by dsimp; rw [hc]; linarith [p.2.1]) (by dsimp; rw [hc, h_j, hlh]; linarith [p.2.2.1])]
        unfold T_piece1; congr 1; refine K_ext (j_j p.1.1) ?_ rfl
        dsimp; rw [hc, j_j, show p.1.2.1 - l * p.1.2.2 + w (j p.1.1) + l * p.1.2.2 - w (j p.1.1) = p.1.2.1 by ring]
        exact clamp0_eq p.2.1 p.2.2.1
    · have hi0 : p.1.1 ≠ 0 := by intro h0; rw [h0] at h2; change ¬ (-(w 0) ≤ p.1.2.1 - l * p.1.2.2) at h2; rw [h0, lh_zero] at hlyh; linarith [p.2.1]
      have hlh := lh_eq p.1.1 hi0
      rw [T_invK_eq_piece2 (le_of_not_ge h2)]; unfold Tinv_piece2
      have hc : clamp0 (w p.1.1) (p.1.2.1 - l * p.1.2.2 + l * h p.1.1) = p.1.2.1 - l * p.1.2.2 + l * h p.1.1 :=
        clamp0_eq (by linarith [p.2.1]) (by linarith)
      change T_fwdK _ = mkX p
      rw [T_fwdK_eq_piece2 (by dsimp; rw [hc]; linarith [p.2.1])]
      unfold T_piece2; congr 1; refine K_ext rfl ?_ rfl
      dsimp; rw [hc, show p.1.2.1 - l * p.1.2.2 + l * h p.1.1 + l * p.1.2.2 - l * h p.1.1 = p.1.2.1 by ring]
      exact clamp0_eq p.2.1 p.2.2.1

noncomputable def T_hom : X ≃ₜ X where
  toFun := T_fun
  invFun := T_inv
  left_inv := T_inv_T_fun
  right_inv := T_fun_T_inv
  continuous_toFun := continuous_T_fwdK.quotient_lift _
  continuous_invFun := continuous_T_invK.quotient_lift _

lemma T_hom_v0 : T_hom v0 = v0 := T_fwdK_of_y_zero rfl

lemma Tmap_inD {p : Fin 5 × ℝ × ℝ} (hp : inD p) : inD (Tmap p) := by
  rcases p with ⟨i, x, y⟩
  rcases hp with ⟨hx0, hxw, hy0, hyh, hne⟩
  have hly0 : 0 ≤ l * y := mul_nonneg hl_pos.le hy0
  have hlyh : l * y < l * h i := mul_lt_mul_of_pos_left hyh hl_pos
  unfold Tmap; dsimp
  split_ifs with h1 h2
  · refine ⟨by linarith, h1, hy0, hyh, ?_⟩
    rcases hne with hx | hy
    · left; have : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx); linarith
    · right; exact hy
  · have hi0 : i ≠ 0 := by intro h0; subst h0; rw [lh_zero] at h2; exact h1 h2
    have hlh := lh_eq i hi0
    have hyne : y ≠ 0 := by intro h0; rw [h0, mul_zero, add_zero] at h1; exact h1 hxw
    refine ⟨by linarith, by linarith, hy0, by rw [h_j]; exact hyh, Or.inr hyne⟩
  · have hyne : y ≠ 0 := by intro h0; rw [h0, mul_zero, add_zero] at h1; exact h1 hxw
    refine ⟨by linarith, by linarith, hy0, hyh, Or.inr hyne⟩

lemma T_hom_mkD {p : Fin 5 × ℝ × ℝ} (hp : inD p) :
    T_hom (mkX (mkD p hp)) = mkX (mkD (Tmap p) (Tmap_inD hp)) := by
  rcases p with ⟨i, x, y⟩
  rcases hp with ⟨hx0, hxw, hy0, hyh, hne⟩
  have hly0 : 0 ≤ l * y := mul_nonneg hl_pos.le hy0
  have hlyh : l * y < l * h i := mul_lt_mul_of_pos_left hyh hl_pos
  change T_fwdK (mkD (i, x, y) _) = mkX (mkD (Tmap (i, x, y)) _)
  unfold Tmap; dsimp
  split_ifs with h1 h2
  · rw [T_fwdK_eq_piece0 h1.le]; unfold T_piece0; congr 1; refine K_ext rfl ?_ rfl
    exact clamp0_eq (by linarith) h1.le
  · have hi0 : i ≠ 0 := by intro h0; subst h0; rw [lh_zero] at h2; exact h1 h2
    have hlh := lh_eq i hi0
    rw [T_fwdK_eq_piece1 (le_of_not_gt h1) h2.le]; unfold T_piece1; congr 1; refine K_ext rfl ?_ rfl
    exact clamp0_eq (by linarith) (by linarith)
  · rw [T_fwdK_eq_piece2 (le_of_not_gt h2)]; unfold T_piece2; congr 1; refine K_ext rfl ?_ rfl
    exact clamp0_eq (by linarith) (by linarith)

private lemma IsAff0_T_flat0 (x : X) (hTx : T_hom x ≠ v0) (r0 : K) (hr0 : mkX r0 = T_hom x) :
    ∃ δ > 0, ∀ r' : K, r'.1.1 = r0.1.1 →
      |r'.1.2.1 - r0.1.2.1| < δ → |r'.1.2.2 - r0.1.2.2| < δ →
      c0 (T_hom x) (mkX r') = ⟨r'.1.2.1 - r0.1.2.1, r'.1.2.2 - r0.1.2.2⟩ := by
  have he0 : e0 (T_hom x) = 1 := by classical unfold e0; exact if_neg hTx
  have hnc0 : ¬ isCorner r0 := fun hc => hTx (hr0 ▸ (mkX_eq_v0_iff r0).mpr hc)
  obtain ⟨δ, hδ, hf⟩ := c0_isFlat (T_hom x) r0 (hr0.symm ▸ (c0_self _).1) hnc0
  refine ⟨δ, hδ, fun r' hr'1 hr'2 hr'3 => ?_⟩
  have h := hf r' hr'1 hr'2 hr'3
  rw [he0, pow_one, pow_one, hr0, (c0_self _).2, zero_add] at h
  exact h

private lemma IsAff0_T_strip0 (x : X) (hTx : T_hom x ≠ v0) (q : K) (hqx : mkX q = x)
    (hz : q.1.2.1 + l * q.1.2.2 < w q.1.1) :
    ∃ δ > 0, ∀ q' : K, q'.1.1 = q.1.1 →
      |q'.1.2.1 - q.1.2.1| < δ → |q'.1.2.2 - q.1.2.2| < δ →
      c0 (T_hom x) (T_hom (mkX q')) = actPlane Tmat ⟨q'.1.2.1 - q.1.2.1, q'.1.2.2 - q.1.2.2⟩ := by
  set z0 := q.1.2.1 + l * q.1.2.2
  have hly0 : 0 ≤ l * q.1.2.2 := mul_nonneg hl_pos.le q.2.2.2.1
  let r0 : K := ⟨(q.1.1, z0, q.1.2.2), by linarith [q.2.1], hz.le, q.2.2.2.1, q.2.2.2.2⟩
  have hr0 : mkX r0 = T_hom x := by
    rw [← hqx]; change mkX r0 = T_fwdK q; rw [T_fwdK_eq_piece0 hz.le]; unfold T_piece0
    congr 1; exact K_ext rfl (clamp0_eq (by linarith [q.2.1]) hz.le).symm rfl
  obtain ⟨δ0, hδ0, hf0⟩ := IsAff0_T_flat0 x hTx r0 hr0
  let δ := min ((w q.1.1 - z0) / 3) (δ0 / 3)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
  have hdx' := abs_lt.mp hdx; have hdy' := abs_lt.mp hdy
  have hδ1 : δ ≤ (w q.1.1 - z0) / 3 := min_le_left _ _
  have hδ2 : δ ≤ δ0 / 3 := min_le_right _ _
  have hz' : q'.1.2.1 + l * q'.1.2.2 ≤ w q'.1.1 := by rw [hq'i]; nlinarith [hl_lt, hl_pos]
  change c0 (T_hom x) (T_fwdK q') = _
  rw [T_fwdK_eq_piece0 hz']; unfold T_piece0
  have hc : clamp0 (w q'.1.1) (q'.1.2.1 + l * q'.1.2.2) = q'.1.2.1 + l * q'.1.2.2 :=
    clamp0_eq (by linarith [q'.2.1, mul_nonneg hl_pos.le q'.2.2.2.1]) hz'
  let r' : K := ⟨(q'.1.1, clamp0 (w q'.1.1) (q'.1.2.1 + l * q'.1.2.2), q'.1.2.2),
    (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, q'.2.2.2.1, q'.2.2.2.2⟩
  have h := hf0 r' hq'i (by dsimp [r0, r']; rw [hc, abs_lt]; constructor <;> nlinarith [hl_lt, hl_pos])
    (by dsimp [r0, r']; exact lt_of_lt_of_le hdy (by linarith))
  change c0 (T_hom x) (mkX r') = _
  rw [h, actPlane_Tmat]; apply Complex.ext <;> simp [r0, r', hc, z0] <;> ring

private lemma IsAff0_T_strip1 (x : X) (hTx : T_hom x ≠ v0) (q : K) (hqx : mkX q = x)
    (hz1 : w q.1.1 < q.1.2.1 + l * q.1.2.2) (hz2 : q.1.2.1 + l * q.1.2.2 < l * h q.1.1) :
    ∃ δ > 0, ∀ q' : K, q'.1.1 = q.1.1 →
      |q'.1.2.1 - q.1.2.1| < δ → |q'.1.2.2 - q.1.2.2| < δ →
      c0 (T_hom x) (T_hom (mkX q')) = actPlane Tmat ⟨q'.1.2.1 - q.1.2.1, q'.1.2.2 - q.1.2.2⟩ := by
  set z0 := q.1.2.1 + l * q.1.2.2
  have hi0 : q.1.1 ≠ 0 := by intro h0; have hw0 : w q.1.1 = l * h q.1.1 := (by rw [h0, lh_zero]); linarith
  have hlh := lh_eq q.1.1 hi0
  let r0 : K := ⟨(j q.1.1, z0 - w q.1.1, q.1.2.2), by linarith, by linarith, q.2.2.2.1, by rw [h_j]; exact q.2.2.2.2⟩
  have hr0 : mkX r0 = T_hom x := by
    rw [← hqx]; change mkX r0 = T_fwdK q; rw [T_fwdK_eq_piece1 hz1.le hz2.le]; unfold T_piece1
    congr 1; exact K_ext rfl (clamp0_eq (by linarith) (by linarith)).symm rfl
  obtain ⟨δ0, hδ0, hf0⟩ := IsAff0_T_flat0 x hTx r0 hr0
  let δ := min (min ((z0 - w q.1.1) / 3) ((l * h q.1.1 - z0) / 3)) (δ0 / 3)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
  have hdx' := abs_lt.mp hdx; have hdy' := abs_lt.mp hdy
  have hδ1 : δ ≤ (z0 - w q.1.1) / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ2 : δ ≤ (l * h q.1.1 - z0) / 3 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ3 : δ ≤ δ0 / 3 := min_le_right _ _
  have hz1' : w q'.1.1 ≤ q'.1.2.1 + l * q'.1.2.2 := by rw [hq'i]; nlinarith [hl_lt, hl_pos]
  have hz2' : q'.1.2.1 + l * q'.1.2.2 ≤ l * h q'.1.1 := by rw [hq'i]; nlinarith [hl_lt, hl_pos]
  change c0 (T_hom x) (T_fwdK q') = _
  rw [T_fwdK_eq_piece1 hz1' hz2']; unfold T_piece1
  have hc : clamp0 (w (j q'.1.1)) (q'.1.2.1 + l * q'.1.2.2 - w q'.1.1) = q'.1.2.1 + l * q'.1.2.2 - w q'.1.1 :=
    clamp0_eq (by linarith) (by rw [hq'i] at hz2' ⊢; linarith)
  let r' : K := ⟨(j q'.1.1, clamp0 (w (j q'.1.1)) (q'.1.2.1 + l * q'.1.2.2 - w q'.1.1), q'.1.2.2),
    (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, q'.2.2.2.1, by rw [h_j]; exact q'.2.2.2.2⟩
  have h := hf0 r' (by dsimp [r0, r']; rw [hq'i])
    (by dsimp [r0, r']; rw [hc, hq'i, abs_lt]; constructor <;> nlinarith [hl_lt, hl_pos])
    (by dsimp [r0, r']; exact lt_of_lt_of_le hdy (by linarith))
  change c0 (T_hom x) (mkX r') = _
  rw [h, actPlane_Tmat]; apply Complex.ext
  · dsimp [r0, r', z0]; rw [hc, hq'i]; ring
  · simp [r0, r']

private lemma IsAff0_T_strip2 (x : X) (hTx : T_hom x ≠ v0) (q : K) (hqx : mkX q = x)
    (hz : l * h q.1.1 < q.1.2.1 + l * q.1.2.2) :
    ∃ δ > 0, ∀ q' : K, q'.1.1 = q.1.1 →
      |q'.1.2.1 - q.1.2.1| < δ → |q'.1.2.2 - q.1.2.2| < δ →
      c0 (T_hom x) (T_hom (mkX q')) = actPlane Tmat ⟨q'.1.2.1 - q.1.2.1, q'.1.2.2 - q.1.2.2⟩ := by
  set z0 := q.1.2.1 + l * q.1.2.2
  have hlyh : l * q.1.2.2 ≤ l * h q.1.1 := mul_le_mul_of_nonneg_left q.2.2.2.2 hl_pos.le
  let r0 : K := ⟨(q.1.1, z0 - l * h q.1.1, q.1.2.2), by linarith, by linarith [q.2.2.1], q.2.2.2.1, q.2.2.2.2⟩
  have hr0 : mkX r0 = T_hom x := by
    rw [← hqx]; change mkX r0 = T_fwdK q; rw [T_fwdK_eq_piece2 hz.le]; unfold T_piece2
    congr 1; exact K_ext rfl (clamp0_eq (by linarith) (by linarith [q.2.2.1])).symm rfl
  obtain ⟨δ0, hδ0, hf0⟩ := IsAff0_T_flat0 x hTx r0 hr0
  let δ := min ((z0 - l * h q.1.1) / 3) (δ0 / 3)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
  have hdx' := abs_lt.mp hdx; have hdy' := abs_lt.mp hdy
  have hδ1 : δ ≤ (z0 - l * h q.1.1) / 3 := min_le_left _ _
  have hδ2 : δ ≤ δ0 / 3 := min_le_right _ _
  have hz' : l * h q'.1.1 ≤ q'.1.2.1 + l * q'.1.2.2 := by rw [hq'i]; nlinarith [hl_lt, hl_pos]
  change c0 (T_hom x) (T_fwdK q') = _
  rw [T_fwdK_eq_piece2 hz']; unfold T_piece2
  have hc : clamp0 (w q'.1.1) (q'.1.2.1 + l * q'.1.2.2 - l * h q'.1.1) = q'.1.2.1 + l * q'.1.2.2 - l * h q'.1.1 :=
    clamp0_eq (by linarith) (by linarith [q'.2.2.1, mul_le_mul_of_nonneg_left q'.2.2.2.2 hl_pos.le])
  let r' : K := ⟨(q'.1.1, clamp0 (w q'.1.1) (q'.1.2.1 + l * q'.1.2.2 - l * h q'.1.1), q'.1.2.2),
    (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, q'.2.2.2.1, q'.2.2.2.2⟩
  have h := hf0 r' hq'i (by dsimp [r0, r']; rw [hc, hq'i, abs_lt]; constructor <;> nlinarith [hl_lt, hl_pos])
    (by dsimp [r0, r']; exact lt_of_lt_of_le hdy (by linarith))
  change c0 (T_hom x) (mkX r') = _
  rw [h, actPlane_Tmat]; apply Complex.ext
  · dsimp [r0, r', z0]; rw [hc, hq'i]; ring
  · simp [r0, r']

private lemma IsAff0_T_eq1 (x : X) (hTx : T_hom x ≠ v0) (q : K) (hqx : mkX q = x)
    (heq1 : q.1.2.1 + l * q.1.2.2 = w q.1.1) :
    ∃ δ > 0, ∀ q' : K, q'.1.1 = q.1.1 →
      |q'.1.2.1 - q.1.2.1| < δ → |q'.1.2.2 - q.1.2.2| < δ →
      c0 (T_hom x) (T_hom (mkX q')) = actPlane Tmat ⟨q'.1.2.1 - q.1.2.1, q'.1.2.2 - q.1.2.2⟩ := by
  set z0 := q.1.2.1 + l * q.1.2.2
  let rL : K := ⟨(q.1.1, w q.1.1, q.1.2.2), (w_pos _).le, le_rfl, q.2.2.2.1, q.2.2.2.2⟩
  let rR : K := ⟨(j q.1.1, 0, q.1.2.2), le_rfl, (w_pos _).le, q.2.2.2.1, by rw [h_j]; exact q.2.2.2.2⟩
  have hrL : mkX rL = T_hom x := by
    rw [← hqx]; change mkX rL = T_fwdK q; rw [T_fwdK_eq_piece0 heq1.le]; unfold T_piece0
    congr 1; exact K_ext rfl (by dsimp [rL]; rw [show q.1.2.1 + l * q.1.2.2 = w q.1.1 from heq1]; exact (clamp0_eq (w_pos _).le le_rfl).symm) rfl
  have hrR : mkX rR = T_hom x := by
    rw [← hrL, mkX_eq_iff]; exact kRel_symm (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
  obtain ⟨δL, hδL, hfL⟩ := IsAff0_T_flat0 x hTx rL hrL
  obtain ⟨δR, hδR, hfR⟩ := IsAff0_T_flat0 x hTx rR hrR
  let δ := min (min (δL / 3) (δR / 3)) (1 / 4)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
  have hdx' := abs_lt.mp hdx; have hdy' := abs_lt.mp hdy
  have hδ1 : δ ≤ δL / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ2 : δ ≤ δR / 3 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ3 : δ ≤ 1 / 4 := min_le_right _ _
  change c0 (T_hom x) (T_fwdK q') = _
  by_cases hle' : q'.1.2.1 + l * q'.1.2.2 ≤ w q'.1.1
  · rw [T_fwdK_eq_piece0 hle']; unfold T_piece0
    have hc : clamp0 (w q'.1.1) (q'.1.2.1 + l * q'.1.2.2) = q'.1.2.1 + l * q'.1.2.2 :=
      clamp0_eq (by linarith [q'.2.1, mul_nonneg hl_pos.le q'.2.2.2.1]) hle'
    let r' : K := ⟨(q'.1.1, clamp0 (w q'.1.1) (q'.1.2.1 + l * q'.1.2.2), q'.1.2.2),
      (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, q'.2.2.2.1, q'.2.2.2.2⟩
    have h := hfL r' hq'i (by dsimp [rL, r']; rw [hc, ← heq1, abs_lt]; constructor <;> nlinarith [hl_lt, hl_pos])
      (by dsimp [rL, r']; exact lt_of_lt_of_le hdy (by linarith))
    change c0 (T_hom x) (mkX r') = _
    rw [h, actPlane_Tmat]; apply Complex.ext <;> simp [rL, r', hc, ← heq1, z0] <;> ring
  · push Not at hle'
    by_cases hi0 : q.1.1 = 0
    · have hq'0 : q'.1.1 = 0 := hq'i.trans hi0
      have hle'0 : w 0 < q'.1.2.1 + l * q'.1.2.2 := by rwa [hq'0] at hle'
      have hq'w0 : q'.1.2.1 ≤ w 0 := by have := q'.2.2.1; rwa [hq'0] at this
      have hq'ly0 : l * q'.1.2.2 ≤ w 0 := by rw [← lh_zero]; exact mul_le_mul_of_nonneg_left (by have := q'.2.2.2.2; rwa [hq'0] at this) hl_pos.le
      rw [T_fwdK_eq_piece2 (by rw [hq'0, lh_zero]; exact hle'0.le)]; unfold T_piece2
      have hc : clamp0 (w q'.1.1) (q'.1.2.1 + l * q'.1.2.2 - l * h q'.1.1) = q'.1.2.1 + l * q'.1.2.2 - w 0 := by
        rw [hq'0, lh_zero]; exact clamp0_eq (by linarith) (by linarith)
      let r' : K := ⟨(q'.1.1, clamp0 (w q'.1.1) (q'.1.2.1 + l * q'.1.2.2 - l * h q'.1.1), q'.1.2.2),
        (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, q'.2.2.2.1, q'.2.2.2.2⟩
      have h := hfR r' (by dsimp [rR, r']; rw [hq'0, hi0]; rfl)
        (by dsimp [rR, r']; rw [hc, ← hi0, ← heq1, abs_lt]; constructor <;> nlinarith [hl_lt, hl_pos])
        (by dsimp [rR, r']; exact lt_of_lt_of_le hdy (by linarith))
      change c0 (T_hom x) (mkX r') = _
      rw [h, actPlane_Tmat]; apply Complex.ext <;> simp [rR, r', hc, ← hi0, ← heq1, z0] <;> ring
    · have hlh := lh_eq q.1.1 hi0
      have hle2' : q'.1.2.1 + l * q'.1.2.2 ≤ l * h q'.1.1 := by
        rw [hq'i, hlh]; nlinarith [hl_lt, hl_pos, w_ge_one (j q.1.1), heq1]
      rw [T_fwdK_eq_piece1 hle'.le hle2']; unfold T_piece1
      have hc : clamp0 (w (j q'.1.1)) (q'.1.2.1 + l * q'.1.2.2 - w q'.1.1) = q'.1.2.1 + l * q'.1.2.2 - w q.1.1 := by
        rw [hq'i]; exact clamp0_eq (by rw [hq'i] at hle'; linarith) (by rw [hq'i] at hle2'; linarith)
      let r' : K := ⟨(j q'.1.1, clamp0 (w (j q'.1.1)) (q'.1.2.1 + l * q'.1.2.2 - w q'.1.1), q'.1.2.2),
        (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, q'.2.2.2.1, by rw [h_j]; exact q'.2.2.2.2⟩
      have h := hfR r' (by dsimp [rR, r']; rw [hq'i])
        (by dsimp [rR, r']; rw [hc, ← heq1, abs_lt]; constructor <;> nlinarith [hl_lt, hl_pos])
        (by dsimp [rR, r']; exact lt_of_lt_of_le hdy (by linarith))
      change c0 (T_hom x) (mkX r') = _
      rw [h, actPlane_Tmat]; apply Complex.ext <;> simp [rR, r', hc, ← heq1, z0] <;> ring

private lemma IsAff0_T_eq2 (x : X) (hTx : T_hom x ≠ v0) (q : K) (hqx : mkX q = x)
    (heq1 : q.1.2.1 + l * q.1.2.2 ≠ w q.1.1) (heq2 : q.1.2.1 + l * q.1.2.2 = l * h q.1.1) :
    ∃ δ > 0, ∀ q' : K, q'.1.1 = q.1.1 →
      |q'.1.2.1 - q.1.2.1| < δ → |q'.1.2.2 - q.1.2.2| < δ →
      c0 (T_hom x) (T_hom (mkX q')) = actPlane Tmat ⟨q'.1.2.1 - q.1.2.1, q'.1.2.2 - q.1.2.2⟩ := by
  set z0 := q.1.2.1 + l * q.1.2.2
  have hi0 : q.1.1 ≠ 0 := by intro h0; have hw0 : w q.1.1 = l * h q.1.1 := (by rw [h0, lh_zero]); exact heq1 (heq2.trans hw0.symm)
  have hlh := lh_eq q.1.1 hi0
  let rL : K := ⟨(j q.1.1, w (j q.1.1), q.1.2.2), (w_pos _).le, le_rfl, q.2.2.2.1, by rw [h_j]; exact q.2.2.2.2⟩
  let rR : K := ⟨(q.1.1, 0, q.1.2.2), le_rfl, (w_pos _).le, q.2.2.2.1, q.2.2.2.2⟩
  have hrR : mkX rR = T_hom x := by
    rw [← hqx]; change mkX rR = T_fwdK q; rw [T_fwdK_eq_piece2 heq2.symm.le]; unfold T_piece2
    congr 1; exact K_ext rfl (by dsimp [rR]; rw [show q.1.2.1 + l * q.1.2.2 = l * h q.1.1 from heq2, sub_self]; exact (clamp0_eq le_rfl (w_pos _).le).symm) rfl
  have hrL : mkX rL = T_hom x := by
    rw [← hrR, mkX_eq_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, (j_j q.1.1).symm, rfl, rfl⟩))
  obtain ⟨δL, hδL, hfL⟩ := IsAff0_T_flat0 x hTx rL hrL
  obtain ⟨δR, hδR, hfR⟩ := IsAff0_T_flat0 x hTx rR hrR
  let δ := min (min (δL / 3) (δR / 3)) (1 / 4)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
  have hdx' := abs_lt.mp hdx; have hdy' := abs_lt.mp hdy
  have hδ1 : δ ≤ δL / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ2 : δ ≤ δR / 3 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ3 : δ ≤ 1 / 4 := min_le_right _ _
  change c0 (T_hom x) (T_fwdK q') = _
  by_cases hle' : q'.1.2.1 + l * q'.1.2.2 ≤ l * h q'.1.1
  · have hge1' : w q'.1.1 ≤ q'.1.2.1 + l * q'.1.2.2 := by
      rw [hq'i]; nlinarith [hl_lt, hl_pos, w_ge_one (j q.1.1), heq2, hlh]
    rw [T_fwdK_eq_piece1 hge1' hle']; unfold T_piece1
    have hc : clamp0 (w (j q'.1.1)) (q'.1.2.1 + l * q'.1.2.2 - w q'.1.1) = q'.1.2.1 + l * q'.1.2.2 - w q.1.1 := by
      rw [hq'i]; exact clamp0_eq (by rw [hq'i] at hge1'; linarith) (by rw [hq'i] at hle'; linarith)
    let r' : K := ⟨(j q'.1.1, clamp0 (w (j q'.1.1)) (q'.1.2.1 + l * q'.1.2.2 - w q'.1.1), q'.1.2.2),
      (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, q'.2.2.2.1, by rw [h_j]; exact q'.2.2.2.2⟩
    have h := hfL r' (by dsimp [rL, r']; rw [hq'i])
      (by dsimp [rL, r']; rw [hc, abs_lt]; constructor <;> nlinarith [hl_lt, hl_pos, heq2, hlh])
      (by dsimp [rL, r']; exact lt_of_lt_of_le hdy (by linarith))
    change c0 (T_hom x) (mkX r') = _
    rw [h, actPlane_Tmat]; apply Complex.ext <;> simp [rL, r', hc, z0] <;> linarith [heq2, hlh]
  · push Not at hle'
    rw [T_fwdK_eq_piece2 hle'.le]; unfold T_piece2
    have hc : clamp0 (w q'.1.1) (q'.1.2.1 + l * q'.1.2.2 - l * h q'.1.1) = q'.1.2.1 + l * q'.1.2.2 - l * h q.1.1 := by
      rw [hq'i]
      have hqw : q'.1.2.1 ≤ w q.1.1 := by have := q'.2.2.1; rwa [hq'i] at this
      have hqy : q'.1.2.2 ≤ h q.1.1 := by have := q'.2.2.2.2; rwa [hq'i] at this
      exact clamp0_eq (by rw [hq'i] at hle'; linarith) (by linarith [mul_le_mul_of_nonneg_left hqy hl_pos.le])
    let r' : K := ⟨(q'.1.1, clamp0 (w q'.1.1) (q'.1.2.1 + l * q'.1.2.2 - l * h q'.1.1), q'.1.2.2),
      (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2, q'.2.2.2.1, q'.2.2.2.2⟩
    have h := hfR r' hq'i (by dsimp [rR, r']; rw [hc, ← heq2, abs_lt]; constructor <;> nlinarith [hl_lt, hl_pos])
      (by dsimp [rR, r']; exact lt_of_lt_of_le hdy (by linarith))
    change c0 (T_hom x) (mkX r') = _
    rw [h, actPlane_Tmat]; apply Complex.ext <;> simp [rR, r', hc, ← heq2, z0] <;> ring

lemma IsAff0_T : IsAff0 Tmat T_hom := by
  refine ⟨Tmat_det, T_hom_v0, fun x hx => ?_⟩
  have hTx : T_hom x ≠ v0 := fun h => hx (T_hom.injective (h.trans T_hom_v0.symm))
  apply c0_deriv_of_local Tmat T_hom x hx hTx
  intro q hqx
  by_cases hlt1 : q.1.2.1 + l * q.1.2.2 < w q.1.1
  · exact IsAff0_T_strip0 x hTx q hqx hlt1
  by_cases hgt2 : l * h q.1.1 < q.1.2.1 + l * q.1.2.2
  · exact IsAff0_T_strip2 x hTx q hqx hgt2
  by_cases heq1 : q.1.2.1 + l * q.1.2.2 = w q.1.1
  · exact IsAff0_T_eq1 x hTx q hqx heq1
  by_cases heq2 : q.1.2.1 + l * q.1.2.2 = l * h q.1.1
  · exact IsAff0_T_eq2 x hTx q hqx heq1 heq2
  · exact IsAff0_T_strip1 x hTx q hqx (lt_of_le_of_ne (le_of_not_gt hlt1) (Ne.symm heq1))
      (lt_of_le_of_ne (le_of_not_gt hgt2) heq2)

-- 5C. F_hom' and word action
noncomputable def homeoPow (f : X ≃ₜ X) : ℕ → (X ≃ₜ X)
  | 0 => Homeomorph.refl X
  | m + 1 => (homeoPow f m).trans f

lemma homeoPow_apply (f : X ≃ₜ X) (m : ℕ) (x : X) : homeoPow f m x = f^[m] x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    change f (homeoPow f m x) = f^[m + 1] x
    rw [ih, Function.iterate_succ_apply']

lemma IsAff0_homeoPow {A : Mat} {f : X ≃ₜ X} (hf : IsAff0 A f) (m : ℕ) :
    IsAff0 (A ^ m) (homeoPow f m) := by
  induction m with
  | zero => simpa [homeoPow] using IsAff0_id
  | succ m ih =>
    rw [pow_succ']
    exact IsAff0_comp hf ih

noncomputable def F_hom' (k : Fin 6) : X ≃ₜ X :=
  (homeoPow R_hom 3).trans (homeoPow (R_hom.trans T_hom) (k.val + 1))

lemma IsAff0_F (k : Fin 6) : IsAff0 (M k) (F_hom' k) := by
  have h1 : IsAff0 (J ^ 3) (homeoPow R_hom 3) := IsAff0_homeoPow IsAff0_R 3
  have h2 : IsAff0 ((Tmat * J) ^ (k.val + 1)) (homeoPow (R_hom.trans T_hom) (k.val + 1)) :=
    IsAff0_homeoPow (IsAff0_comp IsAff0_T IsAff0_R) (k.val + 1)
  have h3 := IsAff0_comp h2 h1
  rwa [F_mat_eq k] at h3

lemma Fmap_inD (k : Fin 6) {p : Fin 5 × ℝ × ℝ} (hp : inD p) : inD (Fmap k p) := by
  have hTR : ∀ m : ℕ, ∀ q, inD q → inD ((Tmap ∘ Rmap)^[m] q) := by
    intro m; induction m with
    | zero => intro q hq; exact hq
    | succ m ih => intro q hq; rw [Function.iterate_succ_apply']; exact Tmap_inD (Rmap_inD (ih q hq))
  exact hTR (k.val + 1) _ (Rmap_inD (Rmap_inD (Rmap_inD hp)))

lemma F_hom'_mkD (k : Fin 6) {p : Fin 5 × ℝ × ℝ} (hp : inD p) :
    F_hom' k (mkX (mkD p hp)) = mkX (mkD (Fmap k p) (Fmap_inD k hp)) := by
  have hTR : ∀ m : ℕ, ∀ q (hq : inD q),
      homeoPow (R_hom.trans T_hom) m (mkX (mkD q hq)) =
      mkX (mkD ((Tmap ∘ Rmap)^[m] q) (by
        clear hp p k; induction m generalizing q with
        | zero => exact hq
        | succ m ih => rw [Function.iterate_succ_apply]; exact ih _ (Tmap_inD (Rmap_inD hq)))) := by
    intro m; induction m with
    | zero => intro q hq; rfl
    | succ m ih =>
      intro q hq
      change T_hom (R_hom (homeoPow (R_hom.trans T_hom) m (mkX (mkD q hq)))) = _
      rw [ih q hq, R_hom_mkD, T_hom_mkD]
      congr 1; apply K_ext <;> simp [Function.iterate_succ_apply']
  change homeoPow (R_hom.trans T_hom) (k.val + 1) (R_hom (R_hom (R_hom (mkX (mkD p hp))))) = _
  rw [R_hom_mkD, R_hom_mkD, R_hom_mkD, hTR]
  rfl

-- 5D. Horizontal cylinder coordinate and T^[n] fixing the n-grid
private def hCyl (i : Fin 5) : Fin 3 := ![0, 1, 1, 2, 2] i

private noncomputable def phiH (p : Fin 5 × ℝ × ℝ) : ℝ :=
  if p.1 = 2 ∨ p.1 = 4 then p.2.1 + w (j p.1) else p.2.1

private lemma phiH_bounds {p : Fin 5 × ℝ × ℝ} (hp : inD p) :
    0 ≤ phiH p ∧ phiH p < l * h p.1 := by
  rcases p with ⟨i, x, y⟩
  fin_cases i
  all_goals rcases hp with ⟨hx0, hxw, _, _, _⟩; dsimp at hx0 hxw
  · simp [phiH, lh_zero]; exact ⟨hx0, hxw⟩
  · simp [phiH, lh_eq 1 (by decide)]; exact ⟨hx0, by linarith [w_pos (j 1)]⟩
  · simp [phiH, lh_eq 2 (by decide)]; exact ⟨by linarith [w_pos (j 2)], by linarith⟩
  · simp [phiH, lh_eq 3 (by decide)]; exact ⟨hx0, by linarith [w_pos (j 3)]⟩
  · simp [phiH, lh_eq 4 (by decide)]; exact ⟨by linarith [w_pos (j 4)], by linarith⟩

private lemma phiH_inj {p q : Fin 5 × ℝ × ℝ} (hp : inD p) (hq : inD q)
    (hcyl : hCyl p.1 = hCyl q.1) (hy : p.2.2 = q.2.2) (hphi : phiH p = phiH q) : p = q := by
  rcases p with ⟨i, x, y⟩; rcases q with ⟨i', x', y'⟩
  dsimp at hcyl hy hphi
  subst hy
  fin_cases i <;> fin_cases i' <;> simp [hCyl] at hcyl
  all_goals
    rcases hp with ⟨hx0, hxw, _, _, _⟩; rcases hq with ⟨hx'0, hx'w, _, _, _⟩
    dsimp at hx0 hxw hx'0 hx'w
    simp [phiH, j] at hphi
    first | (simp [hphi]; done) | (exfalso; linarith)

private lemma Tmap_cyl_y {p : Fin 5 × ℝ × ℝ} :
    hCyl (Tmap p).1 = hCyl p.1 ∧ (Tmap p).2.2 = p.2.2 := by
  rcases p with ⟨i, x, y⟩
  have hjc : hCyl (j i) = hCyl i := by fin_cases i <;> decide
  unfold Tmap; dsimp; split_ifs <;> simp [hjc]

private lemma Tmap_phiH_step {p : Fin 5 × ℝ × ℝ} (hp : inD p) :
    ∃ k : ℤ, phiH (Tmap p) = phiH p + l * p.2.2 + (k : ℝ) * (l * h p.1) := by
  rcases p with ⟨i, x, y⟩
  unfold Tmap; dsimp
  have h0 := lh_zero
  have h1 := lh_eq 1 (by decide)
  have h2 := lh_eq 2 (by decide)
  have h3 := lh_eq 3 (by decide)
  have h4 := lh_eq 4 (by decide)
  simp only [j, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
  fin_cases i <;> split_ifs with ha hb
  all_goals
    simp [phiH, j, lh_zero]
    try first
      | (refine ⟨0, ?_⟩; push_cast; linarith)
      | (refine ⟨-1, ?_⟩; push_cast; linarith)
      | (refine ⟨1, ?_⟩; push_cast; linarith)

private lemma Tmap_iter_inD (m : ℕ) {p : Fin 5 × ℝ × ℝ} (hp : inD p) : inD (Tmap^[m] p) := by
  induction m with
  | zero => exact hp
  | succ m ih => rw [Function.iterate_succ_apply']; exact Tmap_inD ih

private lemma Tmap_iter_cyl_y (m : ℕ) (p : Fin 5 × ℝ × ℝ) :
    hCyl (Tmap^[m] p).1 = hCyl p.1 ∧ (Tmap^[m] p).2.2 = p.2.2 ∧ h (Tmap^[m] p).1 = h p.1 := by
  induction m with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hstep := Tmap_cyl_y (p := Tmap^[m] p)
    have hh : ∀ i1 i2 : Fin 5, hCyl i1 = hCyl i2 → h i1 = h i2 := by
      intro i1 i2 he; fin_cases i1 <;> fin_cases i2 <;> simp_all [hCyl, h]
    exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2.1, hh _ _ (hstep.1.trans ih.1)⟩

private lemma Tmap_iter_phiH (m : ℕ) {p : Fin 5 × ℝ × ℝ} (hp : inD p) :
    ∃ k : ℤ, phiH (Tmap^[m] p) = phiH p + (m : ℝ) * (l * p.2.2) + (k : ℝ) * (l * h p.1) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨k1, hk1⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨k2, hk2⟩ := Tmap_phiH_step (Tmap_iter_inD m hp)
    have hcy := Tmap_iter_cyl_y m p
    refine ⟨k1 + k2, ?_⟩
    rw [hk2, hk1, hcy.2.1, hcy.2.2]; push_cast; ring

lemma Tmap_pow_n_fix_grid {n : ℕ} (hn : 0 < n) {p : Fin 5 × ℝ × ℝ} (hp : inD p)
    (hy : ∃ c : ℕ, p.2.2 = (c : ℝ) * h p.1 / (n : ℝ)) : Tmap^[n] p = p := by
  obtain ⟨c, hc⟩ := hy
  obtain ⟨k, hk⟩ := Tmap_iter_phiH n hp
  have hcy := Tmap_iter_cyl_y n p
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdiff : phiH (Tmap^[n] p) - phiH p = ((c : ℤ) + k : ℤ) * (l * h p.1) := by
    rw [hk, hc]; push_cast; field_simp; ring
  have hb1 := phiH_bounds (Tmap_iter_inD n hp)
  have hb2 := phiH_bounds hp
  rw [hcy.2.2] at hb1
  have hlh_pos : 0 < l * h p.1 := mul_pos hl_pos (h_pos p.1)
  have hlt1 : (((c : ℤ) + k : ℤ) : ℝ) < 1 := by
    by_contra hge; push Not at hge
    have : l * h p.1 ≤ phiH (Tmap^[n] p) - phiH p := by rw [hdiff]; nlinarith
    linarith
  have hgt1 : (-1 : ℝ) < (((c : ℤ) + k : ℤ) : ℝ) := by
    by_contra hle; push Not at hle
    have : phiH (Tmap^[n] p) - phiH p ≤ -(l * h p.1) := by rw [hdiff]; nlinarith
    linarith
  have hck : (c : ℤ) + k = 0 := by
    have h1 : (c : ℤ) + k < 1 := by exact_mod_cast hlt1
    have h2 : (-1 : ℤ) < (c : ℤ) + k := by exact_mod_cast hgt1
    omega
  have hphi : phiH (Tmap^[n] p) = phiH p := by
    have h0 : phiH (Tmap^[n] p) - phiH p = 0 := by rw [hdiff, hck]; simp
    linarith
  exact phiH_inj (Tmap_iter_inD n hp) hp hcy.1 hcy.2.1 hphi

lemma Tmat_pow (n : ℕ) : Tmat ^ n = !![1, (n : ℝ) * l; 0, 1] := by
  induction n with
  | zero => ext i r; fin_cases i <;> fin_cases r <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i r; fin_cases i <;> fin_cases r <;>
      simp [Tmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma shears_mem_veech {n : ℕ} (hn : 0 < n) {P : Set (Fin 5 × ℝ × ℝ)}
    (hP : P ⊆ {p | ∃ (i : Fin 5) (a c : ℕ), 0 < a ∧ a < n ∧ 0 < c ∧ c < n ∧
      p = (i, (a : ℝ) * h (4 - i) / (n : ℝ), (c : ℝ) * h i / (n : ℝ))})
    (S : Set X) (hS : S.Finite)
    (hS_eq : S = insert v0 {x | ∃ p ∈ P, ∃ hp : inD p, x = mkX (mkD p hp)}) :
    !![1, (n : ℝ) * l; 0, 1] ∈ veech S (cOfS S hS) ∧
    !![1, 0; (n : ℝ) * l, 1] ∈ veech S (cOfS S hS) := by
  have hP_inD : ∀ p ∈ P, inD p := by
    intro p hpP
    obtain ⟨i, a, c, ha0, han, hc0, hcn, rfl⟩ := hP hpP
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg a) (w_pos i).le) hn_pos.le, ?_,
      div_nonneg (mul_nonneg (Nat.cast_nonneg c) (h_pos i).le) hn_pos.le, ?_, ?_⟩
    · rw [div_lt_iff₀ hn_pos]; change (a : ℝ) * w i < w i * (n : ℝ)
      have han' : (a : ℝ) < (n : ℝ) := by exact_mod_cast han
      nlinarith [w_pos i]
    · rw [div_lt_iff₀ hn_pos]
      have hcn' : (c : ℝ) < (n : ℝ) := by exact_mod_cast hcn
      nlinarith [h_pos i]
    · left; exact div_ne_zero (mul_ne_zero (by exact_mod_cast ha0.ne') (w_pos i).ne') hn_pos.ne'
  have hT_iter_mkD : ∀ m p (hp : inD p),
      homeoPow T_hom m (mkX (mkD p hp)) = mkX (mkD (Tmap^[m] p) (Tmap_iter_inD m hp)) := by
    intro m; induction m with
    | zero => intro p hp; rfl
    | succ m ih =>
      intro p hp
      change T_hom (homeoPow T_hom m (mkX (mkD p hp))) = _
      rw [ih p hp, T_hom_mkD]
      congr 1; apply K_ext <;> simp [Function.iterate_succ_apply']
  have hTn_fix_S : ∀ x ∈ S, homeoPow T_hom n x = x := by
    intro x hx
    rw [hS_eq] at hx
    rcases hx with rfl | ⟨p, hpP, hpD, rfl⟩
    · exact (IsAff0_homeoPow IsAff0_T n).2.1
    · rw [hT_iter_mkD n p hpD]
      obtain ⟨i, a, c, _, _, _, _, rfl⟩ := hP hpP
      have hfix := Tmap_pow_n_fix_grid hn hpD ⟨c, rfl⟩
      congr 1; apply K_ext <;> simp [hfix]
  have hTn_pres_S : ∀ x, homeoPow T_hom n x ∈ S ↔ x ∈ S := by
    intro x; constructor
    · intro h; have := hTn_fix_S _ h
      have h1 : (homeoPow T_hom n).symm (homeoPow T_hom n (homeoPow T_hom n x)) = (homeoPow T_hom n).symm (homeoPow T_hom n x) :=
        congrArg (homeoPow T_hom n).symm this
      rw [(homeoPow T_hom n).symm_apply_apply, (homeoPow T_hom n).symm_apply_apply] at h1
      rwa [← h1]
    · intro h; rw [hTn_fix_S x h]; exact h
  have haff_Tn : IsAff0 !![1, (n : ℝ) * l; 0, 1] (homeoPow T_hom n) := by
    rw [← Tmat_pow n]; exact IsAff0_homeoPow IsAff0_T n
  have hU : !![1, (n : ℝ) * l; 0, 1] ∈ veech S (cOfS S hS) := by
    refine ⟨haff_Tn.1, homeoPow T_hom n, hTn_pres_S, fun x hx => ?_⟩
    have hxv : x ≠ v0 := fun h => hx (h ▸ hS_eq.symm ▸ mem_insert _ _)
    exact haff_Tn.2.2 x hxv
  -- Second shear: R_hom.trans ((homeoPow T_hom n).symm.trans R_hom.symm)
  let V_hom : X ≃ₜ X := (R_hom.trans (homeoPow T_hom n).symm).trans R_hom.symm
  have haff_V_raw := IsAff0_comp (IsAff0_symm IsAff0_R) (IsAff0_comp (IsAff0_symm haff_Tn) IsAff0_R)
  have hV_mat : !![J 1 1, -J 0 1; -J 1 0, J 0 0] *
      (!![(!![1, (n : ℝ) * l; 0, 1] : Mat) 1 1, -(!![1, (n : ℝ) * l; 0, 1] : Mat) 0 1;
          -(!![1, (n : ℝ) * l; 0, 1] : Mat) 1 0, (!![1, (n : ℝ) * l; 0, 1] : Mat) 0 0] * J) =
      !![1, 0; (n : ℝ) * l, 1] := by
    ext i r; fin_cases i <;> fin_cases r <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hV_mat] at haff_V_raw
  have hV_fix_S : ∀ x ∈ S, V_hom x = x := by
    intro x hx
    rw [hS_eq] at hx
    rcases hx with rfl | ⟨p, hpP, hpD, rfl⟩
    · exact haff_V_raw.2.1
    · obtain ⟨i, a, c, ha0, han, hc0, hcn, rfl⟩ := hP hpP
      have hRp_y : ∃ c' : ℕ, (Rmap (i, (a : ℝ) * h (4 - i) / (n : ℝ), (c : ℝ) * h i / (n : ℝ))).2.2 =
          (c' : ℝ) * h (Rmap (i, (a : ℝ) * h (4 - i) / (n : ℝ), (c : ℝ) * h i / (n : ℝ))).1 / (n : ℝ) := by
        have hy_ne : (c : ℝ) * h i / (n : ℝ) ≠ 0 :=
          div_ne_zero (mul_ne_zero (by exact_mod_cast hc0.ne') (h_pos i).ne') (by exact_mod_cast hn.ne')
        refine ⟨a, ?_⟩
        simp [Rmap, hy_ne]
      have hTn_fix_R : homeoPow T_hom n (R_hom (mkX (mkD _ hpD))) = R_hom (mkX (mkD _ hpD)) := by
        rw [R_hom_mkD, hT_iter_mkD]
        have hfix := Tmap_pow_n_fix_grid hn (Rmap_inD hpD) hRp_y
        congr 1; apply K_ext <;> simp [hfix]
      have hTinv_fix_R : (homeoPow T_hom n).symm (R_hom (mkX (mkD _ hpD))) = R_hom (mkX (mkD _ hpD)) :=
        (homeoPow T_hom n).injective (by rw [(homeoPow T_hom n).apply_symm_apply, hTn_fix_R])
      change R_hom.symm ((homeoPow T_hom n).symm (R_hom (mkX (mkD _ hpD)))) = mkX (mkD _ hpD)
      rw [hTinv_fix_R, R_hom.symm_apply_apply]
  have hV_pres_S : ∀ x, V_hom x ∈ S ↔ x ∈ S := by
    intro x; constructor
    · intro h; have := hV_fix_S _ h
      have h1 := congrArg V_hom.symm this
      rw [V_hom.symm_apply_apply, V_hom.symm_apply_apply] at h1
      rwa [← h1]
    · intro h; rw [hV_fix_S x h]; exact h
  have hV : !![1, 0; (n : ℝ) * l, 1] ∈ veech S (cOfS S hS) := by
    refine ⟨haff_V_raw.1, V_hom, hV_pres_S, fun x hx => ?_⟩
    have hxv : x ≠ v0 := fun h => hx (h ▸ hS_eq.symm ▸ mem_insert _ _)
    exact haff_V_raw.2.2 x hxv
  exact ⟨hU, hV⟩

-- ============================================================
-- Section 6: Fixing v0 and upgrading Veech elements to IsAff0
-- ============================================================

private lemma isPreconnected_ball_diff_zero {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball (0 : ℂ) r \ {0}) := by
  have hpc : IsPathConnected (Metric.ball (0 : ℂ) r \ {0}) := by
    refine ⟨((r / 2 : ℝ) : ℂ), ⟨by simp [Metric.mem_ball, abs_of_pos hr]; linarith,
      by simp only [mem_singleton_iff]; exact_mod_cast (half_pos hr).ne'⟩, ?_⟩
    have hseg : ∀ u v : ℂ, u ∈ Metric.ball (0 : ℂ) r \ {0} → v ∈ Metric.ball (0 : ℂ) r \ {0} →
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v ≠ 0) →
        JoinedIn (Metric.ball (0 : ℂ) r \ {0}) u v := by
      intro u v hu hv hne
      refine ⟨⟨⟨fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * v, ?_⟩, ?_, ?_⟩, ?_⟩
      · exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul continuous_const |>.add
          ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      · simp
      · simp
      · intro t
        refine ⟨?_, hne t.1 t.2.1 t.2.2⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hu' : ‖u‖ < r := by simpa [Metric.mem_ball] using hu.1
        have hv' : ‖v‖ < r := by simpa [Metric.mem_ball] using hv.1
        have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
        have h2 : 0 ≤ (t : ℝ) := t.2.1
        calc ‖((1 - (t : ℝ) : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * v‖
            ≤ ‖((1 - (t : ℝ) : ℝ) : ℂ) * u‖ + ‖((t : ℝ) : ℂ) * v‖ := norm_add_le _ _
          _ = (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * ‖v‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
          _ < (1 - (t : ℝ)) * r + (t : ℝ) * r := by
              by_cases ht0 : (t : ℝ) = 0
              · rw [ht0]; linarith
              · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne h2 (Ne.symm ht0)
                nlinarith
          _ = r := by ring
    intro z hz
    let x0 : ℂ := ((r / 2 : ℝ) : ℂ)
    have hx0 : x0 ∈ Metric.ball (0 : ℂ) r \ {0} :=
      ⟨by simp [x0, Metric.mem_ball, abs_of_pos hr]; linarith, by simp only [mem_singleton_iff, x0]; exact_mod_cast (half_pos hr).ne'⟩
    by_cases hneg : 0 ≤ z.re ∨ z.im ≠ 0
    · apply hseg x0 z hx0 hz
      intro t ht0 ht1 heq
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, zero_mul, sub_zero, x0] at hre
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, zero_mul, add_zero, mul_zero, x0] at him
      rcases hneg with hzre | hzim
      · have h1 : (1 - t) * (r / 2) ≥ 0 := mul_nonneg (sub_nonneg.mpr ht1) (half_pos hr).le
        have h2 : t * z.re ≥ 0 := mul_nonneg ht0 hzre
        have h10 : (1 - t) * (r / 2) = 0 := by linarith
        have ht1' : t = 1 := by nlinarith
        rw [ht1'] at heq; simp at heq; exact hz.2 heq
      · rw [zero_add] at him
        have ht0' : t = 0 := (mul_eq_zero.mp him).resolve_right hzim
        rw [ht0'] at hre; linarith
    · push Not at hneg
      let w0 : ℂ := ((r / 2 : ℝ) : ℂ) * I
      have hw0 : w0 ∈ Metric.ball (0 : ℂ) r \ {0} :=
        ⟨by simp [w0, Metric.mem_ball, abs_of_pos hr]; linarith,
         by simp only [mem_singleton_iff, w0]; exact mul_ne_zero (by exact_mod_cast (half_pos hr).ne') Complex.I_ne_zero⟩
      have h1 : JoinedIn (Metric.ball (0 : ℂ) r \ {0}) x0 w0 := by
        apply hseg x0 w0 hx0 hw0
        intro t ht0 ht1 heq
        have hre := congrArg Complex.re heq
        have him := congrArg Complex.im heq
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_re, x0, w0] at hre
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_im, x0, w0] at him
        nlinarith
      have h2 : JoinedIn (Metric.ball (0 : ℂ) r \ {0}) w0 z := by
        apply hseg w0 z hw0 hz
        intro t ht0 ht1 heq
        have hre := congrArg Complex.re heq
        have him := congrArg Complex.im heq
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_re, w0, hneg.2] at hre
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_im, w0, hneg.2] at him
        nlinarith [hneg.1]
      exact h1.trans h2
  exact hpc.isConnected.isPreconnected

private lemma eq_const_of_loc_const_preconn {α : Type*} [TopologicalSpace α] {U : Set α}
    (hU : IsPreconnected U) {g : α → ℂ}
    (hloc : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, g y = g x) {x0 : α} (hx0 : x0 ∈ U) :
    ∀ x ∈ U, g x = g x0 := by
  intro x hx
  by_contra hne
  let A := interior {y | g y = g x0}
  let B := interior {y | g y ≠ g x0}
  have hsub : U ⊆ A ∪ B := by
    intro y hy
    by_cases hyeq : g y = g x0
    · left; rw [mem_interior_iff_mem_nhds]
      filter_upwards [hloc y hy] with z hz; exact hz.trans hyeq
    · right; rw [mem_interior_iff_mem_nhds]
      filter_upwards [hloc y hy] with z hz; rw [hz]; exact hyeq
  have hx0A : x0 ∈ U ∩ A := ⟨hx0, mem_interior_iff_mem_nhds.mpr (hloc x0 hx0)⟩
  have hxB : x ∈ U ∩ B := ⟨hx, mem_interior_iff_mem_nhds.mpr (by filter_upwards [hloc x hx] with z hz; rw [hz]; exact hne)⟩
  obtain ⟨y, _, hyA, hyB⟩ := hU A B isOpen_interior isOpen_interior hsub ⟨x0, hx0A⟩ ⟨x, hxB⟩
  have h1 : y ∈ {z | g z = g x0} := interior_subset hyA
  have h2 : y ∈ {z | g z ≠ g x0} := interior_subset hyB
  exact h2 h1

private lemma ω_four_ne_one : ω 4 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [ω, Complex.one_im] at him
  rw [Complex.exp_ofReal_mul_I_im] at him
  have hsin : 0 < Real.sin ((4 : ℝ) * (Real.pi / 10)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simpa using hsin.ne' him

private lemma ω_four_pow_five : ω 4 ^ 5 = 1 := by
  rw [ω_pow_five]; norm_num

private lemma ω_four_norm : ‖ω 4‖ = 1 := by
  unfold ω; exact Complex.norm_exp_ofReal_mul_I _

lemma veech_fix_v0 {S : Set X} (hS : S.Finite) (hv0 : v0 ∈ S) {A : Mat} {f : X ≃ₜ X}
    (hfS : ∀ x, f x ∈ S ↔ x ∈ S)
    (hfA : ∀ x ∉ S, ∀ᶠ z in 𝓝 x, cOfS S hS (f x) (f z) = actPlane A (cOfS S hS x z)) :
    f v0 = v0 := by
  classical
  by_contra hfv0
  set q := f v0
  have he0q : e0 q = 1 := by unfold e0; exact if_neg hfv0
  let ch0 := cOfS S hS v0
  let chq := cOfS S hS q
  have hv0_src : v0 ∈ ch0.source := ⟨(c0_self v0).1, fun h => h.2 rfl⟩
  have hq_src : q ∈ chq.source := ⟨(c0_self q).1, fun h => h.2 rfl⟩
  let V : Set X := ch0.source ∩ f ⁻¹' chq.source
  have hV_open : IsOpen V := ch0.open_source.inter (chq.open_source.preimage f.continuous)
  have hv0_V : v0 ∈ V := ⟨hv0_src, hq_src⟩
  have hW_open : IsOpen (chartV0.symm ⁻¹' V ∩ chartV0.target) := by
    rw [Set.inter_comm]
    exact chartV0.continuousOn_invFun.isOpen_inter_preimage chartV0.open_target hV_open
  have h0_W : (0 : ℂ) ∈ chartV0.symm ⁻¹' V ∩ chartV0.target := by
    refine ⟨?_, by change (0 : ℂ) ∈ Metric.ball 0 (1 / 2); simp [Metric.mem_ball]⟩
    have hinv0 : chartV0.symm 0 = v0 := by
      rw [← chartV0_apply_v0]; exact chartV0.left_inv chartV0_mem_source
    change chartV0.symm 0 ∈ V; rw [hinv0]; exact hv0_V
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hW_open 0 h0_W
  let U : Set X := chartV0.symm '' Metric.ball (0 : ℂ) r
  have hU_sub_V : U ⊆ V := by
    rintro z ⟨w, hw, rfl⟩; exact (hr_ball hw).1
  have hU_diff : U \ {v0} = chartV0.symm '' (Metric.ball (0 : ℂ) r \ {0}) := by
    ext z; constructor
    · rintro ⟨⟨w, hw, rfl⟩, hzv⟩
      refine ⟨w, ⟨hw, fun hw0 => hzv ?_⟩, rfl⟩
      rw [hw0, ← chartV0_apply_v0]; exact chartV0.left_inv chartV0_mem_source
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, fun hzv => hw0 ?_⟩
      have h1 := congrArg chartV0 hzv
      rw [chartV0.right_inv (hr_ball hw).2, chartV0_apply_v0] at h1; exact h1
  have hU_preconn : IsPreconnected (U \ {v0}) := by
    rw [hU_diff]
    exact (isPreconnected_ball_diff_zero hr_pos).image _
      (chartV0.continuousOn_invFun.mono (fun w hw => (hr_ball hw.1).2))
  let g : X → ℂ := fun z => c0 q (f z) - actPlane A ((chartV0 z) ^ 5)
  have hg_loc : ∀ y ∈ U \ {v0}, ∀ᶠ z in 𝓝 y, g z = g y := by
    intro y ⟨hyU, hyv0⟩
    have hyV : y ∈ V := hU_sub_V hyU
    have hy_notS : y ∉ S := fun hyS => hyv0 (by_contra fun hne => hyV.1.2 ⟨hyS, hne⟩)
    have hfy_notS : f y ∉ S := fun h => hy_notS ((hfS y).mp h)
    have hfy_nv0 : f y ≠ v0 := fun h => hfy_notS (h ▸ hv0)
    have hc1 : ∀ᶠ z in 𝓝 y, (chartV0 z) ^ 5 = c0 y z + (chartV0 y) ^ 5 := by
      have h := c0_compat v0 y hyV.1.1 hyv0
      simpa [c0_v0, e0] using h
    have hc2 : ∀ᶠ z in 𝓝 y, c0 q (f z) = c0 (f y) (f z) + c0 q (f y) := by
      have h := c0_compat q (f y) hyV.2.1 hfy_nv0
      simp only [he0q, pow_one] at h
      exact (f.continuous.tendsto y).eventually h
    have hc3 : ∀ᶠ z in 𝓝 y, c0 (f y) (f z) = actPlane A (c0 y z) := hfA y hy_notS
    filter_upwards [hc1, hc2, hc3] with z hz1 hz2 hz3
    dsimp [g]
    rw [hz1, hz2, hz3, actPlane_add]
    ring
  have hg_cont : ContinuousAt g v0 := by
    have h1 : ContinuousAt (fun z => c0 q (f z)) v0 :=
      ((c0 q).continuousOn_toFun.continuousAt ((c0 q).open_source.mem_nhds (c0_self q).1)).comp f.continuous.continuousAt
    have h2 : ContinuousAt (fun z => actPlane A ((chartV0 z) ^ 5)) v0 := by
      have hact : Continuous (actPlane A) :=
        continuous_mkC ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
          ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
      exact hact.continuousAt.comp ((chartV0.continuousOn_toFun.continuousAt
        (chartV0.open_source.mem_nhds chartV0_mem_source)).pow 5)
    exact h1.sub h2
  have hg_v0 : g v0 = 0 := by
    dsimp [g, q]; rw [(c0_self (f v0)).2, chartV0_apply_v0, zero_pow (by norm_num : 5 ≠ 0)]
    apply Complex.ext <;> simp [actPlane]
  have hmem_half : chartV0.symm ((r / 2 : ℝ) : ℂ) ∈ U \ {v0} := by
    rw [hU_diff]
    exact ⟨((r / 2 : ℝ) : ℂ), ⟨by simp [Metric.mem_ball, abs_of_pos hr_pos]; linarith,
      by simp only [mem_singleton_iff]; exact_mod_cast (half_pos hr_pos).ne'⟩, rfl⟩
  have hg_const : ∀ z ∈ U \ {v0}, g z = g (chartV0.symm ((r / 2 : ℝ) : ℂ)) :=
    eq_const_of_loc_const_preconn hU_preconn hg_loc hmem_half
  have hconst_zero : g (chartV0.symm ((r / 2 : ℝ) : ℂ)) = 0 := by
    let seq : ℕ → ℂ := fun k => ((r / ((k : ℝ) + 2) : ℝ) : ℂ)
    have hseq_mem : ∀ k : ℕ, seq k ∈ Metric.ball (0 : ℂ) r \ {0} := by
      intro k
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < r / ((k : ℝ) + 2) := div_pos hr_pos hk
      refine ⟨?_, by simp only [mem_singleton_iff, seq]; exact_mod_cast hdiv_pos.ne'⟩
      simp only [seq, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdiv_pos]
      rw [div_lt_iff₀ hk]; nlinarith
    have hseq_tend : Tendsto seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (Complex.continuous_ofReal.tendsto 0).comp h1
    have hinv_cont : ContinuousAt chartV0.symm 0 :=
      chartV0.continuousOn_invFun.continuousAt (chartV0.open_target.mem_nhds (by change (0 : ℂ) ∈ Metric.ball 0 (1 / 2); simp [Metric.mem_ball]))
    have hinv0 : chartV0.symm 0 = v0 := by rw [← chartV0_apply_v0]; exact chartV0.left_inv chartV0_mem_source
    have hcomp_tend : Tendsto (fun k => g (chartV0.symm (seq k))) atTop (𝓝 (g v0)) := by
      have h1 := hinv_cont.tendsto.comp hseq_tend
      rw [hinv0] at h1
      exact hg_cont.tendsto.comp h1
    have hconst_tend : Tendsto (fun k => g (chartV0.symm (seq k))) atTop (𝓝 (g (chartV0.symm ((r / 2 : ℝ) : ℂ)))) := by
      have heq : (fun k => g (chartV0.symm (seq k))) = fun _ => g (chartV0.symm ((r / 2 : ℝ) : ℂ)) := by
        funext k; exact hg_const _ (hU_diff.symm ▸ ⟨seq k, hseq_mem k, rfl⟩)
      rw [heq]; exact tendsto_const_nhds
    exact (tendsto_nhds_unique hconst_tend hcomp_tend).trans hg_v0
  let w1 : ℂ := ((r / 2 : ℝ) : ℂ)
  let w2 : ℂ := ((r / 2 : ℝ) : ℂ) * ω 4
  have hw1_mem : w1 ∈ Metric.ball (0 : ℂ) r \ {0} :=
    ⟨by simp [w1, Metric.mem_ball, abs_of_pos hr_pos]; linarith, by simp only [mem_singleton_iff, w1]; exact_mod_cast (half_pos hr_pos).ne'⟩
  have hw2_mem : w2 ∈ Metric.ball (0 : ℂ) r \ {0} :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, norm_mul, ω_four_norm, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]; linarith,
     mul_ne_zero (by exact_mod_cast (half_pos hr_pos).ne') (fun h => by have := congrArg norm h; rw [ω_four_norm, norm_zero] at this; norm_num at this)⟩
  let z1 := chartV0.symm w1
  let z2 := chartV0.symm w2
  have hz1_U : z1 ∈ U \ {v0} := hU_diff.symm ▸ ⟨w1, hw1_mem, rfl⟩
  have hz2_U : z2 ∈ U \ {v0} := hU_diff.symm ▸ ⟨w2, hw2_mem, rfl⟩
  have hz12_ne : z1 ≠ z2 := by
    intro h
    have h1 := congrArg chartV0 h
    rw [chartV0.right_inv (hr_ball hw1_mem.1).2, chartV0.right_inv (hr_ball hw2_mem.1).2] at h1
    have h2 : w1 * 1 = w1 * ω 4 := by simpa [w1, w2] using h1
    exact ω_four_ne_one (mul_left_cancel₀ hw1_mem.2 h2).symm
  have hpow_eq : (chartV0 z1) ^ 5 = (chartV0 z2) ^ 5 := by
    rw [chartV0.right_inv (hr_ball hw1_mem.1).2, chartV0.right_inv (hr_ball hw2_mem.1).2]
    dsimp [w1, w2]; rw [mul_pow, ω_four_pow_five, mul_one]
  have hfz_eq : c0 q (f z1) = c0 q (f z2) := by
    have h1 : g z1 = 0 := (hg_const z1 hz1_U).trans hconst_zero
    have h2 : g z2 = 0 := (hg_const z2 hz2_U).trans hconst_zero
    dsimp [g] at h1 h2
    rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2, hpow_eq]
  have hfz1_src : f z1 ∈ (c0 q).source := (hU_sub_V hz1_U.1).2.1
  have hfz2_src : f z2 ∈ (c0 q).source := (hU_sub_V hz2_U.1).2.1
  exact hz12_ne (f.injective ((c0 q).injOn hfz1_src hfz2_src hfz_eq))

lemma veech_isAff0 {S : Set X} (hS : S.Finite) (hv0 : v0 ∈ S) {A : Mat} {f : X ≃ₜ X}
    (hdet : A.det = 1) (hfS : ∀ x, f x ∈ S ↔ x ∈ S)
    (hfA : ∀ x ∉ S, ∀ᶠ z in 𝓝 x, cOfS S hS (f x) (f z) = actPlane A (cOfS S hS x z)) :
    IsAff0 A f := by
  classical
  have hfv0 : f v0 = v0 := veech_fix_v0 hS hv0 hfS hfA
  refine ⟨hdet, hfv0, fun x hx => ?_⟩
  by_cases hxS : x ∈ S
  · set q := f x
    have hq_nv0 : q ≠ v0 := fun h => hx (f.injective (h.trans hfv0.symm))
    have he0x : e0 x = 1 := by unfold e0; exact if_neg hx
    have he0q : e0 q = 1 := by unfold e0; exact if_neg hq_nv0
    let chx := cOfS S hS x
    let chq := cOfS S hS q
    let V : Set X := chx.source ∩ f ⁻¹' chq.source
    have hV_open : IsOpen V := chx.open_source.inter (chq.open_source.preimage f.continuous)
    have hx_V : x ∈ V := ⟨⟨(c0_self x).1, fun h => h.2 rfl⟩, ⟨(c0_self q).1, fun h => h.2 rfl⟩⟩
    have hW_open : IsOpen ((c0 x).symm ⁻¹' V ∩ (c0 x).target) := by
      rw [Set.inter_comm]
      exact (c0 x).continuousOn_invFun.isOpen_inter_preimage (c0 x).open_target hV_open
    have h0_W : (0 : ℂ) ∈ (c0 x).symm ⁻¹' V ∩ (c0 x).target := by
      have h0t : (0 : ℂ) ∈ (c0 x).target := (c0_self x).2 ▸ (c0 x).map_source (c0_self x).1
      have hinv0 : (c0 x).symm 0 = x := by rw [← (c0_self x).2]; exact (c0 x).left_inv (c0_self x).1
      exact ⟨by change (c0 x).symm 0 ∈ V; rw [hinv0]; exact hx_V, h0t⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hW_open 0 h0_W
    let U : Set X := (c0 x).symm '' Metric.ball (0 : ℂ) r
    have hU_open : IsOpen U := by
      have heq : U = (c0 x).source ∩ (c0 x) ⁻¹' Metric.ball 0 r := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨(c0 x).map_target (hr_ball hw).2, by rw [mem_preimage, (c0 x).right_inv (hr_ball hw).2]; exact hw⟩
        · rintro ⟨hz1, hz2⟩
          exact ⟨c0 x z, hz2, (c0 x).left_inv hz1⟩
      rw [heq]
      exact (c0 x).continuousOn_toFun.isOpen_inter_preimage (c0 x).open_source Metric.isOpen_ball
    have hx_U : x ∈ U := ⟨0, Metric.mem_ball_self hr_pos, by rw [← (c0_self x).2]; exact (c0 x).left_inv (c0_self x).1⟩
    have hU_sub_V : U ⊆ V := by rintro z ⟨w, hw, rfl⟩; exact (hr_ball hw).1
    have hU_diff : U \ {x} = (c0 x).symm '' (Metric.ball (0 : ℂ) r \ {0}) := by
      ext z; constructor
      · rintro ⟨⟨w, hw, rfl⟩, hzx⟩
        refine ⟨w, ⟨hw, fun hw0 => hzx ?_⟩, rfl⟩
        rw [hw0, ← (c0_self x).2]; exact (c0 x).left_inv (c0_self x).1
      · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, fun hzx => hw0 ?_⟩
        have h1 := congrArg (c0 x) hzx
        rw [(c0 x).right_inv (hr_ball hw).2, (c0_self x).2] at h1; exact h1
    have hU_preconn : IsPreconnected (U \ {x}) := by
      rw [hU_diff]
      exact (isPreconnected_ball_diff_zero hr_pos).image _
        ((c0 x).continuousOn_invFun.mono (fun w hw => (hr_ball hw.1).2))
    let g : X → ℂ := fun z => c0 q (f z) - actPlane A (c0 x z)
    have hg_loc : ∀ y ∈ U \ {x}, ∀ᶠ z in 𝓝 y, g z = g y := by
      intro y ⟨hyU, hyx⟩
      have hyV : y ∈ V := hU_sub_V hyU
      have hy_notS : y ∉ S := fun hyS => hyx (by_contra fun hne => hyV.1.2 ⟨hyS, hne⟩)
      have hyv0 : y ≠ v0 := fun h => hy_notS (h ▸ hv0)
      have hfy_notS : f y ∉ S := fun h => hy_notS ((hfS y).mp h)
      have hfy_nv0 : f y ≠ v0 := fun h => hfy_notS (h ▸ hv0)
      have hc1 : ∀ᶠ z in 𝓝 y, c0 x z = c0 y z + c0 x y := by
        have h := c0_compat x y hyV.1.1 hyv0; simp only [he0x, pow_one] at h; exact h
      have hc2 : ∀ᶠ z in 𝓝 y, c0 q (f z) = c0 (f y) (f z) + c0 q (f y) := by
        have h := c0_compat q (f y) hyV.2.1 hfy_nv0; simp only [he0q, pow_one] at h
        exact (f.continuous.tendsto y).eventually h
      have hc3 : ∀ᶠ z in 𝓝 y, c0 (f y) (f z) = actPlane A (c0 y z) := hfA y hy_notS
      filter_upwards [hc1, hc2, hc3] with z hz1 hz2 hz3
      dsimp [g]; rw [hz1, hz2, hz3, actPlane_add]; ring
    have hg_cont : ContinuousAt g x := by
      have h1 : ContinuousAt (fun z => c0 q (f z)) x :=
        ((c0 q).continuousOn_toFun.continuousAt ((c0 q).open_source.mem_nhds (c0_self q).1)).comp f.continuous.continuousAt
      have h2 : ContinuousAt (fun z => actPlane A (c0 x z)) x := by
        have hact : Continuous (actPlane A) :=
          continuous_mkC ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
            ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
        exact hact.continuousAt.comp ((c0 x).continuousOn_toFun.continuousAt ((c0 x).open_source.mem_nhds (c0_self x).1))
      exact h1.sub h2
    have hg_x : g x = 0 := by
      dsimp [g, q]; rw [(c0_self (f x)).2, (c0_self x).2]
      apply Complex.ext <;> simp [actPlane]
    have hmem_half : (c0 x).symm ((r / 2 : ℝ) : ℂ) ∈ U \ {x} := by
      rw [hU_diff]
      exact ⟨((r / 2 : ℝ) : ℂ), ⟨by simp [Metric.mem_ball, abs_of_pos hr_pos]; linarith,
        by simp only [mem_singleton_iff]; exact_mod_cast (half_pos hr_pos).ne'⟩, rfl⟩
    have hg_const : ∀ z ∈ U \ {x}, g z = g ((c0 x).symm ((r / 2 : ℝ) : ℂ)) :=
      eq_const_of_loc_const_preconn hU_preconn hg_loc hmem_half
    have hconst_zero : g ((c0 x).symm ((r / 2 : ℝ) : ℂ)) = 0 := by
      let seq : ℕ → ℂ := fun k => ((r / ((k : ℝ) + 2) : ℝ) : ℂ)
      have hseq_mem : ∀ k : ℕ, seq k ∈ Metric.ball (0 : ℂ) r \ {0} := by
        intro k
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hdiv_pos : 0 < r / ((k : ℝ) + 2) := div_pos hr_pos hk
        refine ⟨?_, by simp only [mem_singleton_iff, seq]; exact_mod_cast hdiv_pos.ne'⟩
        simp only [seq, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdiv_pos]
        rw [div_lt_iff₀ hk]; nlinarith
      have hseq_tend : Tendsto seq atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact (Complex.continuous_ofReal.tendsto 0).comp h1
      have hinv_cont : ContinuousAt (c0 x).symm 0 :=
        (c0 x).continuousOn_invFun.continuousAt ((c0 x).open_target.mem_nhds ((c0_self x).2 ▸ (c0 x).map_source (c0_self x).1))
      have hinv0 : (c0 x).symm 0 = x := by rw [← (c0_self x).2]; exact (c0 x).left_inv (c0_self x).1
      have hcomp_tend : Tendsto (fun k => g ((c0 x).symm (seq k))) atTop (𝓝 (g x)) := by
        have h1 := hinv_cont.tendsto.comp hseq_tend
        rw [hinv0] at h1
        exact hg_cont.tendsto.comp h1
      have hconst_tend : Tendsto (fun k => g ((c0 x).symm (seq k))) atTop (𝓝 (g ((c0 x).symm ((r / 2 : ℝ) : ℂ)))) := by
        have heq : (fun k => g ((c0 x).symm (seq k))) = fun _ => g ((c0 x).symm ((r / 2 : ℝ) : ℂ)) := by
          funext k; exact hg_const _ (hU_diff.symm ▸ ⟨seq k, hseq_mem k, rfl⟩)
        rw [heq]; exact tendsto_const_nhds
      exact (tendsto_nhds_unique hconst_tend hcomp_tend).trans hg_x
    filter_upwards [hU_open.mem_nhds hx_U] with z hzU
    by_cases hzx : z = x
    · subst hzx; exact sub_eq_zero.mp hg_x
    · exact sub_eq_zero.mp ((hg_const z ⟨hzU, hzx⟩).trans hconst_zero)
  · exact hfA x hxS

-- ============================================================
-- Section 7: Saddle connections, cylinder bounds, and uniqueness
-- ============================================================

def SC (v : ℂ) : Prop :=
  v ≠ 0 ∧ ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = v0 ∧ γ 1 = v0 ∧
    (∀ t ∈ Ioo 0 1, γ t ≠ v0) ∧
    (∀ t ∈ Ioo 0 1, ∀ᶠ s in 𝓝 t, c0 (γ t) (γ s) = ((s - t : ℝ) : ℂ) * v)

lemma SC_neg {v : ℂ} (hv : SC v) : SC (-v) := by
  obtain ⟨hv0, γ, hcont, h0, h1, hnv, hloc⟩ := hv
  refine ⟨neg_ne_zero.mpr hv0, fun t => γ (1 - t), ?_, by simp [h1], by simp [h0], ?_, ?_⟩
  · exact hcont.comp (continuous_const.sub continuous_id).continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · intro t ht; exact hnv (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · intro t ht
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp := ((continuous_const.sub continuous_id).tendsto t).eventually (hloc (1 - t) ht')
    filter_upwards [hcomp] with s hs
    simp only [Pi.sub_apply, id_eq] at hs
    rw [hs]; push_cast; ring

lemma SC_map {A : Mat} {f : X ≃ₜ X} (hf : IsAff0 A f) {v : ℂ} (hv : SC v) :
    SC (actPlane A v) := by
  obtain ⟨hv0, γ, hcont, h0, h1, hnv, hloc⟩ := hv
  have hAv0 : actPlane A v ≠ 0 := by
    intro h
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hf.1
    let Ainv : Mat := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
    have hmul : Ainv * A = 1 := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [Ainv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    have h1 := congrArg (actPlane Ainv) h
    rw [← actPlane_mul, hmul, actPlane_one] at h1
    have h2 : actPlane Ainv 0 = 0 := by apply Complex.ext <;> simp [actPlane]
    exact hv0 (h1.trans h2)
  refine ⟨hAv0, fun t => f (γ t), f.continuous.comp_continuousOn hcont,
    by dsimp; rw [h0, hf.2.1], by dsimp; rw [h1, hf.2.1],
    fun t ht h => hnv t ht (f.injective (h.trans hf.2.1.symm)), ?_⟩
  intro t ht
  have hgt_cont : ContinuousAt γ t := hcont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hf_loc := hgt_cont.tendsto.eventually (hf.2.2 (γ t) (hnv t ht))
  filter_upwards [hf_loc, hloc t ht] with s hs1 hs2
  rw [hs1, hs2, actPlane_smul_real]

private lemma rect_seg_SC (i : Fin 5) (vx vy : ℝ)
    (hne : vx ≠ 0 ∨ vy ≠ 0) (hvx0 : 0 ≤ vx) (hvxw : vx ≤ w i) (hvy0 : 0 ≤ vy) (hvyh : vy ≤ h i)
    (hend : (vx = 0 ∨ vx = w i) ∧ (vy = 0 ∨ vy = h i)) :
    SC ⟨vx, vy⟩ := by
  have hv_ne : (⟨vx, vy⟩ : ℂ) ≠ 0 := by
    intro h
    rcases hne with hx | hy
    · exact hx (congrArg Complex.re h)
    · exact hy (congrArg Complex.im h)
  let γK : ℝ → K := fun t =>
    ⟨(i, clamp0 (w i) (t * vx), clamp0 (h i) (t * vy)),
      (clamp0_mem (w_pos i).le).1, (clamp0_mem (w_pos i).le).2,
      (clamp0_mem (h_pos i).le).1, (clamp0_mem (h_pos i).le).2⟩
  have hγK_cont : Continuous γK := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.prodMk
      (((continuous_clamp0 (w i)).comp (continuous_id.mul continuous_const)).prodMk
       ((continuous_clamp0 (h i)).comp (continuous_id.mul continuous_const)))
  have hγK_val : ∀ t ∈ Icc (0 : ℝ) 1, (γK t).1.2.1 = t * vx ∧ (γK t).1.2.2 = t * vy := by
    intro t ht
    exact ⟨clamp0_eq (mul_nonneg ht.1 hvx0) (by nlinarith [ht.2]),
           clamp0_eq (mul_nonneg ht.1 hvy0) (by nlinarith [ht.2])⟩
  refine ⟨hv_ne, fun t => mkX (γK t), (continuous_quotient_mk'.comp hγK_cont).continuousOn, ?_, ?_, ?_, ?_⟩
  · rw [mkX_eq_v0_iff]
    have hv0 := hγK_val 0 ⟨le_rfl, zero_le_one⟩
    exact ⟨Or.inl (by rw [hv0.1, zero_mul]), Or.inl (by rw [hv0.2, zero_mul])⟩
  · rw [mkX_eq_v0_iff]
    have hv1 := hγK_val 1 ⟨zero_le_one, le_rfl⟩
    unfold isCorner; rw [hv1.1, hv1.2, one_mul, one_mul]; exact hend
  · intro t ht htv0
    rw [mkX_eq_v0_iff] at htv0
    have htv := hγK_val t ⟨ht.1.le, ht.2.le⟩
    unfold isCorner at htv0; rw [htv.1, htv.2] at htv0
    rcases hne with hx | hy
    · have hxpos : 0 < vx := lt_of_le_of_ne hvx0 (Ne.symm hx)
      rcases htv0.1 with h0 | hw
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    · have hypos : 0 < vy := lt_of_le_of_ne hvy0 (Ne.symm hy)
      rcases htv0.2 with h0 | hh
      · nlinarith [ht.1]
      · nlinarith [ht.2]
  · intro t ht
    have hnv : mkX (γK t) ≠ v0 := by
      intro htv0; rw [mkX_eq_v0_iff] at htv0
      have htv := hγK_val t ⟨ht.1.le, ht.2.le⟩
      unfold isCorner at htv0; rw [htv.1, htv.2] at htv0
      rcases hne with hx | hy
      · have hxpos : 0 < vx := lt_of_le_of_ne hvx0 (Ne.symm hx)
        rcases htv0.1 with h0 | hw <;> nlinarith [ht.1, ht.2]
      · have hypos : 0 < vy := lt_of_le_of_ne hvy0 (Ne.symm hy)
        rcases htv0.2 with h0 | hh <;> nlinarith [ht.1, ht.2]
    have hnc : ¬ isCorner (γK t) := fun hc => hnv ((mkX_eq_v0_iff _).mpr hc)
    obtain ⟨δ, hδ, hfl⟩ := c0_isFlat (mkX (γK t)) (γK t) (c0_self _).1 hnc
    have he0 : e0 (mkX (γK t)) = 1 := by classical unfold e0; exact if_neg hnv
    let ε := min (min t (1 - t)) (δ / (w i + h i + 1))
    have hε : 0 < ε := lt_min (lt_min ht.1 (sub_pos.mpr ht.2))
      (div_pos hδ (by linarith [w_pos i, h_pos i]))
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
      have h1 := abs_lt.mp hs
      have h2 : ε ≤ t := le_trans (min_le_left _ _) (min_le_left _ _)
      have h3 : ε ≤ 1 - t := le_trans (min_le_left _ _) (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hst_δ : |s - t| < δ / (w i + h i + 1) := lt_of_lt_of_le hs (min_le_right _ _)
    have htv := hγK_val t ⟨ht.1.le, ht.2.le⟩
    have hsv := hγK_val s hs_Icc
    have hwh_pos : 0 < w i + h i + 1 := by linarith [w_pos i, h_pos i]
    have hdx : |(γK s).1.2.1 - (γK t).1.2.1| < δ := by
      rw [hsv.1, htv.1, ← sub_mul, abs_mul, abs_of_nonneg hvx0]
      have hmul : |s - t| * (w i + h i + 1) < δ := (lt_div_iff₀ hwh_pos).mp hst_δ
      nlinarith [abs_nonneg (s - t), h_pos i]
    have hdy : |(γK s).1.2.2 - (γK t).1.2.2| < δ := by
      rw [hsv.2, htv.2, ← sub_mul, abs_mul, abs_of_nonneg hvy0]
      have hmul : |s - t| * (w i + h i + 1) < δ := (lt_div_iff₀ hwh_pos).mp hst_δ
      nlinarith [abs_nonneg (s - t), w_pos i]
    have h := hfl (γK s) rfl hdx hdy
    rw [he0, pow_one, pow_one, (c0_self _).2, zero_add] at h
    rw [h, hsv.1, htv.1, hsv.2, htv.2]
    apply Complex.ext <;> simp <;> ring

noncomputable def eVec : Fin 7 → ℂ :=
  ![⟨1, 0⟩, ⟨l, 1⟩, ⟨b, l⟩, ⟨b, b⟩, ⟨l, b⟩, ⟨1, l⟩, ⟨0, 1⟩]

lemma SC_eVec (k : Fin 7) : SC (eVec k) := by
  fin_cases k
  · exact rect_seg_SC 4 1 0 (Or.inl one_ne_zero) zero_le_one (by simp [w, h]) le_rfl (h_pos 4).le
      ⟨Or.inr (by simp [w, h]), Or.inl rfl⟩
  · exact rect_seg_SC 0 l 1 (Or.inr one_ne_zero) hl_pos.le (by simp [w, h]) zero_le_one (by simp [h])
      ⟨Or.inr (by simp [w, h]), Or.inr (by simp [h])⟩
  · exact rect_seg_SC 3 b l (Or.inl hb_pos.ne') hb_pos.le (by simp [w, h]) hl_pos.le (by simp [h])
      ⟨Or.inr (by simp [w, h]), Or.inr (by simp [h])⟩
  · exact rect_seg_SC 2 b b (Or.inl hb_pos.ne') hb_pos.le (by simp [w, h]) hb_pos.le (by simp [h])
      ⟨Or.inr (by simp [w, h]), Or.inr (by simp [h])⟩
  · exact rect_seg_SC 1 l b (Or.inl hl_pos.ne') hl_pos.le (by simp [w, h]) hb_pos.le (by simp [h])
      ⟨Or.inr (by simp [w, h]), Or.inr (by simp [h])⟩
  · exact rect_seg_SC 4 1 l (Or.inl one_ne_zero) zero_le_one (by simp [w, h]) hl_pos.le (by simp [h])
      ⟨Or.inr (by simp [w, h]), Or.inr (by simp [h])⟩
  · exact rect_seg_SC 0 0 1 (Or.inr one_ne_zero) le_rfl (w_pos 0).le zero_le_one (by simp [h])
      ⟨Or.inl rfl, Or.inr (by simp [h])⟩

private lemma pow_five_eq_one_of_norm_sub_lt {ζ : ℂ} (h5 : ζ ^ 5 = 1) (hd : ‖ζ - 1‖ < 1 / 4) :
    ζ = 1 := by
  have hnorm : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ 5 = 1 := by rw [← norm_pow, h5, norm_one]
    nlinarith [norm_nonneg ζ, sq_nonneg (‖ζ‖ - 1), sq_nonneg (‖ζ‖ ^ 2 - 1)]
  have hfac : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by linear_combination h5
  rcases mul_eq_zero.mp hfac with h0 | hsum
  · exact sub_eq_zero.mp h0
  · exfalso
    have hdiff : (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) - 5 =
        (ζ - 1) * (ζ ^ 3 + 2 * ζ ^ 2 + 3 * ζ + 4) := by ring
    have hbd1 : ‖ζ ^ 3 + 2 * ζ ^ 2 + 3 * ζ + 4‖ ≤ 10 := by
      calc ‖ζ ^ 3 + 2 * ζ ^ 2 + 3 * ζ + 4‖
          ≤ ‖ζ ^ 3 + 2 * ζ ^ 2 + 3 * ζ‖ + ‖(4 : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖ζ ^ 3 + 2 * ζ ^ 2‖ + ‖3 * ζ‖) + 4 := by gcongr; exact norm_add_le _ _; simp
        _ ≤ ((‖ζ ^ 3‖ + ‖2 * ζ ^ 2‖) + 3) + 4 := by
            gcongr; exact norm_add_le _ _
            rw [norm_mul, hnorm, mul_one]; norm_num
        _ = 10 := by rw [norm_pow, hnorm, one_pow, norm_mul, norm_pow, hnorm, one_pow, mul_one]; norm_num
    have h5lt : ‖(5 : ℂ)‖ < 5 := by
      have heq : ‖(-5 : ℂ)‖ = ‖(ζ - 1) * (ζ ^ 3 + 2 * ζ ^ 2 + 3 * ζ + 4)‖ := by
        rw [← hdiff, hsum, zero_sub]
      rw [norm_neg] at heq
      rw [heq, norm_mul]
      nlinarith [norm_nonneg (ζ - 1)]
    norm_num at h5lt

private lemma sector_smul_pos {q : Fin 20} {z : ℂ} (hz : z ∈ sector q) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℝ) : ℂ) * z ∈ sector q := by
  refine ⟨?_, ?_⟩
  · change 0 ≤ (((c : ℝ) : ℂ) * z * ω (20 - q.val)).im
    rw [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg hc hz.1
  · change (((c : ℝ) : ℂ) * z * ω (20 - (q.val + 1))).im ≤ 0
    rw [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hc hz.2

private lemma SC_depart_v0 {v : ℂ} (hv0 : v ≠ 0) {γ : ℝ → X}
    (hcont : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = v0)
    (hnv : ∀ t ∈ Ioo 0 1, γ t ≠ v0)
    (hloc : ∀ t ∈ Ioo 0 1, ∀ᶠ s in 𝓝 t, c0 (γ t) (γ s) = ((s - t : ℝ) : ℂ) * v) :
    ∃ (δ : ℝ) (q : Fin 20) (u0 : ℂ), 0 < δ ∧ δ ≤ 1 ∧ u0 ∈ sector q ∧ u0 ^ 5 = v ∧
      ∀ t ∈ Ioo 0 δ, ‖((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0‖ < 1 / 2 ∧
        γ t = invV0Piece q (((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) := by
  have hcont0 : ContinuousWithinAt γ (Icc 0 1) 0 := hcont 0 ⟨le_rfl, zero_le_one⟩
  have hpre : γ ⁻¹' chartV0.source ∈ 𝓝[Icc (0 : ℝ) 1] 0 :=
    hcont0 (chartV0.open_source.mem_nhds (h0.symm ▸ chartV0_mem_source))
  rw [Metric.mem_nhdsWithin_iff] at hpre
  obtain ⟨δ0, hδ0, hball0⟩ := hpre
  let δ := min (min (δ0 / 2) 1) (1 / (64 * ‖v‖))
  have hδ : 0 < δ := lt_min (lt_min (half_pos hδ0) one_pos) (div_pos one_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hv0)))
  have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hsrc : ∀ t ∈ Icc 0 δ, γ t ∈ chartV0.source := by
    intro t ht
    apply hball0
    refine ⟨?_, ⟨ht.1, le_trans ht.2 hδ_le1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ0))
  let F : ℝ → ℂ := fun t => (chartV0 (γ t)) ^ 5 - (t : ℂ) * v
  have hF_loc : ∀ t ∈ Ioo 0 δ, ∀ᶠ s in 𝓝 t, F s = F t := by
    intro t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hδ_le1⟩
    have hgt_src : γ t ∈ chartV0.source := hsrc t ⟨ht.1.le, ht.2.le⟩
    have hgt_cont : ContinuousAt γ t := hcont.continuousAt (Icc_mem_nhds ht1.1 ht1.2)
    have hcomp := hgt_cont.tendsto.eventually (c0_compat v0 (γ t) (c0_v0.symm ▸ hgt_src) (hnv t ht1))
    simp only [c0_v0, e0, if_true] at hcomp
    filter_upwards [hcomp, hloc t ht1] with s hs1 hs2
    dsimp [F]; rw [hs1, hs2]; push_cast; ring
  have hF_const : ∀ t ∈ Ioo 0 δ, F t = F (δ / 2) :=
    eq_const_of_loc_const_preconn isPreconnected_Ioo hF_loc ⟨half_pos hδ, half_lt_self hδ⟩
  have hF_cont0 : ContinuousWithinAt F (Icc 0 δ) 0 := by
    have h1 : ContinuousWithinAt (fun t => chartV0 (γ t)) (Icc 0 δ) 0 :=
      (chartV0.continuousOn_toFun.continuousAt (chartV0.open_source.mem_nhds (h0.symm ▸ chartV0_mem_source))).comp_continuousWithinAt
        (hcont.mono (fun t ht => ⟨ht.1, le_trans ht.2 hδ_le1⟩) 0 ⟨le_rfl, hδ.le⟩)
    exact (h1.pow 5).sub ((Complex.continuous_ofReal.continuousWithinAt).mul continuousWithinAt_const)
  have hF0 : F 0 = 0 := by simp [F, h0, chartV0_apply_v0]
  have hF_zero : ∀ t ∈ Ioo 0 δ, F t = 0 := by
    let seq : ℕ → ℝ := fun k => δ / ((k : ℝ) + 2)
    have hseq_mem : ∀ k : ℕ, seq k ∈ Ioo 0 δ := by
      intro k
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      exact ⟨div_pos hδ hk, (div_lt_iff₀ hk).mpr (by nlinarith)⟩
    have hseq_tend : Tendsto seq atTop (𝓝[Icc 0 δ] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k => ⟨(hseq_mem k).1.le, (hseq_mem k).2.le⟩⟩
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k => F (seq k)) atTop (𝓝 0) := hF0 ▸ hF_cont0.tendsto.comp hseq_tend
    have h2 : Tendsto (fun k => F (seq k)) atTop (𝓝 (F (δ / 2))) := by
      have : (fun k => F (seq k)) = fun _ => F (δ / 2) := funext fun k => hF_const _ (hseq_mem k)
      rw [this]; exact tendsto_const_nhds
    have hval : F (δ / 2) = 0 := tendsto_nhds_unique h2 h1
    intro t ht; exact (hF_const t ht).trans hval
  have hpow5 : ∀ t ∈ Ioo 0 δ, (chartV0 (γ t)) ^ 5 = (t : ℂ) * v := fun t ht => sub_eq_zero.mp (hF_zero t ht)
  let φ : ℝ → ℂ := fun t => chartV0 (γ t) / ((t ^ (1 / 5 : ℝ) : ℝ) : ℂ)
  have hφ_pow5 : ∀ t ∈ Ioo 0 δ, (φ t) ^ 5 = v := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hrpow : (t ^ (1 / 5 : ℝ)) ^ 5 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
    dsimp [φ]; rw [div_pow, hpow5 t ht, ← Complex.ofReal_pow, hrpow, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]
  have hφ_ne0 : ∀ t ∈ Ioo 0 δ, φ t ≠ 0 := fun t ht h => hv0 (by rw [← hφ_pow5 t ht, h]; simp)
  have hφ_cont : ContinuousOn φ (Ioo 0 δ) := by
    intro t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hδ_le1⟩
    have h1 : ContinuousAt (fun s => chartV0 (γ s)) t :=
      (chartV0.continuousOn_toFun.continuousAt (chartV0.open_source.mem_nhds (hsrc t ⟨ht.1.le, ht.2.le⟩))).comp
        (hcont.continuousAt (Icc_mem_nhds ht1.1 ht1.2))
    have h2 : ContinuousAt (fun s : ℝ => ((s ^ (1 / 5 : ℝ) : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const t (1 / 5 : ℝ) (Or.inl ht.1.ne'))
    exact (h1.div h2 (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht.1 _).ne')).continuousWithinAt
  have hφ_loc : ∀ t ∈ Ioo 0 δ, ∀ᶠ s in 𝓝 t, φ s = φ t := by
    intro t ht
    have hcont_t : ContinuousAt φ t := hφ_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hrat_cont : ContinuousAt (fun s => φ s / φ t) t := hcont_t.div continuousAt_const (hφ_ne0 t ht)
    have hball := hrat_cont.tendsto.eventually (Metric.ball_mem_nhds (φ t / φ t) (by norm_num : (0 : ℝ) < 1 / 4))
    rw [div_self (hφ_ne0 t ht)] at hball
    filter_upwards [hball, Ioo_mem_nhds ht.1 ht.2] with s hs hsIoo
    have h5 : (φ s / φ t) ^ 5 = 1 := by rw [div_pow, hφ_pow5 s hsIoo, hφ_pow5 t ht, div_self hv0]
    have h1 : φ s / φ t = 1 := pow_five_eq_one_of_norm_sub_lt h5 (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
    exact (div_eq_one_iff_eq (hφ_ne0 t ht)).mp h1
  set u0 := φ (δ / 2)
  have hφ_const : ∀ t ∈ Ioo 0 δ, φ t = u0 :=
    eq_const_of_loc_const_preconn isPreconnected_Ioo hφ_loc ⟨half_pos hδ, half_lt_self hδ⟩
  obtain ⟨q, hq⟩ := exists_sector u0
  refine ⟨δ, q, u0, hδ, hδ_le1, hq, hφ_pow5 (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩, fun t ht => ?_⟩
  have hch_eq : chartV0 (γ t) = ((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0 := by
    have h := hφ_const t ht
    have hne0 : ((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht.1 _).ne'
    dsimp [φ] at h
    exact (div_eq_iff hne0).mp h |>.trans (mul_comm _ _)
  have hnorm_lt : ‖((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0‖ < 1 / 2 := by
    have h1 : ‖chartV0 (γ t)‖ < 1 / 2 := by
      have hm := chartV0.map_source (hsrc t ⟨ht.1.le, ht.2.le⟩)
      simpa [chartV0, Metric.mem_ball] using hm
    rwa [← hch_eq]
  refine ⟨hnorm_lt, ?_⟩
  have hinv := chartV0.left_inv (hsrc t ⟨ht.1.le, ht.2.le⟩)
  change invV0 (chartV0 (γ t)) = γ t at hinv
  rw [← hinv, hch_eq]
  exact invV0_eq_piece hnorm_lt (sector_smul_pos hq (Real.rpow_nonneg ht.1.le _))

private noncomputable def hOfCyl : Fin 3 → ℝ := ![1, b, l]

private lemma h_eq_hOfCyl (i : Fin 5) : h i = hOfCyl (hCyl i) := by
  fin_cases i <;> rfl

private def HCylK (m : Fin 3) : Set K :=
  {p : K | hCyl p.1.1 = m ∧ 0 < p.1.2.2 ∧ p.1.2.2 < h p.1.1}

private def HCyl (m : Fin 3) : Set X := mkX '' HCylK m

private lemma HCylK_sat (m : Fin 3) : mkX ⁻¹' HCyl m = HCylK m := by
  ext p; constructor
  · rintro ⟨q, hq, hqp⟩
    have hr := mkX_eq_iff.mp hqp
    rcases hr with rfl | ⟨hq_c, _⟩ | ⟨_, hpi, _, hpy⟩ | ⟨_, hpi, _, hpy⟩ |
      ⟨hqy, _, _, _⟩ | ⟨hqy, _, _, _⟩
    · exact hq
    · rcases hq_c.2 with h0 | hh <;> linarith [hq.2.1, hq.2.2]
    · have hjc : ∀ i : Fin 5, hCyl (j i) = hCyl i := fun i => by fin_cases i <;> decide
      exact ⟨by rw [hpi, hjc]; exact hq.1, by rw [hpy]; exact hq.2.1, by rw [hpi, hpy, h_j]; exact hq.2.2⟩
    · have hjc : ∀ i : Fin 5, hCyl (j i) = hCyl i := fun i => by fin_cases i <;> decide
      exact ⟨by rw [hpi, hjc]; exact hq.1, by rw [hpy]; exact hq.2.1, by rw [hpi, hpy, h_j]; exact hq.2.2⟩
    · linarith [hq.2.2]
    · linarith [hq.2.1]
  · intro hp; exact ⟨p, hp, rfl⟩

private lemma isOpen_HCyl (m : Fin 3) : IsOpen (HCyl m) := by
  rw [isOpen_X_iff, HCylK_sat]
  have hi : Continuous (fun p : K => p.1.1) := continuous_fst.comp continuous_subtype_val
  have hy : Continuous (fun p : K => p.1.2.2) := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hh : Continuous (fun p : K => h p.1.1) := (continuous_of_discreteTopology (f := h)).comp hi
  have hc : Continuous (fun p : K => hCyl p.1.1) := (continuous_of_discreteTopology (f := hCyl)).comp hi
  exact ((isOpen_discrete {m}).preimage hc).inter ((isOpen_lt continuous_const hy).inter (isOpen_lt hy hh))

private noncomputable def yVal (x : X) : ℝ := (Quotient.out x).1.2.2

private lemma yVal_mkX_of_HCyl {m : Fin 3} {p : K} (hp : p ∈ HCylK m) :
    yVal (mkX p) = p.1.2.2 := by
  have hr := mkX_eq_iff.mp (mkX_out (mkX p))
  rcases hr with heq | ⟨_, hpc⟩ | ⟨_, _, _, hpy⟩ | ⟨_, _, _, hpy⟩ | ⟨_, _, hpy, _⟩ | ⟨_, hpi, hpy, _⟩
  · exact congrArg (fun q : K => q.1.2.2) heq
  · rcases hpc.2 with h0 | hh <;> linarith [hp.2.1, hp.2.2]
  · exact hpy.symm
  · exact hpy.symm
  · linarith [hp.2.1]
  · rw [← hpi] at hpy; linarith [hp.2.2]

private lemma yVal_local_im {m : Fin 3} {x : X} (hx : x ∈ HCyl m) :
    ∀ᶠ z in 𝓝 x, yVal z = yVal x + (c0 x z).im := by
  obtain ⟨p0, hp0, rfl⟩ := hx
  have hnv : mkX p0 ≠ v0 := by
    intro h; rw [mkX_eq_v0_iff] at h
    rcases h.2 with h0 | hh <;> linarith [hp0.2.1, hp0.2.2]
  have he0 : e0 (mkX p0) = 1 := by classical unfold e0; exact if_neg hnv
  have hloc : ∀ q : K, mkX q = mkX p0 → ∃ δ > 0, ∀ q' : K, q'.1.1 = q.1.1 →
      |q'.1.2.1 - q.1.2.1| < δ → |q'.1.2.2 - q.1.2.2| < δ →
      yVal (mkX q') = yVal (mkX p0) + (c0 (mkX p0) (mkX q')).im := by
    intro q hq
    have hq_mem : q ∈ HCylK m := by rw [← HCylK_sat, mem_preimage, hq]; exact ⟨p0, hp0, rfl⟩
    have hnc : ¬ isCorner q := fun hc => hnv (hq ▸ (mkX_eq_v0_iff q).mpr hc)
    obtain ⟨δ0, hδ0, hfl⟩ := c0_isFlat (mkX p0) q (hq.symm ▸ (c0_self _).1) hnc
    let δ := min δ0 (min q.1.2.2 (h q.1.1 - q.1.2.2))
    have hδ : 0 < δ := lt_min hδ0 (lt_min hq_mem.2.1 (sub_pos.mpr hq_mem.2.2))
    refine ⟨δ, hδ, fun q' hq'i hdx hdy => ?_⟩
    have hq'_mem : q' ∈ HCylK m := by
      have hd := abs_lt.mp (lt_of_lt_of_le hdy (min_le_right _ _))
      have h1 : min q.1.2.2 (h q.1.1 - q.1.2.2) ≤ q.1.2.2 := min_le_left _ _
      have h2 : min q.1.2.2 (h q.1.1 - q.1.2.2) ≤ h q.1.1 - q.1.2.2 := min_le_right _ _
      refine ⟨hq'i.symm ▸ hq_mem.1, by linarith, by rw [hq'i]; linarith⟩
    have hf := hfl q' hq'i (lt_of_lt_of_le hdx (min_le_left _ _)) (lt_of_lt_of_le hdy (min_le_left _ _))
    rw [he0, pow_one, pow_one, hq, (c0_self _).2, zero_add] at hf
    rw [hf, yVal_mkX_of_HCyl hq'_mem, yVal_mkX_of_HCyl hp0]
    have hqy : q.1.2.2 = p0.1.2.2 := by rw [← yVal_mkX_of_HCyl hq_mem, hq, yVal_mkX_of_HCyl hp0]
    simp [hqy]
  classical
  have hc0x : c0 (mkX p0) = chartOfD (Classical.choose (exists_inD_rep hnv))
      (Classical.choose (Classical.choose_spec (exists_inD_rep hnv))) := by
    unfold c0; rw [dif_neg hnv]
  set p := Classical.choose (exists_inD_rep hnv)
  set hp := Classical.choose (Classical.choose_spec (exists_inD_rep hnv))
  have hpx : mkX (mkD p hp) = mkX p0 := Classical.choose_spec (Classical.choose_spec (exists_inD_rep hnv))
  have hp_mem : mkD p hp ∈ HCylK m := by rw [← HCylK_sat, mem_preimage, hpx]; exact ⟨p0, hp0, rfl⟩
  have hy_pos : 0 < p.2.2 := hp_mem.2.1
  have hy_ne0 : p.2.2 ≠ 0 := hy_pos.ne'
  set cy := chartOfD p hp
  have hself := c0_self (mkX p0); rw [hc0x] at hself
  have hmap : Tendsto cy (𝓝 (mkX p0)) (𝓝 0) := by
    have hc : Tendsto cy (𝓝 (mkX p0)) (𝓝 (cy (mkX p0))) :=
      (cy.continuousOn_toFun.continuousAt (cy.open_source.mem_nhds hself.1)).tendsto
    rwa [hself.2] at hc
  have hmain : ∃ δ > 0, ∀ ζ : ℂ, |ζ.re| < δ → |ζ.im| < δ →
      yVal (cy.symm ζ) = yVal (mkX p0) + (c0 (mkX p0) (cy.symm ζ)).im := by
    unfold cy chartOfD at *
    split_ifs with hx0
    · set q1 : K := mkD p hp
      set q2 : K := ⟨(j p.1, w (j p.1), p.2.2), (w_pos _).le, le_rfl, hp.2.2.1, by rw [h_j]; exact hp.2.2.2.1.le⟩
      have hq2x : mkX q2 = mkX p0 := by
        rw [← hpx, mkX_eq_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, (j_j p.1).symm, hx0, rfl⟩))
      obtain ⟨δ1, hδ1, hl1⟩ := hloc q1 hpx
      obtain ⟨δ2, hδ2, hl2⟩ := hloc q2 hq2x
      let r := min (min p.2.2 (h p.1 - p.2.2)) (min (w p.1 / 2) (w (j p.1) / 2))
      have hr : 0 < r := by simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hy_pos, by linarith [hp.2.2.2.1]⟩, ⟨by linarith [w_pos p.1], by linarith [w_pos (j p.1)]⟩⟩
      let δ := min r (min δ1 δ2)
      refine ⟨δ, lt_min hr (lt_min hδ1 hδ2), fun ζ hre him => ?_⟩
      have hre_r := abs_lt.mp (lt_of_lt_of_le hre (min_le_left _ _))
      have him_r := abs_lt.mp (lt_of_lt_of_le him (min_le_left _ _))
      have hr1 : r ≤ p.2.2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr2 : r ≤ h p.1 - p.2.2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr3 : r ≤ w p.1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr4 : r ≤ w (j p.1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      change yVal (if 0 ≤ ζ.re then _ else _) = yVal (mkX p0) + (c0 (mkX p0) (if 0 ≤ ζ.re then _ else _)).im
      split_ifs with hζ
      · have hc1 : clamp0 (w p.1) ζ.re = ζ.re := clamp0_eq hζ (by linarith [w_pos p.1])
        have hc2 : clamp0 (h p.1) (p.2.2 + ζ.im) = p.2.2 + ζ.im := clamp0_eq (by linarith) (by linarith)
        exact hl1 ⟨(p.1, clamp0 (w p.1) ζ.re, clamp0 (h p.1) (p.2.2 + ζ.im)),
          (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
          (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
          (by simp [q1, hx0, hc1]; exact lt_of_lt_of_le hre (le_trans (min_le_right _ _) (min_le_left _ _)))
          (by simp [q1, hc2]; exact lt_of_lt_of_le him (le_trans (min_le_right _ _) (min_le_left _ _)))
      · push Not at hζ
        have hc1 : clamp0 (w (j p.1)) (w (j p.1) + ζ.re) = w (j p.1) + ζ.re := clamp0_eq (by linarith [w_pos (j p.1)]) (by linarith)
        have hc2 : clamp0 (h (j p.1)) (p.2.2 + ζ.im) = p.2.2 + ζ.im := clamp0_eq (by linarith) (by rw [h_j]; linarith)
        exact hl2 ⟨(j p.1, clamp0 (w (j p.1)) (w (j p.1) + ζ.re), clamp0 (h (j p.1)) (p.2.2 + ζ.im)),
          (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
          (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
          (by simp [q2, hc1]; exact lt_of_lt_of_le hre (le_trans (min_le_right _ _) (min_le_right _ _)))
          (by simp [q2, hc2]; exact lt_of_lt_of_le him (le_trans (min_le_right _ _) (min_le_right _ _)))
    · have hx_pos : 0 < p.2.1 := lt_of_le_of_ne hp.1 (Ne.symm hx0)
      set q1 : K := mkD p hp
      obtain ⟨δ1, hδ1, hl1⟩ := hloc q1 hpx
      let r := min (min p.2.1 (w p.1 - p.2.1)) (min p.2.2 (h p.1 - p.2.2))
      have hr : 0 < r := by simp only [r, lt_min_iff, sub_pos]; exact ⟨⟨hx_pos, by linarith [hp.2.1]⟩, ⟨hy_pos, by linarith [hp.2.2.2.1]⟩⟩
      let δ := min r δ1
      refine ⟨δ, lt_min hr hδ1, fun ζ hre him => ?_⟩
      have hre_r := abs_lt.mp (lt_of_lt_of_le hre (min_le_left _ _))
      have him_r := abs_lt.mp (lt_of_lt_of_le him (min_le_left _ _))
      have hr1 : r ≤ p.2.1 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr2 : r ≤ w p.1 - p.2.1 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr3 : r ≤ p.2.2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr4 : r ≤ h p.1 - p.2.2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hc1 : clamp0 (w p.1) (p.2.1 + ζ.re) = p.2.1 + ζ.re := clamp0_eq (by linarith) (by linarith)
      have hc2 : clamp0 (h p.1) (p.2.2 + ζ.im) = p.2.2 + ζ.im := clamp0_eq (by linarith) (by linarith)
      exact hl1 ⟨(p.1, clamp0 (w p.1) (p.2.1 + ζ.re), clamp0 (h p.1) (p.2.2 + ζ.im)),
        (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
        (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩ rfl
        (by simp [q1, hc1]; exact lt_of_lt_of_le hre (min_le_right _ _))
        (by simp [q1, hc2]; exact lt_of_lt_of_le him (min_le_right _ _))
  obtain ⟨δ, hδ, hmain⟩ := hmain
  have hopen : IsOpen {ζ : ℂ | |ζ.re| < δ ∧ |ζ.im| < δ} :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  filter_upwards [cy.open_source.mem_nhds hself.1, hmap.eventually (hopen.mem_nhds (by simp [hδ]))] with z hz1 hz2
  have h := hmain (cy z) hz2.1 hz2.2
  rwa [cy.left_inv hz1] at h

private lemma SC_im_ge_of_enter {v : ℂ} (hvim : 0 < v.im) {γ : ℝ → X}
    (hcont : ContinuousOn γ (Icc 0 1)) (h1 : γ 1 = v0)
    (hloc : ∀ t ∈ Ioo 0 1, ∀ᶠ s in 𝓝 t, c0 (γ t) (γ s) = ((s - t : ℝ) : ℂ) * v)
    {m : Fin 3} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (henter : ∀ t ∈ Ioo 0 δ, γ t ∈ HCyl m ∧ yVal (γ t) = t * v.im) :
    hOfCyl m ≤ v.im := by
  let S_t : Set ℝ := {t ∈ Ioc (0 : ℝ) 1 | ∀ s ∈ Ioo 0 t, γ s ∈ HCyl m}
  have hne : S_t.Nonempty := ⟨δ, ⟨hδ, hδ1⟩, fun s hs => (henter s hs).1⟩
  have hbdd : BddAbove S_t := ⟨1, fun t ht => ht.1.2⟩
  set t1 := sSup S_t
  have ht1_ge : δ ≤ t1 := le_csSup hbdd ⟨⟨hδ, hδ1⟩, fun s hs => (henter s hs).1⟩
  have ht1_pos : 0 < t1 := lt_of_lt_of_le hδ ht1_ge
  have ht1_le1 : t1 ≤ 1 := csSup_le hne (fun t ht => ht.1.2)
  have hmem_Ioo : ∀ s ∈ Ioo 0 t1, γ s ∈ HCyl m := by
    intro s hs
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hne hs.2
    exact htS.2 s ⟨hs.1, hst⟩
  let G : ℝ → ℂ := fun s => ((yVal (γ s) - s * v.im : ℝ) : ℂ)
  have hG_loc : ∀ s ∈ Ioo 0 t1, ∀ᶠ s' in 𝓝 s, G s' = G s := by
    intro s hs
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_lt_of_le hs.2 ht1_le1⟩
    have hcont_s : ContinuousAt γ s := hcont.continuousAt (Icc_mem_nhds hs1.1 hs1.2)
    have hy_loc := hcont_s.tendsto.eventually (yVal_local_im (hmem_Ioo s hs))
    filter_upwards [hy_loc, hloc s hs1] with s' hs1' hs2'
    dsimp [G]; congr 1
    rw [hs1', hs2', Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  have hG_const : ∀ s ∈ Ioo 0 t1, G s = G (δ / 2) :=
    eq_const_of_loc_const_preconn isPreconnected_Ioo hG_loc ⟨half_pos hδ, lt_of_lt_of_le (half_lt_self hδ) ht1_ge⟩
  have hG_half : G (δ / 2) = 0 := by
    dsimp [G]; rw [(henter (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩).2, sub_self, Complex.ofReal_zero]
  have hy_eq : ∀ s ∈ Ioo 0 t1, yVal (γ s) = s * v.im := by
    intro s hs
    have h := (hG_const s hs).trans hG_half
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h)
  by_contra hlt; push Not at hlt
  have ht1_im_lt : t1 * v.im < hOfCyl m := by nlinarith
  let sk : ℕ → ℝ := fun k => t1 - t1 / ((k : ℝ) + 2)
  have hsk_mem : ∀ k : ℕ, sk k ∈ Ioo 0 t1 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : t1 / ((k : ℝ) + 2) < t1 := (div_lt_iff₀ hk).mpr (by nlinarith)
    exact ⟨by dsimp [sk]; linarith, by dsimp [sk]; linarith [div_pos ht1_pos hk]⟩
  have hsk_tend : Tendsto sk atTop (𝓝[Icc 0 1] t1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k => ⟨(hsk_mem k).1.le, le_trans (hsk_mem k).2.le ht1_le1⟩⟩
    have h0 : Tendsto (fun k : ℕ => t1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [sk] using tendsto_const_nhds.sub h0
  let pk : ℕ → K := fun k => Quotient.out (γ (sk k))
  have hpk_mem : ∀ k, pk k ∈ HCylK m := by
    intro k; rw [← HCylK_sat, mem_preimage, mkX_out]; exact hmem_Ioo _ (hsk_mem k)
  obtain ⟨pstar, _, hpstar_cl⟩ := isCompact_univ.exists_clusterPt (f := Filter.map pk atTop) (by simp)
  have hcl_eq : ∀ {α : Type} [TopologicalSpace α] [T2Space α] (F : K → α) (a : α),
      Continuous F → Tendsto (fun k => F (pk k)) atTop (𝓝 a) → F pstar = a := by
    intro α _ _ F a hFc hFt
    have h1 : ClusterPt (F pstar) (Filter.map (fun k => F (pk k)) atTop) := by
      change ClusterPt (F pstar) (Filter.map (F ∘ pk) atTop)
      rw [← Filter.map_map]
      exact hpstar_cl.map hFc.continuousAt tendsto_map
    have h2 : ClusterPt (F pstar) (𝓝 a) := h1.mono hFt
    exact eq_of_nhds_neBot h2
  have hpstar_eq : mkX pstar = γ t1 := by
    apply hcl_eq mkX (γ t1) continuous_quotient_mk'
    have heq : (fun k => mkX (pk k)) = fun k => γ (sk k) := funext fun k => mkX_out _
    rw [heq]; exact (hcont t1 ⟨ht1_pos.le, ht1_le1⟩).tendsto.comp hsk_tend
  have hpstar_cyl : hCyl pstar.1.1 = m := by
    apply hcl_eq (fun q : K => hCyl q.1.1) m
      ((continuous_of_discreteTopology (f := hCyl)).comp (continuous_fst.comp continuous_subtype_val))
    have h2 : (fun k => hCyl (pk k).1.1) = fun _ => m := funext fun k => (hpk_mem k).1
    rw [h2]; exact tendsto_const_nhds
  have hpstar_y : pstar.1.2.2 = t1 * v.im := by
    apply hcl_eq (fun q : K => q.1.2.2) (t1 * v.im)
      ((continuous_snd.comp continuous_snd).comp continuous_subtype_val)
    have heq : (fun k => (pk k).1.2.2) = fun k => sk k * v.im :=
      funext fun k => by change yVal (γ (sk k)) = _; exact hy_eq _ (hsk_mem k)
    rw [heq]
    exact (tendsto_nhdsWithin_iff.mp hsk_tend).1.mul tendsto_const_nhds
  have hpstar_mem : pstar ∈ HCylK m :=
    ⟨hpstar_cyl, by rw [hpstar_y]; exact mul_pos ht1_pos hvim, by rw [hpstar_y, h_eq_hOfCyl, hpstar_cyl]; exact ht1_im_lt⟩
  have hγt1_HCyl : γ t1 ∈ HCyl m := hpstar_eq ▸ ⟨pstar, hpstar_mem, rfl⟩
  have ht1_lt1 : t1 < 1 := by
    by_contra hge; have hteq : t1 = 1 := le_antisymm ht1_le1 (le_of_not_gt hge)
    rw [hteq, h1] at hγt1_HCyl
    obtain ⟨q, hq, hqv0⟩ := hγt1_HCyl
    have hc := (mkX_eq_v0_iff q).mp hqv0
    rcases hc.2 with h0 | hh <;> linarith [hq.2.1, hq.2.2]
  have hcont_t1 : ContinuousAt γ t1 := hcont.continuousAt (Icc_mem_nhds ht1_pos ht1_lt1)
  have hopen_t1 := hcont_t1.tendsto.eventually ((isOpen_HCyl m).mem_nhds hγt1_HCyl)
  obtain ⟨ε, hε, hball_t1⟩ := Metric.eventually_nhds_iff.mp hopen_t1
  let t2 := min (t1 + ε / 2) 1
  have ht2_gt : t1 < t2 := lt_min (by linarith) ht1_lt1
  have ht2_mem : t2 ∈ S_t := by
    refine ⟨⟨lt_trans ht1_pos ht2_gt, min_le_right _ _⟩, fun s hs => ?_⟩
    by_cases hst : s < t1
    · exact hmem_Ioo s ⟨hs.1, hst⟩
    · apply hball_t1
      rw [Real.dist_eq, abs_lt]
      have hle : t2 ≤ t1 + ε / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith [hs.2]⟩
  linarith [le_csSup hbdd ht2_mem]

lemma SC_im_pos_bound {v : ℂ} (hv : SC v) (hvim : 0 < v.im) : 1 ≤ v.im := by
  obtain ⟨hv0, γ, hcont, h0, h1, hnv, hloc⟩ := hv
  obtain ⟨δ, q, u0, hδ, hδ1, hq, hu0, hγ⟩ := SC_depart_v0 hv0 hcont h0 hnv hloc
  have hneg := sector_negI_pow5 hq
  rw [hu0] at hneg
  have hmod : q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 := by omega
  have hpow_mod : (-I) ^ q.val = (-I) ^ (q.val % 4) := by
    have h4 : (-I) ^ 4 = (1 : ℂ) := by ring_nf; simp
    conv_lhs => rw [← Nat.div_add_mod q.val 4]; rw [pow_add, pow_mul, h4, one_pow, one_mul]
  rw [hpow_mod] at hneg
  have hq_01 : q.val % 4 = 0 ∨ q.val % 4 = 1 := by
    rcases hmod with hm | hm | hm | hm
    · exact Or.inl hm
    · exact Or.inr hm
    · rw [hm] at hneg; simp at hneg; linarith
    · rw [hm] at hneg
      have h3 : (-I) ^ 3 = I := by ring_nf; simp
      rw [h3] at hneg; simp at hneg; linarith
  have hcy : cornerY q = 0 := by rcases hq_01 with hm | hm <;> simp [cornerY, hm]
  have hge := SC_im_ge_of_enter hvim hcont h1 hloc (m := hCyl (rectSeq q)) (δ := δ) hδ hδ1 (fun t ht => ?_)
  · have h1 := h_ge_one (rectSeq q); rw [h_eq_hOfCyl] at h1; linarith
  · obtain ⟨hnorm, hγt⟩ := hγ t ht
    have hpow : (((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5 = (t : ℂ) * v := by
      have h5 : (1 / 5 : ℝ) * ((5 : ℕ) : ℝ) = 1 := by norm_num
      rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, h5, Real.rpow_one, hu0]
    have him5 : ((((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5).im = t * v.im := by
      rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hnorm5 : ‖(((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5‖ < 1 / 32 := by
      rw [norm_pow]
      calc ‖((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0‖ ^ 5
          < (1 / 2 : ℝ) ^ 5 := pow_lt_pow_left₀ hnorm (norm_nonneg _) (by norm_num)
        _ = 1 / 32 := by norm_num
    have hty_lt : t * v.im < h (rectSeq q) := by
      have habs : |((((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5).im| < 1 / 32 :=
        lt_of_le_of_lt (Complex.abs_im_le_norm _) hnorm5
      rw [him5, abs_lt] at habs; linarith [h_ge_one (rectSeq q)]
    have hc2 : clamp0 (h (rectSeq q)) (cornerY q + ((((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5).im) = t * v.im := by
      rw [hcy, zero_add, him5]; exact clamp0_eq (mul_pos ht.1 hvim).le hty_lt.le
    let p : K := ⟨(rectSeq q,
      clamp0 (w (rectSeq q)) (cornerX q + ((((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5).re),
      clamp0 (h (rectSeq q)) (cornerY q + ((((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5).im)),
      (clamp0_mem (w_pos _).le).1, (clamp0_mem (w_pos _).le).2,
      (clamp0_mem (h_pos _).le).1, (clamp0_mem (h_pos _).le).2⟩
    have hp_mem : p ∈ HCylK (hCyl (rectSeq q)) :=
      ⟨rfl, by dsimp [p]; rw [hc2]; exact mul_pos ht.1 hvim, by dsimp [p]; rw [hc2]; exact hty_lt⟩
    rw [hγt]; change mkX p ∈ HCyl _ ∧ yVal (mkX p) = t * v.im
    exact ⟨⟨p, hp_mem, rfl⟩, by rw [yVal_mkX_of_HCyl hp_mem]; exact hc2⟩

lemma SC_coords {v : ℂ} (hv : SC v) : (v.re = 0 ∨ 1 ≤ |v.re|) ∧ (v.im = 0 ∨ 1 ≤ |v.im|) := by
  have him : ∀ u : ℂ, SC u → u.im = 0 ∨ 1 ≤ |u.im| := by
    intro u hu
    rcases lt_trichotomy u.im 0 with hlt | heq | hgt
    · right; have h := SC_im_pos_bound (SC_neg hu) (by simp; linarith)
      rw [abs_of_neg hlt]; simpa using h
    · left; exact heq
    · right; rw [abs_of_pos hgt]; exact SC_im_pos_bound hu hgt
  refine ⟨?_, him v hv⟩
  have hR := him (actPlane J v) (SC_map IsAff0_R hv)
  simpa [actPlane_J] using hR

lemma SC_pos_sum {v : ℂ} (hv : SC v) (hre : 0 < v.re) (him : 0 < v.im) :
    l + 1 ≤ v.re + v.im := by
  obtain ⟨hv0, γ, hcont, h0, h1, hnv, hloc⟩ := hv
  obtain ⟨δ, q, u0, hδ, hδ1, hq, hu0, hγ⟩ := SC_depart_v0 hv0 hcont h0 hnv hloc
  have hneg := sector_negI_pow5 hq
  rw [hu0] at hneg
  have hmod : q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 := by omega
  have hpow_mod : (-I) ^ q.val = (-I) ^ (q.val % 4) := by
    have h4 : (-I) ^ 4 = (1 : ℂ) := by ring_nf; simp
    conv_lhs => rw [← Nat.div_add_mod q.val 4]; rw [pow_add, pow_mul, h4, one_pow, one_mul]
  rw [hpow_mod] at hneg
  have hq0 : q.val % 4 = 0 := by
    rcases hmod with hm | hm | hm | hm
    · exact hm
    · rw [hm] at hneg; simp at hneg; linarith
    · rw [hm] at hneg; simp at hneg; linarith
    · rw [hm] at hneg
      have h3 : (-I) ^ 3 = I := by ring_nf; simp
      rw [h3] at hneg; simp at hneg; linarith
  have hcx : cornerX q = 0 := by simp [cornerX, hq0]
  have hcy : cornerY q = 0 := by simp [cornerY, hq0]
  set i := rectSeq q
  have hγ_rect : ∀ t ∈ Ioo 0 δ, ∃ (h1x : 0 ≤ t * v.re) (h2x : t * v.re < w i)
      (h1y : 0 ≤ t * v.im) (h2y : t * v.im < h i),
      γ t = mkX ⟨(i, t * v.re, t * v.im), h1x, h2x.le, h1y, h2y.le⟩ := by
    intro t ht
    obtain ⟨hnorm, hγt⟩ := hγ t ht
    have hpow : (((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5 = (t : ℂ) * v := by
      have h5 : (1 / 5 : ℝ) * ((5 : ℕ) : ℝ) = 1 := by norm_num
      rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, h5, Real.rpow_one, hu0]
    have hre5 : ((((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5).re = t * v.re := by
      rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have him5 : ((((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5).im = t * v.im := by
      rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hnorm5 : ‖(((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5‖ < 1 / 32 := by
      rw [norm_pow]
      calc ‖((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0‖ ^ 5
          < (1 / 2 : ℝ) ^ 5 := pow_lt_pow_left₀ hnorm (norm_nonneg _) (by norm_num)
        _ = 1 / 32 := by norm_num
    have htx_lt : t * v.re < w i := by
      have habs := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm5)
      rw [hre5] at habs; linarith [w_ge_one i]
    have hty_lt : t * v.im < h i := by
      have habs := abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm _) hnorm5)
      rw [him5] at habs; linarith [h_ge_one i]
    refine ⟨(mul_pos ht.1 hre).le, htx_lt, (mul_pos ht.1 him).le, hty_lt, ?_⟩
    rw [hγt]; unfold invV0Piece; congr 1
    refine K_ext rfl ?_ ?_
    · dsimp; rw [hcx, zero_add, hre5]; exact clamp0_eq (mul_pos ht.1 hre).le htx_lt.le
    · dsimp; rw [hcy, zero_add, him5]; exact clamp0_eq (mul_pos ht.1 him).le hty_lt.le
  have hbound_im : h i ≤ v.im := by
    rw [h_eq_hOfCyl i]
    refine SC_im_ge_of_enter him hcont h1 hloc (m := hCyl i) (δ := δ) hδ hδ1 (fun t ht => ?_)
    obtain ⟨h1x, h2x, h1y, h2y, hγt⟩ := hγ_rect t ht
    let p : K := ⟨(i, t * v.re, t * v.im), h1x, h2x.le, h1y, h2y.le⟩
    have hp : p ∈ HCylK (hCyl i) := ⟨rfl, mul_pos ht.1 him, h2y⟩
    rw [hγt]; exact ⟨⟨p, hp, rfl⟩, yVal_mkX_of_HCyl hp⟩
  have hbound_re : w i ≤ v.re := by
    change h (4 - i) ≤ v.re
    rw [h_eq_hOfCyl (4 - i)]
    have hcontR : ContinuousOn (fun t => R_hom (γ t)) (Icc 0 1) := R_hom.continuous.comp_continuousOn hcont
    have h1R : R_hom (γ 1) = v0 := by rw [h1, R_hom_v0]
    have hlocR : ∀ t ∈ Ioo 0 1, ∀ᶠ s in 𝓝 t, c0 (R_hom (γ t)) (R_hom (γ s)) = ((s - t : ℝ) : ℂ) * actPlane J v := by
      intro t ht
      have hgt_cont : ContinuousAt γ t := hcont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      filter_upwards [hgt_cont.tendsto.eventually (IsAff0_R.2.2 (γ t) (hnv t ht)), hloc t ht] with s hs1 hs2
      rw [hs1, hs2, actPlane_smul_real]
    have hge := SC_im_ge_of_enter (v := actPlane J v) (by simpa [actPlane_J] using hre) hcontR h1R hlocR
      (m := hCyl (4 - i)) (δ := δ) hδ hδ1 (fun t ht => ?_)
    · simpa [actPlane_J] using hge
    · obtain ⟨h1x, h2x, h1y, h2y, hγt⟩ := hγ_rect t ht
      let p : K := ⟨(i, t * v.re, t * v.im), h1x, h2x.le, h1y, h2y.le⟩
      have hRp_mem : R_K p ∈ HCylK (hCyl (4 - i)) :=
        ⟨rfl, mul_pos ht.1 hre, by change t * v.re < h (4 - i); exact h2x⟩
      rw [hγt]; change mkX (R_K p) ∈ HCyl _ ∧ yVal (mkX (R_K p)) = t * (actPlane J v).im
      exact ⟨⟨R_K p, hRp_mem, rfl⟩, by rw [yVal_mkX_of_HCyl hRp_mem, actPlane_J]; rfl⟩
  linarith [wh_sum_ge i]

lemma IsAff0_eq_id_of_one {f : X ≃ₜ X} (hf : IsAff0 1 f) : ∀ x : X, f x = x := by
  let γ4K : ℝ → K := fun t => ⟨(4, clamp0 (w 4) t, 0),
    (clamp0_mem (w_pos 4).le).1, (clamp0_mem (w_pos 4).le).2, le_rfl, (h_pos 4).le⟩
  have hγ4_cont : Continuous (fun t => mkX (γ4K t)) :=
    continuous_quotient_mk'.comp (Continuous.subtype_mk
      (continuous_const.prodMk (((continuous_clamp0 (w 4)).comp continuous_id).prodMk continuous_const)) _)
  have hw4 : w 4 = 1 := by simp [w, h]
  have hγ4_0 : mkX (γ4K 0) = v0 := by
    rw [mkX_eq_v0_iff]; exact ⟨Or.inl (by dsimp [γ4K]; exact clamp0_eq le_rfl (w_pos 4).le), Or.inl rfl⟩
  have hγ4_1 : mkX (γ4K 1) = v0 := by
    rw [mkX_eq_v0_iff]; exact ⟨Or.inr (by dsimp [γ4K]; rw [hw4]; exact clamp0_eq zero_le_one le_rfl), Or.inl rfl⟩
  have hγ4_nv : ∀ t ∈ Ioo (0 : ℝ) 1, mkX (γ4K t) ≠ v0 := by
    intro t ht h; rw [mkX_eq_v0_iff] at h
    have hc : clamp0 (w 4) t = t := clamp0_eq ht.1.le (by rw [hw4]; exact ht.2.le)
    rcases h.1 with h0 | hw
    · change clamp0 (w 4) t = 0 at h0; linarith [ht.1]
    · change clamp0 (w 4) t = w 4 at hw; linarith [ht.2, hw4]
  have hγ4_loc : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, c0 (mkX (γ4K t)) (mkX (γ4K s)) = ((s - t : ℝ) : ℂ) * 1 := by
    intro t ht
    have hnc : ¬ isCorner (γ4K t) := fun hc => hγ4_nv t ht ((mkX_eq_v0_iff _).mpr hc)
    obtain ⟨δ, hδ, hfl⟩ := c0_isFlat (mkX (γ4K t)) (γ4K t) (c0_self _).1 hnc
    have he0 : e0 (mkX (γ4K t)) = 1 := by classical unfold e0; exact if_neg (hγ4_nv t ht)
    let ε := min (min t (1 - t)) δ
    have hε : 0 < ε := lt_min (lt_min ht.1 (sub_pos.mpr ht.2)) hδ
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs1 := abs_lt.mp hs
    have hst_t : ε ≤ t := le_trans (min_le_left _ _) (min_le_left _ _)
    have hst_1t : ε ≤ 1 - t := le_trans (min_le_left _ _) (min_le_right _ _)
    have hc_t : clamp0 (w 4) t = t := clamp0_eq ht.1.le (by rw [hw4]; exact ht.2.le)
    have hc_s : clamp0 (w 4) s = s := clamp0_eq (by linarith) (by rw [hw4]; linarith)
    have h := hfl (γ4K s) rfl (by dsimp [γ4K]; rw [hc_s, hc_t]; exact lt_of_lt_of_le hs (min_le_right _ _))
      (by dsimp [γ4K]; simp [hδ])
    rw [he0, pow_one, pow_one, (c0_self _).2, zero_add] at h
    rw [h]; apply Complex.ext <;> simp [γ4K, hc_s, hc_t]
  let γ : ℝ → X := fun t => f (mkX (γ4K t))
  have hγ_cont : ContinuousOn γ (Icc 0 1) := (f.continuous.comp hγ4_cont).continuousOn
  have hγ_0 : γ 0 = v0 := by dsimp [γ]; rw [hγ4_0, hf.2.1]
  have hγ_1 : γ 1 = v0 := by dsimp [γ]; rw [hγ4_1, hf.2.1]
  have hγ_nv : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ v0 := fun t ht h => hγ4_nv t ht (f.injective (h.trans hf.2.1.symm))
  have hγ_loc : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, c0 (γ t) (γ s) = ((s - t : ℝ) : ℂ) * 1 := by
    intro t ht
    have hf_loc := (hγ4_cont.tendsto t).eventually (hf.2.2 (mkX (γ4K t)) (hγ4_nv t ht))
    filter_upwards [hf_loc, hγ4_loc t ht] with s hs1 hs2
    dsimp [γ]; rw [hs1, hs2, actPlane_one]
  obtain ⟨δ, q, u0, hδ, hδ1, hq, hu0, hγ_dep⟩ := SC_depart_v0 (one_ne_zero : (1 : ℂ) ≠ 0) hγ_cont hγ_0 hγ_nv hγ_loc
  have hneg := sector_negI_pow5 hq
  rw [hu0] at hneg
  have hmod : q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 := by omega
  have hpow_mod : (-I) ^ q.val = (-I) ^ (q.val % 4) := by
    have h4 : (-I) ^ 4 = (1 : ℂ) := by ring_nf; simp
    conv_lhs => rw [← Nat.div_add_mod q.val 4]; rw [pow_add, pow_mul, h4, one_pow, one_mul]
  rw [hpow_mod] at hneg
  have hq03 : q.val % 4 = 0 ∨ q.val % 4 = 3 := by
    rcases hmod with hm | hm | hm | hm
    · exact Or.inl hm
    · rw [hm] at hneg; simp at hneg; norm_num at hneg
    · rw [hm] at hneg; simp at hneg; norm_num at hneg
    · exact Or.inr hm
  let i0 : Fin 5 := if q.val % 4 = 0 then rectSeq q else kv (rectSeq q)
  let αK : ℝ → K := fun t => ⟨(i0, clamp0 (w i0) t, 0),
    (clamp0_mem (w_pos i0).le).1, (clamp0_mem (w_pos i0).le).2, le_rfl, (h_pos i0).le⟩
  have hα_cont : Continuous (fun t => mkX (αK t)) :=
    continuous_quotient_mk'.comp (Continuous.subtype_mk
      (continuous_const.prodMk (((continuous_clamp0 (w i0)).comp continuous_id).prodMk continuous_const)) _)
  have hγ_eq_α_small : ∀ t ∈ Ioo 0 δ, γ t = mkX (αK t) := by
    intro t ht
    obtain ⟨hnorm, hγt⟩ := hγ_dep t ht
    have hpow : (((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5 = (t : ℂ) := by
      rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
      norm_num; rw [hu0, mul_one]
    have hre5 : ((((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5).re = t := by rw [hpow]; simp
    have him5 : ((((t ^ (1 / 5 : ℝ) : ℝ) : ℂ) * u0) ^ 5).im = 0 := by rw [hpow]; simp
    rw [hγt]; unfold invV0Piece
    rcases hq03 with hm | hm
    · have hi0 : i0 = rectSeq q := if_pos hm
      have hcx : cornerX q = 0 := by simp [cornerX, hm]
      have hcy : cornerY q = 0 := by simp [cornerY, hm]
      congr 1; refine K_ext hi0.symm ?_ ?_
      · dsimp [αK]; rw [hcx, zero_add, hre5, hi0]
      · dsimp [αK]; rw [hcy, zero_add, him5]; exact clamp0_eq le_rfl (h_pos _).le
    · have hi0 : i0 = kv (rectSeq q) := if_neg (by omega)
      have hcx : cornerX q = 0 := by simp [cornerX, hm]
      have hcy : cornerY q = h (rectSeq q) := by simp [cornerY, hm]
      rw [mkX_eq_iff]; right; right; right; right; left
      refine ⟨by change clamp0 (h (rectSeq q)) (cornerY q + _) = h (rectSeq q)
                 rw [hcy, him5, add_zero]; exact clamp0_eq (h_pos _).le le_rfl,
        hi0, rfl, ?_⟩
      change clamp0 (w i0) t = clamp0 (w (rectSeq q)) (cornerX q + _)
      rw [hcx, zero_add, hre5, hi0, w_kv]
  have hγ_eq_α : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = mkX (αK t) := by
    intro t ht
    by_contra hne
    let A := {s : ℝ | γ s = mkX (αK s)}
    let B := {s : ℝ | γ s ≠ mkX (αK s)}
    have hB_open : IsOpen (Ioo (0 : ℝ) 1 ∩ B) := by
      have hclosed : IsClosed {s : ℝ | f (mkX (γ4K s)) = mkX (αK s)} :=
        isClosed_eq (f.continuous.comp hγ4_cont) hα_cont
      exact isOpen_Ioo.inter hclosed.isOpen_compl
    have hA_open : IsOpen (Ioo (0 : ℝ) 1 ∩ A) := by
      rw [isOpen_iff_mem_nhds]
      intro s ⟨hs, hsA⟩
      have hα_nv : mkX (αK s) ≠ v0 := hsA ▸ hγ_nv s hs
      have hnc : ¬ isCorner (αK s) := fun hc => hα_nv ((mkX_eq_v0_iff _).mpr hc)
      obtain ⟨δ', hδ', hfl⟩ := c0_isFlat (mkX (αK s)) (αK s) (c0_self _).1 hnc
      have he0 : e0 (mkX (αK s)) = 1 := by classical unfold e0; exact if_neg hα_nv
      have hsrc_γ := ((f.continuous.comp hγ4_cont).tendsto s).eventually ((c0 (mkX (αK s))).open_source.mem_nhds (hsA ▸ (c0_self _).1))
      have hsrc_α := (hα_cont.tendsto s).eventually ((c0 (mkX (αK s))).open_source.mem_nhds (c0_self _).1)
      have hloc_γ := hγ_loc s hs
      rw [hsA] at hloc_γ
      let ε := min (min s (1 - s)) δ'
      have hε : 0 < ε := lt_min (lt_min hs.1 (sub_pos.mpr hs.2)) hδ'
      filter_upwards [Ioo_mem_nhds hs.1 hs.2, hsrc_γ, hsrc_α, hloc_γ, Metric.ball_mem_nhds s hε] with s' hs' h1' h2' h3' h4'
      refine ⟨hs', ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at h4'
      have hc_s : clamp0 (w i0) s = s := clamp0_eq hs.1.le (le_trans hs.2.le (w_ge_one i0))
      have hc_s' : clamp0 (w i0) s' = s' := clamp0_eq hs'.1.le (le_trans hs'.2.le (w_ge_one i0))
      have hfα := hfl (αK s') rfl (by dsimp [αK]; rw [hc_s', hc_s]; exact lt_of_lt_of_le h4' (min_le_right _ _))
        (by dsimp [αK]; simp [hδ'])
      rw [he0, pow_one, pow_one, (c0_self _).2, zero_add] at hfα
      have hα_val : c0 (mkX (αK s)) (mkX (αK s')) = ((s' - s : ℝ) : ℂ) * 1 := by
        rw [hfα]; apply Complex.ext <;> simp [αK, hc_s', hc_s]
      exact (c0 (mkX (αK s))).injOn h1' h2' (h3'.trans hα_val.symm)
    have hsub : Ioo (0 : ℝ) 1 ⊆ (Ioo 0 1 ∩ A) ∪ (Ioo 0 1 ∩ B) := fun s hs =>
      (em (s ∈ A)).elim (fun h => Or.inl ⟨hs, h⟩) (fun h => Or.inr ⟨hs, h⟩)
    have hhalf : δ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hδ, lt_of_lt_of_le (half_lt_self hδ) hδ1⟩
    obtain ⟨s, _, hsA, hsB⟩ := isPreconnected_Ioo _ _ hA_open hB_open hsub
      ⟨δ / 2, hhalf, hhalf, hγ_eq_α_small (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩⟩
      ⟨t, ht, ht, hne⟩
    exact hsB.2 hsA.2
  have hv0_α1 : v0 = mkX (αK 1) := by
    let sk : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hsk_mem : ∀ k : ℕ, sk k ∈ Ioo (0 : ℝ) 1 := by
      intro k
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk).mpr (by linarith)
      exact ⟨by dsimp [sk]; linarith, by dsimp [sk]; linarith [div_pos one_pos hk]⟩
    have hsk_tend : Tendsto sk atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sk] using tendsto_const_nhds.sub h0
    have h1 : Tendsto (fun k => γ (sk k)) atTop (𝓝 v0) := hγ_1 ▸ ((f.continuous.comp hγ4_cont).tendsto 1).comp hsk_tend
    have h2 : Tendsto (fun k => mkX (αK (sk k))) atTop (𝓝 (mkX (αK 1))) := (hα_cont.tendsto 1).comp hsk_tend
    have heq : (fun k => γ (sk k)) = fun k => mkX (αK (sk k)) := funext fun k => hγ_eq_α _ (hsk_mem k)
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hi0_eq4 : i0 = 4 := by
    rw [← w_eq_one_iff]
    have hc := (mkX_eq_v0_iff (αK 1)).mp hv0_α1.symm
    have hcl : clamp0 (w i0) 1 = 1 := clamp0_eq zero_le_one (w_ge_one i0)
    rcases hc.1 with h0 | hw
    · change clamp0 (w i0) 1 = 0 at h0; linarith
    · change clamp0 (w i0) 1 = w i0 at hw; linarith
  let x0 : X := mkX (γ4K (1 / 2))
  have hx0_nv : x0 ≠ v0 := hγ4_nv (1 / 2) ⟨by norm_num, by norm_num⟩
  have hfx0 : f x0 = x0 := by
    have h := hγ_eq_α (1 / 2) ⟨by norm_num, by norm_num⟩
    change f x0 = mkX (αK (1 / 2)) at h
    rw [h]; congr 1; exact K_ext hi0_eq4 (by dsimp [αK, γ4K]; rw [hi0_eq4]) rfl
  intro x
  by_cases hxv : x = v0
  · subst hxv; exact hf.2.1
  · by_contra hne
    let A := {y : X | y ≠ v0 ∧ f y = y}
    let B := {y : X | y ≠ v0 ∧ f y ≠ y}
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      intro y ⟨hyv, hfy⟩
      have hsrc := f.continuous.tendsto y |>.eventually ((c0 y).open_source.mem_nhds (by rw [hfy]; exact (c0_self y).1))
      have hloc := hf.2.2 y hyv
      rw [hfy] at hloc
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hyv, (c0 y).open_source.mem_nhds (c0_self y).1, hsrc, hloc] with z hzv hz1 hz2 hz3
      rw [actPlane_one] at hz3
      exact ⟨hzv, (c0 y).injOn hz2 hz1 hz3⟩
    have hB_open : IsOpen B :=
      isClosed_singleton.isOpen_compl.inter (isClosed_eq f.continuous continuous_id).isOpen_compl
    have hsub : ({v0}ᶜ : Set X) ⊆ A ∪ B := fun y hy =>
      (em (f y = y)).elim (fun h => Or.inl ⟨hy, h⟩) (fun h => Or.inr ⟨hy, h⟩)
    obtain ⟨y, _, hyA, hyB⟩ := isPreconnected_compl_v0 A B hA_open hB_open hsub
      ⟨x0, hx0_nv, hx0_nv, hfx0⟩ ⟨x, hxv, hxv, hne⟩
    exact hyB.2 hyA.2

-- ============================================================
-- Section 8: Algebraic descent and final proof of H1
-- ============================================================

private lemma J_pow_mod4 (k : ℕ) : J ^ k = J ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, J_pow_four, one_pow, one_mul]

private lemma IsAff0_entry_bounds {A : Mat} {f : X ≃ₜ X} (hf : IsAff0 A f) :
    (A 0 0 = 0 ∨ 1 ≤ |A 0 0|) ∧ (A 1 0 = 0 ∨ 1 ≤ |A 1 0|) ∧
    (A 0 1 = 0 ∨ 1 ≤ |A 0 1|) ∧ (A 1 1 = 0 ∨ 1 ≤ |A 1 1|) := by
  have h0 := SC_coords (SC_map hf (SC_eVec 0))
  have h6 := SC_coords (SC_map hf (SC_eVec 6))
  have ha0 : actPlane A (eVec 0) = ⟨A 0 0, A 1 0⟩ := by apply Complex.ext <;> simp [actPlane, eVec]
  have ha6 : actPlane A (eVec 6) = ⟨A 0 1, A 1 1⟩ := by apply Complex.ext <;> simp [actPlane, eVec]
  rw [ha0] at h0; rw [ha6] at h6
  exact ⟨h0.1, h0.2, h6.1, h6.2⟩

private lemma IsAff0_nonneg_reduce {A : Mat} {f : X ≃ₜ X} (hf : IsAff0 A f) :
    ∃ (s' r' : Fin 4) (B : Mat) (g : X ≃ₜ X),
      B = J ^ s'.val * A * J ^ r'.val ∧ IsAff0 B g ∧
      0 ≤ B 0 0 ∧ 0 ≤ B 0 1 ∧ 0 ≤ B 1 0 ∧ 0 ≤ B 1 1 := by
  have hpos_case : ∀ (A1 : Mat) (f1 : X ≃ₜ X), IsAff0 A1 f1 → 0 < A1 0 0 * A1 1 1 →
      ∃ (s1 r1 : Fin 4) (B : Mat) (g : X ≃ₜ X),
        B = J ^ s1.val * A1 * J ^ r1.val ∧ IsAff0 B g ∧
        0 ≤ B 0 0 ∧ 0 ≤ B 0 1 ∧ 0 ≤ B 1 0 ∧ 0 ≤ B 1 1 := by
    intro A1 f1 hf1 hprod
    obtain ⟨ha, hc, hb', hd⟩ := IsAff0_entry_bounds hf1
    have hdet : A1 0 0 * A1 1 1 - A1 0 1 * A1 1 0 = 1 := by simpa [Matrix.det_fin_two] using hf1.1
    have habs_a : 1 ≤ |A1 0 0| := ha.resolve_left (fun h => by rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod)
    have habs_d : 1 ≤ |A1 1 1| := hd.resolve_left (fun h => by rw [h, mul_zero] at hprod; exact lt_irrefl 0 hprod)
    have had_ge : 1 ≤ A1 0 0 * A1 1 1 := by
      have : 1 ≤ |A1 0 0 * A1 1 1| := by rw [abs_mul]; nlinarith [abs_nonneg (A1 0 0), abs_nonneg (A1 1 1)]
      rwa [abs_of_pos hprod] at this
    have hbc_ge : 0 ≤ A1 0 1 * A1 1 0 := by linarith
    have hstep1 : ∃ (s0 : Fin 4) (A2 : Mat) (f2 : X ≃ₜ X),
        A2 = J ^ s0.val * A1 ∧ IsAff0 A2 f2 ∧ 0 < A2 0 0 ∧ 0 < A2 1 1 ∧ 0 ≤ A2 0 1 * A2 1 0 := by
      by_cases ha0 : 0 < A1 0 0
      · refine ⟨0, A1, f1, by simp, hf1, ha0, ?_, hbc_ge⟩
        by_contra h; push Not at h; nlinarith
      · push Not at ha0
        have ha_neg : A1 0 0 < 0 := lt_of_le_of_ne ha0 (fun h => by rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod)
        have hd_neg : A1 1 1 < 0 := by by_contra h; push Not at h; nlinarith
        have hJ2 : J ^ 2 = -1 := by rw [pow_two, J_sq]
        refine ⟨2, J ^ 2 * A1, f1.trans (homeoPow R_hom 2), rfl,
          IsAff0_comp (IsAff0_homeoPow IsAff0_R 2) hf1, ?_, ?_, ?_⟩
        · rw [hJ2]; simp; linarith
        · rw [hJ2]; simp; linarith
        · rw [hJ2]; simp; linarith
    obtain ⟨s0, A2, f2, hA2, hf2, ha2, hd2, hbc2⟩ := hstep1
    by_cases hb2 : 0 ≤ A2 0 1
    · by_cases hc2 : 0 ≤ A2 1 0
      · exact ⟨s0, 0, A2, f2, by simp [hA2], hf2, ha2.le, hb2, hc2, hd2.le⟩
      · push Not at hc2
        have hb0 : A2 0 1 = 0 := by nlinarith
        let s1 : Fin 4 := ⟨(1 + s0.val) % 4, Nat.mod_lt _ (by norm_num)⟩
        let B := J * A2 * J ^ 3
        have hB_eq : B = J ^ s1.val * A1 * J ^ (3 : Fin 4).val := by
          dsimp [B, s1]; rw [hA2, ← mul_assoc J, ← J_pow_mod4 (1 + s0.val), pow_add, pow_one]
        have hJ3 : J ^ 3 = !![0, 1; -1, 0] := by
          have : J ^ 3 = (J * J) * J := by simp [pow_succ, mul_assoc]
          rw [this, J_sq]; ext i r; fin_cases i <;> fin_cases r <;> simp [J]
        have hJA2 : J * A2 = !![-A2 1 0, -A2 1 1; A2 0 0, A2 0 1] := by
          ext i r; fin_cases i <;> fin_cases r <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
        have hB_vals : B = !![A2 1 1, -A2 1 0; -A2 0 1, A2 0 0] := by
          dsimp [B]; rw [hJA2, hJ3]; ext i r; fin_cases i <;> fin_cases r <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨s1, 3, B, (homeoPow R_hom 3).trans (f2.trans R_hom), hB_eq,
          IsAff0_comp (IsAff0_comp IsAff0_R hf2) (IsAff0_homeoPow IsAff0_R 3), ?_, ?_, ?_, ?_⟩
        · rw [hB_vals]; simp; exact hd2.le
        · rw [hB_vals]; simp; linarith
        · rw [hB_vals]; simp; linarith
        · rw [hB_vals]; simp; exact ha2.le
    · push Not at hb2
      have hc2 : A2 1 0 ≤ 0 := by by_contra h; push Not at h; nlinarith
      let s1 : Fin 4 := ⟨(1 + s0.val) % 4, Nat.mod_lt _ (by norm_num)⟩
      let B := J * A2 * J ^ 3
      have hB_eq : B = J ^ s1.val * A1 * J ^ (3 : Fin 4).val := by
        dsimp [B, s1]; rw [hA2, ← mul_assoc J, ← J_pow_mod4 (1 + s0.val), pow_add, pow_one]
      have hJ3 : J ^ 3 = !![0, 1; -1, 0] := by
        have : J ^ 3 = (J * J) * J := by simp [pow_succ, mul_assoc]
        rw [this, J_sq]; ext i r; fin_cases i <;> fin_cases r <;> simp [J]
      have hJA2 : J * A2 = !![-A2 1 0, -A2 1 1; A2 0 0, A2 0 1] := by
        ext i r; fin_cases i <;> fin_cases r <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
      have hB_vals : B = !![A2 1 1, -A2 1 0; -A2 0 1, A2 0 0] := by
        dsimp [B]; rw [hJA2, hJ3]; ext i r; fin_cases i <;> fin_cases r <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨s1, 3, B, (homeoPow R_hom 3).trans (f2.trans R_hom), hB_eq,
        IsAff0_comp (IsAff0_comp IsAff0_R hf2) (IsAff0_homeoPow IsAff0_R 3), ?_, ?_, ?_, ?_⟩
      · rw [hB_vals]; simp; exact hd2.le
      · rw [hB_vals]; simp; linarith
      · rw [hB_vals]; simp; linarith
      · rw [hB_vals]; simp; exact ha2.le
  by_cases hprod : 0 < A 0 0 * A 1 1
  · exact hpos_case A f hf hprod
  · push Not at hprod
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hf.1
    have hAJ : A * J = !![A 0 1, -A 0 0; A 1 1, -A 1 0] := by
      ext i r; fin_cases i <;> fin_cases r <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    have hprod' : 0 < (A * J) 0 0 * (A * J) 1 1 := by rw [hAJ]; simp; linarith
    obtain ⟨s1, r1, B, g, hB, hg, h00, h01, h10, h11⟩ :=
      hpos_case (A * J) (R_hom.trans f) (IsAff0_comp hf IsAff0_R) hprod'
    let r' : Fin 4 := ⟨(1 + r1.val) % 4, Nat.mod_lt _ (by norm_num)⟩
    have hB' : B = J ^ s1.val * A * J ^ r'.val := by
      rw [hB]; dsimp [r']; rw [← J_pow_mod4 (1 + r1.val), pow_add, pow_one]; simp [mul_assoc]
    exact ⟨s1, r', B, g, hB', hg, h00, h01, h10, h11⟩

private lemma M_cols (k : Fin 6) :
    M k = !![(eVec ⟨k.val, by omega⟩).re, (eVec ⟨k.val + 1, by omega⟩).re;
             (eVec ⟨k.val, by omega⟩).im, (eVec ⟨k.val + 1, by omega⟩).im] := by
  fin_cases k <;> ext i r <;> fin_cases i <;> fin_cases r <;> simp [M, eVec]

private lemma M_det (k : Fin 6) : (M k).det = 1 := by
  have hsq := hl_sq; have hlb' := hlb; have hbrel := hb_rel
  fin_cases k <;> simp [M, Matrix.det_fin_two] <;> nlinarith

private lemma nonneg_cone_step {B : Mat} {g : X ≃ₜ X} (hg : IsAff0 B g)
    (h00 : 0 ≤ B 0 0) (h01 : 0 ≤ B 0 1) (h10 : 0 ≤ B 1 0) (h11 : 0 ≤ B 1 1) (hne1 : B ≠ 1) :
    ∃ (k : Fin 6) (B' : Mat) (g' : X ≃ₜ X),
      B = M k * B' ∧ g = g'.trans (F_hom' k) ∧ IsAff0 B' g' ∧
      0 ≤ B' 0 0 ∧ 0 ≤ B' 0 1 ∧ 0 ≤ B' 1 0 ∧ 0 ≤ B' 1 1 ∧
      B' 0 0 + B' 0 1 + B' 1 0 + B' 1 1 + 1 ≤ B 0 0 + B 0 1 + B 1 0 + B 1 1 := by
  obtain ⟨ha, hc, hb', hd⟩ := IsAff0_entry_bounds hg
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by simpa [Matrix.det_fin_two] using hg.1
  have h00_pos : 0 < B 0 0 := by by_contra h; have h0 : B 0 0 = 0 := le_antisymm (le_of_not_gt h) h00; rw [h0] at hdet; nlinarith
  have h11_pos : 0 < B 1 1 := by by_contra h; have h0 : B 1 1 = 0 := le_antisymm (le_of_not_gt h) h11; rw [h0] at hdet; nlinarith
  have h00_ge1 : 1 ≤ B 0 0 := by
    have := ha.resolve_left h00_pos.ne'; rwa [abs_of_pos h00_pos] at this
  have h11_ge1 : 1 ≤ B 1 1 := by
    have := hd.resolve_left h11_pos.ne'; rwa [abs_of_pos h11_pos] at this
  have hcol_big : l + 1 ≤ B 0 0 + B 1 0 ∨ l + 1 ≤ B 0 1 + B 1 1 := by
    by_cases h10p : 0 < B 1 0
    · left
      have hsc : SC ⟨B 0 0, B 1 0⟩ := by
        have h := SC_map hg (SC_eVec 0)
        have heq : actPlane B (eVec 0) = ⟨B 0 0, B 1 0⟩ := by apply Complex.ext <;> simp [actPlane, eVec]
        rwa [heq] at h
      exact SC_pos_sum hsc h00_pos h10p
    · by_cases h01p : 0 < B 0 1
      · right
        have hsc : SC ⟨B 0 1, B 1 1⟩ := by
          have h := SC_map hg (SC_eVec 6)
          have heq : actPlane B (eVec 6) = ⟨B 0 1, B 1 1⟩ := by apply Complex.ext <;> simp [actPlane, eVec]
          rwa [heq] at h
        exact SC_pos_sum hsc h01p h11_pos
      · exfalso
        have h10z : B 1 0 = 0 := le_antisymm (le_of_not_gt h10p) h10
        have h01z : B 0 1 = 0 := le_antisymm (le_of_not_gt h01p) h01
        rw [h10z, h01z] at hdet
        have h00_1 : B 0 0 = 1 := by nlinarith
        have h11_1 : B 1 1 = 1 := by nlinarith
        apply hne1; ext i r; fin_cases i <;> fin_cases r <;> simp [h00_1, h11_1, h10z, h01z]
  let Binv : Mat := !![B 1 1, -B 0 1; -B 1 0, B 0 0]
  have hBinv : IsAff0 Binv g.symm := IsAff0_symm hg
  let cv : Fin 7 → ℝ := fun idx => B 0 0 * (eVec idx).im - B 1 0 * (eVec idx).re
  let dv : Fin 7 → ℝ := fun idx => B 1 1 * (eVec idx).re - B 0 1 * (eVec idx).im
  have hno_strict : ∀ idx : Fin 7, idx ≠ 0 → idx ≠ 6 → ¬ (0 < dv idx ∧ 0 < cv idx) := by
    intro idx hne0 hne6 ⟨hd_pos, hc_pos⟩
    have hsc : SC ⟨dv idx, cv idx⟩ := by
      have h := SC_map hBinv (SC_eVec idx)
      have heq : actPlane Binv (eVec idx) = ⟨dv idx, cv idx⟩ := by
        apply Complex.ext <;> simp [actPlane, Binv, dv, cv] <;> ring
      rwa [heq] at h
    have hcoords := SC_coords hsc
    have hdv1 : 1 ≤ dv idx := by have := hcoords.1.resolve_left hd_pos.ne'; rwa [abs_of_pos hd_pos] at this
    have hcv1 : 1 ≤ cv idx := by have := hcoords.2.resolve_left hc_pos.ne'; rwa [abs_of_pos hc_pos] at this
    have hsum_ge : l + 1 ≤ dv idx + cv idx := SC_pos_sum hsc hd_pos hc_pos
    have hrecon : (eVec idx).re + (eVec idx).im =
        dv idx * (B 0 0 + B 1 0) + cv idx * (B 0 1 + B 1 1) := by
      dsimp [dv, cv]; linear_combination -((eVec idx).re + (eVec idx).im) * hdet
    have hlb_sum : 2 * l + 1 ≤ (eVec idx).re + (eVec idx).im := by
      rw [hrecon]
      rcases hcol_big with hcb | hcb
      · nlinarith [hl_pos]
      · nlinarith [hl_pos]
    have hub_sum : (eVec idx).re + (eVec idx).im < 2 * l + 1 := by
      fin_cases idx
      · exact absurd rfl hne0
      · simp [eVec]; linarith [hl_gt_one]
      · simp [eVec]; linarith [hb_gt_l, h2b_lt]
      · simp [eVec]; linarith [h2b_lt]
      · simp [eVec]; linarith [hb_gt_l, h2b_lt]
      · simp [eVec]; linarith [hl_gt_one]
      · exact absurd rfl hne6
    linarith
  have hc0 : cv 0 ≤ 0 := by simp [cv, eVec]; linarith
  have hc6 : 0 < cv 6 := by simp [cv, eVec]; exact h00_pos
  have hex_k : ∃ k : Fin 6, cv ⟨k.val, by omega⟩ ≤ 0 ∧ 0 < cv ⟨k.val + 1, by omega⟩ := by
    by_cases h1 : 0 < cv 1
    · exact ⟨0, hc0, h1⟩
    · by_cases h2 : 0 < cv 2
      · exact ⟨1, le_of_not_gt h1, h2⟩
      · by_cases h3 : 0 < cv 3
        · exact ⟨2, le_of_not_gt h2, h3⟩
        · by_cases h4 : 0 < cv 4
          · exact ⟨3, le_of_not_gt h3, h4⟩
          · by_cases h5 : 0 < cv 5
            · exact ⟨4, le_of_not_gt h4, h5⟩
            · exact ⟨5, le_of_not_gt h5, hc6⟩
  obtain ⟨k, hck, hck1⟩ := hex_k
  have hdk_pos : 0 < dv ⟨k.val, by omega⟩ := by
    have hxk_pos : 0 < (eVec ⟨k.val, by omega⟩).re := by
      fin_cases k <;> simp [eVec] <;> linarith [hl_pos, hb_pos]
    have hmul : B 0 0 * dv ⟨k.val, by omega⟩ = (eVec ⟨k.val, by omega⟩).re - B 0 1 * cv ⟨k.val, by omega⟩ := by
      dsimp [dv, cv]; linear_combination (eVec ⟨k.val, by omega⟩).re * hdet
    nlinarith
  have hdk1_le : dv ⟨k.val + 1, by omega⟩ ≤ 0 := by
    by_cases hk5 : k = 5
    · subst hk5; simp [dv, eVec]; linarith
    · by_contra hpos; push Not at hpos
      exact hno_strict ⟨k.val + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => hk5 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) ⟨hpos, hck1⟩
  let Mk_inv : Mat := !![(M k) 1 1, -(M k) 0 1; -(M k) 1 0, (M k) 0 0]
  let B' := Mk_inv * B
  let g' := g.trans (F_hom' k).symm
  have hMk_mul : M k * Mk_inv = 1 := by
    have hdM : (M k) 0 0 * (M k) 1 1 - (M k) 0 1 * (M k) 1 0 = 1 := by simpa [Matrix.det_fin_two] using M_det k
    ext i r; fin_cases i <;> fin_cases r <;> simp [Mk_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hB_eq : B = M k * B' := by dsimp [B']; rw [← mul_assoc, hMk_mul, one_mul]
  have hg_eq : g = g'.trans (F_hom' k) := by ext x; simp [g']
  have hg' : IsAff0 B' g' := IsAff0_comp (IsAff0_symm (IsAff0_F k)) hg
  have hB'_vals : B' 0 0 = cv ⟨k.val + 1, by omega⟩ ∧ B' 0 1 = -dv ⟨k.val + 1, by omega⟩ ∧
      B' 1 0 = -cv ⟨k.val, by omega⟩ ∧ B' 1 1 = dv ⟨k.val, by omega⟩ := by
    dsimp [B', Mk_inv, cv, dv]
    rw [M_cols k]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hB'00 : 0 ≤ B' 0 0 := hB'_vals.1 ▸ hck1.le
  have hB'01 : 0 ≤ B' 0 1 := by rw [hB'_vals.2.1]; linarith
  have hB'10 : 0 ≤ B' 1 0 := by rw [hB'_vals.2.2.1]; linarith
  have hB'11 : 0 ≤ B' 1 1 := hB'_vals.2.2.2 ▸ hdk_pos.le
  obtain ⟨ha', _, _, hd'⟩ := IsAff0_entry_bounds hg'
  have hB'00_ge1 : 1 ≤ B' 0 0 := by
    have hpos : 0 < B' 0 0 := hB'_vals.1 ▸ hck1
    have := ha'.resolve_left hpos.ne'; rwa [abs_of_pos hpos] at this
  have hB'11_ge1 : 1 ≤ B' 1 1 := by
    have hpos : 0 < B' 1 1 := hB'_vals.2.2.2 ▸ hdk_pos
    have := hd'.resolve_left hpos.ne'; rwa [abs_of_pos hpos] at this
  have hdrop : B' 0 0 + B' 0 1 + B' 1 0 + B' 1 1 + 1 ≤ B 0 0 + B 0 1 + B 1 0 + B 1 1 := by
    rw [hB_eq]
    fin_cases k <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hl_gt_one, hb_gt_two]
  exact ⟨k, B', g', hB_eq, hg_eq, hg', hB'00, hB'01, hB'10, hB'11, hdrop⟩

private noncomputable def wordHom : List (Fin 6) → (X ≃ₜ X)
  | [] => Homeomorph.refl X
  | k :: ws => (wordHom ws).trans (F_hom' k)

private lemma IsAff0_wordHom (w : List (Fin 6)) : IsAff0 (w.map M).prod (wordHom w) := by
  induction w with
  | nil => simpa [wordHom] using IsAff0_id
  | cons k ws ih =>
    simp only [List.map_cons, List.prod_cons, wordHom]
    exact IsAff0_comp (IsAff0_F k) ih

private lemma nonneg_word_decomp (N : ℕ) :
    ∀ (B : Mat) (g : X ≃ₜ X), IsAff0 B g →
      0 ≤ B 0 0 → 0 ≤ B 0 1 → 0 ≤ B 1 0 → 0 ≤ B 1 1 →
      B 0 0 + B 0 1 + B 1 0 + B 1 1 < (N : ℝ) →
      ∃ w : List (Fin 6), B = (w.map M).prod := by
  induction N with
  | zero =>
    intro B _ _ h00 h01 h10 h11 hlt
    simp at hlt; linarith
  | succ N ih =>
    intro B g hg h00 h01 h10 h11 hlt
    by_cases h1 : B = 1
    · exact ⟨[], by simp [h1]⟩
    · obtain ⟨k, B', g', hBeq, _, hg', h00', h01', h10', h11', hdrop⟩ :=
        nonneg_cone_step hg h00 h01 h10 h11 h1
      have hlt' : B' 0 0 + B' 0 1 + B' 1 0 + B' 1 1 < (N : ℝ) := by
        push_cast at hlt; linarith
      obtain ⟨ws, hws⟩ := ih B' g' hg' h00' h01' h10' h11' hlt'
      exact ⟨k :: ws, by simp [hBeq, hws]⟩

lemma IsAff0_word_decomp {A : Mat} {f : X ≃ₜ X} (hf : IsAff0 A f) :
    ∃ (w : List (Fin 6)) (r : Fin 4) (s : Fin 2),
      A = J ^ s.val * (w.map M).prod * J ^ r.val ∧
      (s = 0 → ∀ x : X, f x = wordHom w (homeoPow R_hom r.val x)) := by
  obtain ⟨s', r', B, g, hB, hg, h00, h01, h10, h11⟩ := IsAff0_nonneg_reduce hf
  obtain ⟨N, hN⟩ := exists_nat_gt (B 0 0 + B 0 1 + B 1 0 + B 1 1)
  obtain ⟨w, hw⟩ := nonneg_word_decomp N B g hg h00 h01 h10 h11 hN
  let s0 : ℕ := (4 - s'.val) % 4
  let r0 : ℕ := (4 - r'.val) % 4
  have hA_raw : A = J ^ s0 * (w.map M).prod * J ^ r0 := by
    rw [← hw, hB]
    have hL : J ^ s0 * J ^ s'.val = 1 := by
      rw [← pow_add, J_pow_mod4]; have : (s0 + s'.val) % 4 = 0 := by omega
      rw [this, pow_zero]
    have hR : J ^ r'.val * J ^ r0 = 1 := by
      rw [← pow_add, J_pow_mod4]; have : (r'.val + r0) % 4 = 0 := by omega
      rw [this, pow_zero]
    calc A = 1 * A * 1 := by simp
      _ = (J ^ s0 * J ^ s'.val) * A * (J ^ r'.val * J ^ r0) := by rw [hL, hR]
      _ = J ^ s0 * (J ^ s'.val * A * J ^ r'.val) * J ^ r0 := by simp [mul_assoc]
  let s : Fin 2 := ⟨s0 % 2, Nat.mod_lt _ (by norm_num)⟩
  let r : Fin 4 := ⟨(r0 + (s0 / 2) * 2) % 4, Nat.mod_lt _ (by norm_num)⟩
  have hA_eq : A = J ^ s.val * (w.map M).prod * J ^ r.val := by
    rw [hA_raw]
    have hs0_split : s0 = s.val + (s0 / 2) * 2 := by dsimp [s]; omega
    conv_lhs => rw [hs0_split, pow_add]
    have hcomm : J ^ ((s0 / 2) * 2) * (w.map M).prod = (w.map M).prod * J ^ ((s0 / 2) * 2) := by
      rw [mul_comm (s0 / 2) 2, pow_mul]
      have h2 : J ^ 2 = -1 := by rw [pow_two, J_sq]
      rw [h2]
      by_cases hev : Even (s0 / 2)
      · rw [hev.neg_one_pow]; simp
      · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; simp
    calc J ^ s.val * J ^ ((s0 / 2) * 2) * (w.map M).prod * J ^ r0
        = J ^ s.val * (J ^ ((s0 / 2) * 2) * (w.map M).prod) * J ^ r0 := by simp [mul_assoc]
      _ = J ^ s.val * ((w.map M).prod * J ^ ((s0 / 2) * 2)) * J ^ r0 := by rw [hcomm]
      _ = J ^ s.val * (w.map M).prod * (J ^ ((s0 / 2) * 2) * J ^ r0) := by simp [mul_assoc]
      _ = J ^ s.val * (w.map M).prod * J ^ r.val := by
          congr 1; rw [← pow_add, J_pow_mod4]; dsimp [r]; rw [Nat.add_comm]
  refine ⟨w, r, s, hA_eq, fun hs0 => ?_⟩
  have hA0 : A = (w.map M).prod * J ^ r.val := by rw [hA_eq, hs0]; simp
  let h_cand : X ≃ₜ X := (homeoPow R_hom r.val).trans (wordHom w)
  have hh_cand : IsAff0 A h_cand := by
    rw [hA0]; exact IsAff0_comp (IsAff0_wordHom w) (IsAff0_homeoPow IsAff0_R r.val)
  have hdiff := IsAff0_comp (IsAff0_symm hh_cand) hf
  have hmul1 : !![A 1 1, -A 0 1; -A 1 0, A 0 0] * A = 1 := by
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hf.1
    ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  rw [hmul1] at hdiff
  have hid := IsAff0_eq_id_of_one hdiff
  intro x
  have hx := hid x
  change h_cand.symm (f x) = x at hx
  have h2 := congrArg h_cand hx
  rw [h_cand.apply_symm_apply] at h2
  exact h2

private lemma Rmap_iter_inD (m : ℕ) {p : Fin 5 × ℝ × ℝ} (hp : inD p) : inD (Rmap^[m] p) := by
  induction m with
  | zero => exact hp
  | succ m ih => rw [Function.iterate_succ_apply']; exact Rmap_inD ih

private lemma R_hom_iter_mkD (m : ℕ) {p : Fin 5 × ℝ × ℝ} (hp : inD p) :
    homeoPow R_hom m (mkX (mkD p hp)) = mkX (mkD (Rmap^[m] p) (Rmap_iter_inD m hp)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change R_hom (homeoPow R_hom m (mkX (mkD p hp))) = _
    rw [ih, R_hom_mkD]
    congr 1; apply K_ext <;> simp [Function.iterate_succ_apply']

private lemma wordFmap_inD (w : List (Fin 6)) {p : Fin 5 × ℝ × ℝ} (hp : inD p) :
    inD (w.foldr Fmap p) := by
  induction w with
  | nil => exact hp
  | cons k ws ih => exact Fmap_inD k ih

private lemma wordHom_mkD (w : List (Fin 6)) {p : Fin 5 × ℝ × ℝ} (hp : inD p) :
    wordHom w (mkX (mkD p hp)) = mkX (mkD (w.foldr Fmap p) (wordFmap_inD w hp)) := by
  induction w with
  | nil => rfl
  | cons k ws ih =>
    change F_hom' k (wordHom ws (mkX (mkD p hp))) = _
    rw [ih, F_hom'_mkD]
    rfl

theorem H1_proof :
    ∀ (n : ℕ), 0 < n → ∀ P : Set (Fin 5 × ℝ × ℝ),
    P ⊆ {p | ∃ (i : Fin 5) (a c : ℕ), 0 < a ∧ a < n ∧ 0 < c ∧ c < n ∧
      p = (i, (a : ℝ) * h (4 - i) / (n : ℝ), (c : ℝ) * h i / (n : ℝ))} →
    ∃ (X0 : Type) (_ : TopologicalSpace X0),
      T2Space X0 ∧ CompactSpace X0 ∧ ConnectedSpace X0 ∧
      ∃ (S : Set X0) (e : X0 → ℕ) (c : X0 → OpenPartialHomeomorph X0 ℂ),
        TranslationAtlas S e c ∧ !![1, (n : ℝ) * l; 0, 1] ∈ veech S c ∧ !![1, 0; (n : ℝ) * l, 1] ∈ veech S c ∧
        ∀ A ∈ veech S c, ∃ (w : List (Fin 6)) (r : Fin 4) (s : Fin 2),
          A = J ^ s.val * (w.map M).prod * J ^ r.val ∧
          (s = 0 → (fun p => w.foldr Fmap (Rmap^[r.val] p)) '' P = P) := by
  classical
  intro n hn P hP
  have hP_inD : ∀ p ∈ P, inD p := by
    intro p hpP
    obtain ⟨i, a, c, ha0, han, hc0, hcn, rfl⟩ := hP hpP
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg a) (w_pos i).le) hn_pos.le, ?_,
      div_nonneg (mul_nonneg (Nat.cast_nonneg c) (h_pos i).le) hn_pos.le, ?_, ?_⟩
    · rw [div_lt_iff₀ hn_pos]; change (a : ℝ) * w i < w i * (n : ℝ)
      have han' : (a : ℝ) < (n : ℝ) := by exact_mod_cast han
      nlinarith [w_pos i]
    · rw [div_lt_iff₀ hn_pos]
      have hcn' : (c : ℝ) < (n : ℝ) := by exact_mod_cast hcn
      nlinarith [h_pos i]
    · left; exact div_ne_zero (mul_ne_zero (by exact_mod_cast ha0.ne') (w_pos i).ne') hn_pos.ne'
  have hP_fin : P.Finite := by
    let gridFn : Fin 5 × Fin n × Fin n → Fin 5 × ℝ × ℝ :=
      fun ⟨i, a, c⟩ => (i, (a.val : ℝ) * h (4 - i) / (n : ℝ), (c.val : ℝ) * h i / (n : ℝ))
    refine (Set.finite_range gridFn).subset ?_
    intro p hpP
    obtain ⟨i, a, c, _, han, _, hcn, rfl⟩ := hP hpP
    exact ⟨⟨i, ⟨a, han⟩, ⟨c, hcn⟩⟩, rfl⟩
  let S : Set X := insert v0 {x | ∃ p ∈ P, ∃ hp : inD p, x = mkX (mkD p hp)}
  have hS_fin : S.Finite := by
    refine Set.Finite.insert v0 ?_
    let emb : Fin 5 × ℝ × ℝ → X := fun p => if hp : inD p then mkX (mkD p hp) else v0
    refine (hP_fin.image emb).subset ?_
    rintro x ⟨p, hpP, hpD, rfl⟩
    exact ⟨p, hpP, by simp [emb, hpD]⟩
  have hS_comp : (Sᶜ : Set X).Nonempty := by
    have hp0 : inD (0, 1 / 2, 0) :=
      ⟨by norm_num, by linarith [w_ge_one 0], le_rfl, h_pos 0, Or.inl (by norm_num)⟩
    refine ⟨mkX (mkD (0, 1 / 2, 0) hp0), ?_⟩
    rintro (hv | ⟨p, hpP, hpD, heq⟩)
    · exact mkD_not_corner hp0 ((mkX_eq_v0_iff _).mp hv)
    · have hpeq := mkD_inj hp0 hpD heq
      obtain ⟨i, a, c, _, _, hc0, _, hp_form⟩ := hP hpP
      rw [hp_form] at hpeq
      have hy0 : (0 : ℝ) = (c : ℝ) * h i / (n : ℝ) := congrArg (fun t => t.2.2) hpeq
      have hpos : 0 < (c : ℝ) * h i / (n : ℝ) :=
        div_pos (mul_pos (by exact_mod_cast hc0) (h_pos i)) (by exact_mod_cast hn)
      linarith
  have hS_shears := shears_mem_veech hn hP S hS_fin rfl
  refine ⟨X, inferInstance, inferInstance, inferInstance, connectedSpace_X,
    S, e0, cOfS S hS_fin,
    translationAtlas_cOfS S hS_fin (mem_insert v0 _) hS_comp,
    hS_shears.1, hS_shears.2, ?_⟩
  intro A ⟨hdet, f, hfS, hfA⟩
  have haff : IsAff0 A f := veech_isAff0 hS_fin (mem_insert v0 _) hdet hfS hfA
  obtain ⟨w, r, s, hA_eq, hs0_act⟩ := IsAff0_word_decomp haff
  refine ⟨w, r, s, hA_eq, fun hs0 => ?_⟩
  have hf_eq := hs0_act hs0
  ext q; constructor
  · rintro ⟨p, hpP, rfl⟩
    have hpD := hP_inD p hpP
    have hmemS : mkX (mkD p hpD) ∈ S := Or.inr ⟨p, hpP, hpD, rfl⟩
    have hfmemS : f (mkX (mkD p hpD)) ∈ S := (hfS _).mpr hmemS
    have hfnv : f (mkX (mkD p hpD)) ≠ v0 := fun h =>
      mkD_not_corner hpD ((mkX_eq_v0_iff _).mp (f.injective (h.trans haff.2.1.symm)))
    rcases hfmemS with hv | ⟨q', hq'P, hq'D, hq'eq⟩
    · exact absurd hv hfnv
    · rw [hf_eq, R_hom_iter_mkD, wordHom_mkD] at hq'eq
      have heq := mkD_inj (wordFmap_inD w (Rmap_iter_inD r.val hpD)) hq'D hq'eq
      dsimp only; rwa [heq]
  · intro hqP
    have hqD := hP_inD q hqP
    have hmemS : mkX (mkD q hqD) ∈ S := Or.inr ⟨q, hqP, hqD, rfl⟩
    have hfinvS : f.symm (mkX (mkD q hqD)) ∈ S := (hfS _).mp (by rwa [f.apply_symm_apply])
    have hfinv_nv : f.symm (mkX (mkD q hqD)) ≠ v0 := fun h =>
      mkD_not_corner hqD ((mkX_eq_v0_iff _).mp (by have := congrArg f h; rwa [f.apply_symm_apply, haff.2.1] at this))
    rcases hfinvS with hv | ⟨p, hpP, hpD, hpeq⟩
    · exact absurd hv hfinv_nv
    · have hf_p : f (mkX (mkD p hpD)) = mkX (mkD q hqD) := by
        rw [← hpeq, f.apply_symm_apply]
      rw [hf_eq, R_hom_iter_mkD, wordHom_mkD] at hf_p
      exact ⟨p, hpP, mkD_inj (wordFmap_inD w (Rmap_iter_inD r.val hpD)) hqD hf_p⟩

end OMA.P_mo_295103_R1_H1



theorem OMA.solution : OMA.R_mo_295103_R1.H1 :=
  OMA.P_mo_295103_R1_H1.H1_proof
