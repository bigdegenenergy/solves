import OMAStatements.S_arxiv_1905_00721_c2

namespace OMA.P_arxiv_1905_00721_c2

open Set Filter Topology
open OMA.S_arxiv_1905_00721_c2

abbrev Plane := ℝ × ℝ
abbrev Lattice := ℤ × ℤ

def castPoint (u : Lattice) : Plane := (u.1, u.2)

theorem castPoint_injective : Function.Injective castPoint := by
  intro x y h
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst h : (x.1 : ℝ) = y.1))
    (Int.cast_injective (congrArg Prod.snd h : (x.2 : ℝ) = y.2))

-- The three linear coordinates describe vertical, horizontal, and diagonal sides.
def coord (i : Fin 3) : Plane →ₗ[ℝ] ℝ :=
  ![LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ,
    LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ] i

@[simp] theorem coord_zero (x : Plane) : coord 0 x = x.1 := rfl
@[simp] theorem coord_one (x : Plane) : coord 1 x = x.2 := rfl
@[simp] theorem coord_two (x : Plane) : coord 2 x = x.1 - x.2 := rfl

def bands (l u : Fin 3 → ℝ) : Set Plane := {x | ∀ i, l i ≤ coord i x ∧ coord i x ≤ u i}

theorem bands_convex (l u : Fin 3 → ℝ) : Convex ℝ (bands l u) := by
  intro x hx y hy a b ha hb hab i
  obtain ⟨hlx, hux⟩ := hx i
  obtain ⟨hly, huy⟩ := hy i
  simp only [map_add, map_smul, smul_eq_mul]
  constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr hlx),
    mul_nonneg hb (sub_nonneg.mpr hly), mul_nonneg ha (sub_nonneg.mpr hux),
    mul_nonneg hb (sub_nonneg.mpr huy),
    congrArg (fun t : ℝ => t * l i) hab, congrArg (fun t : ℝ => t * u i) hab]

theorem mix3 {S : Set Plane} (hS : Convex ℝ S)
    {p q r : Plane} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    a • p + b • q + c • r ∈ S := by
  by_cases hab : a + b = 0
  · have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    have h₃ : c = 1 := by linarith
    simpa [h₁, h₂, h₃] using hr
  have hab' : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
  have hsum : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div, div_self hab]
  have hm := hS hp hq (div_nonneg ha hab'.le) (div_nonneg hb hab'.le) hsum
  have hm' := hS hm hr hab'.le hc hs
  convert hm' using 1
  rw [smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ a hab, mul_div_cancel₀ b hab]

-- Split each unit lattice square along its main diagonal. Take hexagon centers on the
-- index-three sublattice where the sum of the coordinates is divisible by three.
def triOffsets (b : Bool) : Fin 3 → Lattice :=
  ![(0, 0), (if b then (0, 1) else (1, 0)), (1, 1)]

def hexOffsets : Fin 6 → Lattice :=
  ![(1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1), (1, 0)]

theorem triOffsets_injective (b : Bool) : Function.Injective (triOffsets b) := by
  cases b <;> decide

theorem hexOffsets_injective : Function.Injective hexOffsets := by
  decide

def baseTri (b : Bool) : Set Plane :=
  bands ![0, 0, if b then -1 else 0] ![1, 1, if b then 0 else 1]

def baseHex : Set Plane := bands ![-1, -1, -1] ![1, 1, 1]

@[simp] theorem vec_third {α : Type*} (a b c : α) : (![a,b,c] : Fin 3 → α) 2 = c := rfl

theorem forall_three (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => ?_⟩
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

theorem mem_baseTri_false (x : Plane) : x ∈ baseTri false ↔ 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1 := by
  unfold baseTri bands
  simp only [mem_ofPred_eq, forall_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    vec_third, coord_zero, coord_one, coord_two, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩, h5, _⟩
    exact ⟨h3, by linarith, h2⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨by linarith, h3⟩, ⟨h1, by linarith⟩, by linarith, by linarith⟩

theorem mem_baseTri_true (x : Plane) : x ∈ baseTri true ↔ 0 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ 1 := by
  unfold baseTri bands
  simp only [mem_ofPred_eq, forall_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    vec_third, coord_zero, coord_one, coord_two, if_true]
  constructor
  · rintro ⟨⟨h1,_⟩,⟨_,h4⟩,_,h6⟩
    exact ⟨h1, by linarith, h4⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨h1, by linarith⟩, ⟨by linarith, h3⟩, by linarith, by linarith⟩

theorem mem_baseHex (x : Plane) : x ∈ baseHex ↔
    -1 ≤ x.1 ∧ x.1 ≤ 1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 1 ∧ -1 ≤ x.1 - x.2 ∧ x.1 - x.2 ≤ 1 := by
  unfold baseHex bands
  simp only [mem_ofPred_eq, forall_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    vec_third, coord_zero, coord_one, coord_two]
  tauto

theorem tri_hull (b : Bool) : baseTri b = convexHull ℝ (range (castPoint ∘ triOffsets b)) := by
  have hcv : Convex ℝ (baseTri b) := bands_convex _ _
  have hverts : range (castPoint ∘ triOffsets b) ⊆ baseTri b := by
    rintro _ ⟨i,rfl⟩
    cases b <;> fin_cases i <;>
      norm_num [mem_baseTri_false, mem_baseTri_true, Function.comp_def, castPoint, triOffsets]
  apply Subset.antisymm _ (convexHull_min hverts hcv)
  intro x hx
  have hp (i : Fin 3) : (castPoint ∘ triOffsets b) i ∈
      convexHull ℝ (range (castPoint ∘ triOffsets b)) :=
    subset_convexHull ℝ _ (mem_range_self i)
  have hs := convex_convexHull ℝ (range (castPoint ∘ triOffsets b))
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  cases b
  · rw [mem_baseTri_false] at hx
    have h := mix3 hs h0 h1 h2 (a := 1 - x.1) (b := x.1 - x.2) (c := x.2)
      (by linarith [hx.2.2]) (by linarith [hx.2.1]) hx.1 (by ring)
    convert h using 1
    ext <;> simp [castPoint, triOffsets] <;> ring
  · rw [mem_baseTri_true] at hx
    have h := mix3 hs h0 h1 h2 (a := 1 - x.2) (b := x.2 - x.1) (c := x.1)
      (by linarith [hx.2.2]) (by linarith [hx.2.1]) hx.1 (by ring)
    convert h using 1
    ext <;> simp [castPoint, triOffsets] <;> ring

theorem hex_hull : baseHex = convexHull ℝ (range (castPoint ∘ hexOffsets)) := by
  let S := convexHull ℝ (range (castPoint ∘ hexOffsets))
  have hs : Convex ℝ S := convex_convexHull ℝ _
  have hp (i : Fin 6) : (castPoint ∘ hexOffsets) i ∈ S :=
    subset_convexHull ℝ _ (mem_range_self i)
  have hv0 : (1, 1) ∈ S := by simpa [castPoint, hexOffsets] using hp 0
  have hv1 : (0, 1) ∈ S := by simpa [castPoint, hexOffsets] using hp 1
  have hv2 : (-1, 0) ∈ S := by simpa [castPoint, hexOffsets] using hp 2
  have hv3 : (-1, -1) ∈ S := by simpa [castPoint, hexOffsets] using hp 3
  have hv4 : (0, -1) ∈ S := by simpa [castPoint, hexOffsets] using hp 4
  have hv5 : (1, 0) ∈ S := by simpa [castPoint, hexOffsets] using hp 5
  have hz : (0, 0) ∈ S := by
    convert hs hv0 hv3 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num) using 1
    ext <;> norm_num
  apply Subset.antisymm _ (convexHull_min ?_ (bands_convex _ _))
  · intro x hx
    obtain ⟨hx1,hx2,hy1,hy2,hd1,hd2⟩ := (mem_baseHex x).1 hx
    rcases le_total 0 x.1 with hxpos | hxneg <;> rcases le_total 0 x.2 with hypos | hyneg
    · rcases le_total x.1 x.2 with h | h
      · convert mix3 hs hz hv1 hv0 (a := 1-x.2) (b := x.2-x.1) (c := x.1)
          (by linarith) (by linarith) hxpos (by ring) using 1
        ext <;> simp <;> ring
      · convert mix3 hs hz hv5 hv0 (a := 1-x.1) (b := x.1-x.2) (c := x.2)
          (by linarith) (by linarith) hypos (by ring) using 1
        ext <;> simp <;> ring
    · convert mix3 hs hz hv5 hv4 (a := 1-x.1+x.2) (b := x.1) (c := -x.2)
        (by linarith) hxpos (by linarith) (by ring) using 1
      ext <;> simp <;> ring
    · convert mix3 hs hz hv2 hv1 (a := 1+x.1-x.2) (b := -x.1) (c := x.2)
        (by linarith) (by linarith) hypos (by ring) using 1
      ext <;> simp <;> ring
    · rcases le_total x.1 x.2 with h | h
      · convert mix3 hs hz hv2 hv3 (a := 1+x.1) (b := x.2-x.1) (c := -x.2)
          (by linarith) (by linarith) (by linarith) (by ring) using 1
        ext <;> simp <;> ring
      · convert mix3 hs hz hv4 hv3 (a := 1+x.2) (b := x.1-x.2) (c := -x.1)
          (by linarith) (by linarith) (by linarith) (by ring) using 1
        ext <;> simp <;> ring
  · rintro _ ⟨i,rfl⟩
    change (castPoint ∘ hexOffsets) i ∈ baseHex
    fin_cases i <;> norm_num [mem_baseHex, castPoint, hexOffsets]

theorem saturate_upper {a b p q u : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1)
    (hp : p ≤ u) (hq : q ≤ u) (he : u = a * p + b * q) : p = u := by
  by_contra hn
  have hh : p < u := lt_of_le_of_ne hp hn
  nlinarith [mul_pos ha (sub_pos.mpr hh), mul_nonneg hb.le (sub_nonneg.mpr hq),
    congrArg (fun t : ℝ => t*u) hs]

theorem saturate_lower {a b p q l : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1)
    (hp : l ≤ p) (hq : l ≤ q) (he : l = a * p + b * q) : p = l := by
  have h := saturate_upper ha hb hs (neg_le_neg hp) (neg_le_neg hq)
    (show -l = a * (-p) + b * (-q) by linarith)
  linarith

theorem endpoint_eq_of_wall {l u : Fin 3 → ℝ} {x y z : Plane}
    (hx : x ∈ bands l u) (hy : y ∈ bands l u) (hz : z ∈ openSegment ℝ x y)
    (i : Fin 3) (h : coord i z = l i ∨ coord i z = u i) : coord i x = coord i z := by
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := hz
  simp only [map_add, map_smul, smul_eq_mul] at h ⊢
  rcases h with h | h
  · rw [h]
    exact saturate_lower ha hb hs (hx i).1 (hy i).1 h.symm
  · rw [h]
    exact saturate_upper ha hb hs (hx i).2 (hy i).2 h.symm

theorem extreme_of_two_walls {l u : Fin 3 → ℝ} {z : Plane}
    (hz : z ∈ bands l u) {i j : Fin 3} (hij : i ≠ j)
    (hi : coord i z = l i ∨ coord i z = u i)
    (hj : coord j z = l j ∨ coord j z = u j) :
    z ∈ (bands l u).extremePoints ℝ := by
  refine ⟨hz, fun {x} hx {y} hy hseg => ?_⟩
  have ex := endpoint_eq_of_wall hx hy hseg i hi
  have ey := endpoint_eq_of_wall hx hy hseg j hj
  apply Prod.ext
  all_goals fin_cases i <;> fin_cases j <;> simp_all <;> linarith

theorem tri_extreme (b : Bool) : (baseTri b).extremePoints ℝ =
    range (castPoint ∘ triOffsets b) := by
  apply Subset.antisymm
  · rw [tri_hull]
    exact extremePoints_convexHull_subset
  rintro _ ⟨i,rfl⟩
  have hm : (castPoint ∘ triOffsets b) i ∈ baseTri b := by
    rw [tri_hull]
    exact subset_convexHull ℝ _ (mem_range_self i)
  cases b <;> fin_cases i
  all_goals
    refine extreme_of_two_walls hm (i := 0) (j := 1) (by decide) ?_ ?_ <;>
      norm_num [castPoint, triOffsets]

theorem hex_extreme : baseHex.extremePoints ℝ = range (castPoint ∘ hexOffsets) := by
  apply Subset.antisymm
  · rw [hex_hull]
    exact extremePoints_convexHull_subset
  rintro _ ⟨i,rfl⟩
  have hm : (castPoint ∘ hexOffsets) i ∈ baseHex := by
    rw [hex_hull]
    exact subset_convexHull ℝ _ (mem_range_self i)
  fin_cases i
  all_goals first
    | (refine extreme_of_two_walls hm (i := 0) (j := 1) (by decide) ?_ ?_ <;>
        norm_num [castPoint, hexOffsets, vec_third] <;> done)
    | (refine extreme_of_two_walls hm (i := 0) (j := 2) (by decide) ?_ ?_ <;>
        norm_num [castPoint, hexOffsets, vec_third] <;> done)
    | (refine extreme_of_two_walls hm (i := 1) (j := 2) (by decide) ?_ ?_ <;>
        norm_num [castPoint, hexOffsets, vec_third] <;> done)

theorem affineExtreme {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E ≃ᵃ[ℝ] F) {A B : Set E}
    (h : IsExtreme ℝ A B) : IsExtreme ℝ (f '' A) (f '' B) := by
  refine ⟨image_mono h.subset, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ hseg
  have hs : f z ∈ f '' openSegment ℝ x y := by
    rwa [show f '' openSegment ℝ x y = openSegment ℝ (f x) (f y) from
      image_openSegment ℝ f.toAffineMap x y]
  exact ⟨x, h.left_mem_of_mem_openSegment hx hy hz (f.injective.mem_set_image.mp hs), rfl⟩

theorem affine_vertices {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E ≃ᵃ[ℝ] F) (A : Set E) :
    (f '' A).extremePoints ℝ = f '' A.extremePoints ℝ := by
  ext z
  obtain ⟨w,rfl⟩ := f.surjective z
  rw [f.injective.mem_set_image]
  constructor <;> intro h
  · have h' := affineExtreme f.symm (isExtreme_singleton.mpr h)
    simpa [image_image, Function.comp_def] using h'
  · have h' := affineExtreme f (isExtreme_singleton.mpr h)
    simpa using h'

def shift (u : Lattice) : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.constVAdd ℝ Plane (castPoint u)

@[simp] theorem shift_apply (u : Lattice) (p : Plane) : shift u p = castPoint u + p := rfl

theorem shift_bands (c : Lattice) (l u : Fin 3 → ℝ) :
    shift c '' bands l u =
      bands (fun i => coord i (castPoint c) + l i) (fun i => coord i (castPoint c) + u i) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    simpa only [shift_apply, map_add, add_le_add_iff_left] using hy i
  · intro hx
    refine ⟨x - castPoint c, fun i => ?_, by simp [add_comm]⟩
    have hi := hx i
    rw [map_sub]
    constructor <;> linarith [hi.1, hi.2]

abbrev TriIndex := Lattice × Bool
abbrev HexIndex := {u : Lattice // (u.1 + u.2) % 3 = 0}

def triangle (t : TriIndex) : Set Plane := shift t.1 '' baseTri t.2

def hexagon (c : HexIndex) : Set Plane := shift c.val '' baseHex

def latticeCoord (u : Lattice) (i : Fin 3) : ℤ := ![u.1, u.2, u.1-u.2] i

theorem cast_latticeCoord (u : Lattice) (i : Fin 3) :
    (latticeCoord u i : ℝ) = coord i (castPoint u) := by
  fin_cases i <;> simp [latticeCoord, castPoint] <;> rfl

def triLow (t : TriIndex) (i : Fin 3) : ℤ :=
  latticeCoord t.1 i - (if t.2 && i == 2 then 1 else 0)

def intUnitBands (l : Fin 3 → ℤ) : Set Plane :=
  bands (fun i => l i) (fun i => (l i : ℝ) + 1)

theorem tri_bands (t : TriIndex) : triangle t = intUnitBands (triLow t) := by
  obtain ⟨c,b⟩ := t
  unfold triangle baseTri intUnitBands
  rw [shift_bands]
  congr 1 <;> funext i <;> rw [← cast_latticeCoord]
  all_goals cases b <;> fin_cases i <;> simp [triLow, vec_third] <;> ring

theorem hex_bands (c : HexIndex) : hexagon c =
    bands (fun i => coord i (castPoint c.val) - 1) (fun i => coord i (castPoint c.val) + 1) := by
  unfold hexagon baseHex
  rw [shift_bands]
  congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem tri_face_one (t u : TriIndex) :
    IsExtreme ℝ (triangle t) (triangle t ∩ triangle u) := by
  rw [tri_bands, tri_bands]
  refine ⟨inter_subset_left, fun {x} hx {y} hy {z} hz hseg => ⟨hx, fun i => ?_⟩⟩
  have ha := hz.1 i
  have hb := hz.2 i
  have hie : triLow t i - 1 ≤ triLow u i ∧ triLow u i ≤ triLow t i + 1 := by
    constructor
    · exact_mod_cast (show (triLow t i : ℝ) - 1 ≤ (triLow u i : ℝ) by linarith [ha.1, hb.2])
    · exact_mod_cast (show (triLow u i : ℝ) ≤ (triLow t i : ℝ) + 1 by linarith [ha.2, hb.1])
  rcases (show triLow u i = triLow t i - 1 ∨ triLow u i = triLow t i ∨
      triLow u i = triLow t i + 1 by omega) with hd | hd | hd
  · have he : coord i z = (triLow t i : ℝ) := by
      have hh : (triLow u i : ℝ) = (triLow t i : ℝ) - 1 := by exact_mod_cast hd
      linarith [ha.1, hb.2]
    have hxe := endpoint_eq_of_wall hx hy hseg i (Or.inl he)
    have hh : (triLow u i : ℝ) = (triLow t i : ℝ) - 1 := by exact_mod_cast hd
    constructor <;> linarith
  · simpa only [hd] using hx i
  · have hh : (triLow u i : ℝ) = (triLow t i : ℝ) + 1 := by exact_mod_cast hd
    have he : coord i z = (triLow t i : ℝ) + 1 := by linarith [ha.2, hb.1]
    have hxe := endpoint_eq_of_wall hx hy hseg i (Or.inr he)
    constructor <;> linarith

theorem hexBounds (c : HexIndex) (x : Plane) : x ∈ hexagon c ↔
    (c.val.1 : ℝ) - 1 ≤ x.1 ∧ x.1 ≤ (c.val.1 : ℝ) + 1 ∧
    (c.val.2 : ℝ) - 1 ≤ x.2 ∧ x.2 ≤ (c.val.2 : ℝ) + 1 ∧
    (c.val.1 : ℝ) - c.val.2 - 1 ≤ x.1-x.2 ∧ x.1-x.2 ≤ (c.val.1 : ℝ) - c.val.2 + 1 := by
  rw [hex_bands]
  simp only [bands, mem_ofPred_eq, forall_three, coord_zero, coord_one, coord_two, castPoint]
  tauto

-- Only six nonzero differences of centers allow two hexagons to meet. In each
-- case the common wall cuts out the same edge on both hexagons.
theorem hex_face_one (c d : HexIndex) :
    IsExtreme ℝ (hexagon c) (hexagon c ∩ hexagon d) := by
  by_cases hcd : c = d
  · subst d
    simpa using IsExtreme.refl ℝ (hexagon c)
  refine ⟨inter_subset_left, fun {x} hx {y} hy {z} hz hseg => ⟨hx, ?_⟩⟩
  have hxb := (hexBounds c x).1 hx
  have hzc := (hexBounds c z).1 hz.1
  have hzd := (hexBounds d z).1 hz.2
  rw [hex_bands] at hx hy
  rw [hexBounds]
  obtain ⟨hx1,hx2,hy1,hy2,hxy1,hxy2⟩ := hxb
  obtain ⟨hzc1,hzc2,hzc3,hzc4,hzc5,hzc6⟩ := hzc
  obtain ⟨hzd1,hzd2,hzd3,hzd4,hzd5,hzd6⟩ := hzd
  let a := d.val.1 - c.val.1
  let b := d.val.2 - c.val.2
  have ba : -2 ≤ a ∧ a ≤ 2 := by
    constructor
    · exact_mod_cast (show (-2 : ℝ) ≤ (d.val.1 : ℝ) - c.val.1 by linarith)
    · exact_mod_cast (show (d.val.1 : ℝ) - c.val.1 ≤ (2 : ℝ) by linarith)
  have bb : -2 ≤ b ∧ b ≤ 2 := by
    constructor
    · exact_mod_cast (show (-2 : ℝ) ≤ (d.val.2 : ℝ) - c.val.2 by linarith)
    · exact_mod_cast (show (d.val.2 : ℝ) - c.val.2 ≤ (2 : ℝ) by linarith)
  have bd : -2 ≤ a-b ∧ a-b ≤ 2 := by
    constructor
    · exact_mod_cast (show (-2 : ℝ) ≤ ((d.val.1 : ℝ) - c.val.1) - (d.val.2 - c.val.2) by linarith)
    · exact_mod_cast (show ((d.val.1 : ℝ) - c.val.1) - (d.val.2 - c.val.2) ≤ (2 : ℝ) by linarith)
  have hmod : (a+b) % 3 = 0 := by
    have hc := c.property
    have hd := d.property
    dsimp [a,b]
    omega
  have hne : ¬ (a = 0 ∧ b = 0) := by
    intro ⟨ha,hb⟩
    apply hcd
    apply Subtype.ext
    exact Prod.ext (by dsimp [a] at ha; omega) (by dsimp [b] at hb; omega)
  have casesAB : (a = 2 ∧ b = 1) ∨ (a = -2 ∧ b = -1) ∨
      (a = 1 ∧ b = 2) ∨ (a = -1 ∧ b = -2) ∨
      (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by omega
  rcases casesAB with hab | hab | hab | hab | hab | hab
  · have ha : (d.val.1 : ℝ) - c.val.1 = (2 : ℝ) := by exact_mod_cast hab.1
    have hb : (d.val.2 : ℝ) - c.val.2 = (1 : ℝ) := by exact_mod_cast hab.2
    have he : z.1 = (c.val.1 : ℝ) + 1 := by linarith
    have hxe := endpoint_eq_of_wall hx hy hseg 0 (Or.inr he)
    simp only [coord_zero, coord_one, coord_two] at hxe
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have ha : (d.val.1 : ℝ) - c.val.1 = (-2 : ℝ) := by exact_mod_cast hab.1
    have hb : (d.val.2 : ℝ) - c.val.2 = (-1 : ℝ) := by exact_mod_cast hab.2
    have he : z.1 = (c.val.1 : ℝ) - 1 := by linarith
    have hxe := endpoint_eq_of_wall hx hy hseg 0 (Or.inl he)
    simp only [coord_zero, coord_one, coord_two] at hxe
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have ha : (d.val.1 : ℝ) - c.val.1 = (1 : ℝ) := by exact_mod_cast hab.1
    have hb : (d.val.2 : ℝ) - c.val.2 = (2 : ℝ) := by exact_mod_cast hab.2
    have he : z.2 = (c.val.2 : ℝ) + 1 := by linarith
    have hxe := endpoint_eq_of_wall hx hy hseg 1 (Or.inr he)
    simp only [coord_zero, coord_one, coord_two] at hxe
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have ha : (d.val.1 : ℝ) - c.val.1 = (-1 : ℝ) := by exact_mod_cast hab.1
    have hb : (d.val.2 : ℝ) - c.val.2 = (-2 : ℝ) := by exact_mod_cast hab.2
    have he : z.2 = (c.val.2 : ℝ) - 1 := by linarith
    have hxe := endpoint_eq_of_wall hx hy hseg 1 (Or.inl he)
    simp only [coord_zero, coord_one, coord_two] at hxe
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have ha : (d.val.1 : ℝ) - c.val.1 = (1 : ℝ) := by exact_mod_cast hab.1
    have hb : (d.val.2 : ℝ) - c.val.2 = (-1 : ℝ) := by exact_mod_cast hab.2
    have he : z.1-z.2 = (c.val.1 : ℝ) - c.val.2 + 1 := by linarith
    have hxe := endpoint_eq_of_wall hx hy hseg 2 (Or.inr he)
    simp only [coord_zero, coord_one, coord_two] at hxe
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have ha : (d.val.1 : ℝ) - c.val.1 = (-1 : ℝ) := by exact_mod_cast hab.1
    have hb : (d.val.2 : ℝ) - c.val.2 = (1 : ℝ) := by exact_mod_cast hab.2
    have he : z.1-z.2 = (c.val.1 : ℝ) - c.val.2 - 1 := by linarith
    have hxe := endpoint_eq_of_wall hx hy hseg 2 (Or.inl he)
    simp only [coord_zero, coord_one, coord_two] at hxe
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem tri_mem_sub (t : TriIndex) (x : Plane) :
    x ∈ triangle t ↔ x - castPoint t.1 ∈ baseTri t.2 := by
  have he : shift t.1 (x - castPoint t.1) = x := by simp
  calc
    x ∈ triangle t ↔ shift t.1 (x - castPoint t.1) ∈ triangle t := by rw [he]
    _ ↔ x - castPoint t.1 ∈ baseTri t.2 := (shift t.1).injective.mem_set_image

theorem hex_mem_sub (c : HexIndex) (x : Plane) :
    x ∈ hexagon c ↔ x - castPoint c.val ∈ baseHex := by
  have he : shift c.val (x - castPoint c.val) = x := by simp
  calc
    x ∈ hexagon c ↔ shift c.val (x - castPoint c.val) ∈ hexagon c := by rw [he]
    _ ↔ x - castPoint c.val ∈ baseHex := (shift c.val).injective.mem_set_image

theorem tri_cover (x : Plane) : ∃ t, x ∈ triangle t := by
  let u : Lattice := (⌊x.1⌋, ⌊x.2⌋)
  have h₁ := Int.floor_le x.1
  have h₂ := Int.lt_floor_add_one x.1
  have h₃ := Int.floor_le x.2
  have h₄ := Int.lt_floor_add_one x.2
  rcases le_total (x.2 - ⌊x.2⌋) (x.1 - ⌊x.1⌋) with h | h
  · refine ⟨(u,false), ?_⟩
    rw [tri_mem_sub, mem_baseTri_false]
    change 0 ≤ x.2 - ⌊x.2⌋ ∧ _ ∧ x.1 - ⌊x.1⌋ ≤ 1
    exact ⟨by linarith,h,by linarith⟩
  · refine ⟨(u,true), ?_⟩
    rw [tri_mem_sub, mem_baseTri_true]
    change 0 ≤ x.1 - ⌊x.1⌋ ∧ _ ∧ x.2 - ⌊x.2⌋ ≤ 1
    exact ⟨by linarith,h,by linarith⟩

theorem tri_has_color (t : TriIndex) : ∃ i : Fin 3,
    ((t.1 + triOffsets t.2 i).1 + (t.1 + triOffsets t.2 i).2) % 3 = 0 := by
  have hz := Int.emod_nonneg (t.1.1+t.1.2) (by decide : (3:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos (t.1.1+t.1.2) (by decide : (0:ℤ) < 3)
  cases hb : t.2
  all_goals
    rcases (show (t.1.1+t.1.2) % 3 = 0 ∨ (t.1.1+t.1.2) % 3 = 1 ∨
        (t.1.1+t.1.2) % 3 = 2 by omega) with hm | hm | hm
    · exact ⟨0, by simpa [triOffsets, hb] using hm⟩
    · refine ⟨2, ?_⟩
      simp [triOffsets, hb, vec_third]
      omega
    · refine ⟨1, ?_⟩
      simp [triOffsets, hb]
      omega

-- Every elementary triangle has a center-colored vertex, and lies in its hexagon.
theorem hex_cover (x : Plane) : ∃ c, x ∈ hexagon c := by
  obtain ⟨t,ht⟩ := tri_cover x
  obtain ⟨i,hi⟩ := tri_has_color t
  refine ⟨⟨t.1 + triOffsets t.2 i, hi⟩, ?_⟩
  obtain ⟨u,b⟩ := t
  rw [tri_mem_sub] at ht
  rw [hex_mem_sub, mem_baseHex]
  cases b <;> fin_cases i
  all_goals
    first | rw [mem_baseTri_false] at ht | rw [mem_baseTri_true] at ht
    obtain ⟨h₁,h₂,h₃⟩ := ht
    simp [triOffsets, castPoint, vec_third] at h₁ h₂ h₃ ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

noncomputable def triCenter (t : TriIndex) : Plane :=
  shift t.1 (if t.2 then (1/3, 2/3) else (2/3, 1/3))

theorem tri_center_bounds (t : TriIndex) (i : Fin 3) :
    (triLow t i : ℝ) + 1/3 ≤ coord i (triCenter t) ∧
      coord i (triCenter t) ≤ (triLow t i : ℝ) + 2/3 := by
  obtain ⟨u,b⟩ := t
  simp only [triCenter, shift_apply, map_add, ← cast_latticeCoord]
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  revert i
  rw [forall_three]
  cases b <;> norm_num [triLow, latticeCoord, vec_third, h0, h1] <;> constructor <;> linarith

theorem tri_center_mem (t : TriIndex) : triCenter t ∈ triangle t := by
  rw [tri_bands]
  intro i
  have h := tri_center_bounds t i
  constructor <;> linarith [h.1,h.2]

theorem hex_center_mem (c : HexIndex) : castPoint c.val ∈ hexagon c := by
  rw [hex_bands]
  intro i
  constructor <;> linarith

theorem triangle_injective : Function.Injective triangle := by
  intro t u he
  have hc := tri_center_mem t
  rw [he, tri_bands] at hc
  have hh (i : Fin 3) : triLow t i = triLow u i := by
    have h := tri_center_bounds t i
    have hu := hc i
    have h₁ : triLow t i - 1 < triLow u i := by
      exact_mod_cast (show (triLow t i : ℝ) - 1 < (triLow u i : ℝ) by linarith [h.1,hu.2])
    have h₂ : triLow u i < triLow t i + 1 := by
      exact_mod_cast (show (triLow u i : ℝ) < (triLow t i : ℝ) + 1 by linarith [h.2,hu.1])
    omega
  obtain ⟨⟨a,b⟩,s⟩ := t
  obtain ⟨⟨c,d⟩,t⟩ := u
  have e₁ := hh 0
  have e₂ := hh 1
  have e₃ := hh 2
  simp [triLow, latticeCoord, vec_third] at e₁ e₂ e₃
  subst c
  subst d
  cases s <;> cases t <;> simp_all <;> omega

theorem hexagon_injective : Function.Injective hexagon := by
  intro c d he
  have hc := hex_center_mem c
  rw [he, hexBounds] at hc
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hc
  have hx : -1 ≤ d.val.1-c.val.1 ∧ d.val.1-c.val.1 ≤ 1 := by
    constructor
    · exact_mod_cast (show (-1 : ℝ) ≤ (d.val.1 : ℝ)-c.val.1 by dsimp [castPoint] at *; linarith)
    · exact_mod_cast (show (d.val.1 : ℝ)-c.val.1 ≤ 1 by dsimp [castPoint] at *; linarith)
  have hy : -1 ≤ d.val.2-c.val.2 ∧ d.val.2-c.val.2 ≤ 1 := by
    constructor
    · exact_mod_cast (show (-1 : ℝ) ≤ (d.val.2 : ℝ)-c.val.2 by dsimp [castPoint] at *; linarith)
    · exact_mod_cast (show (d.val.2 : ℝ)-c.val.2 ≤ 1 by dsimp [castPoint] at *; linarith)
  have hz : -1 ≤ (d.val.1-d.val.2)-(c.val.1-c.val.2) ∧
      (d.val.1-d.val.2)-(c.val.1-c.val.2) ≤ 1 := by
    constructor
    · exact_mod_cast (show (-1 : ℝ) ≤ ((d.val.1 : ℝ)-d.val.2)-(c.val.1-c.val.2) by
        dsimp [castPoint] at *; linarith)
    · exact_mod_cast (show ((d.val.1 : ℝ)-d.val.2)-(c.val.1-c.val.2) ≤ 1 by
        dsimp [castPoint] at *; linarith)
  have hcc := c.property
  have hdd := d.property
  exact Subtype.ext (Prod.ext (by omega) (by omega))

theorem shift_cast (u v : Lattice) : shift u (castPoint v) = castPoint (u+v) := by
  ext <;> simp [castPoint]

theorem triangle_vertices (t : TriIndex) : (triangle t).extremePoints ℝ =
    range (fun i => castPoint (t.1 + triOffsets t.2 i)) := by
  unfold triangle
  rw [affine_vertices, tri_extreme, ← range_comp]
  congr 1
  funext i
  exact shift_cast _ _

theorem hexagon_vertices (c : HexIndex) : (hexagon c).extremePoints ℝ =
    range (fun i => castPoint (c.val + hexOffsets i)) := by
  unfold hexagon
  rw [affine_vertices, hex_extreme, ← range_comp]
  congr 1
  funext i
  exact shift_cast _ _

theorem triangle_vertex_count (t : TriIndex) : ((triangle t).extremePoints ℝ).ncard = 3 := by
  rw [triangle_vertices, ncard_range_of_injective]
  · simp
  · intro i j h
    exact triOffsets_injective t.2 (add_left_cancel (castPoint_injective h))

theorem hexagon_vertex_count (c : HexIndex) : ((hexagon c).extremePoints ℝ).ncard = 6 := by
  rw [hexagon_vertices, ncard_range_of_injective]
  · simp
  · intro i j h
    exact hexOffsets_injective (add_left_cancel (castPoint_injective h))

def triIncident (z : Lattice) (x : Bool × Fin 3) : TriIndex :=
  (z - triOffsets x.1 x.2, x.1)

theorem triIncident_injective (z : Lattice) : Function.Injective (triIncident z) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have he : b = c := congrArg Prod.snd h
  subst c
  have hp : z - triOffsets b i = z - triOffsets b j := congrArg Prod.fst h
  exact Prod.ext rfl (triOffsets_injective b (sub_right_inj.mp hp))

theorem tri_incident_set (z : Lattice) :
    {t | castPoint z ∈ (triangle t).extremePoints ℝ} = range (triIncident z) := by
  ext ⟨u,b⟩
  simp only [mem_ofPred_eq, triangle_vertices, mem_range]
  constructor
  · rintro ⟨i,hi⟩
    have he := castPoint_injective hi
    exact ⟨(b,i), Prod.ext (sub_eq_iff_eq_add.mpr he.symm) rfl⟩
  · rintro ⟨⟨c,i⟩, hi⟩
    have he : c = b := congrArg Prod.snd hi
    subst c
    have hu : z - triOffsets b i = u := congrArg Prod.fst hi
    exact ⟨i, congrArg castPoint (eq_sub_iff_add_eq.mp hu.symm)⟩

theorem tri_node_count (z : Lattice) :
    {t | castPoint z ∈ (triangle t).extremePoints ℝ}.ncard = 6 := by
  rw [tri_incident_set, ncard_range_of_injective (triIncident_injective z)]
  simp [Nat.card_eq_fintype_card]

def goodOffset (z : Lattice) (i : Fin 6) : Prop :=
  ((z-hexOffsets i).1 + (z-hexOffsets i).2) % 3 = 0

def hexIncident (z : Lattice) (x : {i // goodOffset z i}) : HexIndex :=
  ⟨z - hexOffsets x.val, x.property⟩

theorem hexIncident_injective (z : Lattice) : Function.Injective (hexIncident z) := by
  intro i j h
  have he : z - hexOffsets i.val = z - hexOffsets j.val := congrArg Subtype.val h
  exact Subtype.ext (hexOffsets_injective (sub_right_inj.mp he))

theorem hex_incident_set (z : Lattice) :
    {c | castPoint z ∈ (hexagon c).extremePoints ℝ} = range (hexIncident z) := by
  ext c
  simp only [mem_ofPred_eq, hexagon_vertices, mem_range]
  constructor
  · rintro ⟨i,hi⟩
    have he := castPoint_injective hi
    have he' : z - hexOffsets i = c.val := sub_eq_iff_eq_add.mpr he.symm
    refine ⟨⟨i, ?_⟩, Subtype.ext he'⟩
    simpa [goodOffset, he'] using c.property
  · rintro ⟨⟨i,hi⟩, he⟩
    have he' : z - hexOffsets i = c.val := congrArg Subtype.val he
    exact ⟨i, congrArg castPoint (eq_sub_iff_add_eq.mp he'.symm)⟩

theorem hex_vert_not_color {z : Lattice} {c : HexIndex}
    (hz : castPoint z ∈ (hexagon c).extremePoints ℝ) :
    (z.1+z.2) % 3 ≠ 0 := by
  rw [hexagon_vertices] at hz
  obtain ⟨i,hi⟩ := hz
  have he := castPoint_injective hi
  rw [← he]
  have hc := c.property
  fin_cases i <;> simp [hexOffsets] <;> omega

-- For either nonzero residue class there are exactly three adjacent hexagon centers.
theorem goodOffset_cases (z : Lattice) (i : Fin 6) :
    goodOffset z i ↔ ((z.1+z.2) % 3 = 1 ∧ i ∈ ({1,3,5} : Set (Fin 6))) ∨
      ((z.1+z.2) % 3 = 2 ∧ i ∈ ({0,2,4} : Set (Fin 6))) := by
  fin_cases i <;> norm_num [goodOffset, hexOffsets, Fin.ext_iff] <;> omega

theorem hex_node_count (z : Lattice) (hz : (z.1+z.2) % 3 ≠ 0) :
    {c | castPoint z ∈ (hexagon c).extremePoints ℝ}.ncard = 3 := by
  rw [hex_incident_set, ncard_range_of_injective (hexIncident_injective z)]
  have h0 := Int.emod_nonneg (z.1+z.2) (by decide : (3:ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos (z.1+z.2) (by decide : (0:ℤ) < 3)
  rcases (show (z.1+z.2) % 3 = 1 ∨ (z.1+z.2) % 3 = 2 by omega) with h | h
  · have he : {i | goodOffset z i} = ({1,3,5} : Set (Fin 6)) := by
      ext i
      simpa [h] using goodOffset_cases z i
    change Nat.card ↥{i | goodOffset z i} = 3
    rw [he]
    change Set.ncard _ = 3
    rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide)]
    simp
  · have he : {i | goodOffset z i} = ({0,2,4} : Set (Fin 6)) := by
      ext i
      simpa [h] using goodOffset_cases z i
    change Nat.card ↥{i | goodOffset z i} = 3
    rw [he]
    change Set.ncard _ = 3
    rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide)]
    simp


theorem forall_four (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun h i => ?_⟩
  fin_cases i
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

def pack : (Plane × Plane) ≃ₗ[ℝ] Space 4 where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  invFun x := ((x 0,x 1),(x 2,x 3))
  left_inv p := rfl
  right_inv x := by
    apply funext
    rw [forall_four]
    exact ⟨rfl,rfl,rfl,rfl⟩
  map_add' _ _ := by
    apply funext
    rw [forall_four]
    exact ⟨rfl,rfl,rfl,rfl⟩
  map_smul' _ _ := by
    apply funext
    rw [forall_four]
    exact ⟨rfl,rfl,rfl,rfl⟩

@[simp] theorem pack_zero (p : Plane × Plane) : pack p 0 = p.1.1 := rfl
@[simp] theorem pack_one (p : Plane × Plane) : pack p 1 = p.1.2 := rfl
@[simp] theorem pack_two (p : Plane × Plane) : pack p 2 = p.2.1 := rfl
@[simp] theorem pack_three (p : Plane × Plane) : pack p 3 = p.2.2 := rfl

-- Take the Cartesian product of the two planar tilings.
def cell (k : TriIndex × HexIndex) : Set (Space 4) :=
  pack '' (triangle k.1 ×ˢ hexagon k.2)

theorem mem_cell_pack (k : TriIndex × HexIndex) (p : Plane × Plane) :
    pack p ∈ cell k ↔ p.1 ∈ triangle k.1 ∧ p.2 ∈ hexagon k.2 :=
  pack.injective.mem_set_image

theorem cell_nonempty (k : TriIndex × HexIndex) : (cell k).Nonempty :=
  ⟨pack (triCenter k.1, castPoint k.2.val),
    (mem_cell_pack k _).2 ⟨tri_center_mem _, hex_center_mem _⟩⟩

theorem cell_injective : Function.Injective cell := by
  intro k l h
  have he : triangle k.1 ×ˢ hexagon k.2 = triangle l.1 ×ˢ hexagon l.2 := by
    ext p
    have e : pack p ∈ cell k ↔ pack p ∈ cell l := by rw [h]
    simpa only [mem_cell_pack, mem_prod] using e
  have ht : Prod.fst '' (triangle k.1 ×ˢ hexagon k.2) = triangle k.1 :=
    Set.fst_image_prod _ ⟨_,hex_center_mem k.2⟩
  have hu : Prod.fst '' (triangle l.1 ×ˢ hexagon l.2) = triangle l.1 :=
    Set.fst_image_prod _ ⟨_,hex_center_mem l.2⟩
  have hh : Prod.snd '' (triangle k.1 ×ˢ hexagon k.2) = hexagon k.2 :=
    Set.snd_image_prod ⟨_,tri_center_mem k.1⟩ _
  have hi : Prod.snd '' (triangle l.1 ×ˢ hexagon l.2) = hexagon l.2 :=
    Set.snd_image_prod ⟨_,tri_center_mem l.1⟩ _
  have et : triangle k.1 = triangle l.1 := by rw [← ht, he, hu]
  have eh : hexagon k.2 = hexagon l.2 := by rw [← hh, he, hi]
  exact Prod.ext (triangle_injective et) (hexagon_injective eh)

theorem cell_polytope (k : TriIndex × HexIndex) :
    ∃ V : Finset (Space 4), cell k = convexHull ℝ (V : Set (Space 4)) := by
  have htri : triangle k.1 =
      convexHull ℝ (shift k.1.1 '' range (castPoint ∘ triOffsets k.1.2)) := by
    unfold triangle
    rw [tri_hull]
    exact (shift k.1.1).toAffineMap.image_convexHull _
  have hhex : hexagon k.2 = convexHull ℝ (shift k.2.val '' range (castPoint ∘ hexOffsets)) := by
    unfold hexagon
    rw [hex_hull]
    exact (shift k.2.val).toAffineMap.image_convexHull _
  let V := pack '' ((shift k.1.1 '' range (castPoint ∘ triOffsets k.1.2)) ×ˢ
    (shift k.2.val '' range (castPoint ∘ hexOffsets)))
  have hV : V.Finite := (((finite_range _).image _).prod ((finite_range _).image _)).image _
  refine ⟨hV.toFinset, ?_⟩
  rw [Finite.coe_toFinset]
  unfold cell
  rw [htri, hhex, ← convexHull_prod]
  exact pack.toLinearMap.image_convexHull _

theorem extreme_prod {A B C D : Set Plane}
    (h : IsExtreme ℝ A C) (g : IsExtreme ℝ B D) :
    IsExtreme ℝ (A ×ˢ B) (C ×ˢ D) := by
  refine ⟨prod_mono h.subset g.subset, ?_⟩
  rintro x hx y hy z hz ⟨a,b,ha,hb,hs,he⟩
  exact ⟨h.left_mem_of_mem_openSegment hx.1 hy.1 hz.1
      ⟨a,b,ha,hb,hs,congrArg Prod.fst he⟩,
    g.left_mem_of_mem_openSegment hx.2 hy.2 hz.2
      ⟨a,b,ha,hb,hs,congrArg Prod.snd he⟩⟩

theorem cell_face_one (k l : TriIndex × HexIndex) :
    IsExtreme ℝ (cell k) (cell k ∩ cell l) := by
  have h := extreme_prod (tri_face_one k.1 l.1) (hex_face_one k.2 l.2)
  have he : pack '' ((triangle k.1 ∩ triangle l.1) ×ˢ (hexagon k.2 ∩ hexagon l.2)) =
      cell k ∩ cell l := by
    ext x
    obtain ⟨p,rfl⟩ := pack.surjective x
    simp only [pack.injective.mem_set_image, mem_prod, mem_inter_iff, mem_cell_pack]
    tauto
  rw [← he]
  exact affineExtreme pack.toAffineEquiv h

theorem extreme_eq_of_interior {A B : Set (Space 4)}
    (h : IsExtreme ℝ A B) {z : Space 4} (hza : z ∈ interior A) (hzb : z ∈ B) : A ⊆ B := by
  intro x hx
  obtain ⟨r,hr,hrA⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hza)
  let δ : ℝ := r / (2 * (‖z-x‖ + 1))
  have hδ : 0 < δ := div_pos hr (by positivity)
  let y := z + δ • (z-x)
  have hy : y ∈ A := by
    apply hrA
    rw [Metric.mem_ball, dist_eq_norm]
    have he : y-z = δ • (z-x) := by dsimp [y]; abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hr.le (norm_nonneg (z-x))]
  refine h.left_mem_of_mem_openSegment hx hy hzb
    ⟨δ/(1+δ), 1/(1+δ), by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div]
    rw [add_comm δ 1, div_self (by positivity : 1 + δ ≠ 0)]
  · ext i
    change δ / (1+δ) * x i + 1 / (1+δ) * (z i + δ * (z i-x i)) = z i
    field_simp
    ring

theorem cell_disjoint (k l : TriIndex × HexIndex) (hkl : cell k ≠ cell l) :
    Disjoint (interior (cell k)) (interior (cell l)) := by
  refine disjoint_left.mpr fun z hk hl => hkl ?_
  have hz : z ∈ cell k ∩ cell l := ⟨interior_subset hk, interior_subset hl⟩
  exact Subset.antisymm
    (fun x hx => (extreme_eq_of_interior (cell_face_one k l) hk hz hx).2)
    (fun x hx => (extreme_eq_of_interior (cell_face_one l k) hl ⟨hz.2,hz.1⟩ hx).2)

theorem tri_outer (t : TriIndex) (x : Plane) (hx : x ∈ triangle t) :
    |x.1 - t.1.1| ≤ 1 ∧ |x.2 - t.1.2| ≤ 1 := by
  rw [tri_mem_sub] at hx
  cases hb : t.2 <;> rw [hb] at hx
  · obtain ⟨h1,h2,h3⟩ := (mem_baseTri_false _).1 hx
    simp only [Prod.fst_sub, Prod.snd_sub, castPoint] at h1 h2 h3
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · obtain ⟨h1,h2,h3⟩ := (mem_baseTri_true _).1 hx
    simp only [Prod.fst_sub, Prod.snd_sub, castPoint] at h1 h2 h3
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem hex_outer (c : HexIndex) (x : Plane) (hx : x ∈ hexagon c) :
    |x.1 - c.val.1| ≤ 1 ∧ |x.2 - c.val.2| ≤ 1 := by
  obtain ⟨h1,h2,h3,h4,_,_⟩ := (hexBounds c x).1 hx
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem changes_coord (x y : Plane) (hx : |x.1-y.1| ≤ 1/8) (hy : |x.2-y.2| ≤ 1/8)
    (i : Fin 3) : |coord i x - coord i y| ≤ 1/4 := by
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  obtain ⟨hy1,hy2⟩ := abs_le.mp hy
  apply abs_le.mpr
  revert i
  rw [forall_three]
  simp only [coord_zero, coord_one, coord_two]
  exact ⟨⟨by linarith,by linarith⟩, ⟨by linarith,by linarith⟩, ⟨by linarith,by linarith⟩⟩

theorem cell_normal (k : TriIndex × HexIndex) :
    ∃ a b : Space 4, Metric.ball a (1/8) ⊆ cell k ∧ cell k ⊆ Metric.closedBall b 2 := by
  refine ⟨pack (triCenter k.1,castPoint k.2.val),
    pack (castPoint k.1.1,castPoint k.2.val), ?_, ?_⟩
  · intro x hx
    obtain ⟨p,rfl⟩ := pack.surjective x
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hh i : |pack p i - pack (triCenter k.1,castPoint k.2.val) i| ≤ 1/8 :=
      (norm_le_pi_norm (pack p - pack (triCenter k.1,castPoint k.2.val)) i).trans hx.le
    have h0 : |p.1.1-(triCenter k.1).1| ≤ 1/8 := by simpa only [pack_zero,pack_one,pack_two,pack_three] using hh 0
    have h1 : |p.1.2-(triCenter k.1).2| ≤ 1/8 := by simpa only [pack_zero,pack_one,pack_two,pack_three] using hh 1
    have h2 : |p.2.1-(castPoint k.2.val).1| ≤ 1/8 := by simpa only [pack_zero,pack_one,pack_two,pack_three] using hh 2
    have h3 : |p.2.2-(castPoint k.2.val).2| ≤ 1/8 := by simpa only [pack_zero,pack_one,pack_two,pack_three] using hh 3
    rw [mem_cell_pack, tri_bands, hex_bands]
    constructor
    · intro i
      obtain ⟨hl,hu⟩ := tri_center_bounds k.1 i
      obtain ⟨ha,hb⟩ := abs_le.mp (changes_coord _ _ h0 h1 i)
      constructor <;> dsimp <;> linarith
    · intro i
      obtain ⟨ha,hb⟩ := abs_le.mp (changes_coord _ _ h2 h3 i)
      constructor <;> dsimp <;> linarith
  · intro x hx
    obtain ⟨p,rfl⟩ := pack.surjective x
    obtain ⟨ht,hh⟩ := (mem_cell_pack k p).mp hx
    obtain ⟨ht1,ht2⟩ := tri_outer _ _ ht
    obtain ⟨hh1,hh2⟩ := hex_outer _ _ hh
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      forall_four]
    simp only [Pi.sub_apply, pack_zero, pack_one, pack_two, pack_three, Real.norm_eq_abs, castPoint]
    have h12 : (1 : ℝ) ≤ 2 := by norm_num
    exact ⟨ht1.trans h12,ht2.trans h12,hh1.trans h12,hh2.trans h12⟩

theorem cell_local_finite (R : ℝ) :
    {C ∈ range cell | (C ∩ Metric.closedBall (0 : Space 4) R).Nonempty}.Finite := by
  let B : ℤ := ⌈R+1⌉
  let I := Set.Icc (-B) B
  let K : Set ((Lattice × Bool) × Lattice) := ((I ×ˢ I) ×ˢ univ) ×ˢ (I ×ˢ I)
  let g : TriIndex × HexIndex → (Lattice × Bool) × Lattice := fun k => (k.1,k.2.val)
  have hg : Function.Injective g := fun _ _ h =>
    Prod.ext (congrArg (fun j : (Lattice × Bool) × Lattice => j.1) h)
      (Subtype.ext (congrArg (fun j : (Lattice × Bool) × Lattice => j.2) h))
  have hI : I.Finite := finite_Icc _ _
  have hK : K.Finite := ((hI.prod hI).prod finite_univ).prod (hI.prod hI)
  apply ((hK.preimage hg.injOn).image cell).subset
  rintro C ⟨⟨k,rfl⟩,x,hx,hxR⟩
  obtain ⟨p,rfl⟩ := pack.surjective x
  refine ⟨k, ?_, rfl⟩
  obtain ⟨ht,hh⟩ := (mem_cell_pack _ _).mp hx
  obtain ⟨h1,h2⟩ := tri_outer _ _ ht
  obtain ⟨h3,h4⟩ := hex_outer _ _ hh
  have hp (i : Fin 4) : |pack p i| ≤ R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hxR
    exact (norm_le_pi_norm (pack p) i).trans hxR
  have hmem (v : ℝ) (u : ℤ) (hv : |v| ≤ R) (hu : |v-u| ≤ 1) : u ∈ I := by
    obtain ⟨hv1,hv2⟩ := abs_le.mp hv
    obtain ⟨hu1,hu2⟩ := abs_le.mp hu
    have hB : R+1 ≤ (B : ℝ) := Int.le_ceil _
    refine ⟨?_, ?_⟩
    · exact_mod_cast (show -(B : ℝ) ≤ u by linarith)
    · exact_mod_cast (show (u : ℝ) ≤ B by linarith)
  exact ⟨⟨⟨hmem _ _ (by simpa only [pack_zero] using hp 0) h1,
      hmem _ _ (by simpa only [pack_one] using hp 1) h2⟩,mem_univ _⟩,
    hmem _ _ (by simpa only [pack_two] using hp 2) h3,
    hmem _ _ (by simpa only [pack_three] using hp 3) h4⟩

def counterMosaic : Mosaic 4 where
  cells := range cell
  polytope := by rintro _ ⟨k,rfl⟩; exact cell_polytope k
  cover := by
    intro x
    obtain ⟨p,rfl⟩ := pack.surjective x
    obtain ⟨t,ht⟩ := tri_cover p.1
    obtain ⟨h,hh⟩ := hex_cover p.2
    exact ⟨cell (t,h), mem_range_self _, (mem_cell_pack _ _).mpr ⟨ht,hh⟩⟩
  interior_disjoint := by
    rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩ hne
    exact cell_disjoint k l hne
  face_to_face := by
    rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩
    exact ⟨cell_face_one k l, by simpa only [inter_comm] using cell_face_one l k⟩
  normal := by
    refine ⟨1/8,2,by norm_num,by norm_num,?_⟩
    rintro _ ⟨k,rfl⟩
    exact cell_normal k
  locally_finite := cell_local_finite

theorem cell_vertices (k : TriIndex × HexIndex) :
    (cell k).extremePoints ℝ = pack '' ((triangle k.1).extremePoints ℝ ×ˢ
      (hexagon k.2).extremePoints ℝ) := by
  unfold cell
  calc
    _ = pack '' (triangle k.1 ×ˢ hexagon k.2).extremePoints ℝ :=
      affine_vertices pack.toAffineEquiv _
    _ = _ := by rw [extremePoints_prod]

theorem cell_degree (k : TriIndex × HexIndex) :
    ((cell k).extremePoints ℝ).ncard = 18 := by
  rw [cell_vertices, ncard_image_of_injective _ pack.injective, ncard_prod,
    triangle_vertex_count, hexagon_vertex_count]

theorem node_degree {x : Space 4} (hx : x ∈ counterMosaic.nodes) :
    {C ∈ counterMosaic.cells | x ∈ C.extremePoints ℝ}.ncard = 18 := by
  obtain ⟨p,rfl⟩ := pack.surjective x
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := hx
  rw [cell_vertices, pack.injective.mem_set_image] at hk
  have hkt := hk.1
  have hkh := hk.2
  rw [triangle_vertices] at hkt
  rw [hexagon_vertices] at hkh
  obtain ⟨a,ha⟩ := hkt
  obtain ⟨b,hb⟩ := hkh
  have he₁ : p.1 = castPoint (k.1.1 + triOffsets k.1.2 a) := ha.symm
  have he₂ : p.2 = castPoint (k.2.val + hexOffsets b) := hb.symm
  let z := k.1.1 + triOffsets k.1.2 a
  let w := k.2.val + hexOffsets b
  have hw : (w.1+w.2) % 3 ≠ 0 := hex_vert_not_color (he₂ ▸ hk.2)
  have he : {C ∈ counterMosaic.cells | pack p ∈ C.extremePoints ℝ} =
      cell '' ({t | castPoint z ∈ (triangle t).extremePoints ℝ} ×ˢ
        {c | castPoint w ∈ (hexagon c).extremePoints ℝ}) := by
    ext C
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      rw [cell_vertices, pack.injective.mem_set_image] at hj
      exact ⟨j, ⟨he₁ ▸ hj.1,he₂ ▸ hj.2⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      rw [cell_vertices, pack.injective.mem_set_image]
      exact ⟨he₁.symm ▸ hj.1, he₂.symm ▸ hj.2⟩
  rw [he, ncard_image_of_injective _ cell_injective, ncard_prod, tri_node_count, hex_node_count w hw]

theorem euclideanBall_subset (r : ℝ) :
    euclideanBall 4 r ⊆ Metric.closedBall (0 : Space 4) r := by
  intro x hx
  change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 4))‖ ≤ r at hx
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)]
  intro i
  exact (PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 4)) i).trans hx

theorem constant_on_sample {α : Type*} {S : Set α} (hS : S.Finite) (hne : S.Nonempty)
    {f : α → ℕ} (k : ℕ) (hf : ∀ x ∈ S, f x = k) :
    sampleMean S f = k := by
  classical
  rw [sampleMean, dif_pos hS]
  have hc : (hS.toFinset.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr (hS.toFinset_nonempty.mpr hne))
  have he : (∑ a ∈ hS.toFinset, (f a : ℝ)) = ∑ _a ∈ hS.toFinset, (k : ℝ) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [hf a (hS.mem_toFinset.mp ha)]
  rw [he, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]

theorem cell_mean_eq {r : ℝ}
    (hn : {C ∈ counterMosaic.cells | C ⊆ euclideanBall 4 r}.Nonempty) :
    counterMosaic.cellMean r = 18 := by
  unfold Mosaic.cellMean
  refine constant_on_sample ?_ hn 18 ?_
  · apply (counterMosaic.locally_finite r).subset
    rintro _ ⟨⟨k,rfl⟩,hk⟩
    obtain ⟨x,hx⟩ := cell_nonempty k
    exact ⟨mem_range_self _,x,hx,euclideanBall_subset r (hk hx)⟩
  · rintro _ ⟨⟨k,rfl⟩,_⟩
    exact cell_degree k

theorem node_mean_eq {r : ℝ} (hn : (counterMosaic.nodes ∩ euclideanBall 4 r).Nonempty) :
    counterMosaic.nodeMean r = 18 := by
  unfold Mosaic.nodeMean
  refine constant_on_sample ?_ hn 18 ?_
  · let W := {C ∈ counterMosaic.cells | (C ∩ Metric.closedBall (0 : Space 4) r).Nonempty}
    have hfin : W.Finite := counterMosaic.locally_finite r
    have hf (C) (hC : C ∈ W) : (C.extremePoints ℝ).Finite := by
      obtain ⟨k,rfl⟩ := hC.1
      exact finite_of_ncard_ne_zero (by rw [cell_degree]; decide)
    apply (hfin.biUnion hf).subset
    rintro x ⟨⟨C,hC,hx⟩,hr⟩
    exact mem_biUnion ⟨hC,x,extremePoints_subset hx,euclideanBall_subset r hr⟩ hx
  · exact fun _ h => node_degree h.1

-- Every sample beyond a fixed radius is nonempty and has constant degrees.
theorem eventual_means :
    (∀ᶠ r : ℝ in atTop, counterMosaic.nodeMean r = 18 ∧ counterMosaic.cellMean r = 18) := by
  let k : TriIndex × HexIndex := (((0,0),false),⟨(0,0),by decide⟩)
  obtain ⟨V,hV⟩ := cell_polytope k
  have hK : IsCompact (cell k) := hV ▸ V.finite_toSet.isCompact_convexHull ℝ
  have hK' : IsCompact ((WithLp.toLp 2 : Space 4 → EuclideanSpace ℝ (Fin 4)) '' cell k) :=
    hK.image (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))
  obtain ⟨B,hB⟩ := hK'.isBounded.exists_norm_le
  obtain ⟨x,hx⟩ : ((cell k).extremePoints ℝ).Nonempty := by
    have hh : 0 < ((cell k).extremePoints ℝ).ncard := by rw [cell_degree]; decide
    exact (ncard_pos (finite_of_ncard_pos hh)).mp hh
  filter_upwards [eventually_ge_atTop B] with r hr
  have hsub : cell k ⊆ euclideanBall 4 r := fun y hy => (hB _ (mem_image_of_mem _ hy)).trans hr
  exact ⟨node_mean_eq ⟨x,⟨cell k,mem_range_self _,hx⟩,hsub (extremePoints_subset hx)⟩,
    cell_mean_eq ⟨cell k,mem_range_self _,hsub⟩⟩

theorem counterexample : ¬ (type_of% @OMA.S_arxiv_1905_00721_c2.main) := by
  intro h
  have hn : Tendsto counterMosaic.nodeMean atTop (𝓝 (18 : ℝ)) :=
    tendsto_const_nhds.congr' (eventual_means.mono fun _ he => he.1.symm)
  have hv : Tendsto counterMosaic.cellMean atTop (𝓝 (18 : ℝ)) :=
    tendsto_const_nhds.congr' (eventual_means.mono fun _ he => he.2.symm)
  have hh := (h 4 (by decide) counterMosaic 18 18 hn hv).2
  norm_num at hh

end OMA.P_arxiv_1905_00721_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1905_00721_c2.main) :=
  OMA.P_arxiv_1905_00721_c2.counterexample
