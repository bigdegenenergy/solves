import OMAStatements.S_mo_360524_c3

open OMA.S_mo_360524_c3

namespace OMA_mo_360524_c3_aux

def cutSet (x : Cut) : Set ℝ := {r : ℝ | ∃ q : ℚ, x.L q ∧ (q : ℝ) = r}

lemma cutSet_nonempty (x : Cut) : (cutSet x).Nonempty := by
  obtain ⟨a, _, ha, _, _⟩ := x.tight 1 one_pos
  exact ⟨(a : ℝ), a, ha, rfl⟩

lemma cutSet_bddAbove (x : Cut) : BddAbove (cutSet x) := by
  obtain ⟨_, b, _, hb, _⟩ := x.tight 1 one_pos
  refine ⟨(b : ℝ), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact_mod_cast (x.sep q b hq hb).le

noncomputable def toReal (x : Cut) : ℝ := sSup (cutSet x)

lemma L_iff_lt_toReal (x : Cut) (q : ℚ) : x.L q ↔ (q : ℝ) < toReal x := by
  constructor
  · intro hq
    obtain ⟨b, hqb, hb⟩ := (x.left q).mp hq
    have hle : (b : ℝ) ≤ toReal x := le_csSup (cutSet_bddAbove x) ⟨b, hb, rfl⟩
    have hlt : (q : ℝ) < (b : ℝ) := by exact_mod_cast hqb
    linarith
  · intro hlt
    obtain ⟨_, ⟨r, hr, rfl⟩, hqr⟩ := exists_lt_of_lt_csSup (cutSet_nonempty x) hlt
    have hq_lt_r : q < r := by exact_mod_cast hqr
    exact (x.left q).mpr ⟨r, hq_lt_r, hr⟩

lemma R_iff_toReal_lt (x : Cut) (q : ℚ) : x.R q ↔ toReal x < (q : ℝ) := by
  constructor
  · intro hq
    obtain ⟨a, haq, ha⟩ := (x.right q).mp hq
    have hle : toReal x ≤ (a : ℝ) := by
      refine csSup_le (cutSet_nonempty x) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact_mod_cast (x.sep p a hp ha).le
    have hlt : (a : ℝ) < (q : ℝ) := by exact_mod_cast haq
    linarith
  · intro hlt
    have hε_pos : (0 : ℝ) < (q : ℝ) - toReal x := sub_pos.mpr hlt
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_rat_btwn hε_pos
    have hδ_pos_q : (0 : ℚ) < δ := by exact_mod_cast hδ_pos
    obtain ⟨a, b, ha, hb, hba⟩ := x.tight δ hδ_pos_q
    have ha_le : (a : ℝ) ≤ toReal x := le_csSup (cutSet_bddAbove x) ⟨a, ha, rfl⟩
    have hba_r : (b : ℝ) - (a : ℝ) < (δ : ℝ) := by exact_mod_cast hba
    have hb_lt_q : (b : ℝ) < (q : ℝ) := by linarith
    have hb_lt_q_q : b < q := by exact_mod_cast hb_lt_q
    exact (x.right q).mpr ⟨b, hb_lt_q_q, hb⟩

def ofReal (r : ℝ) : Cut where
  L q := (q : ℝ) < r
  R q := r < (q : ℝ)
  sep a b ha hb := by exact_mod_cast (lt_trans ha hb)
  left a := by
    constructor
    · intro ha
      obtain ⟨b, hab, hbr⟩ := exists_rat_btwn ha
      exact ⟨b, by exact_mod_cast hab, hbr⟩
    · rintro ⟨b, hab, hbr⟩
      have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
  right b := by
    constructor
    · intro hb
      obtain ⟨a, hra, hab⟩ := exists_rat_btwn hb
      exact ⟨a, by exact_mod_cast hab, hra⟩
    · rintro ⟨a, hab, hra⟩
      have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
  tight ε hε := by
    have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨a, _, ha2⟩ := exists_rat_btwn (show r - (ε : ℝ) / 2 < r by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show r < r + (ε : ℝ) / 2 by linarith)
    refine ⟨a, b, ha2, hb1, ?_⟩
    exact_mod_cast (show (b : ℝ) - (a : ℝ) < (ε : ℝ) by linarith)

lemma cut_ext {x y : Cut} (hL : ∀ q, x.L q ↔ y.L q) (hR : ∀ q, x.R q ↔ y.R q) : x = y := by
  cases x; cases y
  simp only [Cut.mk.injEq]
  exact ⟨funext fun q => propext (hL q), funext fun q => propext (hR q)⟩

lemma ofReal_toReal (x : Cut) : ofReal (toReal x) = x :=
  cut_ext (fun q => (L_iff_lt_toReal x q).symm) (fun q => (R_iff_toReal_lt x q).symm)

lemma toReal_ofReal (r : ℝ) : toReal (ofReal r) = r := by
  apply le_antisymm
  · refine csSup_le (cutSet_nonempty (ofReal r)) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact le_of_lt hq
  · by_contra h
    push Not at h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hq_le : (q : ℝ) ≤ toReal (ofReal r) :=
      le_csSup (cutSet_bddAbove (ofReal r)) ⟨q, hq2, rfl⟩
    linarith

lemma hasSections_ofReal_iff (z : Cut) (r : ℝ) (P Q : ℚ → Prop)
    (hP : ∀ q : ℚ, P q ↔ (q : ℝ) < r) (hQ : ∀ q : ℚ, Q q ↔ r < (q : ℝ)) :
    HasSections z P Q ↔ z = ofReal r := by
  constructor
  · rintro ⟨hL, hR⟩
    exact cut_ext (fun q => (hL q).trans (hP q)) (fun q => (hR q).trans (hQ q))
  · rintro rfl
    exact ⟨fun q => (hP q).symm, fun q => (hQ q).symm⟩

lemma le_iff_toReal_le (x y : Cut) : le x y ↔ toReal x ≤ toReal y := by
  constructor
  · intro h
    refine csSup_le (cutSet_nonempty x) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ((L_iff_lt_toReal y q).mp (h q hq)).le
  · intro h q hq
    exact (L_iff_lt_toReal y q).mpr (lt_of_lt_of_le ((L_iff_lt_toReal x q).mp hq) h)

lemma lt_iff_toReal_lt (x y : Cut) : lt x y ↔ toReal x < toReal y := by
  constructor
  · rintro ⟨q, hxq, hyq⟩
    have h1 : toReal x < (q : ℝ) := (R_iff_toReal_lt x q).mp hxq
    have h2 : (q : ℝ) < toReal y := (L_iff_lt_toReal y q).mp hyq
    linarith
  · intro h
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    exact ⟨q, (R_iff_toReal_lt x q).mpr h1, (L_iff_lt_toReal y q).mpr h2⟩

noncomputable def embed (a : ℚ) : Cut := ofReal (a : ℝ)
noncomputable def add (x y : Cut) : Cut := ofReal (toReal x + toReal y)
noncomputable def neg (x : Cut) : Cut := ofReal (-toReal x)
noncomputable def scale (c : ℚ) (x : Cut) : Cut := ofReal ((c : ℝ) * toReal x)
noncomputable def mul (x y : Cut) : Cut := ofReal (toReal x * toReal y)

lemma corner_approx (x y u v : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hu : |u - x| < δ) (hv : |v - y| < δ) :
    |u * v - x * y| < δ * (|x| + |y| + 1) := by
  have hrew : u * v - x * y = (u - x) * y + x * (v - y) + (u - x) * (v - y) := by ring
  rw [hrew]
  calc |(u - x) * y + x * (v - y) + (u - x) * (v - y)|
      ≤ |(u - x) * y| + |x * (v - y)| + |(u - x) * (v - y)| := by
        linarith [abs_add_le ((u - x) * y + x * (v - y)) ((u - x) * (v - y)),
                  abs_add_le ((u - x) * y) (x * (v - y))]
    _ = |u - x| * |y| + |x| * |v - y| + |u - x| * |v - y| := by
        simp only [abs_mul]
    _ < δ * |y| + |x| * δ + δ * δ := by
        have h1 : |u - x| * |y| ≤ δ * |y| := mul_le_mul_of_nonneg_right hu.le (abs_nonneg y)
        have h2 : |x| * |v - y| ≤ |x| * δ := mul_le_mul_of_nonneg_left hv.le (abs_nonneg x)
        have h3 : |u - x| * |v - y| < δ * δ := by
          nlinarith [abs_nonneg (u - x), abs_nonneg (v - y)]
        linarith
    _ ≤ δ * (|x| + |y| + 1) := by nlinarith

lemma convex_corner_gt {x y a b c d q : ℝ}
    (ha : a < x) (hb : x < b) (hc : c < y) (hd : y < d)
    (h1 : q < a * c) (h2 : q < a * d) (h3 : q < b * c) (h4 : q < b * d) :
    q < x * y := by
  have hba : 0 < b - a := by linarith
  have hdc : 0 < d - c := by linarith
  set t := (x - a) / (b - a)
  set s := (y - c) / (d - c)
  have ht0 : 0 < t := div_pos (by linarith) hba
  have ht1 : 0 < 1 - t := by
    have : 1 - t = (b - x) / (b - a) := by dsimp only [t]; field_simp; ring
    rw [this]; exact div_pos (by linarith) hba
  have hs0 : 0 < s := div_pos (by linarith) hdc
  have hs1 : 0 < 1 - s := by
    have : 1 - s = (d - y) / (d - c) := by dsimp only [s]; field_simp; ring
    rw [this]; exact div_pos (by linarith) hdc
  have hx : x = (1 - t) * a + t * b := by dsimp only [t]; field_simp; ring
  have hy : y = (1 - s) * c + s * d := by dsimp only [s]; field_simp; ring
  have hsum : (1 - t) * (1 - s) + (1 - t) * s + t * (1 - s) + t * s = 1 := by ring
  have hxy : x * y =
      (1 - t) * (1 - s) * (a * c) + (1 - t) * s * (a * d) +
      t * (1 - s) * (b * c) + t * s * (b * d) := by
    rw [hx, hy]; ring
  nlinarith [mul_pos ht1 hs1, mul_pos ht1 hs0, mul_pos ht0 hs1, mul_pos ht0 hs0]

lemma convex_corner_lt {x y a b c d q : ℝ}
    (ha : a < x) (hb : x < b) (hc : c < y) (hd : y < d)
    (h1 : a * c < q) (h2 : a * d < q) (h3 : b * c < q) (h4 : b * d < q) :
    x * y < q := by
  have h := convex_corner_gt (x := x) (y := -y) (a := a) (b := b) (c := -d) (d := -c) (q := -q)
    ha hb (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

lemma addL_iff (x y : Cut) (q : ℚ) : AddL x y q ↔ (q : ℝ) < toReal x + toReal y := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [L_iff_lt_toReal] at ha hb
    push_cast
    linarith
  · intro h
    have hε : (0 : ℝ) < (toReal x + toReal y - (q : ℝ)) / 2 := by linarith
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show toReal x - (toReal x + toReal y - (q : ℝ)) / 2 < toReal x by linarith)
    refine ⟨a, q - a, (L_iff_lt_toReal x a).mpr ha2, ?_, by ring⟩
    rw [L_iff_lt_toReal]
    push_cast
    linarith

lemma addR_iff (x y : Cut) (q : ℚ) : AddR x y q ↔ toReal x + toReal y < (q : ℝ) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [R_iff_toReal_lt] at ha hb
    push_cast
    linarith
  · intro h
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show toReal x < toReal x + ((q : ℝ) - toReal x - toReal y) / 2 by linarith)
    refine ⟨a, q - a, (R_iff_toReal_lt x a).mpr ha1, ?_, by ring⟩
    rw [R_iff_toReal_lt]
    push_cast
    linarith

lemma conwayAddL_iff (x y : Cut) (q : ℚ) :
    ConwayAddL embed add x y q ↔ (q : ℝ) < toReal x + toReal y := by
  unfold ConwayAddL add embed
  simp only [toReal_ofReal]
  dsimp only [ofReal]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨b, hb, h⟩)
    · rw [L_iff_lt_toReal] at ha; linarith
    · rw [L_iff_lt_toReal] at hb; linarith
  · intro h
    left
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show (q : ℝ) - toReal y < toReal x by linarith)
    exact ⟨a, (L_iff_lt_toReal x a).mpr ha2, by linarith⟩

lemma conwayAddR_iff (x y : Cut) (q : ℚ) :
    ConwayAddR embed add x y q ↔ toReal x + toReal y < (q : ℝ) := by
  unfold ConwayAddR add embed
  simp only [toReal_ofReal]
  dsimp only [ofReal]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨b, hb, h⟩)
    · rw [R_iff_toReal_lt] at ha; linarith
    · rw [R_iff_toReal_lt] at hb; linarith
  · intro h
    left
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show toReal x < (q : ℝ) - toReal y by linarith)
    exact ⟨a, (R_iff_toReal_lt x a).mpr ha1, by linarith⟩

lemma scaleL_iff (c : ℚ) (x : Cut) (q : ℚ) :
    ScaleL c x q ↔ (q : ℝ) < (c : ℝ) * toReal x := by
  constructor
  · rintro ⟨a, b, ha, hb, hqa, hqb⟩
    rw [L_iff_lt_toReal] at ha
    rw [R_iff_toReal_lt] at hb
    have hqa' : (q : ℝ) < (c : ℝ) * (a : ℝ) := by exact_mod_cast hqa
    have hqb' : (q : ℝ) < (c : ℝ) * (b : ℝ) := by exact_mod_cast hqb
    rcases lt_trichotomy (c : ℝ) 0 with hc | hc | hc
    · nlinarith
    · rw [hc] at hqa' ⊢; linarith
    · nlinarith
  · intro h
    rcases lt_trichotomy (c : ℝ) 0 with hc | hc | hc
    · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show toReal x - 1 < toReal x by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show toReal x < (q : ℝ) / (c : ℝ) by
        rwa [lt_div_iff_of_neg hc, mul_comm])
      refine ⟨a, b, (L_iff_lt_toReal x a).mpr ha2, (R_iff_toReal_lt x b).mpr hb1, ?_, ?_⟩
      · exact_mod_cast (show (q : ℝ) < (c : ℝ) * (a : ℝ) by nlinarith)
      · exact_mod_cast (show (q : ℝ) < (c : ℝ) * (b : ℝ) by
          have := (lt_div_iff_of_neg hc).mp hb2; linarith)
    · rw [hc, zero_mul] at h
      obtain ⟨a, _, ha2⟩ := exists_rat_btwn (show toReal x - 1 < toReal x by linarith)
      obtain ⟨b, hb1, _⟩ := exists_rat_btwn (show toReal x < toReal x + 1 by linarith)
      refine ⟨a, b, (L_iff_lt_toReal x a).mpr ha2, (R_iff_toReal_lt x b).mpr hb1, ?_, ?_⟩
      · exact_mod_cast (show (q : ℝ) < (c : ℝ) * (a : ℝ) by rw [hc]; linarith)
      · exact_mod_cast (show (q : ℝ) < (c : ℝ) * (b : ℝ) by rw [hc]; linarith)
    · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show (q : ℝ) / (c : ℝ) < toReal x by
        rwa [div_lt_iff₀ hc, mul_comm])
      obtain ⟨b, hb1, _⟩ := exists_rat_btwn (show toReal x < toReal x + 1 by linarith)
      refine ⟨a, b, (L_iff_lt_toReal x a).mpr ha2, (R_iff_toReal_lt x b).mpr hb1, ?_, ?_⟩
      · exact_mod_cast (show (q : ℝ) < (c : ℝ) * (a : ℝ) by
          have := (div_lt_iff₀ hc).mp ha1; linarith)
      · exact_mod_cast (show (q : ℝ) < (c : ℝ) * (b : ℝ) by nlinarith)

lemma scaleR_iff (c : ℚ) (x : Cut) (q : ℚ) :
    ScaleR c x q ↔ (c : ℝ) * toReal x < (q : ℝ) := by
  have h := scaleL_iff (-c) x (-q)
  constructor
  · rintro ⟨a, b, ha, hb, haq, hbq⟩
    have hL : ScaleL (-c) x (-q) := ⟨a, b, ha, hb, by linarith, by linarith⟩
    have h' := h.mp hL
    push_cast at h'
    linarith
  · intro hlt
    have h' : ((-q : ℚ) : ℝ) < ((-c : ℚ) : ℝ) * toReal x := by push_cast; linarith
    obtain ⟨a, b, ha, hb, haq, hbq⟩ := h.mpr h'
    exact ⟨a, b, ha, hb, by linarith, by linarith⟩

lemma conwayOpt_toReal (x y : Cut) (a b : ℚ) :
    toReal (ConwayOpt embed add neg scale x y a b) =
      toReal x * toReal y - (toReal x - (a : ℝ)) * (toReal y - (b : ℝ)) := by
  unfold ConwayOpt add neg scale embed
  simp only [toReal_ofReal]
  push_cast
  ring

lemma conwayMulL_iff (x y : Cut) (q : ℚ) :
    ConwayMulL embed add neg scale x y q ↔ (q : ℝ) < toReal x * toReal y := by
  unfold ConwayMulL
  simp only [L_iff_lt_toReal, R_iff_toReal_lt, conwayOpt_toReal]
  constructor
  · rintro ⟨a, b, h, hq⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · nlinarith
    · nlinarith
  · intro hq
    set ε : ℝ := toReal x * toReal y - (q : ℝ)
    have hε : 0 < ε := sub_pos.mpr hq
    set δ : ℝ := min 1 (ε / 2)
    have hδ_pos : 0 < δ := lt_min one_pos (by linarith)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε / 2 := min_le_right _ _
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show toReal x - δ < toReal x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show toReal y - δ < toReal y by linarith)
    refine ⟨a, b, Or.inl ⟨ha2, hb2⟩, ?_⟩
    nlinarith

lemma conwayMulR_iff (x y : Cut) (q : ℚ) :
    ConwayMulR embed add neg scale x y q ↔ toReal x * toReal y < (q : ℝ) := by
  unfold ConwayMulR
  simp only [L_iff_lt_toReal, R_iff_toReal_lt, conwayOpt_toReal]
  constructor
  · rintro ⟨a, b, h, hq⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · nlinarith
    · nlinarith
  · intro hq
    set ε : ℝ := (q : ℝ) - toReal x * toReal y
    have hε : 0 < ε := sub_pos.mpr hq
    set δ : ℝ := min 1 (ε / 2)
    have hδ_pos : 0 < δ := lt_min one_pos (by linarith)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε / 2 := min_le_right _ _
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show toReal x - δ < toReal x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show toReal y < toReal y + δ by linarith)
    refine ⟨a, b, Or.inl ⟨ha2, hb1⟩, ?_⟩
    nlinarith

lemma directMulL_iff (x y : Cut) (q : ℚ) :
    DirectMulL x y q ↔ (q : ℝ) < toReal x * toReal y := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, h1, h2, h3, h4⟩
    rw [L_iff_lt_toReal] at ha hc
    rw [R_iff_toReal_lt] at hb hd
    exact convex_corner_gt ha hb hc hd
      (by exact_mod_cast h1) (by exact_mod_cast h2)
      (by exact_mod_cast h3) (by exact_mod_cast h4)
  · intro hq
    set ε : ℝ := toReal x * toReal y - (q : ℝ)
    have hε : 0 < ε := sub_pos.mpr hq
    have hdenom : 0 < |toReal x| + |toReal y| + 1 := by positivity
    set δ : ℝ := min 1 (ε / (|toReal x| + |toReal y| + 1))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hdenom)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ_mul : δ * (|toReal x| + |toReal y| + 1) ≤ ε :=
      (le_div_iff₀ hdenom).mp (min_le_right _ _)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show toReal x - δ < toReal x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show toReal x < toReal x + δ by linarith)
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show toReal y - δ < toReal y by linarith)
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show toReal y < toReal y + δ by linarith)
    have ha_abs : |(a : ℝ) - toReal x| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hb_abs : |(b : ℝ) - toReal x| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hc_abs : |(c : ℝ) - toReal y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hd_abs : |(d : ℝ) - toReal y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h1 := corner_approx _ _ (a : ℝ) (c : ℝ) hδ_pos hδ1 ha_abs hc_abs
    have h2 := corner_approx _ _ (a : ℝ) (d : ℝ) hδ_pos hδ1 ha_abs hd_abs
    have h3 := corner_approx _ _ (b : ℝ) (c : ℝ) hδ_pos hδ1 hb_abs hc_abs
    have h4 := corner_approx _ _ (b : ℝ) (d : ℝ) hδ_pos hδ1 hb_abs hd_abs
    refine ⟨a, b, c, d,
      (L_iff_lt_toReal x a).mpr ha2, (R_iff_toReal_lt x b).mpr hb1,
      (L_iff_lt_toReal y c).mpr hc2, (R_iff_toReal_lt y d).mpr hd1,
      ?_, ?_, ?_, ?_⟩
    · exact_mod_cast (show (q : ℝ) < (a : ℝ) * (c : ℝ) by linarith [(abs_lt.mp h1).1])
    · exact_mod_cast (show (q : ℝ) < (a : ℝ) * (d : ℝ) by linarith [(abs_lt.mp h2).1])
    · exact_mod_cast (show (q : ℝ) < (b : ℝ) * (c : ℝ) by linarith [(abs_lt.mp h3).1])
    · exact_mod_cast (show (q : ℝ) < (b : ℝ) * (d : ℝ) by linarith [(abs_lt.mp h4).1])

lemma directMulR_iff (x y : Cut) (q : ℚ) :
    DirectMulR x y q ↔ toReal x * toReal y < (q : ℝ) := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, h1, h2, h3, h4⟩
    rw [L_iff_lt_toReal] at ha hc
    rw [R_iff_toReal_lt] at hb hd
    exact convex_corner_lt ha hb hc hd
      (by exact_mod_cast h1) (by exact_mod_cast h2)
      (by exact_mod_cast h3) (by exact_mod_cast h4)
  · intro hq
    set ε : ℝ := (q : ℝ) - toReal x * toReal y
    have hε : 0 < ε := sub_pos.mpr hq
    have hdenom : 0 < |toReal x| + |toReal y| + 1 := by positivity
    set δ : ℝ := min 1 (ε / (|toReal x| + |toReal y| + 1))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hdenom)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ_mul : δ * (|toReal x| + |toReal y| + 1) ≤ ε :=
      (le_div_iff₀ hdenom).mp (min_le_right _ _)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show toReal x - δ < toReal x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show toReal x < toReal x + δ by linarith)
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show toReal y - δ < toReal y by linarith)
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show toReal y < toReal y + δ by linarith)
    have ha_abs : |(a : ℝ) - toReal x| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hb_abs : |(b : ℝ) - toReal x| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hc_abs : |(c : ℝ) - toReal y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hd_abs : |(d : ℝ) - toReal y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h1 := corner_approx _ _ (a : ℝ) (c : ℝ) hδ_pos hδ1 ha_abs hc_abs
    have h2 := corner_approx _ _ (a : ℝ) (d : ℝ) hδ_pos hδ1 ha_abs hd_abs
    have h3 := corner_approx _ _ (b : ℝ) (c : ℝ) hδ_pos hδ1 hb_abs hc_abs
    have h4 := corner_approx _ _ (b : ℝ) (d : ℝ) hδ_pos hδ1 hb_abs hd_abs
    refine ⟨a, b, c, d,
      (L_iff_lt_toReal x a).mpr ha2, (R_iff_toReal_lt x b).mpr hb1,
      (L_iff_lt_toReal y c).mpr hc2, (R_iff_toReal_lt y d).mpr hd1,
      ?_, ?_, ?_, ?_⟩
    · exact_mod_cast (show (a : ℝ) * (c : ℝ) < (q : ℝ) by linarith [(abs_lt.mp h1).2])
    · exact_mod_cast (show (a : ℝ) * (d : ℝ) < (q : ℝ) by linarith [(abs_lt.mp h2).2])
    · exact_mod_cast (show (b : ℝ) * (c : ℝ) < (q : ℝ) by linarith [(abs_lt.mp h3).2])
    · exact_mod_cast (show (b : ℝ) * (d : ℝ) < (q : ℝ) by linarith [(abs_lt.mp h4).2])

end OMA_mo_360524_c3_aux

theorem OMA.solution : type_of% @OMA.S_mo_360524_c3.main := by
  open OMA_mo_360524_c3_aux in
  refine ⟨embed, add, neg, scale, mul, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a z
    exact hasSections_ofReal_iff z (a : ℝ) (EmbedL a) (EmbedR a)
      (fun q => by unfold EmbedL; exact_mod_cast Iff.rfl)
      (fun q => by unfold EmbedR; exact_mod_cast Iff.rfl)
  · intro x y z
    exact hasSections_ofReal_iff z (toReal x + toReal y) (AddL x y) (AddR x y)
      (addL_iff x y) (addR_iff x y)
  · intro x y z
    exact hasSections_ofReal_iff z (toReal x + toReal y)
      (ConwayAddL embed add x y) (ConwayAddR embed add x y)
      (conwayAddL_iff x y) (conwayAddR_iff x y)
  · intro x z
    exact hasSections_ofReal_iff z (-toReal x) (NegL x) (NegR x)
      (fun q => by unfold NegL; rw [R_iff_toReal_lt]; push_cast; constructor <;> intro h <;> linarith)
      (fun q => by unfold NegR; rw [L_iff_lt_toReal]; push_cast; constructor <;> intro h <;> linarith)
  · intro c x z
    exact hasSections_ofReal_iff z ((c : ℝ) * toReal x) (ScaleL c x) (ScaleR c x)
      (scaleL_iff c x) (scaleR_iff c x)
  · intro x y z
    exact hasSections_ofReal_iff z (toReal x * toReal y)
      (ConwayMulL embed add neg scale x y) (ConwayMulR embed add neg scale x y)
      (conwayMulL_iff x y) (conwayMulR_iff x y)
  · intro x y z
    exact hasSections_ofReal_iff z (toReal x * toReal y)
      (DirectMulL x y) (DirectMulR x y)
      (directMulL_iff x y) (directMulR_iff x y)
  · intro c x
    simp only [mul, scale, embed, toReal_ofReal]
  · intro x y
    simp only [add, add_comm]
  · intro x y z
    simp only [add, toReal_ofReal, add_assoc]
  · intro x
    simp only [add, embed, toReal_ofReal, Rat.cast_zero, zero_add, ofReal_toReal]
  · intro x
    simp only [add, neg, embed, toReal_ofReal, add_neg_cancel, Rat.cast_zero]
  · intro x y
    simp only [mul, mul_comm]
  · intro x y z
    simp only [mul, toReal_ofReal, mul_assoc]
  · intro x
    simp only [mul, embed, toReal_ofReal, Rat.cast_one, one_mul, ofReal_toReal]
  · intro x y z
    simp only [mul, add, toReal_ofReal, mul_add]
  · intro h
    have := congrArg toReal h
    simp only [embed, toReal_ofReal, Rat.cast_zero, Rat.cast_one] at this
    exact zero_ne_one this
  · intro x hx
    refine ⟨ofReal (toReal x)⁻¹, ?_⟩
    have hne : toReal x ≠ 0 := by
      intro h0
      apply hx
      rw [← ofReal_toReal x, h0]
      simp [embed]
    simp only [mul, embed, toReal_ofReal, mul_inv_cancel₀ hne, Rat.cast_one]
  · intro x
    exact (le_iff_toReal_le x x).mpr le_rfl
  · intro x y z hxy hyz
    exact (le_iff_toReal_le x z).mpr (le_trans ((le_iff_toReal_le x y).mp hxy) ((le_iff_toReal_le y z).mp hyz))
  · intro x y hxy hyx
    have h := le_antisymm ((le_iff_toReal_le x y).mp hxy) ((le_iff_toReal_le y x).mp hyx)
    rw [← ofReal_toReal x, ← ofReal_toReal y, h]
  · intro x y
    rw [le_iff_toReal_le, le_iff_toReal_le]
    exact le_total (toReal x) (toReal y)
  · intro x y
    rw [lt_iff_toReal_lt, le_iff_toReal_le, le_iff_toReal_le]
    exact lt_iff_le_not_ge
  · intro x y z hxy
    rw [le_iff_toReal_le] at hxy ⊢
    simp only [add, toReal_ofReal]
    linarith
  · intro x y hx hy
    rw [le_iff_toReal_le] at hx hy ⊢
    simp only [mul, embed, toReal_ofReal, Rat.cast_zero] at hx hy ⊢
    exact mul_nonneg hx hy
  · intro a b
    simp only [embed, add, toReal_ofReal, Rat.cast_add]
  · intro a b
    simp only [embed, mul, toReal_ofReal, Rat.cast_mul]
  · intro a b
    rw [lt_iff_toReal_lt]
    simp only [embed, toReal_ofReal]
    exact_mod_cast Iff.rfl
  · intro S hSne ⟨u, hu⟩
    have hRne : (toReal '' S).Nonempty := hSne.image toReal
    have hRbdd : BddAbove (toReal '' S) := by
      refine ⟨toReal u, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (le_iff_toReal_le x u).mp (hu x hx)
    refine ⟨ofReal (sSup (toReal '' S)), ?_, ?_⟩
    · intro x hx
      rw [le_iff_toReal_le, toReal_ofReal]
      exact le_csSup hRbdd ⟨x, hx, rfl⟩
    · intro v hv
      rw [le_iff_toReal_le, toReal_ofReal]
      refine csSup_le hRne ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (le_iff_toReal_le x v).mp (hv x hx)
