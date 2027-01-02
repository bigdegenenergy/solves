import OMAStatements.S_mo_331760_c3

/-!
Proof of `OMA.S_mo_331760_c3.main`.

Part 4 adapts the order-based circle-line counterexample from `mo-331760-c2`
to arbitrary `d × d` grids of normalized noncollinear triangles inside the
general straightedge-and-compass model.
-/

namespace OMA.P_mo_331760_c3

open OMA.S_mo_331760_c3

/-! Section 1: Similarity normalization and equivariance -/

def vx (T : Triangle) : ℝ := T.b.1 - T.a.1
def vy (T : Triangle) : ℝ := T.b.2 - T.a.2

def baseSq (T : Triangle) : ℝ := vx T ^ 2 + vy T ^ 2

def areaDet (T : Triangle) : ℝ :=
  (T.b.1 - T.a.1) * (T.c.2 - T.a.2) - (T.b.2 - T.a.2) * (T.c.1 - T.a.1)

lemma areaDet_ne_zero (T : Triangle) : areaDet T ≠ 0 :=
  sub_ne_zero.mpr T.noncollinear

lemma baseSq_pos (T : Triangle) : 0 < baseSq T := by
  have hne : vx T ≠ 0 ∨ vy T ≠ 0 := by
    by_contra h
    push Not at h
    have hd : areaDet T = 0 := by
      unfold areaDet
      unfold vx vy at h
      rw [h.1, h.2]
      ring
    exact areaDet_ne_zero T hd
  rcases hne with h | h
  · have h1 : 0 < vx T ^ 2 := sq_pos_of_ne_zero h
    have h2 : 0 ≤ vy T ^ 2 := sq_nonneg _
    unfold baseSq
    linarith
  · have h1 : 0 ≤ vx T ^ 2 := sq_nonneg _
    have h2 : 0 < vy T ^ 2 := sq_pos_of_ne_zero h
    unfold baseSq
    linarith

lemma baseSq_ne_zero (T : Triangle) : baseSq T ≠ 0 :=
  ne_of_gt (baseSq_pos T)

lemma orient_sq (T : Triangle) : orient T ^ 2 = 1 := by
  unfold orient
  split_ifs <;> norm_num

lemma orient_mul_abs_areaDet (T : Triangle) : orient T * |areaDet T| = areaDet T := by
  unfold orient areaDet
  split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · have hlt : (T.b.1 - T.a.1) * (T.c.2 - T.a.2) - (T.b.2 - T.a.2) * (T.c.1 - T.a.1) < 0 :=
      lt_of_le_of_ne (not_lt.mp h) (areaDet_ne_zero T)
    rw [abs_of_neg hlt]
    ring

noncomputable def normX (T : Triangle) : ℝ :=
  ((T.c.1 - T.a.1) * vx T + (T.c.2 - T.a.2) * vy T) / baseSq T

noncomputable def normY (T : Triangle) : ℝ :=
  |areaDet T| / baseSq T

lemma normY_pos (T : Triangle) : 0 < normY T :=
  div_pos (abs_pos.mpr (areaDet_ne_zero T)) (baseSq_pos T)

noncomputable def canon (T : Triangle) : Triangle :=
  normTri (normX T) (normY T) (ne_of_gt (normY_pos T))

lemma orient_normTri_pos (x y : ℝ) (hy : 0 < y) :
    orient (normTri x y (ne_of_gt hy)) = 1 := by
  unfold orient normTri
  simp [hy]

lemma orient_canon (T : Triangle) : orient (canon T) = 1 :=
  orient_normTri_pos (normX T) (normY T) (normY_pos T)

noncomputable def simMap (T : Triangle) (p : Point) : Point :=
  (T.a.1 + p.1 * vx T - orient T * p.2 * vy T,
   T.a.2 + p.1 * vy T + orient T * p.2 * vx T)

lemma simMap_zero (T : Triangle) : simMap T (0, 0) = T.a := by
  ext <;> simp [simMap]

lemma simMap_one (T : Triangle) : simMap T (1, 0) = T.b := by
  ext <;> simp [simMap, vx, vy]

lemma simMap_canon_c (T : Triangle) : simMap T (normX T, normY T) = T.c := by
  have hb : baseSq T ≠ 0 := baseSq_ne_zero T
  have ho : orient T * |areaDet T| = areaDet T := orient_mul_abs_areaDet T
  ext
  · simp only [simMap, normX, normY]
    have h1 : orient T * (|areaDet T| / baseSq T) * vy T = areaDet T * vy T / baseSq T := by
      calc orient T * (|areaDet T| / baseSq T) * vy T
          = (orient T * |areaDet T|) * vy T / baseSq T := by ring
        _ = areaDet T * vy T / baseSq T := by rw [ho]
    rw [h1]
    field_simp [hb]
    unfold baseSq areaDet vx vy
    ring
  · simp only [simMap, normX, normY]
    have h1 : orient T * (|areaDet T| / baseSq T) * vx T = areaDet T * vx T / baseSq T := by
      calc orient T * (|areaDet T| / baseSq T) * vx T
          = (orient T * |areaDet T|) * vx T / baseSq T := by ring
        _ = areaDet T * vx T / baseSq T := by rw [ho]
    rw [h1]
    field_simp [hb]
    unfold baseSq areaDet vx vy
    ring

lemma sqDist_simMap (T : Triangle) (p q : Point) :
    sqDist (simMap T p) (simMap T q) = baseSq T * sqDist p q := by
  have ho : orient T ^ 2 = 1 := orient_sq T
  unfold sqDist simMap baseSq
  linear_combination ((p.2 - q.2) ^ 2 * (vx T ^ 2 + vy T ^ 2)) * ho

lemma simMap_injective (T : Triangle) : Function.Injective (simMap T) := by
  intro p q h
  have hd : sqDist (simMap T p) (simMap T q) = 0 := by
    rw [h]
    simp [sqDist]
  rw [sqDist_simMap] at hd
  have h0 : sqDist p q = 0 := (mul_eq_zero.mp hd).resolve_left (baseSq_ne_zero T)
  unfold sqDist at h0
  have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  ext
  · linarith [sq_eq_zero_iff.mp h1]
  · linarith [sq_eq_zero_iff.mp h2]

lemma similar_normTri_iff {x1 y1 x2 y2 : ℝ} (h1 : 0 < y1) (h2 : 0 < y2) :
    Similar (normTri x1 y1 (ne_of_gt h1)) (normTri x2 y2 (ne_of_gt h2)) ↔
      x1 = x2 ∧ y1 = y2 := by
  constructor
  · rintro ⟨s, _, hab, hac, hbc⟩
    simp only [normTri, sqDist] at hab hac hbc
    have hs : s = 1 := by linarith
    subst hs
    have hx : x1 = x2 := by linarith
    subst hx
    have hy : y1 ^ 2 = y2 ^ 2 := by linarith
    have hyeq : y1 = y2 := by nlinarith
    exact ⟨rfl, hyeq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, zero_lt_one, by simp, by simp, by simp⟩

def mapState (f : Point → Point) (st : State) : State :=
  ⟨st.pts.map f,
   st.lines.map (fun l => (f l.1, f l.2)),
   st.circles.map (fun c => (f c.1, f c.2))⟩

lemma mapState_initState (T : Triangle) :
    mapState (simMap T) (initState (canon T)) = initState T := by
  simp only [mapState, initState, canon, normTri, List.map_cons, List.map_nil]
  rw [simMap_zero, simMap_one, simMap_canon_c]

lemma onLine_simMap (T : Triangle) (p p1 p2 : Point) :
    onLine (simMap T p) (simMap T p1, simMap T p2) ↔ onLine p (p1, p2) := by
  unfold onLine
  have h : ((simMap T p).1 - (simMap T p1).1) * ((simMap T p2).2 - (simMap T p1).2) -
      ((simMap T p).2 - (simMap T p1).2) * ((simMap T p2).1 - (simMap T p1).1) =
      orient T * baseSq T * ((p.1 - p1.1) * (p2.2 - p1.2) - (p.2 - p1.2) * (p2.1 - p1.1)) := by
    unfold simMap baseSq
    ring
  have hnz : orient T * baseSq T ≠ 0 := by
    apply mul_ne_zero
    · intro ho
      have := orient_sq T
      rw [ho] at this
      norm_num at this
    · exact baseSq_ne_zero T
  constructor <;> intro heq
  · have h0 : orient T * baseSq T *
        ((p.1 - p1.1) * (p2.2 - p1.2) - (p.2 - p1.2) * (p2.1 - p1.1)) = 0 := by
      rw [← h, heq, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hnz)
  · have h0 : ((simMap T p).1 - (simMap T p1).1) * ((simMap T p2).2 - (simMap T p1).2) -
        ((simMap T p).2 - (simMap T p1).2) * ((simMap T p2).1 - (simMap T p1).1) = 0 := by
      rw [h, heq, sub_self, mul_zero]
    exact sub_eq_zero.mp h0

lemma onCircle_simMap (T : Triangle) (p o r : Point) :
    onCircle (simMap T p) (simMap T o, simMap T r) ↔ onCircle p (o, r) := by
  unfold onCircle
  rw [sqDist_simMap, sqDist_simMap]
  exact mul_right_inj' (baseSq_ne_zero T)

lemma simMap_affine_line (T : Triangle) (p p1 p2 : Point) (t : ℝ) :
    ((simMap T p).1 + t * ((simMap T p2).1 - (simMap T p1).1),
     (simMap T p).2 + t * ((simMap T p2).2 - (simMap T p1).2)) =
    simMap T (p.1 + t * (p2.1 - p1.1), p.2 + t * (p2.2 - p1.2)) := by
  ext <;> simp [simMap] <;> ring

lemma simMap_reflect_pt (T : Triangle) (o1 o2 p : Point) (t : ℝ) :
    (2 * (simMap T o1).1 - (simMap T p).1 + t * ((simMap T o2).1 - (simMap T o1).1),
     2 * (simMap T o1).2 - (simMap T p).2 + t * ((simMap T o2).2 - (simMap T o1).2)) =
    simMap T (2 * o1.1 - p.1 + t * (o2.1 - o1.1), 2 * o1.2 - p.2 + t * (o2.2 - o1.2)) := by
  ext <;> simp [simMap] <;> ring

lemma dot_simMap (T : Triangle) (p1 p2 p3 p4 : Point) :
    ((simMap T p1).1 - (simMap T p2).1) * ((simMap T p3).1 - (simMap T p4).1) +
    ((simMap T p1).2 - (simMap T p2).2) * ((simMap T p3).2 - (simMap T p4).2) =
    baseSq T * ((p1.1 - p2.1) * (p3.1 - p4.1) + (p1.2 - p2.2) * (p3.2 - p4.2)) := by
  have ho : orient T ^ 2 = 1 := orient_sq T
  unfold simMap baseSq
  linear_combination ((p1.2 - p2.2) * (p3.2 - p4.2) * (vx T ^ 2 + vy T ^ 2)) * ho

lemma cross_simMap (T : Triangle) (p1 p2 p3 p4 : Point) :
    ((simMap T p1).1 - (simMap T p2).1) * ((simMap T p3).2 - (simMap T p4).2) -
    ((simMap T p1).2 - (simMap T p2).2) * ((simMap T p3).1 - (simMap T p4).1) =
    orient T * baseSq T * ((p1.1 - p2.1) * (p3.2 - p4.2) - (p1.2 - p2.2) * (p3.1 - p4.1)) := by
  unfold simMap baseSq
  ring

lemma evalStep_mapState {n : ℕ} (T : Triangle) (st : State) (s : Step n) :
    evalStep T (mapState (simMap T) st) s =
      (evalStep (canon T) st s).map (mapState (simMap T)) := by
  have hbpos : 0 < baseSq T := baseSq_pos T
  have hbnz : baseSq T ≠ 0 := ne_of_gt hbpos
  have ho2 : orient T ^ 2 = 1 := orient_sq T
  have honz : orient T ≠ 0 := by
    intro h
    rw [h] at ho2
    norm_num at ho2
  cases s with
  | addLine i j =>
    simp only [evalStep, mapState, List.getElem?_map]
    cases hi : st.pts[i.val]? with
    | none => simp
    | some p =>
      cases hj : st.pts[j.val]? with
      | none => simp
      | some q =>
        simp only [Option.map_some]
        by_cases hpq : p ≠ q
        · have hne : simMap T p ≠ simMap T q := fun h => hpq (simMap_injective T h)
          rw [if_pos hne, if_pos hpq]
          simp [mapState]
        · have hne : ¬ (simMap T p ≠ simMap T q) := by
            intro h
            exact hpq (fun he => h (by rw [he]))
          rw [if_neg hne, if_neg hpq]
          rfl
  | addCircle i j =>
    simp only [evalStep, mapState, List.getElem?_map]
    cases hi : st.pts[i.val]? with
    | none => simp
    | some o =>
      cases hj : st.pts[j.val]? with
      | none => simp
      | some r =>
        simp only [Option.map_some]
        by_cases hor : o ≠ r
        · have hne : simMap T o ≠ simMap T r := fun h => hor (simMap_injective T h)
          rw [if_pos hne, if_pos hor]
          simp [mapState]
        · have hne : ¬ (simMap T o ≠ simMap T r) := by
            intro h
            exact hor (fun he => h (by rw [he]))
          rw [if_neg hne, if_neg hor]
          rfl
  | interLL l1 l2 =>
    simp only [evalStep, mapState, List.getElem?_map]
    cases hl1 : st.lines[l1.val]? with
    | none => simp
    | some L1 =>
      cases hl2 : st.lines[l2.val]? with
      | none => simp
      | some L2 =>
        rcases L1 with ⟨p1, p2⟩
        rcases L2 with ⟨p3, p4⟩
        simp only [Option.map_some]
        rw [cross_simMap T p2 p1 p4 p3, cross_simMap T p3 p1 p4 p3]
        have hmul : orient T * baseSq T ≠ 0 := mul_ne_zero honz hbnz
        by_cases hdet : (p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1) = 0
        · have hdet' : orient T * baseSq T *
              ((p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1)) = 0 := by
            rw [hdet, mul_zero]
          rw [if_pos hdet', if_pos hdet]
          rfl
        · have hdet' : orient T * baseSq T *
              ((p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1)) ≠ 0 :=
            mul_ne_zero hmul hdet
          rw [if_neg hdet', if_neg hdet]
          simp only [Option.map_some, Option.some.injEq]
          have ht : (orient T * baseSq T *
                ((p3.1 - p1.1) * (p4.2 - p3.2) - (p3.2 - p1.2) * (p4.1 - p3.1))) /
              (orient T * baseSq T *
                ((p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1))) =
              ((p3.1 - p1.1) * (p4.2 - p3.2) - (p3.2 - p1.2) * (p4.1 - p3.1)) /
              ((p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1)) :=
            mul_div_mul_left _ _ hmul
          rw [ht]
          simp only [mapState, List.map_append, List.map_cons, List.map_nil, simMap_affine_line]
  | interLCOther l c idx =>
    simp only [evalStep, mapState, List.getElem?_map]
    cases hl : st.lines[l.val]? with
    | none => simp
    | some L =>
      cases hc : st.circles[c.val]? with
      | none => simp
      | some C =>
        cases hk : st.pts[idx.val]? with
        | none => simp
        | some p =>
          rcases L with ⟨p1, p2⟩
          rcases C with ⟨o, r⟩
          simp only [Option.map_some]
          have hden : ((simMap T p2).1 - (simMap T p1).1) ^ 2 + ((simMap T p2).2 - (simMap T p1).2) ^ 2 =
              baseSq T * ((p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2) := sqDist_simMap T p2 p1
          have hdot := dot_simMap T p o p2 p1
          rw [hden, hdot, onLine_simMap, onCircle_simMap]
          by_cases hcond : (p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2 ≠ 0 ∧ onLine p (p1, p2) ∧ onCircle p (o, r)
          · have hcond' : baseSq T * ((p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2) ≠ 0 ∧
                onLine p (p1, p2) ∧ onCircle p (o, r) := ⟨mul_ne_zero hbnz hcond.1, hcond.2⟩
            rw [if_pos hcond', if_pos hcond]
            simp only [Option.map_some, Option.some.injEq]
            have ht : -2 * (baseSq T * ((p.1 - o.1) * (p2.1 - p1.1) + (p.2 - o.2) * (p2.2 - p1.2))) /
                (baseSq T * ((p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2)) =
                -2 * ((p.1 - o.1) * (p2.1 - p1.1) + (p.2 - o.2) * (p2.2 - p1.2)) /
                ((p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2) := by
              field_simp [hbnz, hcond.1]
            rw [ht]
            simp [mapState, simMap_affine_line]
          · have hcond' : ¬ (baseSq T * ((p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2) ≠ 0 ∧
                onLine p (p1, p2) ∧ onCircle p (o, r)) := by
              intro h
              exact hcond ⟨(mul_ne_zero_iff.mp h.1).2, h.2⟩
            rw [if_neg hcond', if_neg hcond]
            rfl
  | interCCOther c1 c2 idx =>
    simp only [evalStep, mapState, List.getElem?_map]
    cases hc1 : st.circles[c1.val]? with
    | none => simp
    | some C1 =>
      cases hc2 : st.circles[c2.val]? with
      | none => simp
      | some C2 =>
        cases hk : st.pts[idx.val]? with
        | none => simp
        | some p =>
          rcases C1 with ⟨o1, r1⟩
          rcases C2 with ⟨o2, r2⟩
          simp only [Option.map_some]
          have hden : ((simMap T o2).1 - (simMap T o1).1) ^ 2 + ((simMap T o2).2 - (simMap T o1).2) ^ 2 =
              baseSq T * ((o2.1 - o1.1) ^ 2 + (o2.2 - o1.2) ^ 2) := sqDist_simMap T o2 o1
          have hdot := dot_simMap T p o1 o2 o1
          rw [hden, hdot, onCircle_simMap, onCircle_simMap]
          by_cases hcond : (o2.1 - o1.1) ^ 2 + (o2.2 - o1.2) ^ 2 ≠ 0 ∧
              onCircle p (o1, r1) ∧ onCircle p (o2, r2)
          · have hcond' : baseSq T * ((o2.1 - o1.1) ^ 2 + (o2.2 - o1.2) ^ 2) ≠ 0 ∧
                onCircle p (o1, r1) ∧ onCircle p (o2, r2) := ⟨mul_ne_zero hbnz hcond.1, hcond.2⟩
            rw [if_pos hcond', if_pos hcond]
            simp only [Option.map_some, Option.some.injEq]
            have ht : 2 * (baseSq T * ((p.1 - o1.1) * (o2.1 - o1.1) + (p.2 - o1.2) * (o2.2 - o1.2))) /
                (baseSq T * ((o2.1 - o1.1) ^ 2 + (o2.2 - o1.2) ^ 2)) =
                2 * ((p.1 - o1.1) * (o2.1 - o1.1) + (p.2 - o1.2) * (o2.2 - o1.2)) /
                ((o2.1 - o1.1) ^ 2 + (o2.2 - o1.2) ^ 2) := by
              field_simp [hbnz, hcond.1]
            rw [ht]
            simp [mapState, simMap_reflect_pt]
          · have hcond' : ¬ (baseSq T * ((o2.1 - o1.1) ^ 2 + (o2.2 - o1.2) ^ 2) ≠ 0 ∧
                onCircle p (o1, r1) ∧ onCircle p (o2, r2)) := by
              intro h
              exact hcond ⟨(mul_ne_zero_iff.mp h.1).2, h.2⟩
            rw [if_neg hcond', if_neg hcond]
            rfl
  | interLC l c branch =>
    simp only [evalStep, mapState, List.getElem?_map]
    cases hl : st.lines[l.val]? with
    | none => simp
    | some L =>
      cases hc : st.circles[c.val]? with
      | none => simp
      | some C =>
        rcases L with ⟨p1, p2⟩
        rcases C with ⟨o, r⟩
        simp only [Option.map_some]
        have ha : ((simMap T p2).1 - (simMap T p1).1) ^ 2 + ((simMap T p2).2 - (simMap T p1).2) ^ 2 =
            baseSq T * ((p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2) := sqDist_simMap T p2 p1
        have hb := dot_simMap T p1 o p2 p1
        have hcc : sqDist (simMap T p1) (simMap T o) - sqDist (simMap T r) (simMap T o) =
            baseSq T * (sqDist p1 o - sqDist r o) := by
          rw [sqDist_simMap, sqDist_simMap]; ring
        set a := (p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2
        set b := (p1.1 - o.1) * (p2.1 - p1.1) + (p1.2 - o.2) * (p2.2 - p1.2)
        set cc := sqDist p1 o - sqDist r o
        set disc := b ^ 2 - a * cc
        have hdisc : (baseSq T * b) ^ 2 - (baseSq T * a) * (baseSq T * cc) = baseSq T ^ 2 * disc := by
          simp only [disc]; ring
        rw [ha, hb, hcc, hdisc]
        have hdisc_nonneg : 0 ≤ baseSq T ^ 2 * disc ↔ 0 ≤ disc :=
          mul_nonneg_iff_of_pos_left (sq_pos_of_pos hbpos)
        by_cases hcond : a ≠ 0 ∧ 0 ≤ disc
        · have hcond' : baseSq T * a ≠ 0 ∧ 0 ≤ baseSq T ^ 2 * disc :=
            ⟨mul_ne_zero hbnz hcond.1, hdisc_nonneg.mpr hcond.2⟩
          rw [if_pos hcond', if_pos hcond]
          simp only [Option.map_some, Option.some.injEq]
          have hsq : Real.sqrt (baseSq T ^ 2 * disc) = baseSq T * Real.sqrt disc := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hbpos)]
          rw [hsq]
          have ht : (if branch = true then (-(baseSq T * b) + baseSq T * Real.sqrt disc) / (baseSq T * a)
              else (-(baseSq T * b) - baseSq T * Real.sqrt disc) / (baseSq T * a)) =
              (if branch = true then (-b + Real.sqrt disc) / a else (-b - Real.sqrt disc) / a) := by
            cases branch <;> simp <;> field_simp [hbnz, hcond.1]
          rw [ht]
          simp only [mapState, List.map_append, List.map_cons, List.map_nil, simMap_affine_line]
        · have hcond' : ¬ (baseSq T * a ≠ 0 ∧ 0 ≤ baseSq T ^ 2 * disc) := by
            intro h
            exact hcond ⟨(mul_ne_zero_iff.mp h.1).2, hdisc_nonneg.mp h.2⟩
          rw [if_neg hcond', if_neg hcond]
          rfl
  | interCC c1 c2 branch =>
    simp only [evalStep, mapState, List.getElem?_map]
    cases hc1 : st.circles[c1.val]? with
    | none => simp
    | some C1 =>
      cases hc2 : st.circles[c2.val]? with
      | none => simp
      | some C2 =>
        rcases C1 with ⟨o1, r1⟩
        rcases C2 with ⟨o2, r2⟩
        simp only [Option.map_some]
        have hd2 : ((simMap T o2).1 - (simMap T o1).1) ^ 2 + ((simMap T o2).2 - (simMap T o1).2) ^ 2 =
            baseSq T * ((o2.1 - o1.1) ^ 2 + (o2.2 - o1.2) ^ 2) := sqDist_simMap T o2 o1
        rw [hd2, sqDist_simMap, sqDist_simMap]
        set d2 := (o2.1 - o1.1) ^ 2 + (o2.2 - o1.2) ^ 2
        set r1sq := sqDist r1 o1
        set r2sq := sqDist r2 o2
        set num := d2 + r1sq - r2sq
        set disc := 4 * d2 * r1sq - num ^ 2
        have hnum : baseSq T * d2 + baseSq T * r1sq - baseSq T * r2sq = baseSq T * num := by
          simp only [num]; ring
        have hdisc : 4 * (baseSq T * d2) * (baseSq T * r1sq) -
            (baseSq T * d2 + baseSq T * r1sq - baseSq T * r2sq) ^ 2 = baseSq T ^ 2 * disc := by
          simp only [disc, num]; ring
        rw [hdisc]
        have hdisc_nonneg : 0 ≤ baseSq T ^ 2 * disc ↔ 0 ≤ disc :=
          mul_nonneg_iff_of_pos_left (sq_pos_of_pos hbpos)
        by_cases hcond : d2 ≠ 0 ∧ 0 ≤ disc
        · have hcond' : baseSq T * d2 ≠ 0 ∧ 0 ≤ baseSq T ^ 2 * disc :=
            ⟨mul_ne_zero hbnz hcond.1, hdisc_nonneg.mpr hcond.2⟩
          rw [if_pos hcond', if_pos hcond]
          simp only [Option.map_some, Option.some.injEq]
          rw [hnum, orient_canon]
          have hsq : Real.sqrt (baseSq T ^ 2 * disc) = baseSq T * Real.sqrt disc := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hbpos)]
          rw [hsq]
          have hα : baseSq T * num / (2 * (baseSq T * d2)) = num / (2 * d2) := by
            field_simp [hbnz, hcond.1]
          have hβ : (if branch = true then orient T else -orient T) * (baseSq T * Real.sqrt disc) /
              (2 * (baseSq T * d2)) =
              orient T * ((if branch = true then (1 : ℝ) else -1) * Real.sqrt disc / (2 * d2)) := by
            cases branch <;> simp <;> field_simp [hbnz, hcond.1]
          rw [hα, hβ]
          simp only [mapState, List.map_append, List.map_cons, List.map_nil, State.mk.injEq, and_true]
          congr 2
          ext
          · simp only [simMap]
            linear_combination (-( (if branch = true then (1 : ℝ) else -1) * Real.sqrt disc / (2 * d2) *
              (o2.2 - o1.2) * vx T)) * ho2
          · simp only [simMap]
            linear_combination (-( (if branch = true then (1 : ℝ) else -1) * Real.sqrt disc / (2 * d2) *
              (o2.2 - o1.2) * vy T)) * ho2
        · have hcond' : ¬ (baseSq T * d2 ≠ 0 ∧ 0 ≤ baseSq T ^ 2 * disc) := by
            intro h
            exact hcond ⟨(mul_ne_zero_iff.mp h.1).2, hdisc_nonneg.mp h.2⟩
          rw [if_neg hcond', if_neg hcond]
          rfl

lemma evalSteps_mapState {n : ℕ} (T : Triangle) (ss : List (Step n)) :
    ∀ st : State, evalSteps T (mapState (simMap T) st) ss =
      (evalSteps (canon T) st ss).map (mapState (simMap T)) := by
  induction ss with
  | nil => intro st; rfl
  | cons s ss ih =>
    intro st
    simp only [evalSteps, evalStep_mapState]
    cases h : evalStep (canon T) st s with
    | none => rfl
    | some st' =>
      simp only [Option.map_some, Option.bind_some]
      exact ih st'

lemma eval_eq_map_canon {k : ℕ} (P : Program k) (T : Triangle) :
    eval P T = (eval P (canon T)).map (simMap T) := by
  unfold eval
  rw [← mapState_initState T, evalSteps_mapState]
  cases h : evalSteps (canon T) (initState (canon T)) (List.ofFn P.steps) with
  | none => rfl
  | some st =>
    simp [mapState, List.getElem?_map]

lemma eval_eq_iff_canon {k l : ℕ} (P : Program k) (Q : Program l) (T : Triangle) :
    eval P T = eval Q T ↔ eval P (canon T) = eval Q (canon T) := by
  rw [eval_eq_map_canon P T, eval_eq_map_canon Q T]
  constructor
  · intro h
    exact Option.map_injective (simMap_injective T) h
  · intro h
    rw [h]

lemma agreesOn_iff_canon {k l : ℕ} (P : Program k) (Q : Program l) (T : Triangle) :
    AgreesOn P Q T ↔ AgreesOn P Q (canon T) := by
  unfold AgreesOn
  rw [eval_eq_map_canon P T, eval_eq_map_canon Q T]
  constructor
  · intro h p q hp hq
    apply simMap_injective T
    exact h (simMap T p) (simMap T q) (by simp [hp]) (by simp [hq])
  · intro h p q hp hq
    rcases Option.map_eq_some_iff.mp hp with ⟨p', hp', rfl⟩
    rcases Option.map_eq_some_iff.mp hq with ⟨q', hq', rfl⟩
    rw [h p' q' hp' hq']

/-! Section 2: Polynomial representation for branch-free programs -/

abbrev Poly := MvPolynomial (Fin 2) ℚ
abbrev RatPt := Poly × Poly × Poly
abbrev PolyState := List RatPt × List (RatPt × RatPt) × List (RatPt × RatPt)

noncomputable def initPolyState : PolyState :=
  ([(0, 0, 1), (1, 0, 1), (MvPolynomial.X 0, MvPolynomial.X 1, 1)], [], [])

noncomputable def polyStep {n : ℕ} (ps : PolyState) (s : Step n) : Option PolyState :=
  match s with
  | .addLine i j =>
    match ps.1[i.val]?, ps.1[j.val]? with
    | some p, some q => some (ps.1, ps.2.1 ++ [(p, q)], ps.2.2)
    | _, _ => none
  | .addCircle i j =>
    match ps.1[i.val]?, ps.1[j.val]? with
    | some o, some r => some (ps.1, ps.2.1, ps.2.2 ++ [(o, r)])
    | _, _ => none
  | .interLL l1 l2 =>
    match ps.2.1[l1.val]?, ps.2.1[l2.val]? with
    | some ((a1, b1, c1), (a2, b2, c2)), some ((a3, b3, c3), (a4, b4, c4)) =>
      let α1 := b1 * c2 - b2 * c1
      let β1 := a2 * c1 - a1 * c2
      let γ1 := a2 * b1 - a1 * b2
      let α2 := b3 * c4 - b4 * c3
      let β2 := a4 * c3 - a3 * c4
      let γ2 := a4 * b3 - a3 * b4
      let D := α1 * β2 - α2 * β1
      let N1 := γ1 * β2 - γ2 * β1
      let N2 := α1 * γ2 - α2 * γ1
      some (ps.1 ++ [(N1, N2, D)], ps.2.1, ps.2.2)
    | _, _ => none
  | .interLCOther l c idx =>
    match ps.2.1[l.val]?, ps.2.2[c.val]?, ps.1[idx.val]? with
    | some ((a1, b1, c1), (a2, b2, c2)), some ((ao, bo, co), _), some (ap, bp, cp) =>
      let V1 := a2 * c1 - a1 * c2
      let V2 := b2 * c1 - b1 * c2
      let Vnorm := V1 ^ 2 + V2 ^ 2
      let W1 := ap * co - ao * cp
      let W2 := bp * co - bo * cp
      let dot := W1 * V1 + W2 * V2
      let D := co * cp * Vnorm
      let N1 := co * Vnorm * ap - 2 * dot * V1
      let N2 := co * Vnorm * bp - 2 * dot * V2
      some (ps.1 ++ [(N1, N2, D)], ps.2.1, ps.2.2)
    | _, _, _ => none
  | .interCCOther c1 c2 idx =>
    match ps.2.2[c1.val]?, ps.2.2[c2.val]?, ps.1[idx.val]? with
    | some ((a1, b1, c1), _), some ((a2, b2, c2), _), some (ap, bp, cp) =>
      let V1 := a2 * c1 - a1 * c2
      let V2 := b2 * c1 - b1 * c2
      let Vnorm := V1 ^ 2 + V2 ^ 2
      let W1 := ap * c1 - a1 * cp
      let W2 := bp * c1 - b1 * cp
      let dot := W1 * V1 + W2 * V2
      let D := c1 * cp * Vnorm
      let N1 := (2 * cp * a1 - c1 * ap) * Vnorm + 2 * dot * V1
      let N2 := (2 * cp * b1 - c1 * bp) * Vnorm + 2 * dot * V2
      some (ps.1 ++ [(N1, N2, D)], ps.2.1, ps.2.2)
    | _, _, _ => none
  | .interLC _ _ _ => none
  | .interCC _ _ _ => none

noncomputable def polySteps {n : ℕ} : PolyState → List (Step n) → Option PolyState
  | ps, [] => some ps
  | ps, s :: ss => (polyStep ps s).bind (fun ps' => polySteps ps' ss)

noncomputable def polyEval {k : ℕ} (P : Program k) : Option RatPt :=
  (polySteps initPolyState (List.ofFn P.steps)).bind (fun ps => ps.1[P.out.val]?)

noncomputable def ev (x y : ℝ) (f : Poly) : ℝ :=
  MvPolynomial.aeval ![x, y] f

def RatPt.Denotes (rp : RatPt) (x y : ℝ) (p : Point) : Prop :=
  ev x y rp.2.2 ≠ 0 ∧
  p.1 = ev x y rp.1 / ev x y rp.2.2 ∧
  p.2 = ev x y rp.2.1 / ev x y rp.2.2

def PolyState.Denotes (ps : PolyState) (x y : ℝ) (st : State) : Prop :=
  List.Forall₂ (fun rp p => rp.Denotes x y p) ps.1 st.pts ∧
  List.Forall₂ (fun rl l => rl.1.Denotes x y l.1 ∧ rl.2.Denotes x y l.2) ps.2.1 st.lines ∧
  List.Forall₂ (fun rc c => rc.1.Denotes x y c.1 ∧ rc.2.Denotes x y c.2) ps.2.2 st.circles

def RatPt.DegLe (rp : RatPt) (d : ℕ) : Prop :=
  rp.1.totalDegree ≤ d ∧ rp.2.1.totalDegree ≤ d ∧ rp.2.2.totalDegree ≤ d

def PolyState.DegLe (ps : PolyState) (d : ℕ) : Prop :=
  (∀ rp ∈ ps.1, rp.DegLe d) ∧
  (∀ rl ∈ ps.2.1, rl.1.DegLe d ∧ rl.2.DegLe d) ∧
  (∀ rc ∈ ps.2.2, rc.1.DegLe d ∧ rc.2.DegLe d)

lemma forall₂_getElem? {α β : Type*} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) (i : ℕ) {b : β} (hb : l2[i]? = some b) :
    ∃ a, l1[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hb
  | cons hr _ ih =>
    cases i with
    | zero =>
      simp at hb
      subst hb
      exact ⟨_, rfl, hr⟩
    | succ i =>
      exact ih i hb

lemma td_sub {f g : Poly} {d : ℕ} (hf : f.totalDegree ≤ d) (hg : g.totalDegree ≤ d) :
    (f - g).totalDegree ≤ d := by
  calc (f - g).totalDegree
      = (f + -g).totalDegree := by rw [sub_eq_add_neg]
    _ ≤ max f.totalDegree (-g).totalDegree := MvPolynomial.totalDegree_add f (-g)
    _ = max f.totalDegree g.totalDegree := by rw [MvPolynomial.totalDegree_neg]
    _ ≤ d := max_le hf hg

lemma td_add {f g : Poly} {d : ℕ} (hf : f.totalDegree ≤ d) (hg : g.totalDegree ≤ d) :
    (f + g).totalDegree ≤ d :=
  le_trans (MvPolynomial.totalDegree_add f g) (max_le hf hg)

lemma td_mul {f g : Poly} {d1 d2 : ℕ} (hf : f.totalDegree ≤ d1) (hg : g.totalDegree ≤ d2) :
    (f * g).totalDegree ≤ d1 + d2 :=
  le_trans (MvPolynomial.totalDegree_mul f g) (Nat.add_le_add hf hg)

lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l1 l1' : List α} {l2 l2' : List β}
    (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ R l1' l2') :
    List.Forall₂ R (l1 ++ l1') (l2 ++ l2') := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

lemma td_two_mul {f : Poly} {d : ℕ} (hf : f.totalDegree ≤ d) :
    (2 * f).totalDegree ≤ d := by
  have h2 : (2 : Poly).totalDegree ≤ 0 := by
    have : (2 : Poly) = MvPolynomial.C (2 : ℚ) := (map_ofNat MvPolynomial.C 2).symm
    rw [this]
    simp
  simpa using td_mul h2 hf

lemma td_sq {f : Poly} {d : ℕ} (hf : f.totalDegree ≤ d) :
    (f ^ 2).totalDegree ≤ d + d := by
  rw [sq]
  exact td_mul hf hf

lemma RatPt.DegLe.mono {rp : RatPt} {d1 d2 : ℕ} (h : rp.DegLe d1) (hle : d1 ≤ d2) :
    rp.DegLe d2 :=
  ⟨le_trans h.1 hle, le_trans h.2.1 hle, le_trans h.2.2 hle⟩

lemma PolyState.DegLe.mono {ps : PolyState} {d1 d2 : ℕ} (h : ps.DegLe d1) (hle : d1 ≤ d2) :
    ps.DegLe d2 :=
  ⟨fun rp hr => (h.1 rp hr).mono hle,
   fun rl hr => ⟨(h.2.1 rl hr).1.mono hle, (h.2.1 rl hr).2.mono hle⟩,
   fun rc hr => ⟨(h.2.2 rc hr).1.mono hle, (h.2.2 rc hr).2.mono hle⟩⟩

lemma initPolyState_degLe : initPolyState.DegLe 1 := by
  refine ⟨?_, by simp [initPolyState], by simp [initPolyState]⟩
  intro rp hr
  simp only [initPolyState, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨by simp, by simp, by simp⟩
  · exact ⟨by simp, by simp, by simp⟩
  · exact ⟨by simp [MvPolynomial.totalDegree_X], by simp [MvPolynomial.totalDegree_X], by simp⟩

lemma initPolyState_denotes (x y : ℝ) (hy : y ≠ 0) :
    initPolyState.Denotes x y (initState (normTri x y hy)) := by
  refine ⟨?_, .nil, .nil⟩
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil))
  · simp [RatPt.Denotes, ev, normTri]
  · simp [RatPt.Denotes, ev, normTri]
  · simp [RatPt.Denotes, ev, normTri]

lemma polyStep_degLe {n : ℕ} {ps ps' : PolyState} {s : Step n} {d : ℕ}
    (hd : ps.DegLe d) (hs : polyStep ps s = some ps') :
    ps'.DegLe (6 * d) := by
  have hd6 : d ≤ 6 * d := by omega
  cases s with
  | addLine i j =>
    simp only [polyStep] at hs
    cases hi : ps.1[i.val]? <;> cases hj : ps.1[j.val]? <;> simp [hi, hj] at hs
    subst hs
    refine ⟨fun rp hr => (hd.1 rp hr).mono hd6, ?_, fun rc hr => ⟨(hd.2.2 rc hr).1.mono hd6, (hd.2.2 rc hr).2.mono hd6⟩⟩
    intro rl hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ⟨(hd.2.1 rl hr).1.mono hd6, (hd.2.1 rl hr).2.mono hd6⟩
    · exact ⟨(hd.1 _ (List.mem_of_getElem? hi)).mono hd6, (hd.1 _ (List.mem_of_getElem? hj)).mono hd6⟩
  | addCircle i j =>
    simp only [polyStep] at hs
    cases hi : ps.1[i.val]? <;> cases hj : ps.1[j.val]? <;> simp [hi, hj] at hs
    subst hs
    refine ⟨fun rp hr => (hd.1 rp hr).mono hd6, fun rl hr => ⟨(hd.2.1 rl hr).1.mono hd6, (hd.2.1 rl hr).2.mono hd6⟩, ?_⟩
    intro rc hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ⟨(hd.2.2 rc hr).1.mono hd6, (hd.2.2 rc hr).2.mono hd6⟩
    · exact ⟨(hd.1 _ (List.mem_of_getElem? hi)).mono hd6, (hd.1 _ (List.mem_of_getElem? hj)).mono hd6⟩
  | interLL l1 l2 =>
    simp only [polyStep] at hs
    cases hl1 : ps.2.1[l1.val]? <;> cases hl2 : ps.2.1[l2.val]? <;> simp [hl1, hl2] at hs
    rename_i L1 L2
    rcases L1 with ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩
    rcases L2 with ⟨⟨a3, b3, c3⟩, ⟨a4, b4, c4⟩⟩
    have hL1 := hd.2.1 _ (List.mem_of_getElem? hl1)
    have hL2 := hd.2.1 _ (List.mem_of_getElem? hl2)
    rcases hL1 with ⟨⟨ha1, hb1, hc1⟩, ⟨ha2, hb2, hc2⟩⟩
    rcases hL2 with ⟨⟨ha3, hb3, hc3⟩, ⟨ha4, hb4, hc4⟩⟩
    subst hs
    refine ⟨?_, fun rl hr => ⟨(hd.2.1 rl hr).1.mono hd6, (hd.2.1 rl hr).2.mono hd6⟩,
      fun rc hr => ⟨(hd.2.2 rc hr).1.mono hd6, (hd.2.2 rc hr).2.mono hd6⟩⟩
    intro rp hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact (hd.1 rp hr).mono hd6
    · have hα1 : (b1 * c2 - b2 * c1).totalDegree ≤ d + d := td_sub (td_mul hb1 hc2) (td_mul hb2 hc1)
      have hβ1 : (a2 * c1 - a1 * c2).totalDegree ≤ d + d := td_sub (td_mul ha2 hc1) (td_mul ha1 hc2)
      have hγ1 : (a2 * b1 - a1 * b2).totalDegree ≤ d + d := td_sub (td_mul ha2 hb1) (td_mul ha1 hb2)
      have hα2 : (b3 * c4 - b4 * c3).totalDegree ≤ d + d := td_sub (td_mul hb3 hc4) (td_mul hb4 hc3)
      have hβ2 : (a4 * c3 - a3 * c4).totalDegree ≤ d + d := td_sub (td_mul ha4 hc3) (td_mul ha3 hc4)
      have hγ2 : (a4 * b3 - a3 * b4).totalDegree ≤ d + d := td_sub (td_mul ha4 hb3) (td_mul ha3 hb4)
      have h46 : (d + d) + (d + d) ≤ 6 * d := by omega
      exact ⟨le_trans (td_sub (td_mul hγ1 hβ2) (td_mul hγ2 hβ1)) h46,
             le_trans (td_sub (td_mul hα1 hγ2) (td_mul hα2 hγ1)) h46,
             le_trans (td_sub (td_mul hα1 hβ2) (td_mul hα2 hβ1)) h46⟩
  | interLCOther l c idx =>
    simp only [polyStep] at hs
    cases hl : ps.2.1[l.val]? <;> cases hc : ps.2.2[c.val]? <;> cases hk : ps.1[idx.val]? <;>
      simp [hl, hc, hk] at hs
    rename_i L C P
    rcases L with ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩
    rcases C with ⟨⟨ao, bo, co⟩, _⟩
    rcases P with ⟨ap, bp, cp⟩
    have ⟨⟨ha1, hb1, hc1⟩, ⟨ha2, hb2, hc2⟩⟩ := hd.2.1 _ (List.mem_of_getElem? hl)
    have ⟨⟨hao, hbo, hco⟩, _⟩ := hd.2.2 _ (List.mem_of_getElem? hc)
    have ⟨hap, hbp, hcp⟩ := hd.1 _ (List.mem_of_getElem? hk)
    subst hs
    refine ⟨?_, fun rl hr => ⟨(hd.2.1 rl hr).1.mono hd6, (hd.2.1 rl hr).2.mono hd6⟩,
      fun rc hr => ⟨(hd.2.2 rc hr).1.mono hd6, (hd.2.2 rc hr).2.mono hd6⟩⟩
    intro rp hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact (hd.1 rp hr).mono hd6
    · have hV1 : (a2 * c1 - a1 * c2).totalDegree ≤ d + d := td_sub (td_mul ha2 hc1) (td_mul ha1 hc2)
      have hV2 : (b2 * c1 - b1 * c2).totalDegree ≤ d + d := td_sub (td_mul hb2 hc1) (td_mul hb1 hc2)
      have hVn : ((a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2).totalDegree ≤ (d + d) + (d + d) :=
        td_add (td_sq hV1) (td_sq hV2)
      have hW1 : (ap * co - ao * cp).totalDegree ≤ d + d := td_sub (td_mul hap hco) (td_mul hao hcp)
      have hW2 : (bp * co - bo * cp).totalDegree ≤ d + d := td_sub (td_mul hbp hco) (td_mul hbo hcp)
      have hdot : ((ap * co - ao * cp) * (a2 * c1 - a1 * c2) +
          (bp * co - bo * cp) * (b2 * c1 - b1 * c2)).totalDegree ≤ (d + d) + (d + d) :=
        td_add (td_mul hW1 hV1) (td_mul hW2 hV2)
      have h6a : d + ((d + d) + (d + d)) + d = 6 * d := by omega
      have h6b : ((d + d) + (d + d)) + (d + d) = 6 * d := by omega
      have h6c : (d + d) + ((d + d) + (d + d)) = 6 * d := by omega
      refine ⟨?_, ?_, ?_⟩
      · refine td_sub ?_ ?_
        · simpa [h6a] using td_mul (td_mul hco hVn) hap
        · simpa [h6b] using td_mul (td_two_mul hdot) hV1
      · refine td_sub ?_ ?_
        · simpa [h6a] using td_mul (td_mul hco hVn) hbp
        · simpa [h6b] using td_mul (td_two_mul hdot) hV2
      · simpa [h6c] using td_mul (td_mul hco hcp) hVn
  | interCCOther c1 c2 idx =>
    simp only [polyStep] at hs
    cases hc1 : ps.2.2[c1.val]? <;> cases hc2 : ps.2.2[c2.val]? <;> cases hk : ps.1[idx.val]? <;>
      simp [hc1, hc2, hk] at hs
    rename_i C1 C2 P
    rcases C1 with ⟨⟨a1, b1, c1p⟩, _⟩
    rcases C2 with ⟨⟨a2, b2, c2p⟩, _⟩
    rcases P with ⟨ap, bp, cp⟩
    have ⟨⟨ha1, hb1, hc1d⟩, _⟩ := hd.2.2 _ (List.mem_of_getElem? hc1)
    have ⟨⟨ha2, hb2, hc2d⟩, _⟩ := hd.2.2 _ (List.mem_of_getElem? hc2)
    have ⟨hap, hbp, hcp⟩ := hd.1 _ (List.mem_of_getElem? hk)
    subst hs
    refine ⟨?_, fun rl hr => ⟨(hd.2.1 rl hr).1.mono hd6, (hd.2.1 rl hr).2.mono hd6⟩,
      fun rc hr => ⟨(hd.2.2 rc hr).1.mono hd6, (hd.2.2 rc hr).2.mono hd6⟩⟩
    intro rp hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact (hd.1 rp hr).mono hd6
    · have hV1 : (a2 * c1p - a1 * c2p).totalDegree ≤ d + d := td_sub (td_mul ha2 hc1d) (td_mul ha1 hc2d)
      have hV2 : (b2 * c1p - b1 * c2p).totalDegree ≤ d + d := td_sub (td_mul hb2 hc1d) (td_mul hb1 hc2d)
      have hVn : ((a2 * c1p - a1 * c2p) ^ 2 + (b2 * c1p - b1 * c2p) ^ 2).totalDegree ≤ (d + d) + (d + d) :=
        td_add (td_sq hV1) (td_sq hV2)
      have hW1 : (ap * c1p - a1 * cp).totalDegree ≤ d + d := td_sub (td_mul hap hc1d) (td_mul ha1 hcp)
      have hW2 : (bp * c1p - b1 * cp).totalDegree ≤ d + d := td_sub (td_mul hbp hc1d) (td_mul hb1 hcp)
      have hdot : ((ap * c1p - a1 * cp) * (a2 * c1p - a1 * c2p) +
          (bp * c1p - b1 * cp) * (b2 * c1p - b1 * c2p)).totalDegree ≤ (d + d) + (d + d) :=
        td_add (td_mul hW1 hV1) (td_mul hW2 hV2)
      have h6b : ((d + d) + (d + d)) + (d + d) = 6 * d := by omega
      have h6c : (d + d) + ((d + d) + (d + d)) = 6 * d := by omega
      refine ⟨?_, ?_, ?_⟩
      · refine td_add ?_ ?_
        · have ht : (2 * cp * a1 - c1p * ap).totalDegree ≤ d + d :=
            td_sub (td_mul (td_two_mul hcp) ha1) (td_mul hc1d hap)
          simpa [h6c] using td_mul ht hVn
        · simpa [h6b] using td_mul (td_two_mul hdot) hV1
      · refine td_add ?_ ?_
        · have ht : (2 * cp * b1 - c1p * bp).totalDegree ≤ d + d :=
            td_sub (td_mul (td_two_mul hcp) hb1) (td_mul hc1d hbp)
          simpa [h6c] using td_mul ht hVn
        · simpa [h6b] using td_mul (td_two_mul hdot) hV2
      · simpa [h6c] using td_mul (td_mul hc1d hcp) hVn
  | interLC _ _ _ => simp [polyStep] at hs
  | interCC _ _ _ => simp [polyStep] at hs

lemma polySteps_degLe {n : ℕ} (ss : List (Step n)) :
    ∀ {ps ps' : PolyState} {d : ℕ}, ps.DegLe d → polySteps ps ss = some ps' →
      ps'.DegLe (6 ^ ss.length * d) := by
  induction ss with
  | nil =>
    intro ps ps' d hd hs
    simp only [polySteps, Option.some.injEq] at hs
    subst hs
    simpa using hd
  | cons s ss ih =>
    intro ps ps' d hd hs
    simp only [polySteps] at hs
    cases h1 : polyStep ps s with
    | none => simp [h1] at hs
    | some ps1 =>
      simp only [h1, Option.bind_some] at hs
      have h2 := ih (polyStep_degLe hd h1) hs
      simpa [pow_succ, mul_assoc] using h2

lemma polyEval_degLe {k : ℕ} {P : Program k} {rp : RatPt} (h : polyEval P = some rp) :
    rp.DegLe (6 ^ k) := by
  unfold polyEval at h
  cases h1 : polySteps initPolyState (List.ofFn P.steps) with
  | none => simp [h1] at h
  | some ps =>
    simp only [h1, Option.bind_some] at h
    have hd := polySteps_degLe (List.ofFn P.steps) initPolyState_degLe h1
    simp only [List.length_ofFn, mul_one] at hd
    exact hd.1 rp (List.mem_of_getElem? h)

lemma polyStep_sound {n : ℕ} {x y : ℝ} (hy : y ≠ 0) {ps : PolyState} {st st' : State} {s : Step n}
    (hden : ps.Denotes x y st) (hbf : s.isBranchFree)
    (he : evalStep (normTri x y hy) st s = some st') :
    ∃ ps', polyStep ps s = some ps' ∧ ps'.Denotes x y st' := by
  cases s with
  | addLine i j =>
    simp only [evalStep] at he
    cases hi : st.pts[i.val]? <;> cases hj : st.pts[j.val]? <;> simp [hi, hj] at he
    rename_i p q
    rcases he with ⟨_, rfl⟩
    rcases forall₂_getElem? hden.1 i.val hi with ⟨rp, hrp, hdp⟩
    rcases forall₂_getElem? hden.1 j.val hj with ⟨rq, hrq, hdq⟩
    refine ⟨(ps.1, ps.2.1 ++ [(rp, rq)], ps.2.2), ?_, ?_⟩
    · simp [polyStep, hrp, hrq]
    · exact ⟨hden.1, forall₂_append hden.2.1 (.cons ⟨hdp, hdq⟩ .nil), hden.2.2⟩
  | addCircle i j =>
    simp only [evalStep] at he
    cases hi : st.pts[i.val]? <;> cases hj : st.pts[j.val]? <;> simp [hi, hj] at he
    rename_i o r
    rcases he with ⟨_, rfl⟩
    rcases forall₂_getElem? hden.1 i.val hi with ⟨ro, hro, hdo⟩
    rcases forall₂_getElem? hden.1 j.val hj with ⟨rr, hrr, hdr⟩
    refine ⟨(ps.1, ps.2.1, ps.2.2 ++ [(ro, rr)]), ?_, ?_⟩
    · simp [polyStep, hro, hrr]
    · exact ⟨hden.1, hden.2.1, forall₂_append hden.2.2 (.cons ⟨hdo, hdr⟩ .nil)⟩
  | interLL l1 l2 =>
    simp only [evalStep] at he
    cases hl1 : st.lines[l1.val]? <;> cases hl2 : st.lines[l2.val]? <;> simp [hl1, hl2] at he
    rename_i L1 L2
    rcases L1 with ⟨p1, p2⟩
    rcases L2 with ⟨p3, p4⟩
    rcases he with ⟨hdet, rfl⟩
    rcases forall₂_getElem? hden.2.1 l1.val hl1 with ⟨⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩, hr1, ⟨⟨hc1, hp1x, hp1y⟩, ⟨hc2, hp2x, hp2y⟩⟩⟩
    rcases forall₂_getElem? hden.2.1 l2.val hl2 with ⟨⟨⟨a3, b3, c3⟩, ⟨a4, b4, c4⟩⟩, hr2, ⟨⟨hc3, hp3x, hp3y⟩, ⟨hc4, hp4x, hp4y⟩⟩⟩
    let α1 := b1 * c2 - b2 * c1
    let β1 := a2 * c1 - a1 * c2
    let γ1 := a2 * b1 - a1 * b2
    let α2 := b3 * c4 - b4 * c3
    let β2 := a4 * c3 - a3 * c4
    let γ2 := a4 * b3 - a3 * b4
    let D := α1 * β2 - α2 * β1
    let N1 := γ1 * β2 - γ2 * β1
    let N2 := α1 * γ2 - α2 * γ1
    refine ⟨(ps.1 ++ [(N1, N2, D)], ps.2.1, ps.2.2), ?_, ⟨forall₂_append hden.1 (.cons ?_ .nil), hden.2.1, hden.2.2⟩⟩
    · simp [polyStep, hr1, hr2, α1, β1, γ1, α2, β2, γ2, D, N1, N2]
    · simp only [RatPt.Denotes, ev, D, N1, N2, α1, β1, γ1, α2, β2, γ2, map_sub, map_mul] at hc1 hc2 hc3 hc4 hp1x hp1y hp2x hp2y hp3x hp3y hp4x hp4y ⊢
      set f : Poly →ₐ[ℚ] ℝ := MvPolynomial.aeval ![x, y]
      have hD : (f b1 * f c2 - f b2 * f c1) * (f a4 * f c3 - f a3 * f c4) -
          (f b3 * f c4 - f b4 * f c3) * (f a2 * f c1 - f a1 * f c2) =
          f c1 * f c2 * f c3 * f c4 *
          ((p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1)) := by
        rw [hp1x, hp1y, hp2x, hp2y, hp3x, hp3y, hp4x, hp4y]
        field_simp [hc1, hc2, hc3, hc4]
        ring
      have hDne : (f b1 * f c2 - f b2 * f c1) * (f a4 * f c3 - f a3 * f c4) -
          (f b3 * f c4 - f b4 * f c3) * (f a2 * f c1 - f a1 * f c2) ≠ 0 := by
        rw [hD]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hc2) hc3) hc4) hdet
      have hmul : ∀ u v w k d : ℝ, d ≠ 0 → (u + v / d * w) * (k * d) = (u * d + v * w) * k := by
        intro u v w k d hd
        rw [add_mul]
        have : v / d * w * (k * d) = v * w * k := by
          field_simp [hd]
        rw [this]
        ring
      refine ⟨hDne, ?_, ?_⟩
      · rw [eq_div_iff hDne, hD, hmul _ _ _ _ _ hdet, hp1x, hp1y, hp2x, hp2y, hp3x, hp3y, hp4x, hp4y]
        field_simp [hc1, hc2, hc3, hc4]
        ring
      · rw [eq_div_iff hDne, hD, hmul _ _ _ _ _ hdet, hp1x, hp1y, hp2x, hp2y, hp3x, hp3y, hp4x, hp4y]
        field_simp [hc1, hc2, hc3, hc4]
        ring
  | interLCOther l c idx =>
    simp only [evalStep] at he
    cases hl : st.lines[l.val]? <;> cases hc : st.circles[c.val]? <;> cases hk : st.pts[idx.val]? <;>
      simp [hl, hc, hk] at he
    rename_i L C p
    rcases L with ⟨p1, p2⟩
    rcases C with ⟨o, r⟩
    rcases he with ⟨hcond, rfl⟩
    rcases forall₂_getElem? hden.2.1 l.val hl with ⟨⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩, hrL, ⟨⟨hc1, hp1x, hp1y⟩, ⟨hc2, hp2x, hp2y⟩⟩⟩
    rcases forall₂_getElem? hden.2.2 c.val hc with ⟨⟨⟨ao, bo, co⟩, rr⟩, hrC, ⟨⟨hco, hox, hoy⟩, _⟩⟩
    rcases forall₂_getElem? hden.1 idx.val hk with ⟨⟨ap, bp, cp⟩, hrP, ⟨hcp, hpx, hpy⟩⟩
    let V1 := a2 * c1 - a1 * c2
    let V2 := b2 * c1 - b1 * c2
    let Vnorm := V1 ^ 2 + V2 ^ 2
    let W1 := ap * co - ao * cp
    let W2 := bp * co - bo * cp
    let dot := W1 * V1 + W2 * V2
    let D := co * cp * Vnorm
    let N1 := co * Vnorm * ap - 2 * dot * V1
    let N2 := co * Vnorm * bp - 2 * dot * V2
    refine ⟨(ps.1 ++ [(N1, N2, D)], ps.2.1, ps.2.2), ?_, ⟨forall₂_append hden.1 (.cons ?_ .nil), hden.2.1, hden.2.2⟩⟩
    · simp [polyStep, hrL, hrC, hrP, V1, V2, Vnorm, W1, W2, dot, D, N1, N2]
    · simp only [RatPt.Denotes, ev, D, N1, N2, dot, W1, W2, Vnorm, V1, V2, map_sub, map_add, map_mul, map_pow, map_ofNat] at hc1 hc2 hco hcp hp1x hp1y hp2x hp2y hox hoy hpx hpy ⊢
      set f : Poly →ₐ[ℚ] ℝ := MvPolynomial.aeval ![x, y]
      have hD : f co * f cp *
          ((f a2 * f c1 - f a1 * f c2) ^ 2 + (f b2 * f c1 - f b1 * f c2) ^ 2) =
          (f co * f cp * (f c1 * f c2) ^ 2) * ((p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2) := by
        rw [hp1x, hp1y, hp2x, hp2y]
        field_simp [hc1, hc2]
      have hDne : f co * f cp *
          ((f a2 * f c1 - f a1 * f c2) ^ 2 + (f b2 * f c1 - f b1 * f c2) ^ 2) ≠ 0 := by
        rw [hD]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hco hcp) (pow_ne_zero 2 (mul_ne_zero hc1 hc2))) hcond.1
      have hmul : ∀ u v w k d : ℝ, d ≠ 0 → (u + v / d * w) * (k * d) = (u * d + v * w) * k := by
        intro u v w k d hd
        rw [add_mul]
        have : v / d * w * (k * d) = v * w * k := by field_simp [hd]
        rw [this]
        ring
      refine ⟨hDne, ?_, ?_⟩
      · rw [eq_div_iff hDne, hD, hmul _ _ _ _ _ hcond.1, hp1x, hp1y, hp2x, hp2y, hox, hoy, hpx, hpy]
        field_simp [hc1, hc2, hco, hcp]
        ring
      · rw [eq_div_iff hDne, hD, hmul _ _ _ _ _ hcond.1, hp1x, hp1y, hp2x, hp2y, hox, hoy, hpx, hpy]
        field_simp [hc1, hc2, hco, hcp]
        ring
  | interCCOther c1 c2 idx =>
    simp only [evalStep] at he
    cases hc1 : st.circles[c1.val]? <;> cases hc2 : st.circles[c2.val]? <;> cases hk : st.pts[idx.val]? <;>
      simp [hc1, hc2, hk] at he
    rename_i C1 C2 p
    rcases C1 with ⟨o1, r1⟩
    rcases C2 with ⟨o2, r2⟩
    rcases he with ⟨hcond, rfl⟩
    rcases forall₂_getElem? hden.2.2 c1.val hc1 with ⟨⟨⟨a1, b1, c1p⟩, _⟩, hr1, ⟨⟨hc1p, ho1x, ho1y⟩, _⟩⟩
    rcases forall₂_getElem? hden.2.2 c2.val hc2 with ⟨⟨⟨a2, b2, c2p⟩, _⟩, hr2, ⟨⟨hc2p, ho2x, ho2y⟩, _⟩⟩
    rcases forall₂_getElem? hden.1 idx.val hk with ⟨⟨ap, bp, cp⟩, hrP, ⟨hcp, hpx, hpy⟩⟩
    let V1 := a2 * c1p - a1 * c2p
    let V2 := b2 * c1p - b1 * c2p
    let Vnorm := V1 ^ 2 + V2 ^ 2
    let W1 := ap * c1p - a1 * cp
    let W2 := bp * c1p - b1 * cp
    let dot := W1 * V1 + W2 * V2
    let D := c1p * cp * Vnorm
    let N1 := (2 * cp * a1 - c1p * ap) * Vnorm + 2 * dot * V1
    let N2 := (2 * cp * b1 - c1p * bp) * Vnorm + 2 * dot * V2
    refine ⟨(ps.1 ++ [(N1, N2, D)], ps.2.1, ps.2.2), ?_, ⟨forall₂_append hden.1 (.cons ?_ .nil), hden.2.1, hden.2.2⟩⟩
    · simp [polyStep, hr1, hr2, hrP, V1, V2, Vnorm, W1, W2, dot, D, N1, N2]
    · simp only [RatPt.Denotes, ev, D, N1, N2, dot, W1, W2, Vnorm, V1, V2, map_sub, map_add, map_mul, map_pow, map_ofNat] at hc1p hc2p hcp ho1x ho1y ho2x ho2y hpx hpy ⊢
      set f : Poly →ₐ[ℚ] ℝ := MvPolynomial.aeval ![x, y]
      have hD : f c1p * f cp *
          ((f a2 * f c1p - f a1 * f c2p) ^ 2 + (f b2 * f c1p - f b1 * f c2p) ^ 2) =
          (f c1p * f cp * (f c1p * f c2p) ^ 2) * ((o2.1 - o1.1) ^ 2 + (o2.2 - o1.2) ^ 2) := by
        rw [ho1x, ho1y, ho2x, ho2y]
        field_simp [hc1p, hc2p]
      have hDne : f c1p * f cp *
          ((f a2 * f c1p - f a1 * f c2p) ^ 2 + (f b2 * f c1p - f b1 * f c2p) ^ 2) ≠ 0 := by
        rw [hD]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc1p hcp) (pow_ne_zero 2 (mul_ne_zero hc1p hc2p))) hcond.1
      have hmul : ∀ u v w k d : ℝ, d ≠ 0 → (u + v / d * w) * (k * d) = (u * d + v * w) * k := by
        intro u v w k d hd
        rw [add_mul]
        have : v / d * w * (k * d) = v * w * k := by field_simp [hd]
        rw [this]
        ring
      refine ⟨hDne, ?_, ?_⟩
      · rw [eq_div_iff hDne, hD, hmul _ _ _ _ _ hcond.1, ho1x, ho1y, ho2x, ho2y, hpx, hpy]
        field_simp [hc1p, hc2p, hcp]
      · rw [eq_div_iff hDne, hD, hmul _ _ _ _ _ hcond.1, ho1x, ho1y, ho2x, ho2y, hpx, hpy]
        field_simp [hc1p, hc2p, hcp]
  | interLC _ _ _ => exact False.elim hbf
  | interCC _ _ _ => exact False.elim hbf

lemma polySteps_sound {n : ℕ} {x y : ℝ} (hy : y ≠ 0) (ss : List (Step n)) :
    ∀ {ps : PolyState} {st st' : State},
      ps.Denotes x y st →
      (∀ s ∈ ss, s.isBranchFree) →
      evalSteps (normTri x y hy) st ss = some st' →
      ∃ ps', polySteps ps ss = some ps' ∧ ps'.Denotes x y st' := by
  induction ss with
  | nil =>
    intro ps st st' hden _ he
    simp only [evalSteps, Option.some.injEq] at he
    subst he
    exact ⟨ps, rfl, hden⟩
  | cons s ss ih =>
    intro ps st st' hden hbf he
    simp only [evalSteps] at he
    cases h1 : evalStep (normTri x y hy) st s with
    | none => simp [h1] at he
    | some st1 =>
      simp only [h1, Option.bind_some] at he
      rcases polyStep_sound hy hden (hbf s (by simp)) h1 with ⟨ps1, hps1, hden1⟩
      rcases ih hden1 (fun s' hs' => hbf s' (by simp [hs'])) he with ⟨ps', hps', hden'⟩
      exact ⟨ps', by simp [polySteps, hps1, hps'], hden'⟩

lemma polyEval_sound {k : ℕ} {P : Program k} (hbf : P.isBranchFree)
    {x y : ℝ} (hy : y ≠ 0) {p : Point} (he : eval P (normTri x y hy) = some p) :
    ∃ rp, polyEval P = some rp ∧ rp.Denotes x y p := by
  unfold eval at he
  cases h1 : evalSteps (normTri x y hy) (initState (normTri x y hy)) (List.ofFn P.steps) with
  | none => simp [h1] at he
  | some st =>
    simp only [h1, Option.bind_some] at he
    have hbfL : ∀ s ∈ List.ofFn P.steps, s.isBranchFree := by
      intro s hs
      rcases List.mem_ofFn.mp hs with ⟨i, rfl⟩
      exact hbf i
    rcases polySteps_sound hy (List.ofFn P.steps) (initPolyState_denotes x y hy) hbfL h1 with
      ⟨ps, hps, hden⟩
    rcases forall₂_getElem? hden.1 P.out.val he with ⟨rp, hrp, hdrp⟩
    exact ⟨rp, by simp [polyEval, hps, hrp], hdrp⟩

/-! Section 3: Bivariate polynomial vanishing on grids and generic points -/

noncomputable def evalX (x : ℝ) : Poly →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ ℝ)) ![Polynomial.C x, Polynomial.X]

lemma eval_evalX (x y : ℝ) (F : Poly) :
    (evalX x F).eval y = ev x y F := by
  induction F using MvPolynomial.induction_on with
  | C q => simp [evalX, ev]
  | add f g ihf ihg => simp [ihf, ihg, ev]
  | mul_X f i ih =>
    fin_cases i
    · simp only [map_mul, Polynomial.eval_mul, ih]
      simp [evalX, ev]
    · simp only [map_mul, Polynomial.eval_mul, ih]
      simp [evalX, ev]

noncomputable def coeffY (j : ℕ) (F : Poly) : Polynomial ℚ :=
  ∑ m ∈ F.support.filter (fun m => m 1 = j),
    Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

lemma evalX_monomial (x : ℝ) (m : Fin 2 →₀ ℕ) (q : ℚ) :
    evalX x (MvPolynomial.monomial m q) =
      Polynomial.C ((q : ℝ) * x ^ (m 0)) * Polynomial.X ^ (m 1) := by
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _)]
  · simp [evalX, Fin.prod_univ_two, mul_assoc]
  · intro i _; simp

lemma evalX_coeff (x : ℝ) (j : ℕ) (F : Poly) :
    (evalX x F).coeff j = Polynomial.aeval x (coeffY j F) := by
  have hF : F = ∑ m ∈ F.support, MvPolynomial.monomial m (F.coeff m) :=
    MvPolynomial.as_sum F
  conv_lhs => rw [hF]
  rw [map_sum, Polynomial.finsetSum_coeff, coeffY, map_sum]
  rw [← Finset.sum_filter_add_sum_filter_not F.support (fun m => m 1 = j)]
  have hzero : ∑ m ∈ F.support.filter (fun m => ¬ m 1 = j),
      (evalX x (MvPolynomial.monomial m (F.coeff m))).coeff j = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hne : m 1 ≠ j := (Finset.mem_filter.mp hm).2
    rw [evalX_monomial, Polynomial.coeff_C_mul_X_pow]
    simp [hne.symm]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro m hm
  have heq : m 1 = j := (Finset.mem_filter.mp hm).2
  rw [evalX_monomial, heq, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  simp [Polynomial.aeval_C]

lemma coeffY_coeff (i j : ℕ) (F : Poly) :
    (coeffY j F).coeff i = F.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by
  unfold coeffY
  rw [Polynomial.finsetSum_coeff]
  set m0 : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  have hm0_0 : m0 0 = i := by simp [m0]
  have hm0_1 : m0 1 = j := by simp [m0]
  by_cases hmem : m0 ∈ F.support
  · rw [Finset.sum_eq_single m0]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos hm0_0.symm]
    · intro m hm hne
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h0
      · exfalso
        apply hne
        ext k
        fin_cases k
        · simp [hm0_0, h0]
        · simp [hm0_1, (Finset.mem_filter.mp hm).2]
      · rfl
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨hmem, hm0_1⟩)
  · have hzero : F.coeff m0 = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hzero]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h0
    · exfalso
      apply hmem
      have hmeq : m = m0 := by
        ext k
        fin_cases k
        · simp [hm0_0, h0]
        · simp [hm0_1, (Finset.mem_filter.mp hm).2]
      rw [← hmeq]
      exact (Finset.mem_filter.mp hm).1
    · rfl

lemma evalX_natDegree_le (x : ℝ) (F : Poly) :
    (evalX x F).natDegree ≤ F.totalDegree := by
  have hF : F = ∑ m ∈ F.support, MvPolynomial.monomial m (F.coeff m) :=
    MvPolynomial.as_sum F
  conv_lhs => rw [hF]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro m hm
  dsimp only [Function.comp_apply]
  rw [evalX_monomial]
  calc (Polynomial.C (((F.coeff m : ℚ) : ℝ) * x ^ (m 0)) * Polynomial.X ^ (m 1)).natDegree
      ≤ (Polynomial.C (((F.coeff m : ℚ) : ℝ) * x ^ (m 0))).natDegree + (Polynomial.X ^ (m 1) : Polynomial ℝ).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + m 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    _ = m 1 := Nat.zero_add _
    _ ≤ m.sum (fun _ e => e) := by
        rw [Finsupp.sum_of_support_subset m (Finset.subset_univ _)]
        · simp [Fin.sum_univ_two]
        · intro _ _; rfl
    _ ≤ F.totalDegree := by
        unfold MvPolynomial.totalDegree
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm

lemma coeffY_natDegree_le (j : ℕ) (F : Poly) :
    (coeffY j F).natDegree ≤ F.totalDegree := by
  unfold coeffY
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro m hm
  have hsupp : m ∈ F.support := (Finset.mem_filter.mp hm).1
  dsimp only [Function.comp_apply]
  calc (Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)).natDegree
      ≤ (Polynomial.C (F.coeff m)).natDegree + (Polynomial.X ^ (m 0) : Polynomial ℚ).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + m 0 := by simp [Polynomial.natDegree_C]
    _ = m 0 := Nat.zero_add _
    _ ≤ m.sum (fun _ e => e) := by
        rw [Finsupp.sum_of_support_subset m (Finset.subset_univ _)]
        · simp [Fin.sum_univ_two]
        · intro _ _; rfl
    _ ≤ F.totalDegree := by
        unfold MvPolynomial.totalDegree
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hsupp

lemma poly_eq_zero_of_eval_finset {p : Polynomial ℝ} {S : Finset ℝ}
    (hdeg : p.natDegree < S.card) (hzero : ∀ x ∈ S, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hsub : S.val ⊆ p.roots := by
    intro x hx
    exact (Polynomial.mem_roots hp).mpr (hzero x hx)
  have hle_m : S.val ≤ p.roots := by
    have hnd := Multiset.nodup_iff_count_le_one.mp S.nodup
    refine Multiset.le_iff_count.mpr fun a => ?_
    by_cases ha : a ∈ S.val
    · exact le_trans (hnd a) (Multiset.one_le_count_iff_mem.mpr (hsub ha))
    · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
  have hcard : S.card ≤ p.roots.card := Multiset.card_le_card hle_m
  have hle : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

lemma eq_zero_of_vanish_grid {F : Poly} {d : ℕ} {X Y : Finset ℝ}
    (hdeg : F.totalDegree < d) (hX : d ≤ X.card) (hY : d ≤ Y.card)
    (hvan : ∀ x ∈ X, ∀ y ∈ Y, ev x y F = 0) : F = 0 := by
  have hx0 : ∀ x ∈ X, evalX x F = 0 := by
    intro x hx
    apply poly_eq_zero_of_eval_finset (S := Y)
    · exact lt_of_le_of_lt (evalX_natDegree_le x F) (lt_of_lt_of_le hdeg hY)
    · intro y hy
      rw [eval_evalX]
      exact hvan x hx y hy
  have hcoeff0 : ∀ j : ℕ, coeffY j F = 0 := by
    intro j
    have hmap0 : (coeffY j F).map (algebraMap ℚ ℝ) = 0 := by
      apply poly_eq_zero_of_eval_finset (S := X)
      · calc ((coeffY j F).map (algebraMap ℚ ℝ)).natDegree
            ≤ (coeffY j F).natDegree := Polynomial.natDegree_map_le
          _ ≤ F.totalDegree := coeffY_natDegree_le j F
          _ < d := hdeg
          _ ≤ X.card := hX
      · intro x hx
        rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← evalX_coeff, hx0 x hx, Polynomial.coeff_zero]
    exact Polynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective _) (by simpa using hmap0)
  ext m
  have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext k
    fin_cases k <;> simp
  rw [hm, ← coeffY_coeff, hcoeff0 (m 1), Polynomial.coeff_zero, MvPolynomial.coeff_zero]

lemma exists_alg_indep_pair :
    ∃ x₀ y₀ : ℝ, ∀ F : Poly, ev x₀ y₀ F = 0 → F = 0 := by
  have _ : Countable (Polynomial ℚ) := by
    refine Function.Injective.countable
      (f := fun p : Polynomial ℚ => List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i.val) ?_
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      simpa using congrArg List.length h
    have hdeg : p.natDegree = q.natDegree := Nat.succ.inj hlen
    ext n
    by_cases hn : n ≤ p.natDegree
    · have hget := congrArg (fun l => l[n]?) h
      have h1 : n < p.natDegree + 1 := Nat.lt_succ_of_le hn
      have h2 : n < q.natDegree + 1 := hdeg ▸ h1
      rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
      simp [h1, h2] at hget
      exact hget
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hn),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ Nat.lt_of_not_ge hn)]
  have _ : Countable Poly := by
    refine Function.Injective.countable
      (f := fun F : Poly => F.support.image (fun m => (m 0, m 1, F.coeff m))) ?_
    intro F G h
    dsimp only at h
    have hmem : ∀ (H : Poly) (m : Fin 2 →₀ ℕ) (c : ℚ), c ≠ 0 →
        ((m 0, m 1, c) ∈ H.support.image (fun s => (s 0, s 1, H.coeff s)) ↔ H.coeff m = c) := by
      intro H m c hc
      constructor
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨s, _, hs⟩
        have hs0 : s 0 = m 0 := congrArg Prod.fst hs
        have hs1 : s 1 = m 1 := congrArg (fun x => x.2.1) hs
        have hsc : H.coeff s = c := congrArg (fun x => x.2.2) hs
        have hsm : s = m := by
          ext k
          fin_cases k
          · exact hs0
          · exact hs1
        rwa [← hsm]
      · intro hmc
        exact Finset.mem_image.mpr ⟨m, MvPolynomial.mem_support_iff.mpr (hmc ▸ hc), by simp [hmc]⟩
    ext m
    by_cases hF : F.coeff m = 0
    · by_cases hG : G.coeff m = 0
      · rw [hF, hG]
      · exfalso
        have hmG : (m 0, m 1, G.coeff m) ∈ G.support.image (fun s => (s 0, s 1, G.coeff s)) :=
          (hmem G m (G.coeff m) hG).mpr rfl
        rw [← h] at hmG
        exact hG (hF ▸ ((hmem F m (G.coeff m) hG).mp hmG).symm)
    · have hmF : (m 0, m 1, F.coeff m) ∈ F.support.image (fun s => (s 0, s 1, F.coeff s)) :=
        (hmem F m (F.coeff m) hF).mpr rfl
      rw [h] at hmF
      exact ((hmem G m (F.coeff m) hF).mp hmF).symm
  have h1 : ∃ x₀ : ℝ, ∀ p : Polynomial ℚ, Polynomial.aeval x₀ p = 0 → p = 0 := by
    let bad : Set ℝ := ⋃ p : {p : Polynomial ℚ // p ≠ 0}, {x : ℝ | Polynomial.aeval x p.1 = 0}
    have hbad : bad.Countable := by
      apply Set.countable_iUnion
      intro ⟨p, hp⟩
      have hpR : p.map (algebraMap ℚ ℝ) ≠ 0 := by
        intro h
        exact hp (Polynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective _) (by simpa using h))
      have hfin : {x : ℝ | Polynomial.aeval x p = 0}.Finite := by
        refine (p.map (algebraMap ℚ ℝ)).roots.toFinset.finite_toSet.subset ?_
        intro x hx
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpR, Polynomial.IsRoot]
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx
      exact hfin.countable
    have hne : (Set.univ \ bad).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have huniv : (Set.univ : Set ℝ).Countable := hbad.mono hempty
      have : Countable ℝ := Set.countable_univ_iff.mp huniv
      exact not_countable_iff.mpr inferInstance this
    rcases hne with ⟨x₀, _, hx₀⟩
    refine ⟨x₀, fun p hp => ?_⟩
    by_contra hne0
    exact hx₀ (Set.mem_iUnion.mpr ⟨⟨p, hne0⟩, hp⟩)
  rcases h1 with ⟨x₀, hx₀⟩
  let bad2 : Set ℝ := ⋃ F : {F : Poly // F ≠ 0}, {y : ℝ | ev x₀ y F = 0}
  have hbad2 : bad2.Countable := by
    apply Set.countable_iUnion
    intro ⟨F, hF⟩
    have hneX : evalX x₀ F ≠ 0 := by
      intro hzero
      apply hF
      ext m
      have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
        ext k
        fin_cases k <;> simp
      have hcj : Polynomial.aeval x₀ (coeffY (m 1) F) = 0 := by
        rw [← evalX_coeff, hzero, Polynomial.coeff_zero]
      have hcy : coeffY (m 1) F = 0 := hx₀ _ hcj
      rw [hm, ← coeffY_coeff, hcy, Polynomial.coeff_zero, MvPolynomial.coeff_zero]
    have hfin : {y : ℝ | ev x₀ y F = 0}.Finite := by
      refine (evalX x₀ F).roots.toFinset.finite_toSet.subset ?_
      intro y hy
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hneX, Polynomial.IsRoot]
      simpa [eval_evalX] using hy
    exact hfin.countable
  have hne2 : (Set.univ \ bad2).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have huniv : (Set.univ : Set ℝ).Countable := hbad2.mono hempty
    have : Countable ℝ := Set.countable_univ_iff.mp huniv
    exact not_countable_iff.mpr inferInstance this
  rcases hne2 with ⟨y₀, _, hy₀⟩
  refine ⟨x₀, y₀, fun F hF => ?_⟩
  by_contra hne0
  exact hy₀ (Set.mem_iUnion.mpr ⟨⟨F, hne0⟩, hF⟩)

lemma agrees_of_poly_diff_zero {k l : ℕ} {P : Program k} {Q : Program l}
    (hP : P.isBranchFree) (hQ : Q.isBranchFree) {rp rq : RatPt}
    (hrp : polyEval P = some rp) (hrq : polyEval Q = some rq)
    (hF1 : rp.1 * rq.2.2 - rq.1 * rp.2.2 = 0)
    (hF2 : rp.2.1 * rq.2.2 - rq.2.1 * rp.2.2 = 0) :
    ∀ T : Triangle, AgreesOn P Q T := by
  intro T
  rw [agreesOn_iff_canon]
  intro p q hp hq
  rcases polyEval_sound hP (ne_of_gt (normY_pos T)) hp with ⟨rp', hrp', hdp⟩
  rcases polyEval_sound hQ (ne_of_gt (normY_pos T)) hq with ⟨rq', hrq', hdq⟩
  rw [hrp] at hrp'; simp only [Option.some.injEq] at hrp'; subst hrp'
  rw [hrq] at hrq'; simp only [Option.some.injEq] at hrq'; subst hrq'
  have h1 : ev (normX T) (normY T) (rp.1 * rq.2.2 - rq.1 * rp.2.2) = 0 := by rw [hF1]; simp [ev]
  have h2 : ev (normX T) (normY T) (rp.2.1 * rq.2.2 - rq.2.1 * rp.2.2) = 0 := by rw [hF2]; simp [ev]
  simp only [ev, map_sub, map_mul] at h1 h2
  rcases hdp with ⟨hdp0, hpx, hpy⟩
  rcases hdq with ⟨hdq0, hqx, hqy⟩
  ext
  · rw [hpx, hqx]
    exact (div_eq_div_iff hdp0 hdq0).mpr (sub_eq_zero.mp h1)
  · rw [hpy, hqy]
    exact (div_eq_div_iff hdp0 hdq0).mpr (sub_eq_zero.mp h2)

lemma part2 :
    ∀ k l : ℕ, ∃ d : ℕ, ∀ (X Y : Finset ℝ),
      d ≤ X.card → d ≤ Y.card → (0 : ℝ) ∉ Y →
      ∀ (P : Program k) (Q : Program l), P.isBranchFree → Q.isBranchFree →
        (∀ x ∈ X, ∀ y ∈ Y, ∀ hy : y ≠ 0, DefinedAndEqualOn P Q (normTri x y hy)) →
        ∀ T : Triangle, AgreesOn P Q T := by
  intro k l
  refine ⟨6 ^ k + 6 ^ l + 1, ?_⟩
  intro X Y hX hY h0Y P Q hP hQ hgrid
  have hXne : X.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos _) hX)
  have hYne : Y.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos _) hY)
  rcases hXne with ⟨x0, hx0⟩
  rcases hYne with ⟨y0, hy0⟩
  have hy0ne : y0 ≠ 0 := fun h => h0Y (h ▸ hy0)
  rcases hgrid x0 hx0 y0 hy0 hy0ne with ⟨p0, hp0, hq0⟩
  rcases polyEval_sound hP hy0ne hp0 with ⟨rp, hrp, _⟩
  rcases polyEval_sound hQ hy0ne hq0 with ⟨rq, hrq, _⟩
  have hdrp : rp.DegLe (6 ^ k) := polyEval_degLe hrp
  have hdrq : rq.DegLe (6 ^ l) := polyEval_degLe hrq
  have hF1 : rp.1 * rq.2.2 - rq.1 * rp.2.2 = 0 := by
    apply eq_zero_of_vanish_grid (d := 6 ^ k + 6 ^ l + 1) (X := X) (Y := Y)
    · have hle : (rp.1 * rq.2.2 - rq.1 * rp.2.2).totalDegree ≤ 6 ^ k + 6 ^ l :=
        td_sub (td_mul hdrp.1 hdrq.2.2) (by rw [add_comm]; exact td_mul hdrq.1 hdrp.2.2)
      omega
    · exact hX
    · exact hY
    · intro x hx y hy
      have hyne : y ≠ 0 := fun h => h0Y (h ▸ hy)
      rcases hgrid x hx y hy hyne with ⟨p, hp, hq⟩
      rcases polyEval_sound hP hyne hp with ⟨rp', hrp', hdp⟩
      rcases polyEval_sound hQ hyne hq with ⟨rq', hrq', hdq⟩
      rw [hrp] at hrp'; simp only [Option.some.injEq] at hrp'; subst hrp'
      rw [hrq] at hrq'; simp only [Option.some.injEq] at hrq'; subst hrq'
      have heq : ev x y rp.1 / ev x y rp.2.2 = ev x y rq.1 / ev x y rq.2.2 := by
        rw [← hdp.2.1, ← hdq.2.1]
      have hmul := (div_eq_div_iff hdp.1 hdq.1).mp heq
      simp only [ev, map_sub, map_mul] at hmul ⊢
      linarith
  have hF2 : rp.2.1 * rq.2.2 - rq.2.1 * rp.2.2 = 0 := by
    apply eq_zero_of_vanish_grid (d := 6 ^ k + 6 ^ l + 1) (X := X) (Y := Y)
    · have hle : (rp.2.1 * rq.2.2 - rq.2.1 * rp.2.2).totalDegree ≤ 6 ^ k + 6 ^ l :=
        td_sub (td_mul hdrp.2.1 hdrq.2.2) (by rw [add_comm]; exact td_mul hdrq.2.1 hdrp.2.2)
      omega
    · exact hX
    · exact hY
    · intro x hx y hy
      have hyne : y ≠ 0 := fun h => h0Y (h ▸ hy)
      rcases hgrid x hx y hy hyne with ⟨p, hp, hq⟩
      rcases polyEval_sound hP hyne hp with ⟨rp', hrp', hdp⟩
      rcases polyEval_sound hQ hyne hq with ⟨rq', hrq', hdq⟩
      rw [hrp] at hrp'; simp only [Option.some.injEq] at hrp'; subst hrp'
      rw [hrq] at hrq'; simp only [Option.some.injEq] at hrq'; subst hrq'
      have heq : ev x y rp.2.1 / ev x y rp.2.2 = ev x y rq.2.1 / ev x y rq.2.2 := by
        rw [← hdp.2.2, ← hdq.2.2]
      have hmul := (div_eq_div_iff hdp.1 hdq.1).mp heq
      simp only [ev, map_sub, map_mul] at hmul ⊢
      linarith
  exact agrees_of_poly_diff_zero hP hQ hrp hrq hF1 hF2

lemma part3 :
    ∃ T₀ : Triangle, ∀ (k l : ℕ) (P : Program k) (Q : Program l),
      P.isBranchFree → Q.isBranchFree →
      DefinedAndEqualOn P Q T₀ → ∀ T : Triangle, AgreesOn P Q T := by
  rcases exists_alg_indep_pair with ⟨x₀, y₀, hind⟩
  have hy₀ : y₀ ≠ 0 := by
    intro h
    have hX1 : ev x₀ y₀ (MvPolynomial.X 1) = 0 := by simp [ev, h]
    have hzero := hind (MvPolynomial.X 1) hX1
    exact MvPolynomial.X_ne_zero 1 hzero
  refine ⟨normTri x₀ y₀ hy₀, ?_⟩
  intro k l P Q hP hQ ⟨p, hp, hq⟩
  rcases polyEval_sound hP hy₀ hp with ⟨rp, hrp, hdp⟩
  rcases polyEval_sound hQ hy₀ hq with ⟨rq, hrq, hdq⟩
  have hF1 : rp.1 * rq.2.2 - rq.1 * rp.2.2 = 0 := by
    apply hind
    have heq : ev x₀ y₀ rp.1 / ev x₀ y₀ rp.2.2 = ev x₀ y₀ rq.1 / ev x₀ y₀ rq.2.2 := by
      rw [← hdp.2.1, ← hdq.2.1]
    have hmul := (div_eq_div_iff hdp.1 hdq.1).mp heq
    simp only [ev, map_sub, map_mul] at hmul ⊢
    linarith
  have hF2 : rp.2.1 * rq.2.2 - rq.2.1 * rp.2.2 = 0 := by
    apply hind
    have heq : ev x₀ y₀ rp.2.1 / ev x₀ y₀ rp.2.2 = ev x₀ y₀ rq.2.1 / ev x₀ y₀ rq.2.2 := by
      rw [← hdp.2.2, ← hdq.2.2]
    have hmul := (div_eq_div_iff hdp.1 hdq.1).mp heq
    simp only [ev, map_sub, map_mul] at hmul ⊢
    linarith
  exact agrees_of_poly_diff_zero hP hQ hrp hrq hF1 hF2

/-! Section 4: Counterexamples (Parts 1 and 4) -/

lemma evalSteps_noop {n : ℕ} (T : Triangle) (st : State) (m : ℕ)
    (h0 : st.pts[0]? = some T.a) (h1 : st.pts[1]? = some T.b)
    (hneq : T.a ≠ T.b) :
    ∃ ls, evalSteps T st (List.replicate m (Step.addLine (n := n) ⟨0, by omega⟩ ⟨1, by omega⟩)) =
      some { st with lines := st.lines ++ ls } := by
  induction m generalizing st with
  | zero => exact ⟨[], by simp [evalSteps]⟩
  | succ m ih =>
    simp only [List.replicate_succ, evalSteps]
    have hstep : evalStep T st (Step.addLine (n := n) ⟨0, by omega⟩ ⟨1, by omega⟩) =
        some { st with lines := st.lines ++ [(T.a, T.b)] } := by
      simp [evalStep, h0, h1, hneq]
    rw [hstep, Option.bind_some]
    rcases ih { st with lines := st.lines ++ [(T.a, T.b)] } h0 h1 with ⟨ls, hls⟩
    refine ⟨(T.a, T.b) :: ls, ?_⟩
    simpa [List.append_assoc] using hls

lemma evalSteps_append {n : ℕ} (T : Triangle) (st : State) (s1 s2 : List (Step n)) :
    evalSteps T st (s1 ++ s2) = (evalSteps T st s1).bind (fun st' => evalSteps T st' s2) := by
  induction s1 generalizing st with
  | nil => simp [evalSteps]
  | cons s ss ih =>
    simp only [List.cons_append, evalSteps]
    cases evalStep T st s with
    | none => rfl
    | some st' => exact ih st'

def progBF1 (k : ℕ) (hk : 3 ≤ k) : Program k where
  steps i :=
    if i.val = 0 then .addLine ⟨0, by omega⟩ ⟨1, by omega⟩
    else if i.val = 1 then .addCircle ⟨2, by omega⟩ ⟨0, by omega⟩
    else if i.val = 2 then .interLCOther ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
    else .addLine ⟨0, by omega⟩ ⟨1, by omega⟩
  out := ⟨3, by omega⟩

def progBF2 (l : ℕ) : Program l where
  steps _ := .addLine ⟨0, by omega⟩ ⟨1, by omega⟩
  out := ⟨1, by omega⟩

lemma progBF1_isBranchFree (k : ℕ) (hk : 3 ≤ k) : (progBF1 k hk).isBranchFree := by
  intro i
  unfold progBF1
  dsimp only
  split_ifs <;> trivial

lemma progBF2_isBranchFree (l : ℕ) : (progBF2 l).isBranchFree := by
  intro i
  trivial

lemma list_ofFn_progBF1 (k : ℕ) (hk : 3 ≤ k) :
    List.ofFn (progBF1 k hk).steps =
      [Step.addLine (n := k) ⟨0, by omega⟩ ⟨1, by omega⟩,
       Step.addCircle ⟨2, by omega⟩ ⟨0, by omega⟩,
       Step.interLCOther ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩] ++
      List.replicate (k - 3) (Step.addLine ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, progBF1]
    rcases lt_or_ge i 3 with hlt | hge
    · interval_cases i <;> simp
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      rw [if_neg h0, if_neg h1, if_neg h2, List.getElem_append_right (by simp; exact hge)]
      simp

lemma list_ofFn_progBF2 (l : ℕ) :
    List.ofFn (progBF2 l).steps =
      List.replicate l (Step.addLine ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [progBF2]

lemma eval_progBF1_normTri (k : ℕ) (hk : 3 ≤ k) (x y : ℝ) (hy : y ≠ 0) :
    eval (progBF1 k hk) (normTri x y hy) = some (2 * x, 0) := by
  unfold eval
  rw [list_ofFn_progBF1, evalSteps_append]
  have hneq1 : ((0 : ℝ), (0 : ℝ)) ≠ (1, 0) := by norm_num
  have hneq2 : (x, y) ≠ ((0 : ℝ), (0 : ℝ)) := by
    intro h
    exact hy (congrArg Prod.snd h)
  let T := normTri x y hy
  let st0 : State := initState T
  let st1 : State := ⟨[(0, 0), (1, 0), (x, y)], [((0, 0), (1, 0))], []⟩
  let st2 : State := ⟨[(0, 0), (1, 0), (x, y)], [((0, 0), (1, 0))], [((x, y), (0, 0))]⟩
  let st3 : State := ⟨[(0, 0), (1, 0), (x, y), (2 * x, 0)], [((0, 0), (1, 0))], [((x, y), (0, 0))]⟩
  have hs1 : evalStep (n := k) T st0 (Step.addLine ⟨0, by omega⟩ ⟨1, by omega⟩) = some st1 := by
    simp only [evalStep, st0, initState, T, normTri, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [if_pos hneq1]
    rfl
  have hs2 : evalStep (n := k) T st1 (Step.addCircle ⟨2, by omega⟩ ⟨0, by omega⟩) = some st2 := by
    simp only [evalStep, st1, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [if_pos hneq2]
    rfl
  have hs3 : evalStep (n := k) T st2 (Step.interLCOther ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) =
      some st3 := by
    simp only [evalStep, st2, List.getElem?_cons_zero]
    have hcond : ((1 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 ≠ 0 ∧
        onLine (0, 0) ((0, 0), (1, 0)) ∧ onCircle (0, 0) ((x, y), (0, 0)) := by
      refine ⟨by norm_num, ?_, ?_⟩
      · simp [onLine]
      · simp [onCircle, sqDist]
    rw [if_pos hcond]
    simp only [st3, Option.some.injEq, State.mk.injEq, List.cons_append, List.nil_append,
      List.cons.injEq, true_and, and_true]
    ext <;> ring
  have hpre : evalSteps T st0
      [Step.addLine (n := k) ⟨0, by omega⟩ ⟨1, by omega⟩,
       Step.addCircle ⟨2, by omega⟩ ⟨0, by omega⟩,
       Step.interLCOther ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩] = some st3 := by
    simp only [evalSteps, hs1, hs2, hs3, Option.bind_some]
  rw [show initState (normTri x y hy) = st0 from rfl, hpre, Option.bind_some]
  rcases evalSteps_noop (n := k) T st3 (k - 3) rfl rfl hneq1 with ⟨ls, hls⟩
  rw [hls]
  rfl

lemma eval_progBF2_normTri (l : ℕ) (x y : ℝ) (hy : y ≠ 0) :
    eval (progBF2 l) (normTri x y hy) = some (1, 0) := by
  unfold eval
  rw [list_ofFn_progBF2]
  have hneq1 : ((0 : ℝ), (0 : ℝ)) ≠ (1, 0) := by norm_num
  rcases evalSteps_noop (n := l) (normTri x y hy) (initState (normTri x y hy)) l
      rfl rfl hneq1 with ⟨ls, hls⟩
  rw [hls]
  rfl

lemma part1 :
    ∀ k l : ℕ, 3 ≤ k →
      ¬ ∃ m : ℕ, ∀ (P : Program k) (Q : Program l), P.isBranchFree → Q.isBranchFree →
        ∀ F : Fin m → Triangle,
          (∀ i j, i ≠ j → ¬ Similar (F i) (F j)) →
          (∀ i, DefinedAndEqualOn P Q (F i)) →
          ∀ T : Triangle, AgreesOn P Q T := by
  intro k l hk
  rintro ⟨m, hm⟩
  let F : Fin m → Triangle := fun i =>
    normTri (1 / 2) ((i.val : ℝ) + 1) (by positivity)
  have hnsim : ∀ i j : Fin m, i ≠ j → ¬ Similar (F i) (F j) := by
    intro i j hij hsim
    have hpos1 : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
    have heq := ((similar_normTri_iff hpos1 hpos2).mp hsim).2
    have hnat : i.val = j.val := by exact_mod_cast (add_right_cancel heq)
    exact hij (Fin.ext hnat)
  have hdef : ∀ i : Fin m, DefinedAndEqualOn (progBF1 k hk) (progBF2 l) (F i) := by
    intro i
    refine ⟨(1, 0), ?_, eval_progBF2_normTri l _ _ _⟩
    rw [eval_progBF1_normTri]
    norm_num
  have hag := hm (progBF1 k hk) (progBF2 l) (progBF1_isBranchFree k hk) (progBF2_isBranchFree l)
    F hnsim hdef (normTri 2 1 (by norm_num))
  have hbad := hag (4, 0) (1, 0)
    (by rw [eval_progBF1_normTri]; norm_num)
    (eval_progBF2_normTri l 2 1 (by norm_num))
  norm_num at hbad

def progBR1 (k : ℕ) (hk : 3 ≤ k) : Program k where
  steps i :=
    if i.val = 0 then .addLine ⟨0, by omega⟩ ⟨1, by omega⟩
    else if i.val = 1 then .addCircle ⟨0, by omega⟩ ⟨1, by omega⟩
    else if i.val = 2 then .interLC ⟨0, by omega⟩ ⟨0, by omega⟩ true
    else .addLine ⟨0, by omega⟩ ⟨1, by omega⟩
  out := ⟨3, by omega⟩

def progBR2 (l : ℕ) (hl : 3 ≤ l) : Program l where
  steps i :=
    if i.val = 0 then .addLine ⟨0, by omega⟩ ⟨1, by omega⟩
    else if i.val = 1 then .addCircle ⟨2, by omega⟩ ⟨1, by omega⟩
    else if i.val = 2 then .interLC ⟨0, by omega⟩ ⟨0, by omega⟩ true
    else .addLine ⟨0, by omega⟩ ⟨1, by omega⟩
  out := ⟨3, by omega⟩

lemma list_ofFn_progBR1 (k : ℕ) (hk : 3 ≤ k) :
    List.ofFn (progBR1 k hk).steps =
      [Step.addLine (n := k) ⟨0, by omega⟩ ⟨1, by omega⟩,
       Step.addCircle ⟨0, by omega⟩ ⟨1, by omega⟩,
       Step.interLC ⟨0, by omega⟩ ⟨0, by omega⟩ true] ++
      List.replicate (k - 3) (Step.addLine ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, progBR1]
    rcases lt_or_ge i 3 with hlt | hge
    · interval_cases i <;> simp
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      rw [if_neg h0, if_neg h1, if_neg h2, List.getElem_append_right (by simp; exact hge)]
      simp

lemma list_ofFn_progBR2 (l : ℕ) (hl : 3 ≤ l) :
    List.ofFn (progBR2 l hl).steps =
      [Step.addLine (n := l) ⟨0, by omega⟩ ⟨1, by omega⟩,
       Step.addCircle ⟨2, by omega⟩ ⟨1, by omega⟩,
       Step.interLC ⟨0, by omega⟩ ⟨0, by omega⟩ true] ++
      List.replicate (l - 3) (Step.addLine ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, progBR2]
    rcases lt_or_ge i 3 with hlt | hge
    · interval_cases i <;> simp
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      rw [if_neg h0, if_neg h1, if_neg h2, List.getElem_append_right (by simp; exact hge)]
      simp

lemma eval_progBR1_normTri (k : ℕ) (hk : 3 ≤ k) (x y : ℝ) (hy : y ≠ 0) :
    eval (progBR1 k hk) (normTri x y hy) = some (1, 0) := by
  unfold eval
  rw [list_ofFn_progBR1, evalSteps_append]
  have hneq1 : ((0 : ℝ), (0 : ℝ)) ≠ (1, 0) := by norm_num
  let T := normTri x y hy
  let st0 : State := initState T
  let st1 : State := ⟨[(0, 0), (1, 0), (x, y)], [((0, 0), (1, 0))], []⟩
  let st2 : State := ⟨[(0, 0), (1, 0), (x, y)], [((0, 0), (1, 0))], [((0, 0), (1, 0))]⟩
  let st3 : State := ⟨[(0, 0), (1, 0), (x, y), (1, 0)], [((0, 0), (1, 0))], [((0, 0), (1, 0))]⟩
  have hs1 : evalStep (n := k) T st0 (Step.addLine ⟨0, by omega⟩ ⟨1, by omega⟩) = some st1 := by
    simp only [evalStep, st0, initState, T, normTri, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [if_pos hneq1]
    rfl
  have hs2 : evalStep (n := k) T st1 (Step.addCircle ⟨0, by omega⟩ ⟨1, by omega⟩) = some st2 := by
    simp only [evalStep, st1, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [if_pos hneq1]
    rfl
  have hs3 : evalStep (n := k) T st2 (Step.interLC ⟨0, by omega⟩ ⟨0, by omega⟩ true) = some st3 := by
    simp only [evalStep, st2, List.getElem?_cons_zero, sqDist]
    split_ifs with h
    · simp only [st3, Option.some.injEq, State.mk.injEq, List.cons_append,
        List.nil_append, List.cons.injEq, true_and, and_true]
      norm_num
    · exfalso
      apply h
      norm_num
  have hpre : evalSteps T st0
      [Step.addLine (n := k) ⟨0, by omega⟩ ⟨1, by omega⟩,
       Step.addCircle ⟨0, by omega⟩ ⟨1, by omega⟩,
       Step.interLC ⟨0, by omega⟩ ⟨0, by omega⟩ true] = some st3 := by
    simp only [evalSteps, hs1, hs2, hs3, Option.bind_some]
  rw [show initState (normTri x y hy) = st0 from rfl, hpre, Option.bind_some]
  rcases evalSteps_noop (n := k) T st3 (k - 3) rfl rfl hneq1 with ⟨ls, hls⟩
  rw [hls]
  rfl

lemma eval_progBR2_normTri (l : ℕ) (hl : 3 ≤ l) (x y : ℝ) (hy : y ≠ 0) :
    eval (progBR2 l hl) (normTri x y hy) = some (x + |x - 1|, 0) := by
  unfold eval
  rw [list_ofFn_progBR2, evalSteps_append]
  have hneq1 : ((0 : ℝ), (0 : ℝ)) ≠ (1, 0) := by norm_num
  have hneq2 : (x, y) ≠ ((1 : ℝ), (0 : ℝ)) := by
    intro h
    exact hy (congrArg Prod.snd h)
  let T := normTri x y hy
  let st0 : State := initState T
  let st1 : State := ⟨[(0, 0), (1, 0), (x, y)], [((0, 0), (1, 0))], []⟩
  let st2 : State := ⟨[(0, 0), (1, 0), (x, y)], [((0, 0), (1, 0))], [((x, y), (1, 0))]⟩
  let st3 : State := ⟨[(0, 0), (1, 0), (x, y), (x + |x - 1|, 0)], [((0, 0), (1, 0))], [((x, y), (1, 0))]⟩
  have hs1 : evalStep (n := l) T st0 (Step.addLine ⟨0, by omega⟩ ⟨1, by omega⟩) = some st1 := by
    simp only [evalStep, st0, initState, T, normTri, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [if_pos hneq1]
    rfl
  have hs2 : evalStep (n := l) T st1 (Step.addCircle ⟨2, by omega⟩ ⟨1, by omega⟩) = some st2 := by
    simp only [evalStep, st1, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [if_pos hneq2]
    rfl
  have hs3 : evalStep (n := l) T st2 (Step.interLC ⟨0, by omega⟩ ⟨0, by omega⟩ true) = some st3 := by
    simp only [evalStep, st2, List.getElem?_cons_zero, sqDist]
    have hdisc : ((0 - x) * (1 - 0) + (0 - y) * (0 - 0)) ^ 2 -
        ((1 - 0) ^ 2 + (0 - 0) ^ 2) * (((0 - x) ^ 2 + (0 - y) ^ 2) - ((1 - x) ^ 2 + (0 - y) ^ 2)) =
        (x - 1) ^ 2 := by ring
    rw [hdisc]
    have hcond : ((1 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 ≠ 0 ∧ 0 ≤ (x - 1) ^ 2 :=
      ⟨by norm_num, sq_nonneg _⟩
    rw [if_pos hcond]
    simp only [st3, ↓reduceIte, Real.sqrt_sq_eq_abs, Option.some.injEq, State.mk.injEq,
      List.cons_append, List.nil_append, List.cons.injEq, true_and, and_true]
    ext <;> ring
  have hpre : evalSteps T st0
      [Step.addLine (n := l) ⟨0, by omega⟩ ⟨1, by omega⟩,
       Step.addCircle ⟨2, by omega⟩ ⟨1, by omega⟩,
       Step.interLC ⟨0, by omega⟩ ⟨0, by omega⟩ true] = some st3 := by
    simp only [evalSteps, hs1, hs2, hs3, Option.bind_some]
  rw [show initState (normTri x y hy) = st0 from rfl, hpre, Option.bind_some]
  rcases evalSteps_noop (n := l) T st3 (l - 3) rfl rfl hneq1 with ⟨ls, hls⟩
  rw [hls]
  rfl

lemma part4 :
    ∀ k l : ℕ, 3 ≤ k → 3 ≤ l →
      ¬ ∃ d : ℕ, ∀ (X Y : Finset ℝ),
        d ≤ X.card → d ≤ Y.card → (∀ y ∈ Y, 0 < y) →
        ∀ (P : Program k) (Q : Program l),
          (∀ x ∈ X, ∀ y ∈ Y, ∀ hy : y ≠ 0, DefinedAndEqualOn P Q (normTri x y hy)) →
          ∀ T : Triangle, AgreesOn P Q T := by
  intro k l hk hl
  rintro ⟨d, hd⟩
  let X : Finset ℝ := (Finset.range d).image (fun i : ℕ => -(i : ℝ))
  let Y : Finset ℝ := (Finset.range d).image (fun i : ℕ => (i : ℝ) + 1)
  have hXcard : X.card = d := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range d
    · intro i j h
      exact Nat.cast_injective (neg_injective h)
  have hYcard : Y.card = d := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range d
    · intro i j h
      exact Nat.cast_injective (add_right_cancel h)
  have hYpos : ∀ y ∈ Y, 0 < y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    positivity
  have hgrid : ∀ x ∈ X, ∀ y ∈ Y, ∀ hy : y ≠ 0,
      DefinedAndEqualOn (progBR1 k hk) (progBR2 l hl) (normTri x y hy) := by
    intro x hx y _ hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    refine ⟨(1, 0), eval_progBR1_normTri k hk _ _ hy, ?_⟩
    rw [eval_progBR2_normTri]
    have hle : -(i : ℝ) - 1 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [abs_of_nonpos hle]
    congr 1
    ext <;> ring
  have hag := hd X Y (by omega) (by omega) hYpos (progBR1 k hk) (progBR2 l hl) hgrid
    (normTri 2 1 (by norm_num))
  have hbad := hag (1, 0) (3, 0)
    (eval_progBR1_normTri k hk 2 1 (by norm_num))
    (by
      rw [eval_progBR2_normTri]
      norm_num)
  norm_num at hbad

/-! Section 5: Specially designed finite test sets (Part 5) -/

instance instFiniteStep (n : ℕ) : Finite (Step n) := by
  let f : Step n →
      (Fin (n + 3) × Fin (n + 3)) ⊕
      (Fin (n + 3) × Fin (n + 3)) ⊕
      (Fin n × Fin n) ⊕
      (Fin n × Fin n × Fin (n + 3)) ⊕
      (Fin n × Fin n × Fin (n + 3)) ⊕
      (Fin n × Fin n × Bool) ⊕
      (Fin n × Fin n × Bool)
    | .addLine i j => Sum.inl (i, j)
    | .addCircle i j => Sum.inr (Sum.inl (i, j))
    | .interLL l1 l2 => Sum.inr (Sum.inr (Sum.inl (l1, l2)))
    | .interLCOther l c idx => Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, c, idx))))
    | .interCCOther c1 c2 idx => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c1, c2, idx)))))
    | .interLC l c b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, c, b))))))
    | .interCC c1 c2 b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c1, c2, b))))))
  refine Finite.of_injective f ?_
  intro a b h
  cases a <;> cases b <;> simp_all [f]

instance instFiniteProgram (k : ℕ) : Finite (Program k) := by
  refine Finite.of_injective (fun P : Program k => (P.steps, P.out)) ?_
  intro P Q h
  cases P; cases Q
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

lemma part5 :
    ∀ k l : ℕ, ∃ (m : ℕ) (F : Fin m → Triangle),
      (∀ i j, i ≠ j → ¬ Similar (F i) (F j)) ∧
      ∀ k' ≤ k, ∀ l' ≤ l, ∀ (P : Program k') (Q : Program l'),
        ((∀ i, eval P (F i) = eval Q (F i)) → ∀ T : Triangle, eval P T = eval Q T) ∧
        ((∀ i, AgreesOn P Q (F i)) → ∀ T : Triangle, AgreesOn P Q T) := by
  classical
  intro k l
  let ProgLe (n : ℕ) := Σ n' : Fin (n + 1), Program n'.val
  let Pair := ProgLe k × ProgLe l
  let _ : Fintype (Pair ⊕ Pair) := Fintype.ofFinite (Pair ⊕ Pair)
  let PosCoord := {z : ℝ × ℝ // 0 < z.2}
  let witness : Pair ⊕ Pair → Finset PosCoord
    | Sum.inl (⟨_, P⟩, ⟨_, Q⟩) =>
      if h : ∃ T : Triangle, eval P T ≠ eval Q T then
        let T := Classical.choose h
        {⟨(normX T, normY T), normY_pos T⟩}
      else ∅
    | Sum.inr (⟨_, P⟩, ⟨_, Q⟩) =>
      if h : ∃ T : Triangle, ¬ AgreesOn P Q T then
        let T := Classical.choose h
        {⟨(normX T, normY T), normY_pos T⟩}
      else ∅
  let S : Finset PosCoord := Finset.univ.biUnion witness
  let e : Fin S.card ≃ S := S.equivFin.symm
  let F : Fin S.card → Triangle := fun i =>
    normTri (e i).1.1.1 (e i).1.1.2 (ne_of_gt (e i).1.2)
  refine ⟨S.card, F, ?_, ?_⟩
  · intro i j hij hsim
    have heq := (similar_normTri_iff (e i).1.2 (e j).1.2).mp hsim
    apply hij
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext heq.1 heq.2
  · intro k' hk' l' hl' P Q
    let pP : ProgLe k := ⟨⟨k', Nat.lt_succ_of_le hk'⟩, P⟩
    let pQ : ProgLe l := ⟨⟨l', Nat.lt_succ_of_le hl'⟩, Q⟩
    constructor
    · intro hF
      by_contra hnot
      push Not at hnot
      have hmem : (⟨(normX (Classical.choose hnot), normY (Classical.choose hnot)),
          normY_pos (Classical.choose hnot)⟩ : PosCoord) ∈ S := by
        apply Finset.mem_biUnion.mpr
        refine ⟨Sum.inl (pP, pQ), Finset.mem_univ _, ?_⟩
        simp only [witness, pP, pQ, hnot, ↓reduceDIte, Finset.mem_singleton]
      let i : Fin S.card := e.symm ⟨_, hmem⟩
      have hFi : F i = canon (Classical.choose hnot) := by
        simp [F, i, canon]
      have hne : eval P (canon (Classical.choose hnot)) ≠ eval Q (canon (Classical.choose hnot)) := by
        intro heq
        exact Classical.choose_spec hnot ((eval_eq_iff_canon P Q _).mpr heq)
      exact hne (hFi ▸ hF i)
    · intro hF
      by_contra hnot
      push Not at hnot
      have hmem : (⟨(normX (Classical.choose hnot), normY (Classical.choose hnot)),
          normY_pos (Classical.choose hnot)⟩ : PosCoord) ∈ S := by
        apply Finset.mem_biUnion.mpr
        refine ⟨Sum.inr (pP, pQ), Finset.mem_univ _, ?_⟩
        simp only [witness, pP, pQ, hnot, ↓reduceDIte, Finset.mem_singleton]
      let i : Fin S.card := e.symm ⟨_, hmem⟩
      have hFi : F i = canon (Classical.choose hnot) := by
        simp [F, i, canon]
      have hne : ¬ AgreesOn P Q (canon (Classical.choose hnot)) := by
        rw [← agreesOn_iff_canon]
        exact Classical.choose_spec hnot
      exact hne (hFi ▸ hF i)

end OMA.P_mo_331760_c3

theorem OMA.solution : type_of% @OMA.S_mo_331760_c3.main :=
  ⟨OMA.P_mo_331760_c3.part1,
   OMA.P_mo_331760_c3.part2,
   OMA.P_mo_331760_c3.part3,
   OMA.P_mo_331760_c3.part4,
   OMA.P_mo_331760_c3.part5⟩
