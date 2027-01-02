import OMAStatements.S_mo_165782_c3

open OMA.S_mo_165782_c3

namespace OMA.P_mo_165782_c3

lemma pairwise_lt_nodup {l : List ℕ} (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp (fun hlt => ne_of_lt hlt)

lemma list_eq_of_pairwise_lt {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  have hperm : l₁.Perm l₂ :=
    (List.perm_ext_iff_of_nodup (pairwise_lt_nodup h₁) (pairwise_lt_nodup h₂)).2 hmem
  exact hperm.eq_of_pairwise (fun _ _ _ _ hlt hgt => (lt_asymm hlt hgt).elim) h₁ h₂

lemma pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) :=
  List.pairwise_lt_range

lemma pairwise_lt_map {α : Type*} {r : α → α → Prop} {l : List α} {f : α → ℕ}
    (hl : l.Pairwise r) (hf : ∀ a ∈ l, ∀ b ∈ l, r a b → f a < f b) :
    (l.map f).Pairwise (· < ·) := by
  induction hl with
  | nil => simp
  | cons h1 h2 ih =>
    rename_i a as
    simp only [List.map_cons, List.pairwise_cons, List.mem_map]
    refine ⟨?_, ih (fun x hx y hy hxy => hf x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hf a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) (h1 b hb)

def toFinsetLine (N : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < N) : Finset (Fin N) :=
  (l.pmap (fun x hx => (⟨x, hx⟩ : Fin N)) hl).toFinset

lemma mem_toFinsetLine {N : ℕ} {l : List ℕ} {hl : ∀ x ∈ l, x < N} {v : Fin N} :
    v ∈ toFinsetLine N l hl ↔ v.val ∈ l := by
  simp only [toFinsetLine, List.mem_toFinset, List.mem_pmap]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hv; exact ⟨v.val, hv, rfl⟩

lemma card_toFinsetLine {N : ℕ} {l : List ℕ} {hl : ∀ x ∈ l, x < N} (hnd : l.Nodup) :
    (toFinsetLine N l hl).card = l.length := by
  have hnd' : (l.pmap (fun x hx => (⟨x, hx⟩ : Fin N)) hl).Nodup :=
    List.Nodup.pmap (fun _ _ _ _ h => congrArg Fin.val h) hnd
  rw [toFinsetLine, List.toFinset_card_of_nodup hnd', List.length_pmap]

lemma filter_finRange_toFinsetLine {N : ℕ} {l : List ℕ} {hl : ∀ x ∈ l, x < N}
    (hsort : l.Pairwise (· < ·)) :
    ((List.finRange N).filter fun v => decide (v ∈ toFinsetLine N l hl)).map Fin.val = l := by
  refine list_eq_of_pairwise_lt ?_ hsort ?_
  · have hfr' : (List.finRange N).Pairwise (fun a b : Fin N => a.val < b.val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa using hij
    have hflt := hfr'.filter (fun v => decide (v ∈ toFinsetLine N l hl))
    exact pairwise_lt_map (f := Fin.val) hflt (fun _ _ _ _ h => h)
  · intro x
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and,
      mem_toFinsetLine]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hx; exact ⟨⟨x, hl x hx⟩, hx, rfl⟩

lemma encode_line_eq {N : ℕ} {l : List ℕ} {hl : ∀ x ∈ l, x < N}
    (hsort : l.Pairwise (· < ·)) :
    ((List.finRange N).filter fun v => decide (v ∈ toFinsetLine N l hl)).flatMap (fun v => unary v.val) =
      l.flatMap unary := by
  have h1 := filter_finRange_toFinsetLine (hl := hl) hsort
  calc ((List.finRange N).filter fun v => decide (v ∈ toFinsetLine N l hl)).flatMap (fun v => unary v.val)
      = (((List.finRange N).filter fun v => decide (v ∈ toFinsetLine N l hl)).map Fin.val).flatMap unary := by
          rw [List.flatMap_map]
    _ = l.flatMap unary := by rw [h1]

lemma toFinsetLine_inj {N : ℕ} {l₁ l₂ : List ℕ}
    {hl₁ : ∀ x ∈ l₁, x < N} {hl₂ : ∀ x ∈ l₂, x < N}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) :
    toFinsetLine N l₁ hl₁ = toFinsetLine N l₂ hl₂ ↔ l₁ = l₂ := by
  constructor
  · intro heq
    apply list_eq_of_pairwise_lt h₁ h₂
    intro x
    constructor
    · intro hx
      have hmem : (⟨x, hl₁ x hx⟩ : Fin N) ∈ toFinsetLine N l₁ hl₁ := mem_toFinsetLine.2 hx
      rw [heq] at hmem
      exact mem_toFinsetLine.1 hmem
    · intro hx
      have hmem : (⟨x, hl₂ x hx⟩ : Fin N) ∈ toFinsetLine N l₂ hl₂ := mem_toFinsetLine.2 hx
      rw [← heq] at hmem
      exact mem_toFinsetLine.1 hmem
  · rintro rfl; rfl

lemma card_inter_toFinsetLine_le_one {N : ℕ} {l₁ l₂ : List ℕ}
    {hl₁ : ∀ x ∈ l₁, x < N} {hl₂ : ∀ x ∈ l₂, x < N}
    (h : ∀ x ∈ l₁, ∀ y ∈ l₁, x ∈ l₂ → y ∈ l₂ → x = y) :
    (toFinsetLine N l₁ hl₁ ∩ toFinsetLine N l₂ hl₂).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_inter, mem_toFinsetLine, mem_toFinsetLine] at ha hb
  exact Fin.ext (h a.val ha.1 b.val hb.1 ha.2 hb.2)

/-!  Section 1: The zero-proper-hyperplane gadget B_r -/

def bSize (r : ℕ) : ℕ := 1 + (r - 1) * (r * r)

def gridPt (r k i j : ℕ) : ℕ := 1 + k * (r * r) + i * r + j

def phiCol (r i j : ℕ) : ℕ := if i = 0 then (j + 1) % r else j

def bRows (r k : ℕ) : List (List ℕ) :=
  (List.range r).map fun i => (List.range r).map fun j => gridPt r k i j

def bCols (r k : ℕ) : List (List ℕ) :=
  (List.range r).map fun j => (List.range r).map fun i => gridPt r k i j

def bDiag0 (r k : ℕ) : List ℕ :=
  (List.range r).map fun i => gridPt r k i i

def bDiag1 (r k : ℕ) : List ℕ :=
  (List.range r).map fun i => gridPt r k i ((i + 1) % r)

def bLayerLines (r k : ℕ) : List (List ℕ) :=
  bRows r k ++ bCols r k ++ [bDiag0 r k, bDiag1 r k]

def bPillar (r i j : ℕ) : List ℕ :=
  0 :: (List.range (r - 1)).map fun k =>
    if k = 1 then gridPt r k i (phiCol r i j) else gridPt r k i j

def bPillars (r : ℕ) : List (List ℕ) :=
  (List.range r).flatMap fun i => (List.range r).map fun j => bPillar r i j

def bLines (r : ℕ) : List (List ℕ) :=
  ((List.range (r - 1)).flatMap (bLayerLines r)) ++ bPillars r

lemma gridPt_lt_bSize {r k i j : ℕ} (hk : k < r - 1) (hi : i < r) (hj : j < r) :
    gridPt r k i j < bSize r := by
  unfold gridPt bSize
  have h1 : i * r + j < r * r := by
    have : (i + 1) * r ≤ r * r := Nat.mul_le_mul_right r hi
    linarith
  have h2 : (k + 1) * (r * r) ≤ (r - 1) * (r * r) := Nat.mul_le_mul_right (r * r) hk
  linarith

lemma gridPt_inj {r k₁ i₁ j₁ k₂ i₂ j₂ : ℕ}
    (hi₁ : i₁ < r) (hj₁ : j₁ < r) (hi₂ : i₂ < r) (hj₂ : j₂ < r)
    (heq : gridPt r k₁ i₁ j₁ = gridPt r k₂ i₂ j₂) :
    k₁ = k₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
  unfold gridPt at heq
  have hsub : k₁ * (r * r) + (i₁ * r + j₁) = k₂ * (r * r) + (i₂ * r + j₂) := by omega
  have hb₁ : i₁ * r + j₁ < r * r := by
    have : (i₁ + 1) * r ≤ r * r := Nat.mul_le_mul_right r hi₁
    linarith
  have hb₂ : i₂ * r + j₂ < r * r := by
    have : (i₂ + 1) * r ≤ r * r := Nat.mul_le_mul_right r hi₂
    linarith
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ + 1) * (r * r) ≤ k₂ * (r * r) := Nat.mul_le_mul_right (r * r) hlt
      nlinarith
    · have : (k₂ + 1) * (r * r) ≤ k₁ * (r * r) := Nat.mul_le_mul_right (r * r) hgt
      nlinarith
  subst hk
  have hij : i₁ * r + j₁ = i₂ * r + j₂ := by omega
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁ + 1) * r ≤ i₂ * r := Nat.mul_le_mul_right r hlt
      linarith
    · have : (i₂ + 1) * r ≤ i₁ * r := Nat.mul_le_mul_right r hgt
      linarith
  subst hi
  exact ⟨rfl, rfl, by omega⟩

lemma phiCol_lt {r i j : ℕ} (hr : 0 < r) (hj : j < r) : phiCol r i j < r := by
  unfold phiCol
  split_ifs
  · exact Nat.mod_lt _ hr
  · exact hj

lemma phiCol_inj {r i j₁ j₂ : ℕ} (hj₁ : j₁ < r) (hj₂ : j₂ < r)
    (heq : phiCol r i j₁ = phiCol r i j₂) : j₁ = j₂ := by
  unfold phiCol at heq
  split_ifs at heq with h
  · have h1 : (j₁ + 1) % r = if j₁ + 1 < r then j₁ + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : j₁ + 1 = r := by omega
        rw [this, Nat.mod_self]
    have h2 : (j₂ + 1) % r = if j₂ + 1 < r then j₂ + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : j₂ + 1 = r := by omega
        rw [this, Nat.mod_self]
    rw [h1, h2] at heq
    split_ifs at heq <;> omega
  · exact heq

lemma gridPt_lt_of_k_lt {r k₁ i₁ j₁ k₂ i₂ j₂ : ℕ}
    (hk : k₁ < k₂) (hi₁ : i₁ < r) (hj₁ : j₁ < r) :
    gridPt r k₁ i₁ j₁ < gridPt r k₂ i₂ j₂ := by
  unfold gridPt
  have h1 : i₁ * r + j₁ < r * r := by
    have : (i₁ + 1) * r ≤ r * r := Nat.mul_le_mul_right r hi₁
    linarith
  have h2 : (k₁ + 1) * (r * r) ≤ k₂ * (r * r) := Nat.mul_le_mul_right (r * r) hk
  nlinarith

lemma gridPt_lt_of_i_lt {r k i₁ j₁ i₂ j₂ : ℕ} (hi : i₁ < i₂) (hj₁ : j₁ < r) :
    gridPt r k i₁ j₁ < gridPt r k i₂ j₂ := by
  unfold gridPt
  have : (i₁ + 1) * r ≤ i₂ * r := Nat.mul_le_mul_right r hi
  linarith

lemma bLines_props {r : ℕ} (hr : 4 ≤ r) :
    ∀ l ∈ bLines r, l.length = r ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < bSize r := by
  intro l hl
  unfold bLines at hl
  rw [List.mem_append] at hl
  rcases hl with hl | hl
  · rw [List.mem_flatMap] at hl
    rcases hl with ⟨k, hk, hl⟩
    rw [List.mem_range] at hk
    unfold bLayerLines at hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (hl | hl) | rfl | rfl
    · unfold bRows at hl
      rw [List.mem_map] at hl
      rcases hl with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      refine ⟨by simp, ?_, ?_⟩
      · exact pairwise_lt_map (pairwise_lt_range r) (fun a _ b _ hab => by unfold gridPt; omega)
      · intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨j, hj, rfl⟩
        exact gridPt_lt_bSize hk hi (List.mem_range.1 hj)
    · unfold bCols at hl
      rw [List.mem_map] at hl
      rcases hl with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      refine ⟨by simp, ?_, ?_⟩
      · exact pairwise_lt_map (pairwise_lt_range r)
          (fun a _ b _ hab => gridPt_lt_of_i_lt hab hj)
      · intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨i, hi, rfl⟩
        exact gridPt_lt_bSize hk (List.mem_range.1 hi) hj
    · refine ⟨by simp [bDiag0], ?_, ?_⟩
      · exact pairwise_lt_map (pairwise_lt_range r)
          (fun a ha b _ hab => gridPt_lt_of_i_lt hab (List.mem_range.1 ha))
      · intro x hx
        rw [bDiag0, List.mem_map] at hx
        rcases hx with ⟨i, hi, rfl⟩
        exact gridPt_lt_bSize hk (List.mem_range.1 hi) (List.mem_range.1 hi)
    · refine ⟨by simp [bDiag1], ?_, ?_⟩
      · exact pairwise_lt_map (pairwise_lt_range r)
          (fun a _ b _ hab => gridPt_lt_of_i_lt hab (Nat.mod_lt _ (by omega)))
      · intro x hx
        rw [bDiag1, List.mem_map] at hx
        rcases hx with ⟨i, hi, rfl⟩
        exact gridPt_lt_bSize hk (List.mem_range.1 hi) (Nat.mod_lt _ (by omega))
  · unfold bPillars at hl
    rw [List.mem_flatMap] at hl
    rcases hl with ⟨i, hi, hl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hi hj
    refine ⟨by simp [bPillar]; omega, ?_, ?_⟩
    · unfold bPillar
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨k, _, rfl⟩
        split_ifs <;> (unfold gridPt; omega)
      · exact pairwise_lt_map (pairwise_lt_range (r - 1)) fun k₁ _ k₂ _ hlt => by
          split_ifs
          · exact gridPt_lt_of_k_lt hlt hi (phiCol_lt (by omega) hj)
          · exact gridPt_lt_of_k_lt hlt hi (phiCol_lt (by omega) hj)
          · exact gridPt_lt_of_k_lt hlt hi hj
          · exact gridPt_lt_of_k_lt hlt hi hj
    · intro x hx
      unfold bPillar at hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · unfold bSize; omega
      · rw [List.mem_map] at hx
        rcases hx with ⟨k, hk, rfl⟩
        rw [List.mem_range] at hk
        split_ifs
        · exact gridPt_lt_bSize hk hi (phiCol_lt (by omega) hj)
        · exact gridPt_lt_bSize hk hi hj

lemma bLines_nodup {r : ℕ} (hr : 4 ≤ r) : (bLines r).Nodup := by
  unfold bLines
  apply List.Nodup.append
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [List.mem_range] at hk
      unfold bLayerLines
      apply List.Nodup.append
      · apply List.Nodup.append
        · exact (List.nodup_range).map fun i₁ i₂ h => by
            have := congrArg (fun l => l[0]?) h
            simp only [List.getElem?_map, List.getElem?_range (show 0 < r by omega),
              Option.map_some, Option.some.injEq] at this
            unfold gridPt at this; nlinarith
        · exact (List.nodup_range).map fun j₁ j₂ h => by
            have := congrArg (fun l => l[0]?) h
            simp only [List.getElem?_map, List.getElem?_range (show 0 < r by omega),
              Option.map_some, Option.some.injEq] at this
            unfold gridPt at this; omega
        · intro l hl₁ hl₂
          rw [bRows, List.mem_map] at hl₁
          rw [bCols, List.mem_map] at hl₂
          rcases hl₁ with ⟨i, hi, rfl⟩
          rcases hl₂ with ⟨j, hj, heq⟩
          have h0 := congrArg (fun l => l[0]?) heq
          have h1 := congrArg (fun l => l[1]?) heq
          simp only [List.getElem?_map, List.getElem?_range (show 0 < r by omega),
            List.getElem?_range (show 1 < r by omega), Option.map_some, Option.some.injEq] at h0 h1
          unfold gridPt at h0 h1; omega
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_singleton _⟩
        intro heq
        rw [List.mem_singleton] at heq
        have h0 := congrArg (fun l => l[0]?) heq
        simp only [bDiag0, bDiag1, List.getElem?_map, List.getElem?_range (show 0 < r by omega),
          Option.map_some, Option.some.injEq] at h0
        have hmod : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
        unfold gridPt at h0; simp only [hmod] at h0; omega
      · intro l hl₁ hl₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl₂
        rw [List.mem_append] at hl₁
        rcases hl₁ with hl₁ | hl₁
        · rw [bRows, List.mem_map] at hl₁
          rcases hl₁ with ⟨i, hi, rfl⟩
          rcases hl₂ with heq | heq
          · have h0 := congrArg (fun l => l[0]?) heq
            have h1 := congrArg (fun l => l[1]?) heq
            simp only [bDiag0, List.getElem?_map, List.getElem?_range (show 0 < r by omega),
              List.getElem?_range (show 1 < r by omega), Option.map_some, Option.some.injEq] at h0 h1
            unfold gridPt at h0 h1; omega
          · have h0 := congrArg (fun l => l[0]?) heq
            have h1 := congrArg (fun l => l[1]?) heq
            simp only [bDiag1, List.getElem?_map, List.getElem?_range (show 0 < r by omega),
              List.getElem?_range (show 1 < r by omega), Option.map_some, Option.some.injEq] at h0 h1
            have hm1 : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : 2 % r = 2 := Nat.mod_eq_of_lt (by omega)
            unfold gridPt at h0 h1; simp only [hm1, hm2] at h0 h1; omega
        · rw [bCols, List.mem_map] at hl₁
          rcases hl₁ with ⟨j, hj, rfl⟩
          rcases hl₂ with heq | heq
          · have h0 := congrArg (fun l => l[0]?) heq
            have h1 := congrArg (fun l => l[1]?) heq
            simp only [bDiag0, List.getElem?_map, List.getElem?_range (show 0 < r by omega),
              List.getElem?_range (show 1 < r by omega), Option.map_some, Option.some.injEq] at h0 h1
            unfold gridPt at h0 h1; omega
          · have h0 := congrArg (fun l => l[0]?) heq
            have h1 := congrArg (fun l => l[1]?) heq
            simp only [bDiag1, List.getElem?_map, List.getElem?_range (show 0 < r by omega),
              List.getElem?_range (show 1 < r by omega), Option.map_some, Option.some.injEq] at h0 h1
            have hm1 : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : 2 % r = 2 := Nat.mod_eq_of_lt (by omega)
            unfold gridPt at h0 h1; simp only [hm1, hm2] at h0 h1; omega
    · refine List.nodup_range.imp_of_mem ?_
      intro k₁ k₂ hk₁ hk₂ hne
      intro l hl₁ hl₂
      have hlayer : ∀ k, k < r - 1 → ∀ l ∈ bLayerLines r k, ∀ x ∈ l,
          ∃ i < r, ∃ j < r, x = gridPt r k i j := by
        intro k _ l hl x hx
        unfold bLayerLines at hl
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with (hl | hl) | rfl | rfl
        · rw [bRows, List.mem_map] at hl; rcases hl with ⟨i, hi, rfl⟩
          rw [List.mem_map] at hx; rcases hx with ⟨j, hj, rfl⟩
          exact ⟨i, List.mem_range.1 hi, j, List.mem_range.1 hj, rfl⟩
        · rw [bCols, List.mem_map] at hl; rcases hl with ⟨j, hj, rfl⟩
          rw [List.mem_map] at hx; rcases hx with ⟨i, hi, rfl⟩
          exact ⟨i, List.mem_range.1 hi, j, List.mem_range.1 hj, rfl⟩
        · rw [bDiag0, List.mem_map] at hx; rcases hx with ⟨i, hi, rfl⟩
          exact ⟨i, List.mem_range.1 hi, i, List.mem_range.1 hi, rfl⟩
        · rw [bDiag1, List.mem_map] at hx; rcases hx with ⟨i, hi, rfl⟩
          exact ⟨i, List.mem_range.1 hi, (i + 1) % r, Nat.mod_lt _ (by omega), rfl⟩
      have hlen : l.length = r := (bLines_props hr l (by
        unfold bLines; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨k₁, hk₁, hl₁⟩))).1
      have hne_l : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne_l
      obtain ⟨i₁, hi₁, j₁, hj₁, hx₁⟩ := hlayer k₁ (List.mem_range.1 hk₁) l hl₁ x hx
      obtain ⟨i₂, hi₂, j₂, hj₂, hx₂⟩ := hlayer k₂ (List.mem_range.1 hk₂) l hl₂ x hx
      have := gridPt_inj hi₁ hj₁ hi₂ hj₂ (hx₁.symm.trans hx₂)
      exact hne this.1
  · unfold bPillars
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i hi
      exact (List.nodup_range).map fun j₁ j₂ h => by
        have h1 := congrArg (fun l => l[1]?) h
        simp only [bPillar, List.getElem?_cons_succ, List.getElem?_map,
          List.getElem?_range (show 0 < r - 1 by omega), Option.map_some, Option.some.injEq] at h1
        have h01 : ¬ (0 = 1) := by decide
        simp only [h01, ↓reduceIte] at h1
        unfold gridPt at h1; omega
    · refine List.nodup_range.imp_of_mem ?_
      intro i₁ i₂ hi₁ hi₂ hne
      intro l hl₁ hl₂
      rw [List.mem_map] at hl₁ hl₂
      rcases hl₁ with ⟨j₁, hj₁, rfl⟩
      rcases hl₂ with ⟨j₂, hj₂, heq⟩
      have h1 := congrArg (fun l => l[1]?) heq
      simp only [bPillar, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_range (show 0 < r - 1 by omega), Option.map_some, Option.some.injEq] at h1
      have h01 : ¬ (0 = 1) := by decide
      simp only [h01, ↓reduceIte] at h1
      have := gridPt_inj (List.mem_range.1 hi₁) (List.mem_range.1 hj₁)
        (List.mem_range.1 hi₂) (List.mem_range.1 hj₂) h1.symm
      exact hne this.2.1
  · intro l hl₁ hl₂
    rw [List.mem_flatMap] at hl₁
    rcases hl₁ with ⟨k, hk, hl₁⟩
    unfold bPillars at hl₂
    rw [List.mem_flatMap] at hl₂
    rcases hl₂ with ⟨i, _, hl₂⟩
    rw [List.mem_map] at hl₂
    rcases hl₂ with ⟨j, _, rfl⟩
    have h0 : 0 ∈ bPillar r i j := List.mem_cons_self ..
    unfold bLayerLines at hl₁
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl₁
    rcases hl₁ with (hl₁ | hl₁) | heq | heq
    · rw [bRows, List.mem_map] at hl₁; rcases hl₁ with ⟨i', _, heq⟩
      rw [← heq, List.mem_map] at h0; rcases h0 with ⟨_, _, h0⟩; unfold gridPt at h0; omega
    · rw [bCols, List.mem_map] at hl₁; rcases hl₁ with ⟨j', _, heq⟩
      rw [← heq, List.mem_map] at h0; rcases h0 with ⟨_, _, h0⟩; unfold gridPt at h0; omega
    · rw [heq, bDiag0, List.mem_map] at h0; rcases h0 with ⟨_, _, h0⟩; unfold gridPt at h0; omega
    · rw [heq, bDiag1, List.mem_map] at h0; rcases h0 with ⟨_, _, h0⟩; unfold gridPt at h0; omega

lemma bLines_linear {r : ℕ} (hr : 4 ≤ r) :
    ∀ l₁ ∈ bLines r, ∀ l₂ ∈ bLines r, ∀ x ∈ l₁, ∀ y ∈ l₁, x ∈ l₂ → y ∈ l₂ → x ≠ y → l₁ = l₂ := by
  have hlayer_mem : ∀ k < r - 1, ∀ l ∈ bLayerLines r k, ∀ x ∈ l,
      ∃ i < r, ∃ j < r, x = gridPt r k i j := by
    intro k _ l hl x hx
    unfold bLayerLines at hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (hl | hl) | rfl | rfl
    · rw [bRows, List.mem_map] at hl; rcases hl with ⟨i, hi, rfl⟩
      rw [List.mem_map] at hx; rcases hx with ⟨j, hj, rfl⟩
      exact ⟨i, List.mem_range.1 hi, j, List.mem_range.1 hj, rfl⟩
    · rw [bCols, List.mem_map] at hl; rcases hl with ⟨j, hj, rfl⟩
      rw [List.mem_map] at hx; rcases hx with ⟨i, hi, rfl⟩
      exact ⟨i, List.mem_range.1 hi, j, List.mem_range.1 hj, rfl⟩
    · rw [bDiag0, List.mem_map] at hx; rcases hx with ⟨i, hi, rfl⟩
      exact ⟨i, List.mem_range.1 hi, i, List.mem_range.1 hi, rfl⟩
    · rw [bDiag1, List.mem_map] at hx; rcases hx with ⟨i, hi, rfl⟩
      exact ⟨i, List.mem_range.1 hi, (i + 1) % r, Nat.mod_lt _ (by omega), rfl⟩
  have hlayer_no0 : ∀ k < r - 1, ∀ l ∈ bLayerLines r k, 0 ∉ l := by
    intro k hk l hl h0
    obtain ⟨_, _, _, _, hx⟩ := hlayer_mem k hk l hl 0 h0
    unfold gridPt at hx; omega
  have hpillar_uniq : ∀ i₁ < r, ∀ j₁ < r, ∀ i₂ < r, ∀ j₂ < r, ∀ x, x ≠ 0 →
      x ∈ bPillar r i₁ j₁ → x ∈ bPillar r i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ x hx0 hx₁ hx₂
    unfold bPillar at hx₁ hx₂
    simp only [List.mem_cons, List.mem_map, List.mem_range, hx0, false_or] at hx₁ hx₂
    rcases hx₁ with ⟨k₁, hk₁, rfl⟩
    rcases hx₂ with ⟨k₂, hk₂, heq⟩
    split_ifs at heq with h1 h2
    · have ⟨_, hi, hj⟩ := gridPt_inj hi₂ (phiCol_lt (by omega) hj₂) hi₁ (phiCol_lt (by omega) hj₁) heq
      subst hi
      exact ⟨rfl, (phiCol_inj hj₂ hj₁ hj).symm⟩
    · have ⟨hk, _, _⟩ := gridPt_inj hi₂ (phiCol_lt (by omega) hj₂) hi₁ hj₁ heq
      omega
    · have ⟨hk, _, _⟩ := gridPt_inj hi₂ hj₂ hi₁ (phiCol_lt (by omega) hj₁) heq
      omega
    · have ⟨_, hi, hj⟩ := gridPt_inj hi₂ hj₂ hi₁ hj₁ heq
      exact ⟨hi.symm, hj.symm⟩
  have hpillar_diff_k : ∀ i < r, ∀ j < r, ∀ k < r - 1, ∀ i₁ < r, ∀ j₁ < r, ∀ i₂ < r, ∀ j₂ < r,
      gridPt r k i₁ j₁ ∈ bPillar r i j → gridPt r k i₂ j₂ ∈ bPillar r i j →
      gridPt r k i₁ j₁ = gridPt r k i₂ j₂ := by
    intro i hi j hj k hk i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h1 h2
    unfold bPillar at h1 h2
    simp only [List.mem_cons, List.mem_map, List.mem_range] at h1 h2
    have hne0 : ∀ a b, gridPt r k a b ≠ 0 := fun a b => by unfold gridPt; omega
    rcases h1 with h0 | ⟨k₁, _, heq1⟩
    · exact (hne0 i₁ j₁ h0).elim
    rcases h2 with h0 | ⟨k₂, _, heq2⟩
    · exact (hne0 i₂ j₂ h0).elim
    have hk1 : k₁ = k := by
      split_ifs at heq1
      · exact (gridPt_inj hi (phiCol_lt (by omega) hj) hi₁ hj₁ heq1).1
      · exact (gridPt_inj hi hj hi₁ hj₁ heq1).1
    have hk2 : k₂ = k := by
      split_ifs at heq2
      · exact (gridPt_inj hi (phiCol_lt (by omega) hj) hi₂ hj₂ heq2).1
      · exact (gridPt_inj hi hj hi₂ hj₂ heq2).1
    subst hk1; subst hk2; exact heq1.symm.trans heq2
  intro l₁ hl₁ l₂ hl₂ x hx₁ y hy₁ hx₂ hy₂ hxy
  unfold bLines at hl₁ hl₂
  rw [List.mem_append] at hl₁ hl₂
  rcases hl₁ with hl₁ | hl₁ <;> rcases hl₂ with hl₂ | hl₂
  · rw [List.mem_flatMap] at hl₁ hl₂
    rcases hl₁ with ⟨k₁, hk₁, hl₁⟩
    rcases hl₂ with ⟨k₂, hk₂, hl₂⟩
    rw [List.mem_range] at hk₁ hk₂
    obtain ⟨ix₁, hix₁, jx₁, hjx₁, hxeq₁⟩ := hlayer_mem k₁ hk₁ l₁ hl₁ x hx₁
    obtain ⟨ix₂, hix₂, jx₂, hjx₂, hxeq₂⟩ := hlayer_mem k₂ hk₂ l₂ hl₂ x hx₂
    have hk : k₁ = k₂ := (gridPt_inj hix₁ hjx₁ hix₂ hjx₂ (hxeq₁.symm.trans hxeq₂)).1
    subst hk
    obtain ⟨iy₁, hiy₁, jy₁, hjy₁, hyeq₁⟩ := hlayer_mem k₁ hk₁ l₁ hl₁ y hy₁
    -- Now both l₁ and l₂ are in bLayerLines r k₁, containing distinct points x, y
    have hmem_row : ∀ i < r, ∀ a < r, ∀ b < r,
        gridPt r k₁ a b ∈ (List.range r).map (fun j => gridPt r k₁ i j) ↔ a = i := by
      intro i hi a ha b hb
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨j, hj, heq⟩; exact (gridPt_inj hi hj ha hb heq).2.1.symm
      · rintro rfl; exact ⟨b, hb, rfl⟩
    have hmem_col : ∀ j < r, ∀ a < r, ∀ b < r,
        gridPt r k₁ a b ∈ (List.range r).map (fun i => gridPt r k₁ i j) ↔ b = j := by
      intro j hj a ha b hb
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, heq⟩; exact (gridPt_inj hi hj ha hb heq).2.2.symm
      · rintro rfl; exact ⟨a, ha, rfl⟩
    have hmem_d0 : ∀ a < r, ∀ b < r, gridPt r k₁ a b ∈ bDiag0 r k₁ ↔ a = b := by
      intro a ha b hb
      simp only [bDiag0, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, heq⟩
        have ⟨_, h1, h2⟩ := gridPt_inj hi hi ha hb heq; omega
      · rintro rfl; exact ⟨a, ha, rfl⟩
    have hmem_d1 : ∀ a < r, ∀ b < r, gridPt r k₁ a b ∈ bDiag1 r k₁ ↔ b = (a + 1) % r := by
      intro a ha b hb
      simp only [bDiag1, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, heq⟩
        have ⟨_, h1, h2⟩ := gridPt_inj hi (Nat.mod_lt _ (by omega)) ha hb heq
        subst h1; exact h2.symm
      · rintro rfl; exact ⟨a, ha, rfl⟩
    have hne_pt : ix₁ ≠ iy₁ ∨ jx₁ ≠ jy₁ := by
      by_contra h
      push_neg at h
      exact hxy (by rw [hxeq₁, hyeq₁, h.1, h.2])
    rw [hxeq₁] at hx₁ hx₂; rw [hyeq₁] at hy₁ hy₂
    unfold bLayerLines at hl₁ hl₂
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
    rcases hl₁ with (hl₁ | hl₁) | rfl | rfl
    · rw [bRows, List.mem_map] at hl₁; rcases hl₁ with ⟨i₁, hi₁, rfl⟩
      rw [List.mem_range] at hi₁
      have hx' := (hmem_row i₁ hi₁ ix₁ hix₁ jx₁ hjx₁).1 hx₁
      have hy' := (hmem_row i₁ hi₁ iy₁ hiy₁ jy₁ hjy₁).1 hy₁
      rcases hl₂ with (hl₂ | hl₂) | rfl | rfl
      · rw [bRows, List.mem_map] at hl₂; rcases hl₂ with ⟨i₂, hi₂, rfl⟩
        rw [List.mem_range] at hi₂
        have := (hmem_row i₂ hi₂ ix₁ hix₁ jx₁ hjx₁).1 hx₂
        rw [← hx', this]
      · rw [bCols, List.mem_map] at hl₂; rcases hl₂ with ⟨j₂, hj₂, rfl⟩
        rw [List.mem_range] at hj₂
        have h1 := (hmem_col j₂ hj₂ ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have h2 := (hmem_col j₂ hj₂ iy₁ hiy₁ jy₁ hjy₁).1 hy₂
        omega
      · have h1 := (hmem_d0 ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have h2 := (hmem_d0 iy₁ hiy₁ jy₁ hjy₁).1 hy₂
        omega
      · have h1 := (hmem_d1 ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have h2 := (hmem_d1 iy₁ hiy₁ jy₁ hjy₁).1 hy₂
        rw [hx'] at h1; rw [hy'] at h2; omega
    · rw [bCols, List.mem_map] at hl₁; rcases hl₁ with ⟨j₁, hj₁, rfl⟩
      rw [List.mem_range] at hj₁
      have hx' := (hmem_col j₁ hj₁ ix₁ hix₁ jx₁ hjx₁).1 hx₁
      have hy' := (hmem_col j₁ hj₁ iy₁ hiy₁ jy₁ hjy₁).1 hy₁
      rcases hl₂ with (hl₂ | hl₂) | rfl | rfl
      · rw [bRows, List.mem_map] at hl₂; rcases hl₂ with ⟨i₂, hi₂, rfl⟩
        rw [List.mem_range] at hi₂
        have h1 := (hmem_row i₂ hi₂ ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have h2 := (hmem_row i₂ hi₂ iy₁ hiy₁ jy₁ hjy₁).1 hy₂
        omega
      · rw [bCols, List.mem_map] at hl₂; rcases hl₂ with ⟨j₂, hj₂, rfl⟩
        rw [List.mem_range] at hj₂
        have := (hmem_col j₂ hj₂ ix₁ hix₁ jx₁ hjx₁).1 hx₂
        rw [← hx', this]
      · have h1 := (hmem_d0 ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have h2 := (hmem_d0 iy₁ hiy₁ jy₁ hjy₁).1 hy₂
        omega
      · have h1 := (hmem_d1 ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have h2 := (hmem_d1 iy₁ hiy₁ jy₁ hjy₁).1 hy₂
        have heq_mod : (ix₁ + 1) % r = (iy₁ + 1) % r := by omega
        have hi_eq := phiCol_inj (i := 0) hix₁ hiy₁ (by simpa [phiCol] using heq_mod)
        omega
    · have hx' := (hmem_d0 ix₁ hix₁ jx₁ hjx₁).1 hx₁
      have hy' := (hmem_d0 iy₁ hiy₁ jy₁ hjy₁).1 hy₁
      rcases hl₂ with (hl₂ | hl₂) | rfl | rfl
      · rw [bRows, List.mem_map] at hl₂; rcases hl₂ with ⟨i₂, hi₂, rfl⟩
        rw [List.mem_range] at hi₂
        have h1 := (hmem_row i₂ hi₂ ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have h2 := (hmem_row i₂ hi₂ iy₁ hiy₁ jy₁ hjy₁).1 hy₂
        omega
      · rw [bCols, List.mem_map] at hl₂; rcases hl₂ with ⟨j₂, hj₂, rfl⟩
        rw [List.mem_range] at hj₂
        have h1 := (hmem_col j₂ hj₂ ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have h2 := (hmem_col j₂ hj₂ iy₁ hiy₁ jy₁ hjy₁).1 hy₂
        omega
      · rfl
      · have h1 := (hmem_d1 ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have : ix₁ ≠ (ix₁ + 1) % r := by
          have : (ix₁ + 1) % r = if ix₁ + 1 < r then ix₁ + 1 else 0 := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · have : ix₁ + 1 = r := by omega
              rw [this, Nat.mod_self]
          rw [this]; split_ifs <;> omega
        omega
    · have hx' := (hmem_d1 ix₁ hix₁ jx₁ hjx₁).1 hx₁
      have hy' := (hmem_d1 iy₁ hiy₁ jy₁ hjy₁).1 hy₁
      rcases hl₂ with (hl₂ | hl₂) | rfl | rfl
      · rw [bRows, List.mem_map] at hl₂; rcases hl₂ with ⟨i₂, hi₂, rfl⟩
        rw [List.mem_range] at hi₂
        have h1 := (hmem_row i₂ hi₂ ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have h2 := (hmem_row i₂ hi₂ iy₁ hiy₁ jy₁ hjy₁).1 hy₂
        rw [h1] at hx'; rw [h2] at hy'; omega
      · rw [bCols, List.mem_map] at hl₂; rcases hl₂ with ⟨j₂, hj₂, rfl⟩
        rw [List.mem_range] at hj₂
        have h1 := (hmem_col j₂ hj₂ ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have h2 := (hmem_col j₂ hj₂ iy₁ hiy₁ jy₁ hjy₁).1 hy₂
        have heq_mod : (ix₁ + 1) % r = (iy₁ + 1) % r := by omega
        have hi_eq := phiCol_inj (i := 0) hix₁ hiy₁ (by simpa [phiCol] using heq_mod)
        omega
      · have h1 := (hmem_d0 ix₁ hix₁ jx₁ hjx₁).1 hx₂
        have : ix₁ ≠ (ix₁ + 1) % r := by
          have : (ix₁ + 1) % r = if ix₁ + 1 < r then ix₁ + 1 else 0 := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · have : ix₁ + 1 = r := by omega
              rw [this, Nat.mod_self]
          rw [this]; split_ifs <;> omega
        omega
      · rfl
  · -- l₁ in layers, l₂ is pillar: impossible because pillar has at most 1 point in layer k₁
    rw [List.mem_flatMap] at hl₁; rcases hl₁ with ⟨k₁, hk₁, hl₁⟩
    rw [List.mem_range] at hk₁
    unfold bPillars at hl₂; rw [List.mem_flatMap] at hl₂
    rcases hl₂ with ⟨i, hi, hl₂⟩; rw [List.mem_map] at hl₂; rcases hl₂ with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hi hj
    obtain ⟨ix, hix, jx, hjx, rfl⟩ := hlayer_mem k₁ hk₁ l₁ hl₁ x hx₁
    obtain ⟨iy, hiy, jy, hjy, rfl⟩ := hlayer_mem k₁ hk₁ l₁ hl₁ y hy₁
    exact (hxy (hpillar_diff_k i hi j hj k₁ hk₁ ix hix jx hjx iy hiy jy hjy hx₂ hy₂)).elim
  · -- l₁ is pillar, l₂ in layers: symmetric
    rw [List.mem_flatMap] at hl₂; rcases hl₂ with ⟨k₂, hk₂, hl₂⟩
    rw [List.mem_range] at hk₂
    unfold bPillars at hl₁; rw [List.mem_flatMap] at hl₁
    rcases hl₁ with ⟨i, hi, hl₁⟩; rw [List.mem_map] at hl₁; rcases hl₁ with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hi hj
    obtain ⟨ix, hix, jx, hjx, rfl⟩ := hlayer_mem k₂ hk₂ l₂ hl₂ x hx₂
    obtain ⟨iy, hiy, jy, hjy, rfl⟩ := hlayer_mem k₂ hk₂ l₂ hl₂ y hy₂
    exact (hxy (hpillar_diff_k i hi j hj k₂ hk₂ ix hix jx hjx iy hiy jy hjy hx₁ hy₁)).elim
  · -- both are pillars: at least one of x, y is nonzero
    unfold bPillars at hl₁ hl₂
    rw [List.mem_flatMap] at hl₁ hl₂
    rcases hl₁ with ⟨i₁, hi₁, hl₁⟩; rw [List.mem_map] at hl₁; rcases hl₁ with ⟨j₁, hj₁, rfl⟩
    rcases hl₂ with ⟨i₂, hi₂, hl₂⟩; rw [List.mem_map] at hl₂; rcases hl₂ with ⟨j₂, hj₂, rfl⟩
    rw [List.mem_range] at hi₁ hj₁ hi₂ hj₂
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := by intro hy0; exact hxy (hx0.trans hy0.symm)
      obtain ⟨rfl, rfl⟩ := hpillar_uniq i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ y hy0 hy₁ hy₂
      rfl
    · obtain ⟨rfl, rfl⟩ := hpillar_uniq i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ x hx0 hx₁ hx₂
      rfl

/-!  Zero proper hyperplanes of B_r -/

lemma finset_subset_of_two_mem {α : Type*} [DecidableEq α] {l H : Finset α}
    (hhyp : (l ∩ H).card = 1 ∨ l ⊆ H) {a b : α}
    (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (haH : a ∈ H) (hbH : b ∈ H) : l ⊆ H := by
  rcases hhyp with h1 | hsub
  · exfalso
    have h2 : 2 ≤ (l ∩ H).card := by
      have : ({a, b} : Finset α) ⊆ l ∩ H := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.2 ⟨by assumption, by assumption⟩
      calc 2 = ({a, b} : Finset α).card := (Finset.card_pair hab).symm
        _ ≤ (l ∩ H).card := Finset.card_le_card this
    omega
  · exact hsub

lemma grid_hyperplane_dichotomy {r : ℕ} (hr : 4 ≤ r) (S : Finset (Fin r × Fin r))
    (hrow : ∀ i : Fin r, ((Finset.univ.image fun j : Fin r => (i, j)) ∩ S).card = 1 ∨
      (Finset.univ.image fun j : Fin r => (i, j)) ⊆ S)
    (hcol : ∀ j : Fin r, ((Finset.univ.image fun i : Fin r => (i, j)) ∩ S).card = 1 ∨
      (Finset.univ.image fun i : Fin r => (i, j)) ⊆ S)
    (hd0 : ((Finset.univ.image fun i : Fin r => (i, i)) ∩ S).card = 1 ∨
      (Finset.univ.image fun i : Fin r => (i, i)) ⊆ S)
    (hd1 : ((Finset.univ.image fun i : Fin r => (i, (⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r))) ∩ S).card = 1 ∨
      (Finset.univ.image fun i : Fin r => (i, (⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r))) ⊆ S) :
    S = Finset.univ ∨
      (S.card = r ∧
       (∀ i : Fin r, ((Finset.univ.image fun j : Fin r => (i, j)) ∩ S).card = 1) ∧
       (∀ j : Fin r, ((Finset.univ.image fun i : Fin r => (i, j)) ∩ S).card = 1)) := by
  by_cases huniv : S = Finset.univ
  · exact Or.inl huniv
  right
  have hex : ∃ p : Fin r × Fin r, p ∉ S := by
    by_contra hall; push_neg at hall
    exact huniv (Finset.eq_univ_iff_forall.2 hall)
  rcases hex with ⟨⟨i₁, j₁⟩, hij₁⟩
  -- Helper: if S contains row i₀ and col j₀, then S = row i₀ ∪ col j₀, contradicting hd0/hd1
  have hno_rc : ∀ i₀ j₀ : Fin r,
      (∀ j, (i₀, j) ∈ S) → (∀ i, (i, j₀) ∈ S) → False := by
    intro i₀ j₀ hri₀ hcj₀
    have hmem_only : ∀ i j : Fin r, (i, j) ∈ S → i = i₀ ∨ j = j₀ := by
      intro i j hij
      by_contra hne; push_neg at hne
      have hri : (Finset.univ.image fun j' : Fin r => (i, j')) ⊆ S :=
        finset_subset_of_two_mem (hrow i) (by simp [hne.2.symm])
          (Finset.mem_image.2 ⟨j₀, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
          (hcj₀ i) hij
      have hij1 : (i, j₁) ∈ S := hri (Finset.mem_image.2 ⟨j₁, Finset.mem_univ _, rfl⟩)
      have hcj1 : (Finset.univ.image fun i' : Fin r => (i', j₁)) ⊆ S :=
        finset_subset_of_two_mem (hcol j₁) (by simp [hne.1.symm])
          (Finset.mem_image.2 ⟨i₀, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
          (hri₀ j₁) hij1
      exact hij₁ (hcj1 (Finset.mem_image.2 ⟨i₁, Finset.mem_univ _, rfl⟩))
    have heq_ij : i₀ = j₀ := by
      by_contra hne
      have hd0_sub : (Finset.univ.image fun i : Fin r => (i, i)) ⊆ S :=
        finset_subset_of_two_mem hd0 (by simp [hne])
          (Finset.mem_image.2 ⟨i₀, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.2 ⟨j₀, Finset.mem_univ _, rfl⟩)
          (hri₀ i₀) (hcj₀ j₀)
      -- Pick k ∉ {i₀, j₀}
      have hlt : ({i₀, j₀} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card := by
        calc ({i₀, j₀} : Finset (Fin r)).card ≤ 2 := Finset.card_le_two
          _ < r := by omega
          _ = (Finset.univ : Finset (Fin r)).card := by simp
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hkk : (k, k) ∈ S := hd0_sub (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
      rcases hmem_only k k hkk with rfl | rfl
      · exact hk.1 rfl
      · exact hk.2 rfl
    subst heq_ij
    -- Now use hd1: (i₀, (i₀+1)%r) ∈ S and (i', i₀) ∈ S where (i'+1)%r = i₀
    let i' : Fin r := ⟨(i₀.val + r - 1) % r, Nat.mod_lt _ (by omega)⟩
    have hi'_next : (i'.val + 1) % r = i₀.val := by
      dsimp [i']
      have hi₀lt := i₀.isLt
      by_cases hz : i₀.val = 0
      · rw [hz]; simp [Nat.mod_eq_of_lt (show r - 1 < r by omega)]
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      · have h1 : (i₀.val + r - 1) % r = i₀.val - 1 := by
          have : i₀.val + r - 1 = (i₀.val - 1) + r := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi₀lt]
    have hi'_ne : i' ≠ i₀ := by
      intro heq
      have hv : i'.val = i₀.val := congrArg Fin.val heq
      have h1 : (i₀.val + 1) % r = i₀.val := by rwa [hv] at hi'_next
      have h2 : (i₀.val + 1) % r = if i₀.val + 1 < r then i₀.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : i₀.val + 1 = r := by omega
          rw [this, Nat.mod_self]
      rw [h2] at h1; split_ifs at h1 <;> omega
    have hd1_sub :
        (Finset.univ.image fun i : Fin r => (i, (⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r))) ⊆ S :=
      finset_subset_of_two_mem hd1 (by intro h; exact hi'_ne (Prod.mk.inj h).1.symm)
        (Finset.mem_image.2 ⟨i₀, Finset.mem_univ _, rfl⟩)
        (Finset.mem_image.2 ⟨i', Finset.mem_univ _, rfl⟩)
        (hri₀ _)
        (by
          have : (⟨(i'.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i₀ := Fin.ext hi'_next
          rw [this]; exact hcj₀ i')
    have hlt : ({i₀, i'} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card := by
      calc ({i₀, i'} : Finset (Fin r)).card ≤ 2 := Finset.card_le_two
        _ < r := by omega
        _ = (Finset.univ : Finset (Fin r)).card := by simp
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hkS : (k, (⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r)) ∈ S :=
      hd1_sub (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
    rcases hmem_only _ _ hkS with hki | hkc
    · exact hk.1 hki
    · have hmod : (k.val + 1) % r = (i'.val + 1) % r := by
        rw [hi'_next]; exact congrArg Fin.val hkc
      have := phiCol_inj (i := 0) k.isLt i'.isLt (by simpa [phiCol] using hmod)
      exact hk.2 (Fin.ext this)
  have hrow1 : ∀ i : Fin r, ((Finset.univ.image fun j : Fin r => (i, j)) ∩ S).card = 1 := by
    intro i₀
    rcases hrow i₀ with h1 | hsub
    · exact h1
    · exfalso
      have hri₀ : ∀ j, (i₀, j) ∈ S := fun j => hsub (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
      have hi₀_ne : i₀ ≠ i₁ := fun h => hij₁ (h ▸ hri₀ j₁)
      have hr1 : ((Finset.univ.image fun j : Fin r => (i₁, j)) ∩ S).card = 1 := by
        rcases hrow i₁ with h1 | hsub1
        · exact h1
        · exact (hij₁ (hsub1 (Finset.mem_image.2 ⟨j₁, Finset.mem_univ _, rfl⟩))).elim
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hr1
      have hp_mem : p ∈ (Finset.univ.image fun j : Fin r => (i₁, j)) ∩ S := by rw [hp]; simp
      rw [Finset.mem_inter, Finset.mem_image] at hp_mem
      rcases hp_mem with ⟨⟨j₀, _, rfl⟩, hj₀S⟩
      have hcj₀_sub : (Finset.univ.image fun i : Fin r => (i, j₀)) ⊆ S :=
        finset_subset_of_two_mem (hcol j₀) (by simp [hi₀_ne])
          (Finset.mem_image.2 ⟨i₀, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.2 ⟨i₁, Finset.mem_univ _, rfl⟩)
          (hri₀ j₀) hj₀S
      exact hno_rc i₀ j₀ hri₀ (fun i => hcj₀_sub (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
  have hcol1 : ∀ j : Fin r, ((Finset.univ.image fun i : Fin r => (i, j)) ∩ S).card = 1 := by
    intro j₀
    rcases hcol j₀ with h1 | hsub
    · exact h1
    · exfalso
      have hcj₀ : ∀ i, (i, j₀) ∈ S := fun i => hsub (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      have hj₀_ne : j₀ ≠ j₁ := fun h => hij₁ (h ▸ hcj₀ i₁)
      have hc1 : ((Finset.univ.image fun i : Fin r => (i, j₁)) ∩ S).card = 1 := by
        rcases hcol j₁ with h1 | hsub1
        · exact h1
        · exact (hij₁ (hsub1 (Finset.mem_image.2 ⟨i₁, Finset.mem_univ _, rfl⟩))).elim
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hc1
      have hp_mem : p ∈ (Finset.univ.image fun i : Fin r => (i, j₁)) ∩ S := by rw [hp]; simp
      rw [Finset.mem_inter, Finset.mem_image] at hp_mem
      rcases hp_mem with ⟨⟨i₀, _, rfl⟩, hi₀S⟩
      have hri₀_sub : (Finset.univ.image fun j : Fin r => (i₀, j)) ⊆ S :=
        finset_subset_of_two_mem (hrow i₀) (by simp [hj₀_ne])
          (Finset.mem_image.2 ⟨j₀, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.2 ⟨j₁, Finset.mem_univ _, rfl⟩)
          (hcj₀ i₀) hi₀S
      exact hno_rc i₀ j₀ (fun j => hri₀_sub (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)) hcj₀
  have hcard : S.card = r := by
    have hpart : S = Finset.univ.biUnion (fun i : Fin r => (Finset.univ.image fun j : Fin r => (i, j)) ∩ S) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, Finset.mem_image, true_and]
      constructor
      · intro h; exact ⟨i, ⟨j, rfl⟩, h⟩
      · rintro ⟨_, _, h⟩; exact h
    rw [hpart, Finset.card_biUnion]
    · simp [hrow1]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_inter, Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨⟨_, _, rfl⟩, _⟩
      rcases hp₂ with ⟨⟨_, _, h⟩, _⟩
      exact hab (Prod.mk.inj h).1.symm
  exact ⟨hcard, hrow1, hcol1⟩

lemma bLines_no_proper_hyperplane {r : ℕ} (hr : 4 ≤ r) (H : Finset ℕ)
    (hH : ∀ l ∈ bLines r, (l.toFinset ∩ H).card = 1 ∨ l.toFinset ⊆ H) :
    Finset.range (bSize r) ⊆ H := by
  let S : Fin (r - 1) → Finset (Fin r × Fin r) := fun k =>
    Finset.univ.filter fun p => gridPt r k.val p.1.val p.2.val ∈ H
  have hgrid : ∀ k : Fin (r - 1),
      S k = Finset.univ ∨
      ((S k).card = r ∧
       (∀ i : Fin r, ((Finset.univ.image fun j : Fin r => (i, j)) ∩ S k).card = 1) ∧
       (∀ j : Fin r, ((Finset.univ.image fun i : Fin r => (i, j)) ∩ S k).card = 1)) := by
    intro k
    have hlift : ∀ (f : Fin r → Fin r × Fin r) (l : List ℕ),
        l ∈ bLayerLines r k.val →
        (∀ a b, f a = f b → a = b) →
        (∀ x, x ∈ l ↔ ∃ a : Fin r, x = gridPt r k.val (f a).1.val (f a).2.val) →
        ((Finset.univ.image f) ∩ S k).card = 1 ∨ Finset.univ.image f ⊆ S k := by
      intro f l hl hfinj hlm
      have hl' : l ∈ bLines r := List.mem_append_left _ (List.mem_flatMap.2 ⟨k.val, List.mem_range.2 k.isLt, hl⟩)
      let g : Fin r × Fin r → ℕ := fun p => gridPt r k.val p.1.val p.2.val
      have hginj : Function.Injective g := fun p₁ p₂ heq => by
        have ⟨_, h1, h2⟩ := gridPt_inj p₁.1.isLt p₁.2.isLt p₂.1.isLt p₂.2.isLt heq
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      have himg : ((Finset.univ.image f) ∩ S k).image g = l.toFinset ∩ H := by
        ext x
        simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_univ, true_and,
          List.mem_toFinset, S, Finset.mem_filter]
        constructor
        · rintro ⟨p, ⟨⟨a, rfl⟩, hpH⟩, rfl⟩
          exact ⟨(hlm _).2 ⟨a, rfl⟩, hpH⟩
        · rintro ⟨hxl, hxH⟩
          obtain ⟨a, rfl⟩ := (hlm x).1 hxl
          exact ⟨f a, ⟨⟨a, rfl⟩, hxH⟩, rfl⟩
      rcases hH l hl' with h1 | hsub
      · left
        rw [← Finset.card_image_of_injective _ hginj, himg]
        exact h1
      · right
        intro p hp
        rw [Finset.mem_image] at hp
        rcases hp with ⟨a, _, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hsub (List.mem_toFinset.2 ((hlm _).2 ⟨a, rfl⟩))
    apply grid_hyperplane_dichotomy hr (S k)
    · intro i
      exact hlift (fun j => (i, j)) ((List.range r).map fun j => gridPt r k.val i.val j)
        (by unfold bLayerLines bRows; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨i.val, List.mem_range.2 i.isLt, rfl⟩)))
        (fun a b h => (Prod.mk.inj h).2)
        (fun x => by
          simp only [List.mem_map, List.mem_range]
          exact ⟨fun ⟨j, hj, hx⟩ => ⟨⟨j, hj⟩, hx.symm⟩, fun ⟨j, hx⟩ => ⟨j.val, j.isLt, hx.symm⟩⟩)
    · intro j
      exact hlift (fun i => (i, j)) ((List.range r).map fun i => gridPt r k.val i j.val)
        (by unfold bLayerLines bCols; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j.val, List.mem_range.2 j.isLt, rfl⟩)))
        (fun a b h => (Prod.mk.inj h).1)
        (fun x => by
          simp only [List.mem_map, List.mem_range]
          exact ⟨fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx.symm⟩, fun ⟨i, hx⟩ => ⟨i.val, i.isLt, hx.symm⟩⟩)
    · exact hlift (fun i => (i, i)) (bDiag0 r k.val)
        (by unfold bLayerLines; simp)
        (fun a b h => (Prod.mk.inj h).1)
        (fun x => by
          simp only [bDiag0, List.mem_map, List.mem_range]
          exact ⟨fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx.symm⟩, fun ⟨i, hx⟩ => ⟨i.val, i.isLt, hx.symm⟩⟩)
    · exact hlift (fun i => (i, ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) (bDiag1 r k.val)
        (by unfold bLayerLines; simp)
        (fun a b h => (Prod.mk.inj h).1)
        (fun x => by
          simp only [bDiag1, List.mem_map, List.mem_range]
          exact ⟨fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx.symm⟩, fun ⟨i, hx⟩ => ⟨i.val, i.isLt, hx.symm⟩⟩)
  -- Twist bijection on Fin r × Fin r
  let twist : Fin r × Fin r → Fin r × Fin r := fun p =>
    (p.1, ⟨phiCol r p.1.val p.2.val, phiCol_lt (by omega) p.2.isLt⟩)
  have htwist_inj : Function.Injective twist := fun p₁ p₂ heq => by
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
    have h2 : phiCol r p₁.1.val p₁.2.val = phiCol r p₂.1.val p₂.2.val :=
      congrArg Fin.val (Prod.mk.inj heq).2
    rw [h1] at h2
    exact Prod.ext h1 (Fin.ext (phiCol_inj p₁.2.isLt p₂.2.isLt h2))
  have htwist_bij : Function.Bijective twist :=
    Finite.injective_iff_bijective.1 htwist_inj
  -- Pillar helper
  have hpil_mem : ∀ p : Fin r × Fin r, bPillar r p.1.val p.2.val ∈ bLines r := fun p => by
    unfold bLines bPillars
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨p.1.val, List.mem_range.2 p.1.isLt,
      List.mem_map.2 ⟨p.2.val, List.mem_range.2 p.2.isLt, rfl⟩⟩)
  -- First prove 0 ∈ H
  have h0H : 0 ∈ H := by
    by_contra h0
    have hpil_one : ∀ p : Fin r × Fin r, ((bPillar r p.1.val p.2.val).toFinset ∩ H).card = 1 := by
      intro p
      rcases hH _ (hpil_mem p) with h1 | hsub
      · exact h1
      · exact (h0 (hsub (List.mem_toFinset.2 (List.mem_cons_self ..)))).elim
    -- For each p, count k such that p's point in layer k is in H
    let layerPt : Fin r × Fin r → Fin (r - 1) → ℕ := fun p k =>
      if k.val = 1 then gridPt r k.val (twist p).1.val (twist p).2.val
      else gridPt r k.val p.1.val p.2.val
    have hpil_card_k : ∀ p : Fin r × Fin r,
        (Finset.univ.filter fun k : Fin (r - 1) => layerPt p k ∈ H).card = 1 := by
      intro p
      have himg : (Finset.univ.filter fun k : Fin (r - 1) => layerPt p k ∈ H).image (layerPt p) =
          (bPillar r p.1.val p.2.val).toFinset ∩ H := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, List.mem_toFinset, bPillar, List.mem_cons, List.mem_map, List.mem_range]
        constructor
        · rintro ⟨k, hkH, rfl⟩
          exact ⟨Or.inr ⟨k.val, k.isLt, by simp [layerPt, twist]⟩, hkH⟩
        · rintro ⟨rfl | ⟨k, hk, rfl⟩, hxH⟩
          · exact (h0 hxH).elim
          · exact ⟨⟨k, hk⟩, by simpa [layerPt, twist] using hxH, by simp [layerPt, twist]⟩
      have hinj : Function.Injective (layerPt p) := fun k₁ k₂ heq => by
        dsimp only [layerPt] at heq
        split_ifs at heq with h1 h2
        · exact Fin.ext (by omega)
        · exact Fin.ext (gridPt_inj (twist p).1.isLt (twist p).2.isLt p.1.isLt p.2.isLt heq).1
        · exact Fin.ext (gridPt_inj p.1.isLt p.2.isLt (twist p).1.isLt (twist p).2.isLt heq).1
        · exact Fin.ext (gridPt_inj p.1.isLt p.2.isLt p.1.isLt p.2.isLt heq).1
      rw [← Finset.card_image_of_injective _ hinj, himg, hpil_one]
    have hsum1 : ∑ p : Fin r × Fin r,
        (Finset.univ.filter fun k : Fin (r - 1) => layerPt p k ∈ H).card = r * r := by
      simp [hpil_card_k]
    have hsum2 : ∑ k : Fin (r - 1), (S k).card = r * r := by
      rw [← hsum1]
      have hswap : ∀ k : Fin (r - 1),
          (S k).card = (Finset.univ.filter fun p : Fin r × Fin r => layerPt p k ∈ H).card := by
        intro k
        by_cases hk1 : k.val = 1
        · have heq : (Finset.univ.filter fun p : Fin r × Fin r => layerPt p k ∈ H).image twist = S k := by
            ext q
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S,
              layerPt, hk1, ↓reduceIte]
            constructor
            · rintro ⟨p, hp, rfl⟩; exact hp
            · intro hq
              obtain ⟨p, rfl⟩ := htwist_bij.2 q
              exact ⟨p, hq, rfl⟩
          rw [← heq, Finset.card_image_of_injective _ htwist_inj]
        · congr 1; ext p; simp [S, layerPt, hk1]
      simp_rw [hswap, Finset.card_filter]
      exact Finset.sum_comm
    -- Now each (S k).card is either r * r or r
    have hcard_cases : ∀ k : Fin (r - 1), (S k).card = r * r ∨ (S k).card = r := by
      intro k
      rcases hgrid k with huniv | ⟨hc, _, _⟩
      · left; rw [huniv]; simp
      · right; exact hc
    by_cases hex : ∃ k : Fin (r - 1), (S k).card = r * r
    · rcases hex with ⟨k₀, hk₀⟩
      have hother : ∃ k₁ : Fin (r - 1), k₁ ≠ k₀ := by
        by_cases hz : k₀.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      rcases hother with ⟨k₁, hk₁⟩
      have hle : (S k₀).card + (S k₁).card ≤ ∑ k : Fin (r - 1), (S k).card := by
        have hsub : ({k₀, k₁} : Finset (Fin (r - 1))) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset (f := fun k => (S k).card) hsub
        rw [Finset.sum_pair hk₁.symm] at this
        exact this
      rcases hcard_cases k₁ with h1 | h1 <;> nlinarith
    · push_neg at hex
      have hall_r : ∀ k : Fin (r - 1), (S k).card = r := fun k => (hcard_cases k).resolve_left (hex k)
      simp only [hall_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum2
      have : (r - 1) * r < r * r := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
  -- Now 0 ∈ H! Show S 0 = univ
  let k0 : Fin (r - 1) := ⟨0, by omega⟩
  let k1 : Fin (r - 1) := ⟨1, by omega⟩
  have hpil_sync : ∀ p : Fin r × Fin r, p ∈ S k0 →
      ∀ k : Fin (r - 1), (if k.val = 1 then twist p else p) ∈ S k := by
    intro p hp k
    have hp_pil : gridPt r 0 p.1.val p.2.val ∈ (bPillar r p.1.val p.2.val).toFinset := by
      rw [List.mem_toFinset, bPillar]
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), by simp⟩)
    have h0_pil : 0 ∈ (bPillar r p.1.val p.2.val).toFinset :=
      List.mem_toFinset.2 (List.mem_cons_self ..)
    have hne : (0 : ℕ) ≠ gridPt r 0 p.1.val p.2.val := by unfold gridPt; omega
    have hsub : (bPillar r p.1.val p.2.val).toFinset ⊆ H :=
      finset_subset_of_two_mem (hH _ (hpil_mem p)) hne h0_pil hp_pil h0H
        (by simpa [S, k0] using hp)
    have hmemk : (if k.val = 1 then gridPt r k.val (twist p).1.val (twist p).2.val
        else gridPt r k.val p.1.val p.2.val) ∈ (bPillar r p.1.val p.2.val).toFinset := by
      rw [List.mem_toFinset, bPillar]
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, by simp [twist]⟩)
    have hHmem := hsub hmemk
    split_ifs with hk
    · simpa [S, hk] using hHmem
    · simpa [S, hk] using hHmem
  have hpil_sync_rev : ∀ p : Fin r × Fin r, twist p ∈ S k1 → p ∈ S k0 := by
    intro p hp
    have hp_pil : gridPt r 1 (twist p).1.val (twist p).2.val ∈ (bPillar r p.1.val p.2.val).toFinset := by
      rw [List.mem_toFinset, bPillar]
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨1, List.mem_range.2 (by omega), by simp [twist]⟩)
    have h0_pil : 0 ∈ (bPillar r p.1.val p.2.val).toFinset :=
      List.mem_toFinset.2 (List.mem_cons_self ..)
    have hne : (0 : ℕ) ≠ gridPt r 1 (twist p).1.val (twist p).2.val := by unfold gridPt; omega
    have hsub : (bPillar r p.1.val p.2.val).toFinset ⊆ H :=
      finset_subset_of_two_mem (hH _ (hpil_mem p)) hne h0_pil hp_pil h0H
        (by simpa [S, k1] using hp)
    have hmem0 : gridPt r 0 p.1.val p.2.val ∈ (bPillar r p.1.val p.2.val).toFinset := by
      rw [List.mem_toFinset, bPillar]
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), by simp⟩)
    simpa [S, k0] using hsub hmem0
  have hS0_univ : S k0 = Finset.univ := by
    rcases hgrid k0 with huniv | ⟨hc0, hrow0, hcol0⟩
    · exact huniv
    · exfalso
      have hS1_eq : S k1 = (S k0).image twist := by
        ext q
        simp only [Finset.mem_image]
        constructor
        · intro hq
          obtain ⟨p, rfl⟩ := htwist_bij.2 q
          exact ⟨p, hpil_sync_rev p hq, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          simpa [k1] using hpil_sync p hp k1
      have hc1 : (S k1).card = r := by
        rw [hS1_eq, Finset.card_image_of_injective _ htwist_inj, hc0]
      have hcol1 : ∀ j : Fin r, ((Finset.univ.image fun i : Fin r => (i, j)) ∩ S k1).card = 1 := by
        rcases hgrid k1 with huniv1 | ⟨_, _, hcol1⟩
        · exfalso
          rw [huniv1] at hc1; simp at hc1; nlinarith
        · exact hcol1
      -- Pick unique j₀ with (0, j₀) ∈ S k0
      let zeroF : Fin r := ⟨0, by omega⟩
      obtain ⟨p0, hp0⟩ := Finset.card_eq_one.1 (hrow0 zeroF)
      have hp0_mem : p0 ∈ (Finset.univ.image fun j : Fin r => (zeroF, j)) ∩ S k0 := by rw [hp0]; simp
      rw [Finset.mem_inter, Finset.mem_image] at hp0_mem
      rcases hp0_mem with ⟨⟨j₀, _, rfl⟩, hj₀S⟩
      let c : Fin r := ⟨(j₀.val + 1) % r, Nat.mod_lt _ (by omega)⟩
      have hc_ne : c ≠ j₀ := by
        intro heq
        have hv : (j₀.val + 1) % r = j₀.val := congrArg Fin.val heq
        have h2 : (j₀.val + 1) % r = if j₀.val + 1 < r then j₀.val + 1 else 0 := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have : j₀.val + 1 = r := by omega
            rw [this, Nat.mod_self]
        rw [h2] at hv; split_ifs at hv <;> omega
      -- Pick unique i₁ with (i₁, c) ∈ S k0
      obtain ⟨p1, hp1⟩ := Finset.card_eq_one.1 (hcol0 c)
      have hp1_mem : p1 ∈ (Finset.univ.image fun i : Fin r => (i, c)) ∩ S k0 := by rw [hp1]; simp
      rw [Finset.mem_inter, Finset.mem_image] at hp1_mem
      rcases hp1_mem with ⟨⟨i₁, _, rfl⟩, hi₁S⟩
      have hi₁_ne : i₁ ≠ zeroF := by
        intro heq; subst heq
        have hmem1 : (zeroF, c) ∈ (Finset.univ.image fun j : Fin r => (zeroF, j)) ∩ S k0 :=
          Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩, hi₁S⟩
        rw [hp0, Finset.mem_singleton] at hmem1
        exact hc_ne (Prod.mk.inj hmem1).2
      -- Both (zeroF, c) and (i₁, c) are in S k1!
      have h0c : (zeroF, c) ∈ S k1 := by
        rw [hS1_eq, Finset.mem_image]
        refine ⟨(zeroF, j₀), hj₀S, ?_⟩
        ext <;> simp [twist, zeroF, phiCol, c]
      have h1c : (i₁, c) ∈ S k1 := by
        rw [hS1_eq, Finset.mem_image]
        refine ⟨(i₁, c), hi₁S, ?_⟩
        have hne0 : i₁.val ≠ 0 := fun h => hi₁_ne (Fin.ext h)
        ext <;> simp [twist, phiCol, hne0]
      have h2 : 2 ≤ ((Finset.univ.image fun i : Fin r => (i, c)) ∩ S k1).card := by
        have hsub : ({(zeroF, c), (i₁, c)} : Finset (Fin r × Fin r)) ⊆
            (Finset.univ.image fun i : Fin r => (i, c)) ∩ S k1 := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨zeroF, Finset.mem_univ _, rfl⟩, h0c⟩
          · exact Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨i₁, Finset.mem_univ _, rfl⟩, h1c⟩
        calc 2 = ({(zeroF, c), (i₁, c)} : Finset (Fin r × Fin r)).card :=
              (Finset.card_pair (by intro h; exact hi₁_ne (Prod.mk.inj h).1.symm)).symm
          _ ≤ ((Finset.univ.image fun i : Fin r => (i, c)) ∩ S k1).card := Finset.card_le_card hsub
      have := hcol1 c
      omega
  -- Hence every point < bSize r is in H!
  intro x hx
  rw [Finset.mem_range] at hx
  by_cases hx0 : x = 0
  · subst hx0; exact h0H
  · let y := x - 1
    let k := y / (r * r)
    let rem := y % (r * r)
    let i := rem / r
    let j := rem % r
    have hy : y < (r - 1) * (r * r) := by unfold bSize at hx; omega
    have hk : k < r - 1 := Nat.div_lt_of_lt_mul (by linarith)
    have hrem : rem < r * r := Nat.mod_lt _ (by positivity)
    have hi : i < r := Nat.div_lt_of_lt_mul (by linarith)
    have hj : j < r := Nat.mod_lt _ (by omega)
    have hx_eq : x = gridPt r k i j := by
      unfold gridPt
      have h1 : y = k * (r * r) + rem := (Nat.div_add_mod y (r * r)).symm.trans (by ring)
      have h2 : rem = i * r + j := (Nat.div_add_mod rem r).symm.trans (by ring)
      omega
    rw [hx_eq]
    by_cases hk1 : k = 1
    · obtain ⟨p, hp⟩ := htwist_bij.2 (⟨i, hi⟩, ⟨j, hj⟩)
      have hsync := hpil_sync p (by rw [hS0_univ]; exact Finset.mem_univ p) ⟨k, hk⟩
      simp only [hk1, ↓reduceIte, hp] at hsync
      simpa [S, hk1] using hsync
    · have hsync := hpil_sync (⟨i, hi⟩, ⟨j, hj⟩) (by rw [hS0_univ]; exact Finset.mem_univ _) ⟨k, hk⟩
      simp only [hk1, ↓reduceIte] at hsync
      simpa [S] using hsync

/-!  Section 2: Reduction from 3-SAT to PartialLinearSpace r -/

inductive VarOp
  | zero
  | varPos
  | varNeg
  | curPlus (k : ℕ)

inductive ClauseOp
  | zero
  | lit (t : Fin 3)
  | curPlus (k : ℕ)

def evalVarOp (cur i : ℕ) : VarOp → ℕ
  | .zero => 0
  | .varPos => 1 + 2 * i
  | .varNeg => 2 + 2 * i
  | .curPlus k => cur + k

def evalClauseOp (cur l0 l1 l2 : ℕ) : ClauseOp → ℕ
  | .zero => 0
  | .lit ⟨0, _⟩ => l0
  | .lit ⟨1, _⟩ => l1
  | .lit ⟨2, _⟩ => l2
  | .curPlus k => cur + k

def litVertex (l : Literal) (flip : Bool) : ℕ :=
  if (l.pos != flip) then 1 + 2 * l.var else 2 + 2 * l.var

def starSize (r : ℕ) : ℕ := 1 + bSize r + (r - 3)
def varBlockSize (r : ℕ) : ℕ := (r - 2) * starSize r
def clauseBlockSize (r : ℕ) : ℕ := 3 * starSize r + 4 + 3 * (r - 3) * starSize r

def bLinesVarOps (r off : ℕ) : List (List VarOp) :=
  (bLines r).map fun l => l.map fun x => VarOp.curPlus (off + 1 + x)

def starLineVarOps (r off : ℕ) (target : VarOp) : List VarOp :=
  target :: VarOp.curPlus off :: VarOp.curPlus (off + 1) ::
    (List.range (r - 3)).map fun d => VarOp.curPlus (off + 1 + bSize r + d)

def varBlockLineOps (r : ℕ) : List (List VarOp) :=
  ((List.range (r - 2)).flatMap fun q =>
    bLinesVarOps r (q * starSize r) ++ [starLineVarOps r (q * starSize r) .zero]) ++
  [VarOp.varPos :: VarOp.varNeg :: (List.range (r - 2)).map fun q => VarOp.curPlus (q * starSize r)]

def bLinesClauseOps (r off : ℕ) : List (List ClauseOp) :=
  (bLines r).map fun l => l.map fun x => ClauseOp.curPlus (off + 1 + x)

def starLineClauseOps (r off : ℕ) (target : ClauseOp) : List ClauseOp :=
  target :: ClauseOp.curPlus off :: ClauseOp.curPlus (off + 1) ::
    (List.range (r - 3)).map fun d => ClauseOp.curPlus (off + 1 + bSize r + d)

def clauseBlockLineOps (r : ℕ) : List (List ClauseOp) :=
  let litStars := (List.finRange 3).flatMap fun t =>
    bLinesClauseOps r (t.val * starSize r) ++ [starLineClauseOps r (t.val * starSize r) (.lit t)]
  let uBase := 3 * starSize r
  let sBase := uBase + 4
  let swStars := (List.finRange 3).flatMap fun t =>
    (List.range (r - 3)).flatMap fun q =>
      let off := sBase + (t.val * (r - 3) + q) * starSize r
      bLinesClauseOps r off ++ [starLineClauseOps r off .zero]
  let clLines := (List.finRange 3).map fun t =>
    ClauseOp.curPlus (t.val * starSize r) ::
    ClauseOp.curPlus (uBase + t.val) ::
    ClauseOp.curPlus (uBase + t.val + 1) ::
    (List.range (r - 3)).map fun q => ClauseOp.curPlus (sBase + (t.val * (r - 3) + q) * starSize r)
  litStars ++ swStars ++ clLines

def varBlockLines (r cur i : ℕ) : List (List ℕ) :=
  (varBlockLineOps r).map (List.map (evalVarOp cur i))

def clauseBlockLines (r cur l0 l1 l2 : ℕ) : List (List ℕ) :=
  (clauseBlockLineOps r).map (List.map (evalClauseOp cur l0 l1 l2))

def varBlocksLinesAux (r : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | _, _, 0 => []
  | cur, i, rem + 1 =>
    varBlockLines r cur i ++ varBlocksLinesAux r (cur + varBlockSize r) (i + 1) rem

def clauseBlocksLinesAux (r : ℕ) : ℕ → List (Literal × Literal × Literal) → List (List ℕ)
  | _, [] => []
  | cur, (c0, c1, c2) :: cs =>
    clauseBlockLines r cur (litVertex c0 true) (litVertex c1 false) (litVertex c2 true) ++
    clauseBlocksLinesAux r (cur + clauseBlockSize r) cs

def rawLines (r : ℕ) (φ : ThreeCNF) : List (List ℕ) :=
  varBlocksLinesAux r (1 + 2 * φ.numVars) 0 φ.numVars ++
  clauseBlocksLinesAux r (1 + 2 * φ.numVars + φ.numVars * varBlockSize r) φ.clauses

def totalPoints (r : ℕ) (φ : ThreeCNF) : ℕ :=
  1 + φ.numVars * (2 + varBlockSize r) + φ.clauses.length * clauseBlockSize r

def varBlocksBitsAux (vBlockSize : ℕ) (vOps : List VarOp) : ℕ → ℕ → ℕ → List Bool
  | _, _, 0 => []
  | cur, i, rem + 1 =>
    (vOps.flatMap fun op => unary (evalVarOp cur i op)) ++
      varBlocksBitsAux vBlockSize vOps (cur + vBlockSize) (i + 1) rem

def clauseBlocksBitsAux (cBlockSize : ℕ) (cOps : List ClauseOp) :
    ℕ → List (Literal × Literal × Literal) → List Bool
  | _, [] => []
  | cur, (c0, c1, c2) :: cs =>
    (cOps.flatMap fun op =>
      unary (evalClauseOp cur (litVertex c0 true) (litVertex c1 false) (litVertex c2 true) op)) ++
    clauseBlocksBitsAux cBlockSize cOps (cur + cBlockSize) cs

def targetBits (vBlockSize cBlockSize : ℕ) (vOps : List VarOp) (cOps : List ClauseOp)
    (φ : ThreeCNF) : List Bool :=
  unary (1 + φ.numVars * (2 + vBlockSize) + φ.clauses.length * cBlockSize) ++
    varBlocksBitsAux vBlockSize vOps (1 + 2 * φ.numVars) 0 φ.numVars ++
    clauseBlocksBitsAux cBlockSize cOps (1 + 2 * φ.numVars + φ.numVars * vBlockSize) φ.clauses

/-!  StarBlock lines and Pairwise InterLeOne -/

def starBlockLines (r base target : ℕ) : List (List ℕ) :=
  ((bLines r).map fun l => l.map (· + (base + 1))) ++
  [target :: base :: (base + 1) :: (List.range (r - 3)).map fun d => base + 1 + bSize r + d]

def InterLeOne (l₁ l₂ : List ℕ) : Prop :=
  ∀ x ∈ l₁, ∀ y ∈ l₁, x ∈ l₂ → y ∈ l₂ → x = y

lemma InterLeOne.symm {l₁ l₂ : List ℕ} (h : InterLeOne l₁ l₂) : InterLeOne l₂ l₁ :=
  fun x hx₂ y hy₂ hx₁ hy₁ => h x hx₁ y hy₁ hx₂ hy₂

lemma pairwise_append_of {α : Type*} {R : α → α → Prop} {A B : List α}
    (hA : A.Pairwise R) (hB : B.Pairwise R) (hAB : ∀ a ∈ A, ∀ b ∈ B, R a b) :
    (A ++ B).Pairwise R :=
  List.pairwise_append.2 ⟨hA, hB, hAB⟩

lemma pairwise_flatMap_of {α β : Type*} {R : β → β → Prop} {l : List α} {f : α → List β}
    (hEach : ∀ a ∈ l, (f a).Pairwise R)
    (hCross : l.Pairwise fun a₁ a₂ => ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, R b₁ b₂) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [List.pairwise_cons] at hCross
    apply pairwise_append_of (hEach a (List.mem_cons_self ..))
    · exact ih (fun x hx => hEach x (List.mem_cons_of_mem _ hx)) hCross.2
    · intro b₁ hb₁ b₂ hb₂
      rw [List.mem_flatMap] at hb₂
      rcases hb₂ with ⟨a₂, ha₂, hb₂⟩
      exact hCross.1 a₂ ha₂ b₁ hb₁ b₂ hb₂

lemma pairwise_nodup_of_inter_le_one {ls : List (List ℕ)}
    (hlen : ∀ l ∈ ls, 2 ≤ l.length ∧ l.Nodup)
    (hpw : ls.Pairwise InterLeOne) : ls.Nodup := by
  refine hpw.imp_of_mem fun {l₁ l₂} h₁ _ hinter heq => ?_
  subst heq
  obtain ⟨hl, hnd⟩ := hlen l₁ h₁
  have hx : l₁[0]'(by omega) ∈ l₁ := List.getElem_mem _
  have hy : l₁[1]'(by omega) ∈ l₁ := List.getElem_mem _
  have h01 := hinter _ hx _ hy hx hy
  have hinj := List.nodup_iff_injective_getElem.1 hnd
  have hfin : (⟨0, by omega⟩ : Fin l₁.length) = ⟨1, by omega⟩ := hinj h01
  simp at hfin

lemma pairwise_inter_of_eq_or_nodup {ls : List (List ℕ)}
    (hpw : ls.Pairwise InterLeOne) :
    ∀ l₁ ∈ ls, ∀ l₂ ∈ ls, l₁ ≠ l₂ → InterLeOne l₁ l₂ := by
  induction ls with
  | nil => intro _ h; cases h
  | cons a as ih =>
    rw [List.pairwise_cons] at hpw
    intro l₁ hl₁ l₂ hl₂ hne
    simp only [List.mem_cons] at hl₁ hl₂
    rcases hl₁ with rfl | hl₁ <;> rcases hl₂ with rfl | hl₂
    · exact (hne rfl).elim
    · exact hpw.1 l₂ hl₂
    · exact (hpw.1 l₁ hl₁).symm
    · exact ih hpw.2 l₁ hl₁ l₂ hl₂ hne

lemma starBlockLines_props {r base target : ℕ} (hr : 4 ≤ r) (ht : target < base) :
    (∀ l ∈ starBlockLines r base target,
      l.length = r ∧ l.Pairwise (· < ·) ∧
      (∀ x ∈ l, x = target ∨ (base ≤ x ∧ x < base + starSize r)) ∧
      (∀ x ∈ l, ∀ y ∈ l, x < base → y < base → x = y)) ∧
    (starBlockLines r base target).Pairwise InterLeOne := by
  have hbsize : 1 ≤ bSize r := by unfold bSize; omega
  refine ⟨?_, ?_⟩
  · intro l hl
    unfold starBlockLines at hl
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hl
    rcases hl with ⟨l₀, hl₀, rfl⟩ | rfl
    · obtain ⟨hlen, hsort, hlt⟩ := bLines_props hr l₀ hl₀
      refine ⟨by simp [hlen], pairwise_lt_map hsort (fun _ _ _ _ h => by omega), ?_, ?_⟩
      · intro x hx
        rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
        have := hlt y hy
        right; unfold starSize; omega
      · intro x hx y hy hxb _
        rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; omega
    · refine ⟨by simp; omega, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
          rcases hx with rfl | rfl | ⟨d, _, rfl⟩ <;> omega
        · rw [List.pairwise_cons]
          refine ⟨?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
            rcases hx with rfl | ⟨d, _, rfl⟩ <;> omega
          · rw [List.pairwise_cons]
            refine ⟨?_, pairwise_lt_map (pairwise_lt_range (r - 3)) (fun _ _ _ _ h => by omega)⟩
            intro x hx
            rw [List.mem_map] at hx; rcases hx with ⟨d, _, rfl⟩; omega
      · intro x hx
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
        rcases hx with rfl | rfl | rfl | ⟨d, hd, rfl⟩
        · left; rfl
        · right; unfold starSize; omega
        · right; unfold starSize; omega
        · right; unfold starSize; omega
      · intro x hx y hy hxb hyb
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hx hy
        rcases hx with rfl | rfl | rfl | ⟨d, _, rfl⟩
        · rcases hy with rfl | rfl | rfl | ⟨d', _, rfl⟩ <;> first | rfl | omega
        all_goals omega
  · unfold starBlockLines
    apply pairwise_append_of
    · have hnd := bLines_nodup hr
      have hlin := bLines_linear hr
      have hpwB : (bLines r).Pairwise InterLeOne := by
        refine hnd.imp_of_mem fun {l₁ l₂} h₁ h₂ hne x hx₁ y hy₁ hx₂ hy₂ => ?_
        by_contra hxy
        exact hne (hlin l₁ h₁ l₂ h₂ x hx₁ y hy₁ hx₂ hy₂ hxy)
      rw [List.pairwise_map]
      refine hpwB.imp fun h x hx₁ y hy₁ hx₂ hy₂ => ?_
      rw [List.mem_map] at hx₁ hy₁ hx₂ hy₂
      rcases hx₁ with ⟨x₀, hx₀, rfl⟩; rcases hy₁ with ⟨y₀, hy₀, rfl⟩
      rcases hx₂ with ⟨x₁, hx₁', hx1eq⟩; rcases hy₂ with ⟨y₁, hy₁', hy1eq⟩
      have hx1 : x₁ = x₀ := by omega
      have hy1 : y₁ = y₀ := by omega
      rw [hx1] at hx₁'
      rw [hy1] at hy₁'
      rw [h x₀ hx₀ y₀ hy₀ hx₁' hy₁']
    · exact List.pairwise_singleton _ _
    · intro l₁ hl₁ l₂ hl₂
      rw [List.mem_map] at hl₁; rcases hl₁ with ⟨l₀, hl₀, rfl⟩
      rw [List.mem_singleton] at hl₂; subst hl₂
      obtain ⟨_, _, hlt⟩ := bLines_props hr l₀ hl₀
      intro x hx₁ y hy₁ hx₂ hy₂
      rw [List.mem_map] at hx₁ hy₁
      rcases hx₁ with ⟨x₀, hx₀, rfl⟩; rcases hy₁ with ⟨y₀, hy₀, rfl⟩
      have hx0lt := hlt x₀ hx₀
      have hy0lt := hlt y₀ hy₀
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hx₂ hy₂
      have hx_eq : x₀ + (base + 1) = base + 1 := by
        rcases hx₂ with h | h | h | ⟨d, _, h⟩ <;> omega
      have hy_eq : y₀ + (base + 1) = base + 1 := by
        rcases hy₂ with h | h | h | ⟨d, _, h⟩ <;> omega
      omega

lemma starBlock_inter_disjoint {r b₁ t₁ b₂ t₂ : ℕ} (hr : 4 ≤ r)
    (ht₁ : t₁ < b₁) (ht₂ : t₂ < b₂) (hdisj : b₁ + starSize r ≤ b₂) (ht₂_out : t₂ < b₁ ∨ b₁ + starSize r ≤ t₂) :
    ∀ l₁ ∈ starBlockLines r b₁ t₁, ∀ l₂ ∈ starBlockLines r b₂ t₂, InterLeOne l₁ l₂ := by
  intro l₁ hl₁ l₂ hl₂ x hx₁ y hy₁ hx₂ hy₂
  have hp1 := (starBlockLines_props hr ht₁).1 l₁ hl₁
  have hp2 := (starBlockLines_props hr ht₂).1 l₂ hl₂
  have h1x := hp1.2.2.1 x hx₁
  have h1y := hp1.2.2.1 y hy₁
  have h2x := hp2.2.2.1 x hx₂
  have h2y := hp2.2.2.1 y hy₂
  have hxb : x < b₂ := by rcases h1x with rfl | ⟨_, h⟩ <;> omega
  have hyb : y < b₂ := by rcases h1y with rfl | ⟨_, h⟩ <;> omega
  exact hp2.2.2.2 x hx₂ y hy₂ hxb hyb

lemma varBlockLines_eq (r cur i : ℕ) :
    varBlockLines r cur i =
      ((List.range (r - 2)).flatMap fun q => starBlockLines r (cur + q * starSize r) 0) ++
      [(1 + 2 * i) :: (2 + 2 * i) :: (List.range (r - 2)).map fun q => cur + q * starSize r] := by
  unfold varBlockLines varBlockLineOps bLinesVarOps starLineVarOps starBlockLines
  simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, evalVarOp]
  congr 1
  congr 1; funext q
  congr 1
  · congr 1; funext l; congr 1; funext x; omega
  · congr 1; simp only [List.cons.injEq, true_and]; exact ⟨by omega, by congr 1; funext d; omega⟩

lemma clauseBlockLines_eq (r cur l0 l1 l2 : ℕ) :
    clauseBlockLines r cur l0 l1 l2 =
      ((List.finRange 3).flatMap fun t =>
        starBlockLines r (cur + t.val * starSize r) (evalClauseOp cur l0 l1 l2 (.lit t))) ++
      ((List.finRange 3).flatMap fun t =>
        (List.range (r - 3)).flatMap fun q =>
          starBlockLines r (cur + (3 * starSize r + 4) + (t.val * (r - 3) + q) * starSize r) 0) ++
      ((List.finRange 3).map fun t =>
        (cur + t.val * starSize r) :: (cur + 3 * starSize r + t.val) :: (cur + 3 * starSize r + t.val + 1) ::
          (List.range (r - 3)).map fun q => cur + (3 * starSize r + 4) + (t.val * (r - 3) + q) * starSize r) := by
  unfold clauseBlockLines clauseBlockLineOps bLinesClauseOps starLineClauseOps starBlockLines
  simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, evalClauseOp]
  congr 1; congr 1
  · congr 1; funext t
    congr 1
    · congr 1; funext l; congr 1; funext x; omega
    · congr 1; simp only [List.cons.injEq, true_and]; exact ⟨by omega, by congr 1; funext d; omega⟩
  · congr 1; funext t; congr 1; funext q
    congr 1
    · congr 1; funext l; congr 1; funext x; omega
    · congr 1; simp only [List.cons.injEq, true_and]; exact ⟨by omega, by omega, by congr 1; funext d; omega⟩
  · congr 1; funext t
    simp only [List.cons.injEq, true_and]
    refine ⟨by omega, by omega, ?_⟩
    congr 1; funext q; omega

lemma varBlockLines_props {r cur i : ℕ} (hr : 4 ≤ r) (hcur : 2 + 2 * i < cur) :
    (∀ l ∈ varBlockLines r cur i,
      l.length = r ∧ l.Pairwise (· < ·) ∧
      (∀ x ∈ l, x = 0 ∨ x = 1 + 2 * i ∨ x = 2 + 2 * i ∨ (cur ≤ x ∧ x < cur + varBlockSize r)) ∧
      (∀ x ∈ l, x < cur + varBlockSize r)) ∧
    (varBlockLines r cur i).Pairwise InterLeOne := by
  have hss : 1 ≤ starSize r := by unfold starSize bSize; omega
  rw [varBlockLines_eq]
  refine ⟨?_, ?_⟩
  · intro l hl
    rw [List.mem_append, List.mem_flatMap, List.mem_singleton] at hl
    rcases hl with ⟨q, hq, hl⟩ | rfl
    · rw [List.mem_range] at hq
      have hp := (starBlockLines_props hr (base := cur + q * starSize r) (target := 0) (by omega)).1 l hl
      have hqbound : (q + 1) * starSize r ≤ varBlockSize r := by
        unfold varBlockSize; exact Nat.mul_le_mul_right _ hq
      refine ⟨hp.1, hp.2.1, ?_, ?_⟩
      · intro x hx
        rcases hp.2.2.1 x hx with rfl | ⟨h1, h2⟩
        · left; rfl
        · right; right; right; exact ⟨by nlinarith, by nlinarith⟩
      · intro x hx
        rcases hp.2.2.1 x hx with rfl | ⟨h1, h2⟩ <;> nlinarith
    · refine ⟨by simp; omega, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
          rcases hx with rfl | ⟨q, _, rfl⟩ <;> omega
        · rw [List.pairwise_cons]
          refine ⟨?_, pairwise_lt_map (pairwise_lt_range (r - 2)) (fun _ _ _ _ h => by nlinarith)⟩
          intro x hx
          rw [List.mem_map] at hx; rcases hx with ⟨q, _, rfl⟩; omega
      · intro x hx
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
        rcases hx with rfl | rfl | ⟨q, hq, rfl⟩
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right
          have : (q + 1) * starSize r ≤ varBlockSize r := by
            unfold varBlockSize; exact Nat.mul_le_mul_right _ hq
          exact ⟨by omega, by nlinarith⟩
      · intro x hx
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
        rcases hx with rfl | rfl | ⟨q, hq, rfl⟩
        · omega
        · omega
        · have : (q + 1) * starSize r ≤ varBlockSize r := by
            unfold varBlockSize; exact Nat.mul_le_mul_right _ hq
          nlinarith
  · apply pairwise_append_of
    · apply pairwise_flatMap_of
      · intro q hq; exact (starBlockLines_props hr (by omega)).2
      · refine (pairwise_lt_range (r - 2)).imp_of_mem fun {q₁ q₂} _ _ hlt => ?_
        exact starBlock_inter_disjoint hr (by omega) (by omega)
          (by have : (q₁ + 1) * starSize r ≤ q₂ * starSize r := Nat.mul_le_mul_right _ hlt; nlinarith)
          (Or.inl (by omega))
    · exact List.pairwise_singleton _ _
    · intro l₁ hl₁ l₂ hl₂
      rw [List.mem_flatMap] at hl₁; rcases hl₁ with ⟨q, hq, hl₁⟩
      rw [List.mem_range] at hq
      rw [List.mem_singleton] at hl₂; subst hl₂
      have hp := (starBlockLines_props hr (base := cur + q * starSize r) (target := 0) (by omega)).1 l₁ hl₁
      intro x hx₁ y hy₁ hx₂ hy₂
      have hfin : ∀ z, z ∈ l₁ → z ∈ ((1 + 2 * i) :: (2 + 2 * i) :: (List.range (r - 2)).map fun q' => cur + q' * starSize r) →
          z = cur + q * starSize r := by
        intro z hz₁ hz₂
        have hz_range := hp.2.2.1 z hz₁
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hz₂
        rcases hz₂ with rfl | rfl | ⟨q', hq', rfl⟩
        · rcases hz_range with h | ⟨h, _⟩ <;> omega
        · rcases hz_range with h | ⟨h, _⟩ <;> omega
        · rcases hz_range with h | ⟨h1, h2⟩
          · omega
          · have hqq : q' = q := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : (q' + 1) * starSize r ≤ q * starSize r := Nat.mul_le_mul_right _ hlt
                nlinarith
              · have : (q + 1) * starSize r ≤ q' * starSize r := Nat.mul_le_mul_right _ hgt
                nlinarith
            subst hqq; rfl
      rw [hfin x hx₁ hx₂, hfin y hy₁ hy₂]

lemma clauseBlockLines_props {r cur l0 l1 l2 : ℕ} (hr : 4 ≤ r)
    (hcur0 : 0 < cur) (hl0 : l0 < cur) (hl1 : l1 < cur) (hl2 : l2 < cur) :
    (∀ l ∈ clauseBlockLines r cur l0 l1 l2,
      l.length = r ∧ l.Pairwise (· < ·) ∧
      (∀ x ∈ l, x < cur + clauseBlockSize r) ∧
      (∀ x ∈ l, ∀ y ∈ l, x < cur → y < cur → x = y)) ∧
    (clauseBlockLines r cur l0 l1 l2).Pairwise InterLeOne := by
  have hss : 1 ≤ starSize r := by unfold starSize bSize; omega
  have hcb_eq : clauseBlockSize r = 3 * starSize r + 4 + 3 * (r - 3) * starSize r := rfl
  let uBase := 3 * starSize r
  let sBase := uBase + 4
  have hl_lt : ∀ t : Fin 3, evalClauseOp cur l0 l1 l2 (.lit t) < cur := by
    intro t; fin_cases t <;> simpa [evalClauseOp]
  rw [clauseBlockLines_eq]
  refine ⟨?_, ?_⟩
  · intro l hl
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_range,
      List.mem_map] at hl
    rcases hl with (⟨t, hl⟩ | ⟨t, q, hq, hl⟩) | ⟨t, rfl⟩
    · have hp := (starBlockLines_props hr (base := cur + t.val * starSize r)
        (target := evalClauseOp cur l0 l1 l2 (.lit t)) (by have := hl_lt t; omega)).1 l hl
      have ht_le : (t.val + 1) * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega)
      refine ⟨hp.1, hp.2.1, ?_, ?_⟩
      · intro x hx
        rcases hp.2.2.1 x hx with rfl | ⟨_, h2⟩
        · have := hl_lt t; omega
        · nlinarith
      · intro x hx y hy hxc hyc
        exact hp.2.2.2 x hx y hy (by omega) (by omega)
    · have hp := (starBlockLines_props hr (base := cur + (3 * starSize r + 4) + (t.val * (r - 3) + q) * starSize r)
        (target := 0) (by omega)).1 l hl
      have hidx_lt : t.val * (r - 3) + q < 3 * (r - 3) := by
        have : (t.val + 1) * (r - 3) ≤ 3 * (r - 3) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hmul_le : (t.val * (r - 3) + q + 1) * starSize r ≤ 3 * (r - 3) * starSize r :=
        Nat.mul_le_mul_right _ hidx_lt
      refine ⟨hp.1, hp.2.1, ?_, ?_⟩
      · intro x hx
        rcases hp.2.2.1 x hx with rfl | ⟨_, h2⟩
        · omega
        · nlinarith
      · intro x hx y hy hxc hyc
        exact hp.2.2.2 x hx y hy (by omega) (by omega)
    · refine ⟨by simp; omega, ?_, ?_, ?_⟩
      · have ht_le : (t.val + 1) * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega)
        have ht_lt : t.val * starSize r < 3 * starSize r := by nlinarith
        rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
          rcases hx with rfl | rfl | ⟨q, _, rfl⟩ <;> omega
        · rw [List.pairwise_cons]
          refine ⟨?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
            rcases hx with rfl | ⟨q, _, rfl⟩ <;> omega
          · rw [List.pairwise_cons]
            refine ⟨?_, pairwise_lt_map (pairwise_lt_range (r - 3)) (fun _ _ _ _ h => by nlinarith)⟩
            intro x hx
            rw [List.mem_map] at hx; rcases hx with ⟨q, _, rfl⟩; omega
      · intro x hx
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
        rcases hx with rfl | rfl | rfl | ⟨q, hq, rfl⟩
        · have : t.val * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega)
          omega
        · omega
        · omega
        · have hidx_lt : t.val * (r - 3) + q < 3 * (r - 3) := by
            have : (t.val + 1) * (r - 3) ≤ 3 * (r - 3) := Nat.mul_le_mul_right _ (by omega)
            nlinarith
          have hmul_le : (t.val * (r - 3) + q + 1) * starSize r ≤ 3 * (r - 3) * starSize r :=
            Nat.mul_le_mul_right _ hidx_lt
          nlinarith
      · intro x hx y _ hxc _
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
        rcases hx with rfl | rfl | rfl | ⟨_, _, rfl⟩ <;> omega
  · -- Pairwise InterLeOne inside clauseBlockLines
    have hfin3 : (List.finRange 3).Pairwise (fun a b : Fin 3 => a.val < b.val) := by decide
    apply pairwise_append_of
    · apply pairwise_append_of
      · -- litStars pairwise
        apply pairwise_flatMap_of
        · intro t _; exact (starBlockLines_props hr (by have := hl_lt t; omega)).2
        · refine hfin3.imp fun {t₁ t₂} hlt => ?_
          exact starBlock_inter_disjoint hr (by have := hl_lt t₁; omega) (by have := hl_lt t₂; omega)
            (by have : (t₁.val + 1) * starSize r ≤ t₂.val * starSize r := Nat.mul_le_mul_right _ hlt; nlinarith)
            (Or.inl (by have := hl_lt t₂; omega))
      · -- swStars pairwise
        apply pairwise_flatMap_of
        · intro t _
          apply pairwise_flatMap_of
          · intro q _; exact (starBlockLines_props hr (by omega)).2
          · refine (pairwise_lt_range (r - 3)).imp_of_mem fun {q₁ q₂} _ _ hlt => ?_
            exact starBlock_inter_disjoint hr (by omega) (by omega)
              (by have : (t.val * (r - 3) + q₁ + 1) * starSize r ≤ (t.val * (r - 3) + q₂) * starSize r :=
                    Nat.mul_le_mul_right _ (by omega); nlinarith)
              (Or.inl (by omega))
        · refine hfin3.imp fun {t₁ t₂} hlt l₁ hl₁ l₂ hl₂ => ?_
          rw [List.mem_flatMap] at hl₁ hl₂
          rcases hl₁ with ⟨q₁, hq₁, hl₁⟩; rcases hl₂ with ⟨q₂, hq₂, hl₂⟩
          rw [List.mem_range] at hq₁ hq₂
          have hidx : t₁.val * (r - 3) + q₁ + 1 ≤ t₂.val * (r - 3) + q₂ := by
            have : (t₁.val + 1) * (r - 3) ≤ t₂.val * (r - 3) := Nat.mul_le_mul_right _ hlt
            nlinarith
          exact starBlock_inter_disjoint hr (by omega) (by omega)
            (by have := Nat.mul_le_mul_right (starSize r) hidx; nlinarith)
            (Or.inl (by omega)) l₁ hl₁ l₂ hl₂
      · -- litStars vs swStars
        intro l₁ hl₁ l₂ hl₂
        rw [List.mem_flatMap] at hl₁ hl₂
        rcases hl₁ with ⟨t₁, _, hl₁⟩
        rcases hl₂ with ⟨t₂, _, hl₂⟩
        rw [List.mem_flatMap] at hl₂; rcases hl₂ with ⟨q₂, _, hl₂⟩
        have hle : (t₁.val + 1) * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hle
        exact starBlock_inter_disjoint hr (by have := hl_lt t₁; omega) (by omega)
          (by omega) (Or.inl (by omega)) l₁ hl₁ l₂ hl₂
    · -- clLines pairwise
      rw [List.pairwise_map]
      refine hfin3.imp fun {t₁ t₂} hlt x hx₁ y hy₁ hx₂ hy₂ => ?_
      have hmem_cl : ∀ t : Fin 3, ∀ z,
          z ∈ ((cur + t.val * starSize r) :: (cur + 3 * starSize r + t.val) :: (cur + 3 * starSize r + t.val + 1) ::
            (List.range (r - 3)).map fun q => cur + (3 * starSize r + 4) + (t.val * (r - 3) + q) * starSize r) →
          z = cur + t.val * starSize r ∨ z = cur + 3 * starSize r + t.val ∨ z = cur + 3 * starSize r + t.val + 1 ∨
          (∃ q < r - 3, z = cur + (3 * starSize r + 4) + (t.val * (r - 3) + q) * starSize r) := by
        intro t z hz
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hz
        rcases hz with rfl | rfl | rfl | ⟨q, hq, rfl⟩
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; exact ⟨q, hq, rfl⟩
      have hcommon : ∀ z,
          z ∈ ((cur + t₁.val * starSize r) :: (cur + 3 * starSize r + t₁.val) :: (cur + 3 * starSize r + t₁.val + 1) ::
            (List.range (r - 3)).map fun q => cur + (3 * starSize r + 4) + (t₁.val * (r - 3) + q) * starSize r) →
          z ∈ ((cur + t₂.val * starSize r) :: (cur + 3 * starSize r + t₂.val) :: (cur + 3 * starSize r + t₂.val + 1) ::
            (List.range (r - 3)).map fun q => cur + (3 * starSize r + 4) + (t₂.val * (r - 3) + q) * starSize r) →
          z = cur + 3 * starSize r + t₂.val := by
        intro z hz1 hz2
        have h1 := hmem_cl t₁ z hz1
        have h2 := hmem_cl t₂ z hz2
        have ht1_lt : t₁.val * starSize r < 3 * starSize r := by
          have : (t₁.val + 1) * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega); nlinarith
        have ht2_lt : t₂.val * starSize r < 3 * starSize r := by
          have : (t₂.val + 1) * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega); nlinarith
        have hlt_mul : t₁.val * starSize r < t₂.val * starSize r := by
          have : (t₁.val + 1) * starSize r ≤ t₂.val * starSize r := Nat.mul_le_mul_right _ hlt; nlinarith
        rcases h1 with rfl | rfl | rfl | ⟨q₁, hq₁, rfl⟩ <;>
          rcases h2 with h | h | h | ⟨q₂, hq₂, h⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · have hidx : t₁.val * (r - 3) + q₁ + 1 ≤ t₂.val * (r - 3) + q₂ := by
            have : (t₁.val + 1) * (r - 3) ≤ t₂.val * (r - 3) := Nat.mul_le_mul_right _ hlt
            nlinarith
          have := Nat.mul_le_mul_right (starSize r) hidx
          nlinarith
      rw [hcommon x hx₁ hx₂, hcommon y hy₁ hy₂]
    · -- (litStars ++ swStars) vs clLines
      intro l₁ hl₁ l₂ hl₂
      rw [List.mem_map] at hl₂; rcases hl₂ with ⟨t₂, _, rfl⟩
      rw [List.mem_append] at hl₁
      rcases hl₁ with hl₁ | hl₁
      · rw [List.mem_flatMap] at hl₁; rcases hl₁ with ⟨t₁, _, hl₁⟩
        have hp := (starBlockLines_props hr (base := cur + t₁.val * starSize r)
          (target := evalClauseOp cur l0 l1 l2 (.lit t₁)) (by have := hl_lt t₁; omega)).1 l₁ hl₁
        have honly : ∀ z, z ∈ l₁ →
            z ∈ ((cur + t₂.val * starSize r) :: (cur + 3 * starSize r + t₂.val) :: (cur + 3 * starSize r + t₂.val + 1) ::
              (List.range (r - 3)).map fun q => cur + (3 * starSize r + 4) + (t₂.val * (r - 3) + q) * starSize r) →
            z = cur + t₁.val * starSize r := by
          intro z hz₁ hz₂
          have hz_r := hp.2.2.1 z hz₁
          have ht1_u : (t₁.val + 1) * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega)
          have ht1_u' : t₁.val * starSize r + starSize r ≤ 3 * starSize r := by nlinarith
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hz₂
          rcases hz₂ with rfl | rfl | rfl | ⟨q, _, rfl⟩
          · rcases hz_r with h | ⟨h1, h2⟩
            · have := hl_lt t₁; omega
            · have hteq : t₂.val = t₁.val := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hm : (t₂.val + 1) * starSize r ≤ t₁.val * starSize r := Nat.mul_le_mul_right _ hlt
                  rw [Nat.succ_mul] at hm; omega
                · have hm : (t₁.val + 1) * starSize r ≤ t₂.val * starSize r := Nat.mul_le_mul_right _ hgt
                  rw [Nat.succ_mul] at hm; omega
              rw [hteq]
          · rcases hz_r with h | ⟨h1, h2⟩
            · have := hl_lt t₁; omega
            · omega
          · rcases hz_r with h | ⟨h1, h2⟩
            · have := hl_lt t₁; omega
            · omega
          · rcases hz_r with h | ⟨h1, h2⟩
            · have := hl_lt t₁; omega
            · omega
        intro x hx₁ y hy₁ hx₂ hy₂
        rw [honly x hx₁ hx₂, honly y hy₁ hy₂]
      · rw [List.mem_flatMap] at hl₁; rcases hl₁ with ⟨t₁, _, hl₁⟩
        rw [List.mem_flatMap] at hl₁; rcases hl₁ with ⟨q₁, hq₁, hl₁⟩
        rw [List.mem_range] at hq₁
        let off₁ := cur + (3 * starSize r + 4) + (t₁.val * (r - 3) + q₁) * starSize r
        have hp := (starBlockLines_props hr (base := off₁) (target := 0) (by omega)).1 l₁ hl₁
        have honly : ∀ z, z ∈ l₁ →
            z ∈ ((cur + t₂.val * starSize r) :: (cur + 3 * starSize r + t₂.val) :: (cur + 3 * starSize r + t₂.val + 1) ::
              (List.range (r - 3)).map fun q => cur + (3 * starSize r + 4) + (t₂.val * (r - 3) + q) * starSize r) →
            z = off₁ := by
          intro z hz₁ hz₂
          have hz_r := hp.2.2.1 z hz₁
          have ht2_u : t₂.val * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega)
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hz₂
          rcases hz₂ with rfl | rfl | rfl | ⟨q₂, hq₂, rfl⟩
          · rcases hz_r with h | ⟨h1, h2⟩ <;> (dsimp [off₁] at *; omega)
          · rcases hz_r with h | ⟨h1, h2⟩ <;> (dsimp [off₁] at *; omega)
          · rcases hz_r with h | ⟨h1, h2⟩ <;> (dsimp [off₁] at *; omega)
          · rcases hz_r with h | ⟨h1, h2⟩
            · omega
            · have hidx : t₂.val * (r - 3) + q₂ = t₁.val * (r - 3) + q₁ := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hm : (t₂.val * (r - 3) + q₂ + 1) * starSize r ≤ (t₁.val * (r - 3) + q₁) * starSize r :=
                    Nat.mul_le_mul_right _ hlt
                  rw [Nat.succ_mul] at hm; dsimp [off₁] at h1; omega
                · have hm : (t₁.val * (r - 3) + q₁ + 1) * starSize r ≤ (t₂.val * (r - 3) + q₂) * starSize r :=
                    Nat.mul_le_mul_right _ hgt
                  rw [Nat.succ_mul] at hm; dsimp [off₁] at h2; omega
              dsimp [off₁]; rw [hidx]
        intro x hx₁ y hy₁ hx₂ hy₂
        rw [honly x hx₁ hx₂, honly y hy₁ hy₂]

lemma varBlocksLinesAux_props {r cur i rem : ℕ} (hr : 4 ≤ r) (hcur : 1 + 2 * (i + rem) ≤ cur) :
    (∀ l ∈ varBlocksLinesAux r cur i rem,
      l.length = r ∧ l.Pairwise (· < ·) ∧
      (∀ x ∈ l, x = 0 ∨ (1 + 2 * i ≤ x ∧ x < 1 + 2 * (i + rem)) ∨ (cur ≤ x ∧ x < cur + rem * varBlockSize r)) ∧
      (∀ x ∈ l, x < cur + rem * varBlockSize r)) ∧
    (varBlocksLinesAux r cur i rem).Pairwise InterLeOne := by
  induction rem generalizing cur i with
  | zero => simp [varBlocksLinesAux]
  | succ rem ih =>
    simp only [varBlocksLinesAux]
    have hp1 := varBlockLines_props hr (cur := cur) (i := i) (by omega)
    have hcur2 : 1 + 2 * (i + 1 + rem) ≤ cur + varBlockSize r := by omega
    have hp2 := ih hcur2
    have hvb_eq : cur + varBlockSize r + rem * varBlockSize r = cur + (rem + 1) * varBlockSize r := by
      rw [Nat.succ_mul]; omega
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.mem_append] at hl
      rcases hl with hl | hl
      · obtain ⟨hlen, hsort, hmem, hlt⟩ := hp1.1 l hl
        refine ⟨hlen, hsort, ?_, ?_⟩
        · intro x hx
          rcases hmem x hx with rfl | rfl | rfl | ⟨h1, h2⟩
          · left; rfl
          · right; left; omega
          · right; left; omega
          · right; right; rw [← hvb_eq]; omega
        · intro x hx; have := hlt x hx; rw [← hvb_eq]; omega
      · obtain ⟨hlen, hsort, hmem, hlt⟩ := hp2.1 l hl
        refine ⟨hlen, hsort, ?_, ?_⟩
        · intro x hx
          rcases hmem x hx with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rfl
          · right; left; omega
          · right; right; rw [← hvb_eq]; omega
        · intro x hx; have := hlt x hx; rw [← hvb_eq]; omega
    · apply pairwise_append_of hp1.2 hp2.2
      intro l₁ hl₁ l₂ hl₂ x hx₁ y hy₁ hx₂ hy₂
      have hm1 := (hp1.1 l₁ hl₁).2.2.1
      have hm2 := (hp2.1 l₂ hl₂).2.2.1
      have h0 : ∀ z, z ∈ l₁ → z ∈ l₂ → z = 0 := by
        intro z hz₁ hz₂
        have h2m := hm2 z hz₂
        rcases hm1 z hz₁ with rfl | rfl | rfl | ⟨h1, h2⟩ <;>
          rcases h2m with h | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> first | rfl | omega
      rw [h0 x hx₁ hx₂, h0 y hy₁ hy₂]

lemma clauseBlocksLinesAux_props {r cur n : ℕ} {cs : List (Literal × Literal × Literal)}
    (hr : 4 ≤ r) (hcur : 1 + 2 * n ≤ cur)
    (hw : ∀ c ∈ cs, c.1.var < n ∧ c.2.1.var < n ∧ c.2.2.var < n) :
    (∀ l ∈ clauseBlocksLinesAux r cur cs,
      l.length = r ∧ l.Pairwise (· < ·) ∧
      (∀ x ∈ l, x < cur + cs.length * clauseBlockSize r) ∧
      (∀ x ∈ l, ∀ y ∈ l, x < cur → y < cur → x = y)) ∧
    (clauseBlocksLinesAux r cur cs).Pairwise InterLeOne := by
  induction cs generalizing cur with
  | nil => simp [clauseBlocksLinesAux]
  | cons c cs ih =>
    rcases c with ⟨c0, c1, c2⟩
    obtain ⟨hv0, hv1, hv2⟩ := hw (c0, c1, c2) (List.mem_cons_self ..)
    dsimp only at hv0 hv1 hv2
    have hl0 : litVertex c0 true < cur := by cases h : c0.pos <;> (simp only [litVertex, h]; dsimp; omega)
    have hl1 : litVertex c1 false < cur := by cases h : c1.pos <;> (simp only [litVertex, h]; dsimp; omega)
    have hl2 : litVertex c2 true < cur := by cases h : c2.pos <;> (simp only [litVertex, h]; dsimp; omega)
    have hp1 := clauseBlockLines_props hr (by omega) hl0 hl1 hl2
    have hp2 := ih (cur := cur + clauseBlockSize r) (by omega) (fun c' hc' => hw c' (List.mem_cons_of_mem _ hc'))
    have hcb_eq : cur + clauseBlockSize r + cs.length * clauseBlockSize r =
        cur + (cs.length + 1) * clauseBlockSize r := by rw [Nat.succ_mul]; omega
    simp only [clauseBlocksLinesAux, List.length_cons]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.mem_append] at hl
      rcases hl with hl | hl
      · obtain ⟨hlen, hsort, hlt, huniq⟩ := hp1.1 l hl
        exact ⟨hlen, hsort, fun x hx => by have := hlt x hx; omega, huniq⟩
      · obtain ⟨hlen, hsort, hlt, huniq⟩ := hp2.1 l hl
        refine ⟨hlen, hsort, fun x hx => by have := hlt x hx; omega,
          fun x hx y hy hxc hyc => huniq x hx y hy (by omega) (by omega)⟩
    · apply pairwise_append_of hp1.2 hp2.2
      intro l₁ hl₁ l₂ hl₂ x hx₁ y hy₁ hx₂ hy₂
      have hlt1 := (hp1.1 l₁ hl₁).2.2.1
      have huniq2 := (hp2.1 l₂ hl₂).2.2.2
      exact huniq2 x hx₂ y hy₂ (hlt1 x hx₁) (hlt1 y hy₁)

lemma rawLines_props {r : ℕ} (hr : 4 ≤ r) (φ : ThreeCNF) :
    (∀ l ∈ rawLines r φ, l.length = r ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < totalPoints r φ) ∧
    (rawLines r φ).Pairwise InterLeOne ∧
    (rawLines r φ).Nodup := by
  let n := φ.numVars
  let mid := 1 + 2 * n + n * varBlockSize r
  have hpV := varBlocksLinesAux_props hr (cur := 1 + 2 * n) (i := 0) (rem := n) (by omega)
  have hpC := clauseBlocksLinesAux_props hr (cur := mid) (n := n) (cs := φ.clauses) (by omega) φ.wellFormed
  have htot : mid + φ.clauses.length * clauseBlockSize r = totalPoints r φ := by
    dsimp [mid, totalPoints, n]; ring
  have hall : ∀ l ∈ rawLines r φ, l.length = r ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < totalPoints r φ := by
    intro l hl
    unfold rawLines at hl
    rw [List.mem_append] at hl
    rcases hl with hl | hl
    · obtain ⟨hlen, hsort, _, hlt⟩ := hpV.1 l hl
      exact ⟨hlen, hsort, fun x hx => by have := hlt x hx; omega⟩
    · obtain ⟨hlen, hsort, hlt, _⟩ := hpC.1 l hl
      exact ⟨hlen, hsort, fun x hx => by have := hlt x hx; omega⟩
  have hpw : (rawLines r φ).Pairwise InterLeOne := by
    unfold rawLines
    apply pairwise_append_of hpV.2 hpC.2
    intro l₁ hl₁ l₂ hl₂ x hx₁ y hy₁ hx₂ hy₂
    have hlt1 := (hpV.1 l₁ hl₁).2.2.2
    have huniq2 := (hpC.1 l₂ hl₂).2.2.2
    exact huniq2 x hx₂ y hy₂ (hlt1 x hx₁) (hlt1 y hy₁)
  have hnd : (rawLines r φ).Nodup :=
    pairwise_nodup_of_inter_le_one (fun l hl => ⟨by have := (hall l hl).1; omega, pairwise_lt_nodup (hall l hl).2.1⟩) hpw
  exact ⟨hall, hpw, hnd⟩

def reducePLS (r : ℕ) (hr : 4 ≤ r) (φ : ThreeCNF) : PartialLinearSpace r where
  numPoints := totalPoints r φ
  lines := (rawLines r φ).pmap (fun l (hl : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < totalPoints r φ) =>
      toFinsetLine (totalPoints r φ) l hl.2)
    (fun l hl => ⟨(rawLines_props hr φ).1 l hl |>.2.1, (rawLines_props hr φ).1 l hl |>.2.2⟩)
  nodup := by
    have hprops := rawLines_props hr φ
    refine List.Nodup.pmap ?_ hprops.2.2
    intro l₁ hl₁ l₂ hl₂ heq
    exact (toFinsetLine_inj hl₁.1 hl₂.1).1 heq
  uniform := by
    intro lf hlf
    rw [List.mem_pmap] at hlf
    rcases hlf with ⟨l, hl, rfl⟩
    have hp := (rawLines_props hr φ).1 l hl
    rw [card_toFinsetLine (pairwise_lt_nodup hp.2.1), hp.1]
  linear := by
    intro lf₁ hlf₁ lf₂ hlf₂ hne
    rw [List.mem_pmap] at hlf₁ hlf₂
    rcases hlf₁ with ⟨l₁, hl₁, rfl⟩
    rcases hlf₂ with ⟨l₂, hl₂, rfl⟩
    have hne' : l₁ ≠ l₂ := fun h => hne (by subst h; rfl)
    have hinter := pairwise_inter_of_eq_or_nodup (rawLines_props hr φ).2.1 l₁ hl₁ l₂ hl₂ hne'
    exact card_inter_toFinsetLine_le_one hinter

/-!  Encoding equality: encodePLS r (reducePLS r hr φ) = targetBits ... φ -/

lemma list_flatMap_flatten {α β : Type*} (f : α → List β) (ls : List (List α)) :
    ls.flatten.flatMap f = ls.flatMap (fun l => l.flatMap f) := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [List.flatMap_append, ih]

lemma flatMap_varBlocksLinesAux (r cur i rem : ℕ) :
    (varBlocksLinesAux r cur i rem).flatMap (fun l => l.flatMap unary) =
      varBlocksBitsAux (varBlockSize r) (varBlockLineOps r).flatten cur i rem := by
  induction rem generalizing cur i with
  | zero => simp [varBlocksLinesAux, varBlocksBitsAux]
  | succ rem ih =>
    simp only [varBlocksLinesAux, varBlocksBitsAux, List.flatMap_append, ih]
    congr 1
    unfold varBlockLines
    rw [List.flatMap_map, list_flatMap_flatten]
    congr 1; funext ops
    rw [List.flatMap_map]

lemma flatMap_clauseBlocksLinesAux (r cur : ℕ) (cs : List (Literal × Literal × Literal)) :
    (clauseBlocksLinesAux r cur cs).flatMap (fun l => l.flatMap unary) =
      clauseBlocksBitsAux (clauseBlockSize r) (clauseBlockLineOps r).flatten cur cs := by
  induction cs generalizing cur with
  | nil => simp [clauseBlocksLinesAux, clauseBlocksBitsAux]
  | cons c cs ih =>
    rcases c with ⟨c0, c1, c2⟩
    simp only [clauseBlocksLinesAux, clauseBlocksBitsAux, List.flatMap_append, ih]
    congr 1
    unfold clauseBlockLines
    rw [List.flatMap_map, list_flatMap_flatten]
    congr 1; funext ops
    rw [List.flatMap_map]

lemma encodePLS_reducePLS {r : ℕ} (hr : 4 ≤ r) (φ : ThreeCNF) :
    encodePLS r (reducePLS r hr φ) =
      targetBits (varBlockSize r) (clauseBlockSize r)
        (varBlockLineOps r).flatten (clauseBlockLineOps r).flatten φ := by
  unfold encodePLS reducePLS targetBits
  rw [List.append_assoc]
  refine congrArg₂ (· ++ ·) rfl ?_
  have hpmap : ∀ (ls : List (List ℕ)) (h : ∀ l ∈ ls, l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < totalPoints r φ),
      (ls.pmap (fun l (hl : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < totalPoints r φ) =>
        toFinsetLine (totalPoints r φ) l hl.2) h).flatMap
        (fun lf => ((List.finRange (totalPoints r φ)).filter fun v => decide (v ∈ lf)).flatMap fun v => unary v.val) =
      ls.flatMap (fun l => l.flatMap unary) := by
    intro ls h
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.pmap, List.flatMap_cons]
      rw [encode_line_eq (h l (List.mem_cons_self ..)).1,
        ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]
  dsimp only
  rw [hpmap]
  unfold rawLines
  rw [List.flatMap_append, flatMap_varBlocksLinesAux, flatMap_clauseBlocksLinesAux]

/-!  Correctness: Satisfiable φ ↔ HasProperHyperplane (reducePLS r hr φ) -/

lemma starBlock_forced {r base target : ℕ} (hr : 4 ≤ r) (ht : target < base)
    (H : Finset ℕ) (hH : ∀ l ∈ starBlockLines r base target, (l.toFinset ∩ H).card = 1 ∨ l.toFinset ⊆ H) :
    (∀ x, base + 1 ≤ x → x < base + 1 + bSize r → x ∈ H) ∧
    (base ∈ H ↔ target ∈ H) ∧
    (∀ d < r - 3, base + 1 + bSize r + d ∈ H ↔ target ∈ H) := by
  have hB : ∀ x, base + 1 ≤ x → x < base + 1 + bSize r → x ∈ H := by
    let H' : Finset ℕ := (Finset.range (bSize r)).filter fun y => y + (base + 1) ∈ H
    have hH' : ∀ l ∈ bLines r, (l.toFinset ∩ H').card = 1 ∨ l.toFinset ⊆ H' := by
      intro l hl
      have hl_mem : l.map (· + (base + 1)) ∈ starBlockLines r base target :=
        List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩)
      have hlt := (bLines_props hr l hl).2.2
      have himg : (l.toFinset ∩ H').image (· + (base + 1)) = (l.map (· + (base + 1))).toFinset ∩ H := by
        ext z
        simp only [Finset.mem_image, Finset.mem_inter, List.mem_toFinset, H', Finset.mem_filter,
          Finset.mem_range, List.mem_map]
        constructor
        · rintro ⟨y, ⟨hyl, _, hyH⟩, rfl⟩
          exact ⟨⟨y, hyl, rfl⟩, hyH⟩
        · rintro ⟨⟨y, hyl, rfl⟩, hyH⟩
          exact ⟨y, ⟨hyl, hlt y hyl, hyH⟩, rfl⟩
      rcases hH _ hl_mem with h1 | hsub
      · left
        rw [← Finset.card_image_of_injective _ (fun a b h => Nat.add_right_cancel h : Function.Injective (· + (base + 1))), himg]
        exact h1
      · right
        intro y hy
        rw [List.mem_toFinset] at hy
        simp only [H', Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt y hy, hsub (List.mem_toFinset.2 (List.mem_map.2 ⟨y, hy, rfl⟩))⟩
    have hsub := bLines_no_proper_hyperplane hr H' hH'
    intro x hx1 hx2
    have hmem : x - (base + 1) ∈ H' := hsub (Finset.mem_range.2 (by omega))
    simp only [H', Finset.mem_filter] at hmem
    have : x - (base + 1) + (base + 1) = x := by omega
    exact this ▸ hmem.2
  have hbsize : 1 ≤ bSize r := by unfold bSize; omega
  have hapex : base + 1 ∈ H := hB (base + 1) le_rfl (by omega)
  let sl := target :: base :: (base + 1) :: (List.range (r - 3)).map fun d => base + 1 + bSize r + d
  have hsl : (sl.toFinset ∩ H).card = 1 ∨ sl.toFinset ⊆ H :=
    hH sl (List.mem_append_right _ (List.mem_singleton_self _))
  have hmem_t : target ∈ sl.toFinset := List.mem_toFinset.2 (List.mem_cons_self ..)
  have hmem_b : base ∈ sl.toFinset := List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hmem_a : base + 1 ∈ sl.toFinset :=
    List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hmem_d : ∀ d < r - 3, base + 1 + bSize r + d ∈ sl.toFinset := fun d hd =>
    List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨d, List.mem_range.2 hd, rfl⟩))))
  have hequiv : ∀ z ∈ sl.toFinset, z ≠ base + 1 → (z ∈ H ↔ target ∈ H) := by
    intro z hz hzne
    constructor
    · intro hzH
      have hsub := finset_subset_of_two_mem hsl hzne hz hmem_a hzH hapex
      exact hsub hmem_t
    · intro htH
      have hsub := finset_subset_of_two_mem hsl (by omega) hmem_t hmem_a htH hapex
      exact hsub hz
  refine ⟨hB, hequiv base hmem_b (by omega), fun d hd => hequiv _ (hmem_d d hd) (by omega)⟩

lemma starBlock_valid {r base target : ℕ} (hr : 4 ≤ r) (ht : target < base)
    (H : Finset ℕ)
    (hB : ∀ x, base + 1 ≤ x → x < base + 1 + bSize r → x ∈ H)
    (hb : base ∈ H ↔ target ∈ H)
    (hd : ∀ d < r - 3, base + 1 + bSize r + d ∈ H ↔ target ∈ H) :
    ∀ l ∈ starBlockLines r base target, (l.toFinset ∩ H).card = 1 ∨ l.toFinset ⊆ H := by
  have hbsize : 1 ≤ bSize r := by unfold bSize; omega
  intro l hl
  unfold starBlockLines at hl
  rw [List.mem_append, List.mem_map, List.mem_singleton] at hl
  rcases hl with ⟨l₀, hl₀, rfl⟩ | rfl
  · right
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have := (bLines_props hr l₀ hl₀).2.2 y hy
    exact hB _ (by omega) (by omega)
  · by_cases htH : target ∈ H
    · right
      intro x hx
      rw [List.mem_toFinset] at hx
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
      rcases hx with rfl | rfl | rfl | ⟨d, hd', rfl⟩
      · exact htH
      · exact hb.2 htH
      · exact hB (base + 1) le_rfl (by omega)
      · exact (hd d hd').2 htH
    · left
      have heq : (target :: base :: (base + 1) ::
          (List.range (r - 3)).map fun d => base + 1 + bSize r + d).toFinset ∩ H = {base + 1} := by
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, List.mem_map,
          List.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | ⟨d, hd', rfl⟩, hxH⟩
          · exact (htH hxH).elim
          · exact (htH (hb.1 hxH)).elim
          · rfl
          · exact (htH ((hd d hd').1 hxH)).elim
        · rintro rfl
          exact ⟨Or.inr (Or.inr (Or.inl rfl)), hB (base + 1) le_rfl (by omega)⟩
      rw [heq]; simp

def clauseAuxVal (e0 e1 e2 : Bool) (k : ℕ) : Bool :=
  if e1 then (match k with | 0 => e0 | 1 => false | 2 => false | _ => e2)
  else if e0 then (match k with | 0 => false | 1 => true | 2 => false | _ => e2)
  else (match k with | 0 => e0 | 1 => false | 2 => true | _ => false)

lemma clauseAuxVal_triple (e0 e1 e2 : Bool) (h : (e0 || e1 || e2) = true) (t : Fin 3) :
    let w : Bool := if t.val = 0 then !e0 else if t.val = 1 then e1 else !e2
    (w = true ∧ clauseAuxVal e0 e1 e2 t.val ≠ true ∧ clauseAuxVal e0 e1 e2 (t.val + 1) ≠ true) ∨
    (w ≠ true ∧ clauseAuxVal e0 e1 e2 t.val = true ∧ clauseAuxVal e0 e1 e2 (t.val + 1) ≠ true) ∨
    (w ≠ true ∧ clauseAuxVal e0 e1 e2 t.val ≠ true ∧ clauseAuxVal e0 e1 e2 (t.val + 1) = true) := by
  fin_cases t <;> cases e0 <;> cases e1 <;> cases e2 <;> simp_all [clauseAuxVal]

lemma satisfiable_iff_hasProperHyperplane {r : ℕ} (hr : 4 ≤ r) (φ : ThreeCNF) :
    Satisfiable φ ↔ HasProperHyperplane (reducePLS r hr φ) := by
  let N := totalPoints r φ
  let n := φ.numVars
  let m := φ.clauses.length
  let mid := 1 + 2 * n + n * varBlockSize r
  have hN_eq : N = mid + m * clauseBlockSize r := by dsimp [N, totalPoints, mid, n, m]; ring
  have hmem_varBlock : ∀ i < n, ∀ l ∈ varBlockLines r (1 + 2 * n + i * varBlockSize r) i,
      l ∈ rawLines r φ := by
    have haux : ∀ cur a rem j, j < rem →
        ∀ l ∈ varBlockLines r (cur + j * varBlockSize r) (a + j),
        l ∈ varBlocksLinesAux r cur a rem := by
      intro cur a rem
      induction rem generalizing cur a with
      | zero => intro j hj; omega
      | succ rem ih =>
        intro j hj l hl
        simp only [varBlocksLinesAux, List.mem_append]
        cases j with
        | zero => left; simpa using hl
        | succ j =>
          right
          have := ih (cur + varBlockSize r) (a + 1) j (by omega) l
          apply this
          have h1 : cur + varBlockSize r + j * varBlockSize r = cur + (j + 1) * varBlockSize r := by
            rw [Nat.succ_mul]; omega
          have h2 : a + 1 + j = a + (j + 1) := by omega
          rwa [h1, h2]
    intro i hi l hl
    exact List.mem_append_left _ (by simpa using haux (1 + 2 * n) 0 n i hi l (by simpa using hl))
  have hmem_clauseBlock : ∀ j (hj : j < m),
      let c := φ.clauses[j]'hj
      ∀ l ∈ clauseBlockLines r (mid + j * clauseBlockSize r)
        (litVertex c.1 true) (litVertex c.2.1 false) (litVertex c.2.2 true),
      l ∈ rawLines r φ := by
    have haux : ∀ cur (cs : List (Literal × Literal × Literal)) j (hj : j < cs.length),
        ∀ l ∈ clauseBlockLines r (cur + j * clauseBlockSize r)
          (litVertex (cs[j]'hj).1 true) (litVertex (cs[j]'hj).2.1 false) (litVertex (cs[j]'hj).2.2 true),
        l ∈ clauseBlocksLinesAux r cur cs := by
      intro cur cs
      induction cs generalizing cur with
      | nil => intro j hj; simp at hj
      | cons c cs ih =>
        intro j hj l hl
        rcases c with ⟨c0, c1, c2⟩
        simp only [clauseBlocksLinesAux, List.mem_append]
        cases j with
        | zero => left; simpa using hl
        | succ j =>
          right
          have hj' : j < cs.length := by simpa using hj
          have := ih (cur + clauseBlockSize r) j hj' l
          apply this
          have h1 : cur + clauseBlockSize r + j * clauseBlockSize r = cur + (j + 1) * clauseBlockSize r := by
            rw [Nat.succ_mul]; omega
          simpa [h1] using hl
    intro j hj c l hl
    exact List.mem_append_right _ (haux mid φ.clauses j hj l hl)
  constructor
  · -- Direction (→): Satisfiable φ → HasProperHyperplane
    rintro ⟨σ, hσ⟩
    -- Define the Boolean predicate for membership in H ⊆ Fin N
    let inVarStar (base : ℕ) (tgVal : Bool) (x : ℕ) : Bool :=
      if base + 1 ≤ x ∧ x < base + 1 + bSize r then true else tgVal
    let auxVals (c : Literal × Literal × Literal) (k : ℕ) : Bool :=
      clauseAuxVal (evalLit σ c.1) (evalLit σ c.2.1) (evalLit σ c.2.2) k
    let inHNat (x : ℕ) : Bool :=
      if x = 0 then false
      else if x < 1 + 2 * n then
        if (x - 1) % 2 = 0 then σ ((x - 1) / 2) else !(σ ((x - 1) / 2))
      else if x < mid then
        let off := (x - (1 + 2 * n)) % varBlockSize r
        let soff := off % starSize r
        decide (1 ≤ soff ∧ soff < 1 + bSize r)
      else
        let j := (x - mid) / clauseBlockSize r
        let off := (x - mid) % clauseBlockSize r
        if hj : j < m then
          let c := φ.clauses[j]'hj
          if off < 3 * starSize r then
            let t := off / starSize r
            let soff := off % starSize r
            if 1 ≤ soff ∧ soff < 1 + bSize r then true
            else if t = 0 then !(evalLit σ c.1)
            else if t = 1 then evalLit σ c.2.1
            else !(evalLit σ c.2.2)
          else if off < 3 * starSize r + 4 then
            auxVals c (off - 3 * starSize r)
          else
            let soff := (off - (3 * starSize r + 4)) % starSize r
            decide (1 ≤ soff ∧ soff < 1 + bSize r)
        else false
    let H : Finset (Fin N) := Finset.univ.filter fun v => inHNat v.val = true
    let Hnat : Finset ℕ := (Finset.range N).filter fun x => inHNat x = true
    have hHnat_mem : ∀ x < N, x ∈ Hnat ↔ inHNat x = true := by
      intro x hx; simp [Hnat, hx]
    have h0lt : 0 < N := by unfold N totalPoints; omega
    have hne_univ : H ≠ Finset.univ := by
      intro heq
      have h0 : (⟨0, h0lt⟩ : Fin N) ∈ H := by rw [heq]; exact Finset.mem_univ _
      simp [H, inHNat] at h0
    refine ⟨H, hne_univ, ?_⟩
    intro lf hlf
    rcases List.mem_pmap.1 hlf with ⟨l, hl, rfl⟩
    have hlt_l := (rawLines_props hr φ).1 l hl |>.2.2
    -- Bridge (toFinsetLine N l _ ∩ H) to (l.toFinset ∩ Hnat)
    have hbridge : (l.toFinset ∩ Hnat).card = 1 ∨ l.toFinset ⊆ Hnat →
        (toFinsetLine N l hlt_l ∩ H).card = 1 ∨ toFinsetLine N l hlt_l ⊆ H := by
      have himg : (toFinsetLine N l hlt_l ∩ H).image Fin.val = l.toFinset ∩ Hnat := by
        ext x
        simp only [Finset.mem_image, Finset.mem_inter, mem_toFinsetLine, H, Finset.mem_filter,
          Finset.mem_univ, true_and, List.mem_toFinset, Hnat, Finset.mem_range]
        constructor
        · rintro ⟨v, ⟨hvl, hvH⟩, rfl⟩; exact ⟨hvl, v.isLt, hvH⟩
        · rintro ⟨hxl, hxN, hxH⟩; exact ⟨⟨x, hxN⟩, ⟨hxl, hxH⟩, rfl⟩
      rintro (h1 | hsub)
      · left; rw [← Finset.card_image_of_injective _ Fin.val_injective, himg]; exact h1
      · right; intro v hv
        have hmem : v.val ∈ Hnat := hsub (List.mem_toFinset.2 (mem_toFinsetLine.1 hv))
        simpa [H, Hnat] using hmem
    apply hbridge
    -- Helpful evaluations of inHNat on structured points
    have h0_out : 0 ∉ Hnat := by simp [Hnat, inHNat]
    have hpos_val : ∀ i < n, (1 + 2 * i ∈ Hnat ↔ σ i = true) := by
      intro i hi
      have hltN : 1 + 2 * i < N := by dsimp [mid] at hN_eq; omega
      rw [hHnat_mem _ hltN]
      have h1 : 1 + 2 * i ≠ 0 := by omega
      have h2 : 1 + 2 * i < 1 + 2 * n := by omega
      have h3 : (1 + 2 * i - 1) % 2 = 0 := by omega
      have h4 : (1 + 2 * i - 1) / 2 = i := by omega
      simp [inHNat, h1, h2, h3, h4]
    have hneg_val : ∀ i < n, (2 + 2 * i ∈ Hnat ↔ σ i = false) := by
      intro i hi
      have hltN : 2 + 2 * i < N := by dsimp [mid] at hN_eq; omega
      rw [hHnat_mem _ hltN]
      have h1 : 2 + 2 * i ≠ 0 := by omega
      have h2 : 2 + 2 * i < 1 + 2 * n := by omega
      have h3 : (2 + 2 * i - 1) % 2 ≠ 0 := by omega
      have h4 : (2 + 2 * i - 1) / 2 = i := by omega
      simp only [inHNat, h1, h2, h3, h4, ↓reduceIte]
      cases σ i <;> decide
    have hlit_val : ∀ (lit : Literal) (fl : Bool), lit.var < n →
        (litVertex lit fl ∈ Hnat ↔ (if fl then !(evalLit σ lit) else evalLit σ lit) = true) := by
      intro lit fl hvar
      rcases lit with ⟨v, p⟩
      cases p <;> cases fl <;> simp [litVertex, evalLit, hpos_val v hvar, hneg_val v hvar]
    have hss : 1 ≤ starSize r := by unfold starSize bSize; omega
    have hvbs : 1 ≤ varBlockSize r := by unfold varBlockSize; exact Nat.mul_pos (by omega) hss
    have hcbs : 1 ≤ clauseBlockSize r := by unfold clauseBlockSize; omega
    have hb_le_ss : 1 + bSize r ≤ starSize r := by unfold starSize; omega
    have hvarStar_val : ∀ i < n, ∀ q < r - 2, ∀ s < starSize r,
        (1 + 2 * n + i * varBlockSize r + q * starSize r + s ∈ Hnat ↔ (1 ≤ s ∧ s < 1 + bSize r)) := by
      intro i hi q hq s hs
      let x := 1 + 2 * n + i * varBlockSize r + q * starSize r + s
      change x ∈ Hnat ↔ (1 ≤ s ∧ s < 1 + bSize r)
      have hqle : q * starSize r + s < varBlockSize r := by
        unfold varBlockSize
        have : (q + 1) * starSize r ≤ (r - 2) * starSize r := Nat.mul_le_mul_right _ hq
        rw [Nat.add_mul, one_mul] at this; omega
      have hxlt : x < mid := by
        dsimp [x, mid]
        have : (i + 1) * varBlockSize r ≤ n * varBlockSize r := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, one_mul] at this; omega
      have hxN : x < N := by omega
      rw [hHnat_mem x hxN]
      have h1 : x ≠ 0 := by dsimp [x]; omega
      have h2 : ¬ (x < 1 + 2 * n) := by dsimp [x]; omega
      have h3 : (x - (1 + 2 * n)) % varBlockSize r = q * starSize r + s := by
        have hsub : x - (1 + 2 * n) = i * varBlockSize r + (q * starSize r + s) := by dsimp [x]; omega
        rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqle]
      have h4 : (q * starSize r + s) % starSize r = s := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
      simp [inHNat, h1, h2, hxlt, h3, h4]
    -- Now case split on l ∈ varBlocksLinesAux vs l ∈ clauseBlocksLinesAux
    unfold rawLines at hl
    rw [List.mem_append] at hl
    rcases hl with hl | hl
    · -- l is in some varBlockLines r (1 + 2 * n + i * varBlockSize r) i
      have hmem_v : ∀ cur a rem, ∀ l ∈ varBlocksLinesAux r cur a rem,
          ∃ k < rem, l ∈ varBlockLines r (cur + k * varBlockSize r) (a + k) := by
        intro cur a rem
        induction rem generalizing cur a with
        | zero => intro _ h; cases h
        | succ rem ih =>
          intro l hl
          simp only [varBlocksLinesAux, List.mem_append] at hl
          rcases hl with hl | hl
          · exact ⟨0, Nat.zero_lt_succ _, by simpa using hl⟩
          · obtain ⟨k, hk, hl'⟩ := ih (cur + varBlockSize r) (a + 1) l hl
            refine ⟨k + 1, by omega, ?_⟩
            have h1 : cur + varBlockSize r + k * varBlockSize r = cur + (k + 1) * varBlockSize r := by
              rw [Nat.succ_mul]; omega
            have h2 : a + 1 + k = a + (k + 1) := by omega
            rwa [h1, h2] at hl'
      obtain ⟨i, hi, hl⟩ := hmem_v (1 + 2 * n) 0 n l hl
      simp only [Nat.zero_add] at hl
      rw [varBlockLines_eq, List.mem_append, List.mem_flatMap, List.mem_singleton] at hl
      rcases hl with ⟨q, hq, hl⟩ | rfl
      · rw [List.mem_range] at hq
        apply starBlock_valid hr (by omega) Hnat _ _ _ l hl
        · intro x hx1 hx2
          have := hvarStar_val i hi q hq (x - (1 + 2 * n + i * varBlockSize r + q * starSize r)) (by omega)
          have hxe : 1 + 2 * n + i * varBlockSize r + q * starSize r + (x - (1 + 2 * n + i * varBlockSize r + q * starSize r)) = x := by omega
          rw [hxe] at this; exact this.2 (by omega)
        · have := hvarStar_val i hi q hq 0 (by omega)
          simp only [Nat.add_zero] at this
          rw [this]; exact ⟨fun h => by omega, fun h => (h0_out h).elim⟩
        · intro d hd
          have := hvarStar_val i hi q hq (1 + bSize r + d) (by have : 1 + bSize r + (r - 3) = starSize r := rfl; omega)
          have hxe : 1 + 2 * n + i * varBlockSize r + q * starSize r + (1 + bSize r + d) =
              1 + 2 * n + i * varBlockSize r + q * starSize r + 1 + bSize r + d := by omega
          rw [hxe] at this; rw [this]
          exact ⟨fun h => by omega, fun h => (h0_out h).elim⟩
      · -- Forcing line m_i
        left
        have hsw_out : ∀ q < r - 2, 1 + 2 * n + i * varBlockSize r + q * starSize r ∉ Hnat := by
          intro q hq; have := hvarStar_val i hi q hq 0 (by omega); simp only [Nat.add_zero] at this
          rw [this]; omega
        by_cases hsi : σ i = true
        · have heq : ((1 + 2 * i) :: (2 + 2 * i) :: (List.range (r - 2)).map fun q => 1 + 2 * n + i * varBlockSize r + q * starSize r).toFinset ∩ Hnat = {1 + 2 * i} := by
            ext x
            simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, List.mem_map, List.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | ⟨q, hq, rfl⟩, hxH⟩
              · rfl
              · have := (hneg_val i hi).1 hxH; simp [hsi] at this
              · exact (hsw_out q hq hxH).elim
            · rintro rfl; exact ⟨Or.inl rfl, (hpos_val i hi).2 hsi⟩
          rw [heq]; simp
        · have hsf : σ i = false := Bool.eq_false_iff.2 hsi
          have heq : ((1 + 2 * i) :: (2 + 2 * i) :: (List.range (r - 2)).map fun q => 1 + 2 * n + i * varBlockSize r + q * starSize r).toFinset ∩ Hnat = {2 + 2 * i} := by
            ext x
            simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, List.mem_map, List.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | ⟨q, hq, rfl⟩, hxH⟩
              · have := (hpos_val i hi).1 hxH; exact (hsi this).elim
              · rfl
              · exact (hsw_out q hq hxH).elim
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), (hneg_val i hi).2 hsf⟩
          rw [heq]; simp
    · -- l is in some clauseBlockLines r (mid + j * clauseBlockSize r) ...
      have hmem_c : ∀ cur (cs : List (Literal × Literal × Literal)), ∀ l ∈ clauseBlocksLinesAux r cur cs,
          ∃ j, ∃ (hj : j < cs.length),
            l ∈ clauseBlockLines r (cur + j * clauseBlockSize r)
              (litVertex (cs[j]'hj).1 true) (litVertex (cs[j]'hj).2.1 false) (litVertex (cs[j]'hj).2.2 true) := by
        intro cur cs
        induction cs generalizing cur with
        | nil => intro _ h; cases h
        | cons c cs ih =>
          intro l hl
          rcases c with ⟨c0, c1, c2⟩
          simp only [clauseBlocksLinesAux, List.mem_append] at hl
          rcases hl with hl | hl
          · exact ⟨0, Nat.zero_lt_succ _, by simpa using hl⟩
          · obtain ⟨j, hj, hl'⟩ := ih (cur + clauseBlockSize r) l hl
            refine ⟨j + 1, by simp; omega, ?_⟩
            have h1 : cur + clauseBlockSize r + j * clauseBlockSize r = cur + (j + 1) * clauseBlockSize r := by
              rw [Nat.succ_mul]; omega
            simpa [h1] using hl'
      obtain ⟨j, hj, hl⟩ := hmem_c mid φ.clauses l hl
      have hjm : j < m := hj
      let c := φ.clauses[j]'hj
      have hwc := φ.wellFormed c (List.getElem_mem hj)
      have hclause_eval : evalClause σ c = true := hσ c (List.getElem_mem hj)
      let curj := mid + j * clauseBlockSize r
      let uBase := 3 * starSize r
      let sBase := uBase + 4
      have hcl_lit_val : ∀ (t : Fin 3) (s : ℕ), s < starSize r →
          (curj + t.val * starSize r + s ∈ Hnat ↔
            ((1 ≤ s ∧ s < 1 + bSize r) ∨
              (if t.val = 0 then !(evalLit σ c.1) else if t.val = 1 then evalLit σ c.2.1 else !(evalLit σ c.2.2)) = true)) := by
        intro t s hs
        let off := t.val * starSize r + s
        have hoff_lt3 : off < 3 * starSize r := by
          have : (t.val + 1) * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; dsimp [off]; omega
        have hoff_lt : off < clauseBlockSize r := by unfold clauseBlockSize; omega
        have hxN : curj + off < N := by
          have : (j + 1) * clauseBlockSize r ≤ m * clauseBlockSize r := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, one_mul] at this; rw [hN_eq]; dsimp [curj]; omega
        have hx_eq : curj + t.val * starSize r + s = curj + off := by dsimp [off]; omega
        rw [hx_eq, hHnat_mem _ hxN]
        have h1 : curj + off ≠ 0 := by dsimp [curj, mid]; omega
        have h2 : ¬ (curj + off < 1 + 2 * n) := by dsimp [curj, mid]; omega
        have h3 : ¬ (curj + off < mid) := by dsimp [curj]; omega
        have hdiv : (curj + off - mid) / clauseBlockSize r = j := by
          have hsub : curj + off - mid = off + j * clauseBlockSize r := by dsimp [curj]; omega
          rw [hsub, Nat.add_mul_div_right _ _ hcbs, Nat.div_eq_of_lt hoff_lt, Nat.zero_add]
        have hmod : (curj + off - mid) % clauseBlockSize r = off := by
          have hsub : curj + off - mid = off + j * clauseBlockSize r := by dsimp [curj]; omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt]
        have htdiv : off / starSize r = t.val := by
          dsimp [off]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hss, Nat.div_eq_of_lt hs, Nat.zero_add]
        have htmod : off % starSize r = s := by
          dsimp [off]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
        simp only [inHNat, h1, h2, h3, ↓reduceIte, hdiv, hmod, hjm, ↓reduceDIte, hoff_lt3, htdiv, htmod]
        by_cases h : 1 ≤ s ∧ s < 1 + bSize r
        · simp [h]
        · simp [h, c]
      have hcl_u_val : ∀ k < 4, (curj + uBase + k ∈ Hnat ↔ auxVals c k = true) := by
        intro k hk
        let off := uBase + k
        have hoff_ge : ¬ (off < 3 * starSize r) := by dsimp [off, uBase]; omega
        have hoff_lt4 : off < 3 * starSize r + 4 := by dsimp [off, uBase]; omega
        have hoff_lt : off < clauseBlockSize r := by unfold clauseBlockSize; dsimp [off, uBase]; omega
        have hxN : curj + off < N := by
          have : (j + 1) * clauseBlockSize r ≤ m * clauseBlockSize r := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, one_mul] at this; rw [hN_eq]; dsimp [curj]; omega
        have hx_eq : curj + uBase + k = curj + off := by dsimp [off]; omega
        rw [hx_eq, hHnat_mem _ hxN]
        have h1 : curj + off ≠ 0 := by dsimp [curj, mid]; omega
        have h2 : ¬ (curj + off < 1 + 2 * n) := by dsimp [curj, mid]; omega
        have h3 : ¬ (curj + off < mid) := by dsimp [curj]; omega
        have hdiv : (curj + off - mid) / clauseBlockSize r = j := by
          have hsub : curj + off - mid = off + j * clauseBlockSize r := by dsimp [curj]; omega
          rw [hsub, Nat.add_mul_div_right _ _ hcbs, Nat.div_eq_of_lt hoff_lt, Nat.zero_add]
        have hmod : (curj + off - mid) % clauseBlockSize r = off := by
          have hsub : curj + off - mid = off + j * clauseBlockSize r := by dsimp [curj]; omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt]
        have hsub4 : off - 3 * starSize r = k := by dsimp [off, uBase]; omega
        simp only [inHNat, h1, h2, h3, ↓reduceIte, hdiv, hmod, hjm, ↓reduceDIte, hoff_ge, hoff_lt4, hsub4, c]
      have hcl_sw_val : ∀ (t : Fin 3) (q : ℕ), q < r - 3 → ∀ s < starSize r,
          (curj + sBase + (t.val * (r - 3) + q) * starSize r + s ∈ Hnat ↔ (1 ≤ s ∧ s < 1 + bSize r)) := by
        intro t q hq s hs
        let off := sBase + (t.val * (r - 3) + q) * starSize r + s
        have hidx_lt : t.val * (r - 3) + q < 3 * (r - 3) := by
          have : (t.val + 1) * (r - 3) ≤ 3 * (r - 3) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        have hmul_lt : (t.val * (r - 3) + q) * starSize r + s < 3 * (r - 3) * starSize r := by
          have : (t.val * (r - 3) + q + 1) * starSize r ≤ 3 * (r - 3) * starSize r :=
            Nat.mul_le_mul_right _ hidx_lt
          rw [Nat.add_mul, one_mul] at this; omega
        have hoff_lt : off < clauseBlockSize r := by unfold clauseBlockSize; dsimp [off, sBase, uBase]; omega
        have hxN : curj + off < N := by
          have : (j + 1) * clauseBlockSize r ≤ m * clauseBlockSize r := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, one_mul] at this; rw [hN_eq]; dsimp [curj]; omega
        have hx_eq : curj + sBase + (t.val * (r - 3) + q) * starSize r + s = curj + off := by dsimp [off]; omega
        rw [hx_eq, hHnat_mem _ hxN]
        have h1 : curj + off ≠ 0 := by dsimp [curj, mid]; omega
        have h2 : ¬ (curj + off < 1 + 2 * n) := by dsimp [curj, mid]; omega
        have h3 : ¬ (curj + off < mid) := by dsimp [curj]; omega
        have hdiv : (curj + off - mid) / clauseBlockSize r = j := by
          have hsub : curj + off - mid = off + j * clauseBlockSize r := by dsimp [curj]; omega
          rw [hsub, Nat.add_mul_div_right _ _ hcbs, Nat.div_eq_of_lt hoff_lt, Nat.zero_add]
        have hmod : (curj + off - mid) % clauseBlockSize r = off := by
          have hsub : curj + off - mid = off + j * clauseBlockSize r := by dsimp [curj]; omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt]
        have hoff_ge3 : ¬ (off < 3 * starSize r) := by dsimp [off, sBase, uBase]; omega
        have hoff_ge4 : ¬ (off < 3 * starSize r + 4) := by dsimp [off, sBase, uBase]; omega
        have hsmod : (off - (3 * starSize r + 4)) % starSize r = s := by
          have : off - (3 * starSize r + 4) = s + (t.val * (r - 3) + q) * starSize r := by dsimp [off, sBase, uBase]; omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
        simp only [inHNat, h1, h2, h3, ↓reduceIte, hdiv, hmod, hjm, ↓reduceDIte, hoff_ge3, hoff_ge4, hsmod, decide_eq_true_eq]
      rw [clauseBlockLines_eq] at hl
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_range, List.mem_map] at hl
      rcases hl with (⟨t, hl⟩ | ⟨t, q, hq, hl⟩) | ⟨t, rfl⟩
      · -- Literal star t
        have htg : evalClauseOp curj (litVertex c.1 true) (litVertex c.2.1 false) (litVertex c.2.2 true) (.lit t) < curj + t.val * starSize r := by
          fin_cases t
          · have := hwc.1; cases h : c.1.pos <;> (simp only [evalClauseOp, litVertex, h, curj, mid]; dsimp; omega)
          · have := hwc.2.1; cases h : c.2.1.pos <;> (simp only [evalClauseOp, litVertex, h, curj, mid]; dsimp; omega)
          · have := hwc.2.2; cases h : c.2.2.pos <;> (simp only [evalClauseOp, litVertex, h, curj, mid]; dsimp; omega)
        have htg_iff : evalClauseOp curj (litVertex c.1 true) (litVertex c.2.1 false) (litVertex c.2.2 true) (.lit t) ∈ Hnat ↔
            (if t.val = 0 then !(evalLit σ c.1) else if t.val = 1 then evalLit σ c.2.1 else !(evalLit σ c.2.2)) = true := by
          fin_cases t
          · simpa [evalClauseOp] using hlit_val c.1 true hwc.1
          · simpa [evalClauseOp] using hlit_val c.2.1 false hwc.2.1
          · simpa [evalClauseOp] using hlit_val c.2.2 true hwc.2.2
        apply starBlock_valid hr htg Hnat _ _ _ l hl
        · intro x hx1 hx2
          have := hcl_lit_val t (x - (curj + t.val * starSize r)) (by omega)
          have hxe : curj + t.val * starSize r + (x - (curj + t.val * starSize r)) = x := by omega
          rw [hxe] at this; exact this.2 (Or.inl (by omega))
        · have := hcl_lit_val t 0 (by omega)
          simp only [Nat.add_zero] at this
          rw [this, htg_iff]; simp
        · intro d hd
          have := hcl_lit_val t (1 + bSize r + d) (by unfold starSize; omega)
          have hxe : curj + t.val * starSize r + (1 + bSize r + d) =
              curj + t.val * starSize r + 1 + bSize r + d := by omega
          rw [hxe] at this; rw [this, htg_iff]
          have : ¬ (1 ≤ 1 + bSize r + d ∧ 1 + bSize r + d < 1 + bSize r) := by omega
          simp [this]
      · -- Switch star (t, q)
        apply starBlock_valid hr (by dsimp [curj, mid]; omega) Hnat _ _ _ l hl
        · intro x hx1 hx2
          have := hcl_sw_val t q hq (x - (curj + sBase + (t.val * (r - 3) + q) * starSize r)) (by omega)
          have hxe : curj + sBase + (t.val * (r - 3) + q) * starSize r +
              (x - (curj + sBase + (t.val * (r - 3) + q) * starSize r)) = x := by omega
          rw [hxe] at this; exact this.2 (by omega)
        · have := hcl_sw_val t q hq 0 (by omega)
          simp only [Nat.add_zero] at this
          rw [this]; exact ⟨fun h => by omega, fun h => (h0_out h).elim⟩
        · intro d hd
          have := hcl_sw_val t q hq (1 + bSize r + d) (by unfold starSize; omega)
          have hxe : curj + sBase + (t.val * (r - 3) + q) * starSize r + (1 + bSize r + d) =
              curj + sBase + (t.val * (r - 3) + q) * starSize r + 1 + bSize r + d := by omega
          rw [hxe] at this; rw [this]
          exact ⟨fun h => by omega, fun h => (h0_out h).elim⟩
      · -- Clause line t ∈ Fin 3
        left
        have hsw_out : ∀ q < r - 3, curj + sBase + (t.val * (r - 3) + q) * starSize r ∉ Hnat := by
          intro q hq; have := hcl_sw_val t q hq 0 (by omega); simp only [Nat.add_zero] at this
          rw [this]; omega
        -- Check that among {w_t, u_t, u_{t+1}}, exactly one is in Hnat!
        let a0 := curj + t.val * starSize r
        let a1 := curj + uBase + t.val
        let a2 := curj + uBase + t.val + 1
        have hdist01 : a0 ≠ a1 := by
          have : (t.val + 1) * starSize r ≤ uBase := by dsimp [uBase]; exact Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; dsimp [a0, a1]; omega
        have hdist02 : a0 ≠ a2 := by
          have : (t.val + 1) * starSize r ≤ uBase := by dsimp [uBase]; exact Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; dsimp [a0, a2]; omega
        have hdist12 : a1 ≠ a2 := by dsimp [a1, a2]; omega
        have htriple : ((a0 ∈ Hnat ∧ a1 ∉ Hnat ∧ a2 ∉ Hnat) ∨
                        (a0 ∉ Hnat ∧ a1 ∈ Hnat ∧ a2 ∉ Hnat) ∨
                        (a0 ∉ Hnat ∧ a1 ∉ Hnat ∧ a2 ∈ Hnat)) := by
          have ha0 : a0 ∈ Hnat ↔ (if t.val = 0 then !(evalLit σ c.1) else if t.val = 1 then evalLit σ c.2.1 else !(evalLit σ c.2.2)) = true := by
            have := hcl_lit_val t 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; simp [a0]
          have ha1 : a1 ∈ Hnat ↔ auxVals c t.val = true := by
            simpa [a1] using hcl_u_val t.val (by omega)
          have ha2 : a2 ∈ Hnat ↔ auxVals c (t.val + 1) = true := by
            simpa [a2, Nat.add_assoc] using hcl_u_val (t.val + 1) (by omega)
          rw [ha0, ha1, ha2]
          exact clauseAuxVal_triple (evalLit σ c.1) (evalLit σ c.2.1) (evalLit σ c.2.2) hclause_eval t
        have hcard_one : ∀ z, (z = a0 ∨ z = a1 ∨ z = a2) → z ∈ Hnat →
            (∀ w, (w = a0 ∨ w = a1 ∨ w = a2) → w ∈ Hnat → w = z) →
            (a0 :: a1 :: a2 :: (List.range (r - 3)).map fun q => curj + sBase + (t.val * (r - 3) + q) * starSize r).toFinset ∩ Hnat = {z} := by
          intro z hz hzH huniq
          ext x
          simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, List.mem_map, List.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | ⟨q, hq, rfl⟩, hxH⟩
            · exact huniq _ (Or.inl rfl) hxH
            · exact huniq _ (Or.inr (Or.inl rfl)) hxH
            · exact huniq _ (Or.inr (Or.inr rfl)) hxH
            · exact (hsw_out q hq hxH).elim
          · rintro rfl
            rcases hz with rfl | rfl | rfl
            · exact ⟨Or.inl rfl, hzH⟩
            · exact ⟨Or.inr (Or.inl rfl), hzH⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hzH⟩
        rcases htriple with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · rw [hcard_one a0 (Or.inl rfl) h0 (fun w hw hwH => by rcases hw with rfl | rfl | rfl <;> first | rfl | exact (h1 hwH).elim | exact (h2 hwH).elim)]
          simp
        · rw [hcard_one a1 (Or.inr (Or.inl rfl)) h1 (fun w hw hwH => by rcases hw with rfl | rfl | rfl <;> first | rfl | exact (h0 hwH).elim | exact (h2 hwH).elim)]
          simp
        · rw [hcard_one a2 (Or.inr (Or.inr rfl)) h2 (fun w hw hwH => by rcases hw with rfl | rfl | rfl <;> first | rfl | exact (h0 hwH).elim | exact (h1 hwH).elim)]
          simp
  · -- Direction (←): HasProperHyperplane → Satisfiable φ
    rintro ⟨H0, hne_univ, hHyp⟩
    let H : Finset (Fin N) := H0
    let Hnat : Finset ℕ := H.image Fin.val
    have hHnat_iff : ∀ v : Fin N, v.val ∈ Hnat ↔ v ∈ H := by
      intro v; simp [Hnat, Fin.val_injective.eq_iff]
    have hraw_hyp : ∀ l ∈ rawLines r φ, (l.toFinset ∩ Hnat).card = 1 ∨ l.toFinset ⊆ Hnat := by
      intro l hl
      have hlt_l := (rawLines_props hr φ).1 l hl |>.2.2
      have hlf : toFinsetLine N l hlt_l ∈ (reducePLS r hr φ).lines := by
        show toFinsetLine (totalPoints r φ) l hlt_l ∈ (rawLines r φ).pmap
          (fun l (hl : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < totalPoints r φ) => toFinsetLine (totalPoints r φ) l hl.2) _
        exact List.mem_pmap.2 ⟨l, hl, rfl⟩
      have himg : (toFinsetLine N l hlt_l ∩ H).image Fin.val = l.toFinset ∩ Hnat := by
        ext x
        simp only [Finset.mem_image, Finset.mem_inter, mem_toFinsetLine, List.mem_toFinset, Hnat]
        constructor
        · rintro ⟨v, ⟨hvl, hvH⟩, rfl⟩; exact ⟨hvl, ⟨v, hvH, rfl⟩⟩
        · rintro ⟨hxl, ⟨v, hvH, rfl⟩⟩; exact ⟨v, ⟨hxl, hvH⟩, rfl⟩
      rcases hHyp _ hlf with h1 | hsub
      · left; rw [← himg, Finset.card_image_of_injective _ Fin.val_injective]; exact h1
      · right; intro x hx; rw [List.mem_toFinset] at hx
        exact Finset.mem_image.2 ⟨⟨x, hlt_l x hx⟩, hsub (mem_toFinsetLine.2 hx), rfl⟩
    -- Extract star forcing for every variable star and clause star
    have hvar_star : ∀ i < n, ∀ q < r - 2,
        let base := 1 + 2 * n + i * varBlockSize r + q * starSize r
        (∀ x, base + 1 ≤ x → x < base + 1 + bSize r → x ∈ Hnat) ∧
        (base ∈ Hnat ↔ 0 ∈ Hnat) ∧
        (∀ d < r - 3, base + 1 + bSize r + d ∈ Hnat ↔ 0 ∈ Hnat) := by
      intro i hi q hq
      apply starBlock_forced hr (by omega) Hnat
      intro l hl
      apply hraw_hyp l
      apply hmem_varBlock i hi
      rw [varBlockLines_eq]
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, hl⟩)
    have hcl_lit_star : ∀ j (hj : j < m), ∀ t : Fin 3,
        let c := φ.clauses[j]'hj
        let base := mid + j * clauseBlockSize r + t.val * starSize r
        let tg := evalClauseOp (mid + j * clauseBlockSize r) (litVertex c.1 true) (litVertex c.2.1 false) (litVertex c.2.2 true) (.lit t)
        (∀ x, base + 1 ≤ x → x < base + 1 + bSize r → x ∈ Hnat) ∧
        (base ∈ Hnat ↔ tg ∈ Hnat) ∧
        (∀ d < r - 3, base + 1 + bSize r + d ∈ Hnat ↔ tg ∈ Hnat) := by
      intro j hj t c base tg
      have hwc := φ.wellFormed c (List.getElem_mem hj)
      have htg : tg < base := by
        fin_cases t
        · have := hwc.1; cases h : c.1.pos <;> (simp only [tg, base, evalClauseOp, litVertex, h, mid]; dsimp; omega)
        · have := hwc.2.1; cases h : c.2.1.pos <;> (simp only [tg, base, evalClauseOp, litVertex, h, mid]; dsimp; omega)
        · have := hwc.2.2; cases h : c.2.2.pos <;> (simp only [tg, base, evalClauseOp, litVertex, h, mid]; dsimp; omega)
      apply starBlock_forced hr htg Hnat
      intro l hl
      apply hraw_hyp l
      apply hmem_clauseBlock j hj
      rw [clauseBlockLines_eq]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_finRange t, hl⟩))
    have hcl_sw_star : ∀ j (hj : j < m), ∀ t : Fin 3, ∀ q < r - 3,
        let base := mid + j * clauseBlockSize r + (3 * starSize r + 4) + (t.val * (r - 3) + q) * starSize r
        (∀ x, base + 1 ≤ x → x < base + 1 + bSize r → x ∈ Hnat) ∧
        (base ∈ Hnat ↔ 0 ∈ Hnat) ∧
        (∀ d < r - 3, base + 1 + bSize r + d ∈ Hnat ↔ 0 ∈ Hnat) := by
      intro j hj t q hq base
      apply starBlock_forced hr (by dsimp [base, mid]; omega) Hnat
      intro l hl
      apply hraw_hyp l
      apply hmem_clauseBlock j hj
      rw [clauseBlockLines_eq]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨t, List.mem_finRange t, List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, hl⟩⟩))
    -- Step 1: Prove 0 ∉ Hnat (otherwise H = Finset.univ!)
    have h0_out : 0 ∉ Hnat := by
      intro h0H
      -- All v_i, v̄_i ∈ Hnat from forcing lines m_i (since r - 2 >= 2)
      have hvar_in : ∀ i < n, 1 + 2 * i ∈ Hnat ∧ 2 + 2 * i ∈ Hnat := by
        intro i hi
        let mi := (1 + 2 * i) :: (2 + 2 * i) :: (List.range (r - 2)).map fun q => 1 + 2 * n + i * varBlockSize r + q * starSize r
        have hmi_hyp : (mi.toFinset ∩ Hnat).card = 1 ∨ mi.toFinset ⊆ Hnat := by
          apply hraw_hyp mi
          apply hmem_varBlock i hi
          rw [varBlockLines_eq]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hs0 : 1 + 2 * n + i * varBlockSize r + 0 * starSize r ∈ Hnat :=
          (hvar_star i hi 0 (by omega)).2.1.2 h0H
        have hs1 : 1 + 2 * n + i * varBlockSize r + 1 * starSize r ∈ Hnat :=
          (hvar_star i hi 1 (by omega)).2.1.2 h0H
        have hss : 1 ≤ starSize r := by unfold starSize bSize; omega
        have hsub : mi.toFinset ⊆ Hnat :=
          finset_subset_of_two_mem hmi_hyp (by omega)
            (List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩))))
            (List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨1, List.mem_range.2 (by omega), rfl⟩))))
            hs0 hs1
        exact ⟨hsub (List.mem_toFinset.2 (List.mem_cons_self ..)),
          hsub (List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
      have hlit_in : ∀ (lit : Literal) (fl : Bool), lit.var < n → litVertex lit fl ∈ Hnat := by
        intro lit fl hv; rcases lit with ⟨v, p⟩; cases p <;> cases fl <;> simp [litVertex, hvar_in v hv]
      -- All u_{j, k} ∈ Hnat from clause lines l_{j, t} (since w_t ∈ Hnat and s_{t, 0} ∈ Hnat!)
      have hu_in : ∀ j (hj : j < m), ∀ k < 4, mid + j * clauseBlockSize r + 3 * starSize r + k ∈ Hnat := by
        intro j hj k hk
        let c := φ.clauses[j]'hj
        have hwc := φ.wellFormed c (List.getElem_mem hj)
        have hcl_sub : ∀ t : Fin 3,
            ((mid + j * clauseBlockSize r + t.val * starSize r) ::
             (mid + j * clauseBlockSize r + 3 * starSize r + t.val) ::
             (mid + j * clauseBlockSize r + 3 * starSize r + t.val + 1) ::
             (List.range (r - 3)).map fun q => mid + j * clauseBlockSize r + (3 * starSize r + 4) + (t.val * (r - 3) + q) * starSize r).toFinset ⊆ Hnat := by
          intro t
          let lt := (mid + j * clauseBlockSize r + t.val * starSize r) ::
             (mid + j * clauseBlockSize r + 3 * starSize r + t.val) ::
             (mid + j * clauseBlockSize r + 3 * starSize r + t.val + 1) ::
             (List.range (r - 3)).map fun q => mid + j * clauseBlockSize r + (3 * starSize r + 4) + (t.val * (r - 3) + q) * starSize r
          have hlt_hyp : (lt.toFinset ∩ Hnat).card = 1 ∨ lt.toFinset ⊆ Hnat := by
            apply hraw_hyp lt
            apply hmem_clauseBlock j hj
            rw [clauseBlockLines_eq]
            exact List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
          have hwt : mid + j * clauseBlockSize r + t.val * starSize r ∈ Hnat := by
            apply (hcl_lit_star j hj t).2.1.2
            fin_cases t
            · exact hlit_in c.1 true hwc.1
            · exact hlit_in c.2.1 false hwc.2.1
            · exact hlit_in c.2.2 true hwc.2.2
          have hst0 : mid + j * clauseBlockSize r + (3 * starSize r + 4) + (t.val * (r - 3) + 0) * starSize r ∈ Hnat :=
            (hcl_sw_star j hj t 0 (by omega)).2.1.2 h0H
          have hne : mid + j * clauseBlockSize r + t.val * starSize r ≠
              mid + j * clauseBlockSize r + (3 * starSize r + 4) + (t.val * (r - 3) + 0) * starSize r := by
            have : t.val * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega)
            omega
          exact finset_subset_of_two_mem hlt_hyp hne
            (List.mem_toFinset.2 (List.mem_cons_self ..))
            (List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩)))))
            hwt hst0
        by_cases hk3 : k < 3
        · exact hcl_sub ⟨k, hk3⟩ (List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        · have hk_eq : k = 3 := by omega
          subst hk_eq
          exact hcl_sub ⟨2, by omega⟩ (List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      -- Now EVERY v : Fin N is in H, contradicting hne_univ!
      apply hne_univ
      change H = Finset.univ
      rw [Finset.eq_univ_iff_forall]
      intro v
      rw [← hHnat_iff]
      have hv := v.isLt
      have hss : 1 ≤ starSize r := by unfold starSize bSize; omega
      have hvbs : 1 ≤ varBlockSize r := by unfold varBlockSize; exact Nat.mul_pos (by omega) hss
      have hcbs : 1 ≤ clauseBlockSize r := by unfold clauseBlockSize; omega
      by_cases h0 : v.val = 0
      · rw [h0]; exact h0H
      · by_cases hhd : v.val < 1 + 2 * n
        · have hi : (v.val - 1) / 2 < n := by omega
          have hpair := hvar_in ((v.val - 1) / 2) hi
          by_cases hpar : (v.val - 1) % 2 = 0
          · have : v.val = 1 + 2 * ((v.val - 1) / 2) := by omega
            rw [this]; exact hpair.1
          · have : v.val = 2 + 2 * ((v.val - 1) / 2) := by omega
            rw [this]; exact hpair.2
        · by_cases hvm : v.val < mid
          · let i := (v.val - (1 + 2 * n)) / varBlockSize r
            let off := (v.val - (1 + 2 * n)) % varBlockSize r
            let q := off / starSize r
            let s := off % starSize r
            have hi : i < n := Nat.div_lt_of_lt_mul (by
              have hcomm : n * varBlockSize r = varBlockSize r * n := Nat.mul_comm _ _
              dsimp [mid] at hvm; omega)
            have hoff : off < varBlockSize r := Nat.mod_lt _ hvbs
            have hq : q < r - 2 := Nat.div_lt_of_lt_mul (by unfold varBlockSize at hoff; rw [Nat.mul_comm]; omega)
            have hs : s < starSize r := Nat.mod_lt _ hss
            have hv_eq : v.val = 1 + 2 * n + i * varBlockSize r + q * starSize r + s := by
              have h1 : varBlockSize r * i + off = v.val - (1 + 2 * n) := Nat.div_add_mod _ _
              have h2 : starSize r * q + s = off := Nat.div_add_mod _ _
              rw [Nat.mul_comm] at h1 h2; omega
            rw [hv_eq]
            have hst := hvar_star i hi q hq
            by_cases hs0 : s = 0
            · rw [hs0, Nat.add_zero]; exact hst.2.1.2 h0H
            · by_cases hsB : s < 1 + bSize r
              · exact hst.1 _ (by omega) (by omega)
              · have hd : s - (1 + bSize r) < r - 3 := by unfold starSize at hs; omega
                have hse : 1 + 2 * n + i * varBlockSize r + q * starSize r + s =
                    1 + 2 * n + i * varBlockSize r + q * starSize r + 1 + bSize r + (s - (1 + bSize r)) := by omega
                rw [hse]; exact (hst.2.2 _ hd).2 h0H
          · let j := (v.val - mid) / clauseBlockSize r
            let off := (v.val - mid) % clauseBlockSize r
            have hj : j < m := Nat.div_lt_of_lt_mul (by
              have hcomm : m * clauseBlockSize r = clauseBlockSize r * m := Nat.mul_comm _ _
              omega)
            have hoff : off < clauseBlockSize r := Nat.mod_lt _ hcbs
            have hv_eq : v.val = mid + j * clauseBlockSize r + off := by
              have h1 : clauseBlockSize r * j + off = v.val - mid := Nat.div_add_mod _ _
              rw [Nat.mul_comm] at h1; omega
            rw [hv_eq]
            by_cases hlt3 : off < 3 * starSize r
            · let t := off / starSize r
              let s := off % starSize r
              have ht : t < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              have hs : s < starSize r := Nat.mod_lt _ hss
              have ho_eq : off = t * starSize r + s := by
                have h1 : starSize r * t + s = off := Nat.div_add_mod _ _
                rw [Nat.mul_comm] at h1; omega
              have hv2 : mid + j * clauseBlockSize r + off = mid + j * clauseBlockSize r + t * starSize r + s := by omega
              rw [hv2]
              have hst := hcl_lit_star j hj ⟨t, ht⟩
              dsimp only at hst
              have hwc := φ.wellFormed (φ.clauses[j]'hj) (List.getElem_mem hj)
              have htgH : evalClauseOp (mid + j * clauseBlockSize r)
                  (litVertex (φ.clauses[j]'hj).1 true) (litVertex (φ.clauses[j]'hj).2.1 false)
                  (litVertex (φ.clauses[j]'hj).2.2 true) (.lit ⟨t, ht⟩) ∈ Hnat := by
                have ht_cases : ∀ x : ℕ, x < 3 → x = 0 ∨ x = 1 ∨ x = 2 := by intro x hx; omega
                rcases ht_cases t ht with h0 | h1 | h2
                · have hfin : (⟨t, ht⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext h0
                  rw [hfin]; exact hlit_in _ true hwc.1
                · have hfin : (⟨t, ht⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext h1
                  rw [hfin]; exact hlit_in _ false hwc.2.1
                · have hfin : (⟨t, ht⟩ : Fin 3) = ⟨2, by decide⟩ := Fin.ext h2
                  rw [hfin]; exact hlit_in _ true hwc.2.2
              by_cases hs0 : s = 0
              · rw [hs0, Nat.add_zero]; exact hst.2.1.2 htgH
              · by_cases hsB : s < 1 + bSize r
                · exact hst.1 _ (by omega) (by omega)
                · have hd : s - (1 + bSize r) < r - 3 := by unfold starSize at hs; omega
                  have hse : mid + j * clauseBlockSize r + t * starSize r + s =
                      mid + j * clauseBlockSize r + t * starSize r + 1 + bSize r + (s - (1 + bSize r)) := by omega
                  rw [hse]; exact (hst.2.2 _ hd).2 htgH
            · by_cases hlt4 : off < 3 * starSize r + 4
              · have hk : off - 3 * starSize r < 4 := by omega
                have hv2 : mid + j * clauseBlockSize r + off =
                    mid + j * clauseBlockSize r + 3 * starSize r + (off - 3 * starSize r) := by omega
                rw [hv2]; exact hu_in j hj _ hk
              · let rem := off - (3 * starSize r + 4)
                let blk := rem / starSize r
                let s := rem % starSize r
                have hrem : rem < 3 * (r - 3) * starSize r := by dsimp [rem]; unfold clauseBlockSize at hoff; omega
                have hblk : blk < 3 * (r - 3) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem)
                have hs : s < starSize r := Nat.mod_lt _ hss
                let t := blk / (r - 3)
                let q := blk % (r - 3)
                have ht : t < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hblk)
                have hq : q < r - 3 := Nat.mod_lt _ (by omega)
                have hv2 : mid + j * clauseBlockSize r + off =
                    mid + j * clauseBlockSize r + (3 * starSize r + 4) + (t * (r - 3) + q) * starSize r + s := by
                  have h1 : starSize r * blk + s = rem := Nat.div_add_mod _ _
                  have h2 : (r - 3) * t + q = blk := Nat.div_add_mod _ _
                  rw [Nat.mul_comm] at h1 h2
                  rw [← h2] at h1
                  dsimp [rem] at h1
                  omega
                rw [hv2]
                have hst := hcl_sw_star j hj ⟨t, ht⟩ q hq
                dsimp only at hst
                by_cases hs0 : s = 0
                · rw [hs0, Nat.add_zero]; exact hst.2.1.2 h0H
                · by_cases hsB : s < 1 + bSize r
                  · exact hst.1 _ (by omega) (by omega)
                  · have hd : s - (1 + bSize r) < r - 3 := by unfold starSize at hs; omega
                    have hse : mid + j * clauseBlockSize r + (3 * starSize r + 4) + (t * (r - 3) + q) * starSize r + s =
                        mid + j * clauseBlockSize r + (3 * starSize r + 4) + (t * (r - 3) + q) * starSize r + 1 + bSize r + (s - (1 + bSize r)) := by omega
                    rw [hse]; exact (hst.2.2 _ hd).2 h0H
    -- Step 2: Define σ i := decide (1 + 2 * i ∈ Hnat) and prove every clause is satisfied!
    let σ : ℕ → Bool := fun i => decide (1 + 2 * i ∈ Hnat)
    have hneg_iff : ∀ i < n, (2 + 2 * i ∈ Hnat ↔ σ i = false) := by
      intro i hi
      let mi := (1 + 2 * i) :: (2 + 2 * i) :: (List.range (r - 2)).map fun q => 1 + 2 * n + i * varBlockSize r + q * starSize r
      have hmi_hyp : (mi.toFinset ∩ Hnat).card = 1 ∨ mi.toFinset ⊆ Hnat := by
        apply hraw_hyp mi; apply hmem_varBlock i hi; rw [varBlockLines_eq]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      have hsw_out : ∀ q < r - 2, 1 + 2 * n + i * varBlockSize r + q * starSize r ∉ Hnat :=
        fun q hq h => h0_out ((hvar_star i hi q hq).2.1.1 h)
      have hcard1 : (mi.toFinset ∩ Hnat).card = 1 := by
        rcases hmi_hyp with h1 | hsub
        · exact h1
        · exfalso
          exact hsw_out 0 (by omega) (hsub (List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩)))))
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hcard1
      have hz_mem : z ∈ mi.toFinset ∩ Hnat := by rw [hz]; simp
      rw [Finset.mem_inter, List.mem_toFinset] at hz_mem
      have hz_or : z = 1 + 2 * i ∨ z = 2 + 2 * i := by
        simp only [mi, List.mem_cons, List.mem_map, List.mem_range] at hz_mem
        rcases hz_mem.1 with rfl | rfl | ⟨q, hq, rfl⟩
        · left; rfl
        · right; rfl
        · exact (hsw_out q hq hz_mem.2).elim
      rcases hz_or with rfl | rfl
      · have h1in : 1 + 2 * i ∈ Hnat := hz_mem.2
        have h2out : 2 + 2 * i ∉ Hnat := by
          intro h2in
          have hmem : 2 + 2 * i ∈ mi.toFinset ∩ Hnat :=
            Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h2in⟩
          rw [hz, Finset.mem_singleton] at hmem; omega
        simp [σ, h1in, h2out]
      · have h2in : 2 + 2 * i ∈ Hnat := hz_mem.2
        have h1out : 1 + 2 * i ∉ Hnat := by
          intro h1in
          have hmem : 1 + 2 * i ∈ mi.toFinset ∩ Hnat :=
            Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.mem_cons_self ..), h1in⟩
          rw [hz, Finset.mem_singleton] at hmem; omega
        simp [σ, h1out, h2in]
    have hlit_iff : ∀ (lit : Literal) (fl : Bool), lit.var < n →
        (litVertex lit fl ∈ Hnat ↔ (if fl then !(evalLit σ lit) else evalLit σ lit) = true) := by
      intro lit fl hv
      rcases lit with ⟨v, p⟩
      cases p <;> cases fl <;> simp [litVertex, evalLit, σ, hneg_iff v hv]
    refine ⟨σ, ?_⟩
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hwc := φ.wellFormed (φ.clauses[j]'hj) (List.getElem_mem hj)
    -- Analyze the 3 clause lines for clause j
    have hcl_one : ∀ t : Fin 3,
        let w := mid + j * clauseBlockSize r + t.val * starSize r
        let uA := mid + j * clauseBlockSize r + 3 * starSize r + t.val
        let uB := mid + j * clauseBlockSize r + 3 * starSize r + t.val + 1
        (w ∈ Hnat → uA ∉ Hnat ∧ uB ∉ Hnat) ∧
        (w ∈ Hnat ∨ uA ∈ Hnat ∨ uB ∈ Hnat) := by
      intro t w uA uB
      let lt := w :: uA :: uB :: (List.range (r - 3)).map fun q =>
        mid + j * clauseBlockSize r + (3 * starSize r + 4) + (t.val * (r - 3) + q) * starSize r
      have hlt_hyp : (lt.toFinset ∩ Hnat).card = 1 ∨ lt.toFinset ⊆ Hnat := by
        apply hraw_hyp lt; apply hmem_clauseBlock j hj; rw [clauseBlockLines_eq]
        exact List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
      have hsw_out : ∀ q < r - 3, mid + j * clauseBlockSize r + (3 * starSize r + 4) + (t.val * (r - 3) + q) * starSize r ∉ Hnat :=
        fun q hq h => h0_out ((hcl_sw_star j hj t q hq).2.1.1 h)
      have hcard1 : (lt.toFinset ∩ Hnat).card = 1 := by
        rcases hlt_hyp with h1 | hsub
        · exact h1
        · exfalso
          exact hsw_out 0 (by omega) (hsub (List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩))))))
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hcard1
      have hz_mem : z ∈ lt.toFinset ∩ Hnat := by rw [hz]; simp
      rw [Finset.mem_inter, List.mem_toFinset] at hz_mem
      have hss : 1 ≤ starSize r := by unfold starSize bSize; omega
      have hwuA : w ≠ uA := by
        have : (t.val + 1) * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; dsimp [w, uA]; omega
      have hwuB : w ≠ uB := by
        have : (t.val + 1) * starSize r ≤ 3 * starSize r := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; dsimp [w, uB]; omega
      have hz_or : z = w ∨ z = uA ∨ z = uB := by
        simp only [lt, List.mem_cons, List.mem_map, List.mem_range] at hz_mem
        rcases hz_mem.1 with rfl | rfl | rfl | ⟨q, hq, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (hsw_out q hq hz_mem.2).elim
      refine ⟨?_, ?_⟩
      · intro hwH
        have hw_eq : w = z := by
          have : w ∈ lt.toFinset ∩ Hnat := Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.mem_cons_self ..), hwH⟩
          rwa [hz, Finset.mem_singleton] at this
        constructor
        · intro huA
          have : uA ∈ lt.toFinset ∩ Hnat := Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)), huA⟩
          rw [hz, Finset.mem_singleton] at this; exact hwuA (hw_eq.trans this.symm)
        · intro huB
          have : uB ∈ lt.toFinset ∩ Hnat := Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), huB⟩
          rw [hz, Finset.mem_singleton] at this; exact hwuB (hw_eq.trans this.symm)
      · rcases hz_or with rfl | rfl | rfl
        · exact Or.inl hz_mem.2
        · exact Or.inr (Or.inl hz_mem.2)
        · exact Or.inr (Or.inr hz_mem.2)
    by_contra hfalse
    have hff : evalClause σ (φ.clauses[j]'hj) = false := Bool.eq_false_iff.2 hfalse
    unfold evalClause at hff
    have he0 : evalLit σ (φ.clauses[j]'hj).1 = false := by
      cases h0 : evalLit σ (φ.clauses[j]'hj).1
      · rfl
      · rw [h0] at hff; simp at hff
    have he1 : evalLit σ (φ.clauses[j]'hj).2.1 = false := by
      cases h1 : evalLit σ (φ.clauses[j]'hj).2.1
      · rfl
      · rw [he0, h1] at hff; simp at hff
    have he2 : evalLit σ (φ.clauses[j]'hj).2.2 = false := by
      cases h2 : evalLit σ (φ.clauses[j]'hj).2.2
      · rfl
      · rw [he0, he1, h2] at hff; simp at hff
    have hw0 : mid + j * clauseBlockSize r + 0 * starSize r ∈ Hnat := by
      apply (hcl_lit_star j hj 0).2.1.2
      exact (hlit_iff _ true hwc.1).2 (by simp [he0])
    have hw1 : mid + j * clauseBlockSize r + 1 * starSize r ∉ Hnat := by
      intro h
      have h' := (hcl_lit_star j hj 1).2.1.1 h
      have := (hlit_iff _ false hwc.2.1).1 h'
      simp [he1] at this
    have hw2 : mid + j * clauseBlockSize r + 2 * starSize r ∈ Hnat := by
      apply (hcl_lit_star j hj 2).2.1.2
      exact (hlit_iff _ true hwc.2.2).2 (by simp [he2])
    have hu2_out : mid + j * clauseBlockSize r + 3 * starSize r + 1 ∉ Hnat :=
      ((hcl_one 0).1 hw0).2
    have hu3_out : mid + j * clauseBlockSize r + 3 * starSize r + 2 ∉ Hnat :=
      ((hcl_one 2).1 hw2).1
    rcases (hcl_one 1).2 with h | h | h
    · exact hw1 h
    · exact hu2_out h
    · exact hu3_out h


-- Generic TM2 machine for targetBits

abbrev sInp : Fin 10 := 0
abbrev sOut : Fin 10 := 1
abbrev sRev : Fin 10 := 2
abbrev sCur : Fin 10 := 3
abbrev sCntN : Fin 10 := 4
abbrev sVarIdx : Fin 10 := 5
abbrev sSave : Fin 10 := 6
abbrev sLit0 : Fin 10 := 7
abbrev sLit1 : Fin 10 := 8
abbrev sLit2 : Fin 10 := 9

def litStk : Fin 3 → Fin 10
  | ⟨0, _⟩ => sLit0
  | ⟨1, _⟩ => sLit1
  | ⟨2, _⟩ => sLit2

def mkStk (inp out rev cur cntN varIdx save lit0 lit1 lit2 : List Bool) : Fin 10 → List Bool
  | ⟨0, _⟩ => inp
  | ⟨1, _⟩ => out
  | ⟨2, _⟩ => rev
  | ⟨3, _⟩ => cur
  | ⟨4, _⟩ => cntN
  | ⟨5, _⟩ => varIdx
  | ⟨6, _⟩ => save
  | ⟨7, _⟩ => lit0
  | ⟨8, _⟩ => lit1
  | ⟨9, _⟩ => lit2

lemma upd_inp (a b c d e f g h i j x : List Bool) :
    Function.update (mkStk a b c d e f g h i j) sInp x = mkStk x b c d e f g h i j := by
  funext k; fin_cases k <;> rfl

lemma upd_out (a b c d e f g h i j x : List Bool) :
    Function.update (mkStk a b c d e f g h i j) sOut x = mkStk a x c d e f g h i j := by
  funext k; fin_cases k <;> rfl

lemma upd_rev (a b c d e f g h i j x : List Bool) :
    Function.update (mkStk a b c d e f g h i j) sRev x = mkStk a b x d e f g h i j := by
  funext k; fin_cases k <;> rfl

lemma upd_cur (a b c d e f g h i j x : List Bool) :
    Function.update (mkStk a b c d e f g h i j) sCur x = mkStk a b c x e f g h i j := by
  funext k; fin_cases k <;> rfl

lemma upd_cntN (a b c d e f g h i j x : List Bool) :
    Function.update (mkStk a b c d e f g h i j) sCntN x = mkStk a b c d x f g h i j := by
  funext k; fin_cases k <;> rfl

lemma upd_varIdx (a b c d e f g h i j x : List Bool) :
    Function.update (mkStk a b c d e f g h i j) sVarIdx x = mkStk a b c d e x g h i j := by
  funext k; fin_cases k <;> rfl

lemma upd_save (a b c d e f g h i j x : List Bool) :
    Function.update (mkStk a b c d e f g h i j) sSave x = mkStk a b c d e f x h i j := by
  funext k; fin_cases k <;> rfl

lemma upd_lit0 (a b c d e f g h i j x : List Bool) :
    Function.update (mkStk a b c d e f g h i j) sLit0 x = mkStk a b c d e f g x i j := by
  funext k; fin_cases k <;> rfl

lemma upd_lit1 (a b c d e f g h i j x : List Bool) :
    Function.update (mkStk a b c d e f g h i j) sLit1 x = mkStk a b c d e f g h x j := by
  funext k; fin_cases k <;> rfl

lemma upd_lit2 (a b c d e f g h i j x : List Bool) :
    Function.update (mkStk a b c d e f g h i j) sLit2 x = mkStk a b c d e f g h i x := by
  funext k; fin_cases k <;> rfl

inductive Lab (vLen cLen : ℕ)
  | start
  | readN
  | scan (p : Fin 6)
  | revSave
  | varLoop
  | varStep (idx : Fin (vLen + 1))
  | varCopyC (idx : Fin vLen)
  | varRestC (idx : Fin vLen)
  | varCopyV (idx : Fin vLen)
  | varRestV (idx : Fin vLen)
  | drainVarIdx
  | clauseLoop
  | readLit (t : Fin 3)
  | readPol (t : Fin 3)
  | clauseStep (idx : Fin (cLen + 1))
  | clauseCopyC (idx : Fin cLen)
  | clauseRestC (idx : Fin cLen)
  | clauseCopyL (idx : Fin cLen)
  | clauseRestL (idx : Fin cLen)
  | drainLit (t : Fin 3)
  | drainCur
  | revOut
  deriving DecidableEq

def labEquiv (vLen cLen : ℕ) :
    Lab vLen cLen ≃
      (Fin 8 ⊕ Fin 6 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3) ⊕
      (Fin (vLen + 1) ⊕ Fin vLen ⊕ Fin vLen ⊕ Fin vLen ⊕ Fin vLen) ⊕
      (Fin (cLen + 1) ⊕ Fin cLen ⊕ Fin cLen ⊕ Fin cLen ⊕ Fin cLen) where
  toFun
    | .start => Sum.inl (Sum.inl 0)
    | .readN => Sum.inl (Sum.inl 1)
    | .revSave => Sum.inl (Sum.inl 2)
    | .varLoop => Sum.inl (Sum.inl 3)
    | .drainVarIdx => Sum.inl (Sum.inl 4)
    | .clauseLoop => Sum.inl (Sum.inl 5)
    | .drainCur => Sum.inl (Sum.inl 6)
    | .revOut => Sum.inl (Sum.inl 7)
    | .scan p => Sum.inl (Sum.inr (Sum.inl p))
    | .readLit t => Sum.inl (Sum.inr (Sum.inr (Sum.inl t)))
    | .readPol t => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
    | .drainLit t => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))
    | .varStep i => Sum.inr (Sum.inl (Sum.inl i))
    | .varCopyC i => Sum.inr (Sum.inl (Sum.inr (Sum.inl i)))
    | .varRestC i => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl i))))
    | .varCopyV i => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    | .varRestV i => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
    | .clauseStep i => Sum.inr (Sum.inr (Sum.inl i))
    | .clauseCopyC i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .clauseRestC i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | .clauseCopyL i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    | .clauseRestL i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
  invFun
    | Sum.inl (Sum.inl ⟨0, _⟩) => .start
    | Sum.inl (Sum.inl ⟨1, _⟩) => .readN
    | Sum.inl (Sum.inl ⟨2, _⟩) => .revSave
    | Sum.inl (Sum.inl ⟨3, _⟩) => .varLoop
    | Sum.inl (Sum.inl ⟨4, _⟩) => .drainVarIdx
    | Sum.inl (Sum.inl ⟨5, _⟩) => .clauseLoop
    | Sum.inl (Sum.inl ⟨6, _⟩) => .drainCur
    | Sum.inl (Sum.inl ⟨7, _⟩) => .revOut
    | Sum.inl (Sum.inr (Sum.inl p)) => .scan p
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl t))) => .readLit t
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) => .readPol t
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))) => .drainLit t
    | Sum.inr (Sum.inl (Sum.inl i)) => .varStep i
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl i))) => .varCopyC i
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl i)))) => .varRestC i
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => .varCopyV i
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) => .varRestV i
    | Sum.inr (Sum.inr (Sum.inl i)) => .clauseStep i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .clauseCopyC i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .clauseRestC i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => .clauseCopyL i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) => .clauseRestL i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (x | x | x | x | x) | (x | x | x | x | x) | (x | x | x | x | x)
    · fin_cases x <;> rfl
    all_goals rfl

instance instFintypeLab (vLen cLen : ℕ) : Fintype (Lab vLen cLen) :=
  Fintype.ofEquiv _ (labEquiv vLen cLen).symm

abbrev GStmt (vLen cLen : ℕ) :=
  Turing.TM2.Stmt (fun _ : Fin 10 => Bool) (Lab vLen cLen) (Option Bool)

def pushMany {vLen cLen : ℕ} (k : Fin 10) : ℕ → Bool → GStmt vLen cLen → GStmt vLen cLen
  | 0, _, q => q
  | n + 1, b, q => .push k (fun _ => b) (pushMany k n b q)

lemma stepAux_pushMany {vLen cLen : ℕ} (k : Fin 10) (n : ℕ) (b : Bool)
    (q : GStmt vLen cLen) (v : Option Bool) (S : Fin 10 → List Bool) :
    Turing.TM2.stepAux (pushMany k n b q) v S =
      Turing.TM2.stepAux q v (Function.update S k (List.replicate n b ++ S k)) := by
  induction n generalizing S with
  | zero => simp [pushMany]
  | succ n ih =>
    simp only [pushMany, Turing.TM2.stepAux, ih, Function.update_idem, Function.update_self]
    congr 1; congr 1
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]

def popCase {vLen cLen : ℕ} (k : Fin 10)
    (qNone qFalse qTrue : GStmt vLen cLen) : GStmt vLen cLen :=
  .pop k (fun _ o => o)
    (.branch (fun o => o.isSome)
      (.branch (fun o => o.getD false) qTrue qFalse)
      qNone)

def mkProg (vBlockSize cBlockSize : ℕ) (vOps : List VarOp) (cOps : List ClauseOp) :
    Lab vOps.length cOps.length → GStmt vOps.length cOps.length
  | .start =>
    .push sRev (fun _ => true)
      (.push sCur (fun _ => true)
        (.goto fun _ => .readN))
  | .readN =>
    popCase sInp
      (.goto fun _ => .scan 0)
      (.goto fun _ => .scan 0)
      (.push sCntN (fun _ => true)
        (pushMany sCur 2 true
          (pushMany sRev (2 + vBlockSize) true
            (.goto fun _ => .readN))))
  | .scan ⟨0, _⟩ =>
    popCase sInp
      (.push sRev (fun _ => false) (.goto fun _ => .revSave))
      (.push sSave (fun _ => false) (.goto fun _ => .scan 1))
      (.push sSave (fun _ => true) (.goto fun _ => .scan 1))
  | .scan ⟨1, _⟩ =>
    popCase sInp
      (.goto fun _ => .revSave)
      (.push sSave (fun _ => false) (.goto fun _ => .scan 2))
      (.push sSave (fun _ => true) (.goto fun _ => .scan 1))
  | .scan ⟨2, _⟩ =>
    popCase sInp
      (.goto fun _ => .revSave)
      (.push sSave (fun _ => false) (.goto fun _ => .scan 3))
      (.push sSave (fun _ => true) (.goto fun _ => .scan 3))
  | .scan ⟨3, _⟩ =>
    popCase sInp
      (.goto fun _ => .revSave)
      (.push sSave (fun _ => false) (.goto fun _ => .scan 4))
      (.push sSave (fun _ => true) (.goto fun _ => .scan 3))
  | .scan ⟨4, _⟩ =>
    popCase sInp
      (.goto fun _ => .revSave)
      (.push sSave (fun _ => false) (.goto fun _ => .scan 5))
      (.push sSave (fun _ => true) (.goto fun _ => .scan 5))
  | .scan ⟨5, _⟩ =>
    popCase sInp
      (.goto fun _ => .revSave)
      (.push sSave (fun _ => false)
        (pushMany sRev cBlockSize true (.goto fun _ => .scan 0)))
      (.push sSave (fun _ => true) (.goto fun _ => .scan 5))
  | .revSave =>
    popCase sSave
      (.goto fun _ => .varLoop)
      (.push sInp (fun _ => false) (.goto fun _ => .revSave))
      (.push sInp (fun _ => true) (.goto fun _ => .revSave))
  | .varLoop =>
    popCase sCntN
      (.goto fun _ => .drainVarIdx)
      (.goto fun _ => .varStep ⟨0, Nat.zero_lt_succ _⟩)
      (.goto fun _ => .varStep ⟨0, Nat.zero_lt_succ _⟩)
  | .varStep idx =>
    if h : idx.val < vOps.length then
      match vOps[idx.val]'h with
      | .zero =>
        .push sRev (fun _ => false) (.goto fun _ => .varStep ⟨idx.val + 1, by omega⟩)
      | .varPos => .goto fun _ => .varCopyV ⟨idx.val, h⟩
      | .varNeg => .goto fun _ => .varCopyV ⟨idx.val, h⟩
      | .curPlus _ => .goto fun _ => .varCopyC ⟨idx.val, h⟩
    else
      pushMany sCur vBlockSize true
        (.push sVarIdx (fun _ => true) (.goto fun _ => .varLoop))
  | .varCopyC idx =>
    popCase sCur
      (.goto fun _ => .varRestC idx)
      (.push sSave (fun _ => false) (.push sRev (fun _ => true) (.goto fun _ => .varCopyC idx)))
      (.push sSave (fun _ => true) (.push sRev (fun _ => true) (.goto fun _ => .varCopyC idx)))
  | .varRestC idx =>
    let k := match vOps[idx.val]'idx.isLt with | .curPlus k => k | _ => 0
    popCase sSave
      (pushMany sRev k true (.push sRev (fun _ => false)
        (.goto fun _ => .varStep ⟨idx.val + 1, by omega⟩)))
      (.push sCur (fun _ => false) (.goto fun _ => .varRestC idx))
      (.push sCur (fun _ => true) (.goto fun _ => .varRestC idx))
  | .varCopyV idx =>
    popCase sVarIdx
      (.goto fun _ => .varRestV idx)
      (.push sSave (fun _ => false) (pushMany sRev 2 true (.goto fun _ => .varCopyV idx)))
      (.push sSave (fun _ => true) (pushMany sRev 2 true (.goto fun _ => .varCopyV idx)))
  | .varRestV idx =>
    let k := match vOps[idx.val]'idx.isLt with | .varPos => 1 | _ => 2
    popCase sSave
      (pushMany sRev k true (.push sRev (fun _ => false)
        (.goto fun _ => .varStep ⟨idx.val + 1, by omega⟩)))
      (.push sVarIdx (fun _ => false) (.goto fun _ => .varRestV idx))
      (.push sVarIdx (fun _ => true) (.goto fun _ => .varRestV idx))
  | .drainVarIdx =>
    popCase sVarIdx
      (.goto fun _ => .clauseLoop)
      (.goto fun _ => .drainVarIdx)
      (.goto fun _ => .drainVarIdx)
  | .clauseLoop =>
    popCase sInp
      (.goto fun _ => .drainCur)
      (pushMany sLit0 1 true (.goto fun _ => .readLit 0))
      (pushMany sLit0 2 true (.goto fun _ => .readLit 0))
  | .readLit ⟨0, _⟩ =>
    popCase sInp
      (.goto fun _ => .drainCur)
      (.goto fun _ => .readPol 1)
      (pushMany sLit0 2 true (.goto fun _ => .readLit 0))
  | .readLit ⟨1, _⟩ =>
    popCase sInp
      (.goto fun _ => .drainCur)
      (.goto fun _ => .readPol 2)
      (pushMany sLit1 2 true (.goto fun _ => .readLit 1))
  | .readLit ⟨2, _⟩ =>
    popCase sInp
      (.goto fun _ => .drainCur)
      (.goto fun _ => .clauseStep ⟨0, Nat.zero_lt_succ _⟩)
      (pushMany sLit2 2 true (.goto fun _ => .readLit 2))
  | .readPol ⟨1, _⟩ =>
    popCase sInp
      (.goto fun _ => .drainCur)
      (pushMany sLit1 2 true (.goto fun _ => .readLit 1))
      (pushMany sLit1 1 true (.goto fun _ => .readLit 1))
  | .readPol ⟨2, _⟩ =>
    popCase sInp
      (.goto fun _ => .drainCur)
      (pushMany sLit2 1 true (.goto fun _ => .readLit 2))
      (pushMany sLit2 2 true (.goto fun _ => .readLit 2))
  | .readPol ⟨0, _⟩ => .goto fun _ => .drainCur
  | .clauseStep idx =>
    if h : idx.val < cOps.length then
      match cOps[idx.val]'h with
      | .zero =>
        .push sRev (fun _ => false) (.goto fun _ => .clauseStep ⟨idx.val + 1, by omega⟩)
      | .curPlus _ => .goto fun _ => .clauseCopyC ⟨idx.val, h⟩
      | .lit _ => .goto fun _ => .clauseCopyL ⟨idx.val, h⟩
    else
      pushMany sCur cBlockSize true (.goto fun _ => .drainLit 0)
  | .clauseCopyC idx =>
    popCase sCur
      (.goto fun _ => .clauseRestC idx)
      (.push sSave (fun _ => false) (.push sRev (fun _ => true) (.goto fun _ => .clauseCopyC idx)))
      (.push sSave (fun _ => true) (.push sRev (fun _ => true) (.goto fun _ => .clauseCopyC idx)))
  | .clauseRestC idx =>
    let k := match cOps[idx.val]'idx.isLt with | .curPlus k => k | _ => 0
    popCase sSave
      (pushMany sRev k true (.push sRev (fun _ => false)
        (.goto fun _ => .clauseStep ⟨idx.val + 1, by omega⟩)))
      (.push sCur (fun _ => false) (.goto fun _ => .clauseRestC idx))
      (.push sCur (fun _ => true) (.goto fun _ => .clauseRestC idx))
  | .clauseCopyL idx =>
    let t : Fin 3 := match cOps[idx.val]'idx.isLt with | .lit t => t | _ => 0
    popCase (litStk t)
      (.goto fun _ => .clauseRestL idx)
      (.push sSave (fun _ => false) (.push sRev (fun _ => true) (.goto fun _ => .clauseCopyL idx)))
      (.push sSave (fun _ => true) (.push sRev (fun _ => true) (.goto fun _ => .clauseCopyL idx)))
  | .clauseRestL idx =>
    let t : Fin 3 := match cOps[idx.val]'idx.isLt with | .lit t => t | _ => 0
    popCase sSave
      (.push sRev (fun _ => false) (.goto fun _ => .clauseStep ⟨idx.val + 1, by omega⟩))
      (.push (litStk t) (fun _ => false) (.goto fun _ => .clauseRestL idx))
      (.push (litStk t) (fun _ => true) (.goto fun _ => .clauseRestL idx))
  | .drainLit ⟨0, _⟩ =>
    popCase sLit0 (.goto fun _ => .drainLit 1) (.goto fun _ => .drainLit 0) (.goto fun _ => .drainLit 0)
  | .drainLit ⟨1, _⟩ =>
    popCase sLit1 (.goto fun _ => .drainLit 2) (.goto fun _ => .drainLit 1) (.goto fun _ => .drainLit 1)
  | .drainLit ⟨2, _⟩ =>
    popCase sLit2 (.goto fun _ => .clauseLoop) (.goto fun _ => .drainLit 2) (.goto fun _ => .drainLit 2)
  | .drainCur =>
    popCase sCur (.goto fun _ => .revOut) (.goto fun _ => .drainCur) (.goto fun _ => .drainCur)
  | .revOut =>
    popCase sRev
      (.load (fun _ => none) .halt)
      (.push sOut (fun _ => false) (.goto fun _ => .revOut))
      (.push sOut (fun _ => true) (.goto fun _ => .revOut))

def mkFinTM2 (vBlockSize cBlockSize : ℕ) (vOps : List VarOp) (cOps : List ClauseOp) :
    Turing.FinTM2 where
  K := Fin 10
  k₀ := sInp
  k₁ := sOut
  Γ _ := Bool
  Λ := Lab vOps.length cOps.length
  main := .start
  σ := Option Bool
  initialState := none
  m := mkProg vBlockSize cBlockSize vOps cOps

/-!  Step/Reachability proofs for mkFinTM2 -/

def ReachesIn (tm : Turing.FinTM2) (a b : tm.Cfg) (n : ℕ) : Prop :=
  ∃ k ≤ n, (flip bind tm.step)^[k] (some a) = some b

lemma ReachesIn.refl (tm : Turing.FinTM2) (a : tm.Cfg) : ReachesIn tm a a 0 :=
  ⟨0, le_rfl, rfl⟩

lemma ReachesIn.step {tm : Turing.FinTM2} {a b : tm.Cfg} (h : tm.step a = some b) :
    ReachesIn tm a b 1 :=
  ⟨1, le_rfl, by change Option.bind (some a) tm.step = some b; exact h⟩

lemma ReachesIn.trans {tm : Turing.FinTM2} {a b c : tm.Cfg} {n₁ n₂ : ℕ}
    (h₁ : ReachesIn tm a b n₁) (h₂ : ReachesIn tm b c n₂) :
    ReachesIn tm a c (n₁ + n₂) := by
  rcases h₁ with ⟨k₁, hk₁, he₁⟩
  rcases h₂ with ⟨k₂, hk₂, he₂⟩
  refine ⟨k₁ + k₂, by omega, ?_⟩
  rw [Nat.add_comm k₁ k₂, Function.iterate_add_apply, he₁, he₂]

lemma ReachesIn.mono {tm : Turing.FinTM2} {a b : tm.Cfg} {n m : ℕ}
    (h : ReachesIn tm a b n) (hle : n ≤ m) : ReachesIn tm a b m := by
  rcases h with ⟨k, hk, he⟩
  exact ⟨k, le_trans hk hle, he⟩

lemma ReachesIn.of_eq {tm : Turing.FinTM2} {a a' b b' : tm.Cfg} {n m : ℕ}
    (h : ReachesIn tm a b n) (ha : a = a') (hb : b = b') (hle : n ≤ m) :
    ReachesIn tm a' b' m := ha ▸ hb ▸ h.mono hle

lemma rev_unary_add (a b : ℕ) (rev : List Bool) :
    false :: List.replicate b true ++ (List.replicate a true ++ rev) =
      (unary (a + b)).reverse ++ rev := by
  unfold unary
  rw [List.reverse_append, List.reverse_singleton, List.reverse_replicate,
    List.singleton_append, List.cons_append, List.cons_append, ← List.append_assoc,
    ← List.replicate_add, Nat.add_comm]

lemma rev_unary_add' (a b : ℕ) (rev : List Bool) :
    false :: List.replicate a true ++ (List.replicate b true ++ rev) =
      (unary (a + b)).reverse ++ rev := by
  rw [Nat.add_comm a b]; exact rev_unary_add b a rev

section RunProof

variable (vBlockSize cBlockSize : ℕ) (vOps : List VarOp) (cOps : List ClauseOp)

abbrev MCfg := (mkFinTM2 vBlockSize cBlockSize vOps cOps).Cfg

def mkCfg (l : Option (Lab vOps.length cOps.length)) (v : Option Bool)
    (inp out rev cur cntN varIdx save lit0 lit1 lit2 : List Bool) :
    MCfg vBlockSize cBlockSize vOps cOps :=
  ⟨l, v, mkStk inp out rev cur cntN varIdx save lit0 lit1 lit2⟩

lemma step_mkCfg (l : Lab vOps.length cOps.length) (v : Option Bool)
    (inp out rev cur cntN varIdx save lit0 lit1 lit2 : List Bool) :
    (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
      (mkCfg vBlockSize cBlockSize vOps cOps (some l) v inp out rev cur cntN varIdx save lit0 lit1 lit2) =
    some (Turing.TM2.stepAux (mkProg vBlockSize cBlockSize vOps cOps l) v
      (mkStk inp out rev cur cntN varIdx save lit0 lit1 lit2)) := rfl

lemma run_readN (n : ℕ) (rest : List Bool) (rev cur cntN : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some .readN) v (unary n ++ rest) [] rev cur cntN [] [] [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan 0)) (some false) rest []
        (List.replicate (n * (2 + vBlockSize)) true ++ rev)
        (List.replicate (2 * n) true ++ cur)
        (List.replicate n true ++ cntN) [] [] [] [] [])
      (n + 1) := by
  induction n generalizing rev cur cntN v with
  | zero =>
    apply ReachesIn.step
    rw [step_mkCfg]
    simp [mkProg, popCase, unary, mkStk, upd_inp, mkCfg]; rfl
  | succ n ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some .readN) v (unary (n + 1) ++ rest) [] rev cur cntN [] [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some .readN) (some true) (unary n ++ rest) []
          (List.replicate (2 + vBlockSize) true ++ rev)
          (List.replicate 2 true ++ cur)
          (true :: cntN) [] [] [] [] []) := by
      rw [step_mkCfg]
      simp [mkProg, popCase, unary, List.replicate_succ, mkStk,
        stepAux_pushMany, upd_inp, upd_cntN, upd_cur, upd_rev, mkCfg]; rfl
    have hrec := ih (List.replicate (2 + vBlockSize) true ++ rev)
      (List.replicate 2 true ++ cur) (true :: cntN) (some true)
    refine ((ReachesIn.step hstep).trans hrec).of_eq rfl ?_ (by omega)
    unfold mkCfg; congr 2
    · simp only [Nat.succ_mul, List.replicate_add, List.append_assoc]
    · simp only [Nat.mul_succ, List.replicate_add, List.append_assoc]
    · simp only [List.replicate_succ', List.append_assoc, List.singleton_append]

lemma run_scanLit (p : Fin 6) (hp : p = 1 ∨ p = 3 ∨ p = 5)
    (m : ℕ) (rest rev cur cntN save : List Bool) (v : Option Bool) :
    let nextL : Lab vOps.length cOps.length :=
      if p = 1 then .scan 2 else if p = 3 then .scan 4 else .scan 0
    let extraRev : List Bool := if p = 5 then List.replicate cBlockSize true else []
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan p)) v (unary m ++ rest) [] rev cur cntN [] save [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some nextL) (some false) rest [] (extraRev ++ rev) cur cntN []
        ((unary m).reverse ++ save) [] [] [])
      (m + 1) := by
  induction m generalizing save v with
  | zero =>
    dsimp only
    rcases hp with rfl | rfl | rfl
    · apply ReachesIn.step; rw [step_mkCfg]
      simp [mkProg, popCase, unary, mkStk, upd_inp, upd_save, mkCfg]; rfl
    · apply ReachesIn.step; rw [step_mkCfg]
      simp [mkProg, popCase, unary, mkStk, upd_inp, upd_save, mkCfg]; rfl
    · apply ReachesIn.step; rw [step_mkCfg]
      simp [mkProg, popCase, unary, mkStk, stepAux_pushMany, upd_inp, upd_save, upd_rev, mkCfg]; rfl
  | succ m ih =>
    dsimp only
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan p)) v (unary (m + 1) ++ rest) [] rev cur cntN [] save [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan p)) (some true)
          (unary m ++ rest) [] rev cur cntN [] (true :: save) [] [] []) := by
      rw [step_mkCfg]
      rcases hp with rfl | rfl | rfl <;>
        (simp [mkProg, popCase, unary, List.replicate_succ, mkStk, upd_inp, upd_save, mkCfg]; rfl)
    have hrec := ih (true :: save) (some true)
    dsimp only at hrec
    refine ((ReachesIn.step hstep).trans hrec).of_eq rfl ?_ (by omega)
    unfold mkCfg; congr 2
    simp [unary, List.replicate_succ, List.append_assoc]

lemma run_scanClauses (cs : List (Literal × Literal × Literal))
    (rev cur cntN save : List Bool) (v : Option Bool) :
    let enc := cs.flatMap fun c => encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan 0)) v enc [] rev cur cntN [] save [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some .revSave) none [] []
        (false :: List.replicate (cs.length * cBlockSize) true ++ rev)
        cur cntN [] (enc.reverse ++ save) [] [] [])
      (enc.length + 1) := by
  induction cs generalizing rev save v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]
    simp [mkProg, popCase, mkStk, upd_inp, upd_rev, mkCfg]; rfl
  | cons c cs ih =>
    rcases c with ⟨l0, l1, l2⟩
    let encRest := cs.flatMap fun c => encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2
    have h0 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan 0)) v
          (l0.pos :: (unary l0.var ++ (l1.pos :: (unary l1.var ++ (l2.pos :: (unary l2.var ++ encRest))))))
          [] rev cur cntN [] save [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan 1)) (some l0.pos)
          (unary l0.var ++ (l1.pos :: (unary l1.var ++ (l2.pos :: (unary l2.var ++ encRest)))))
            [] rev cur cntN [] (l0.pos :: save) [] [] []) := by
      rw [step_mkCfg]
      cases l0.pos <;> (simp [mkProg, popCase, mkStk, upd_inp, upd_save, mkCfg]; rfl)
    have h1 := run_scanLit vBlockSize cBlockSize vOps cOps 1 (Or.inl rfl) l0.var
      (l1.pos :: (unary l1.var ++ (l2.pos :: (unary l2.var ++ encRest))))
      rev cur cntN (l0.pos :: save) (some l0.pos)
    dsimp only at h1; rw [if_pos rfl, if_neg (by decide), List.nil_append] at h1
    have h2 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan 2)) (some false)
          (l1.pos :: (unary l1.var ++ (l2.pos :: (unary l2.var ++ encRest))))
            [] rev cur cntN [] ((unary l0.var).reverse ++ l0.pos :: save) [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan 3)) (some l1.pos)
          (unary l1.var ++ (l2.pos :: (unary l2.var ++ encRest)))
            [] rev cur cntN [] (l1.pos :: ((unary l0.var).reverse ++ (l0.pos :: save))) [] [] []) := by
      rw [step_mkCfg]
      cases l1.pos <;> (simp [mkProg, popCase, mkStk, upd_inp, upd_save, mkCfg]; rfl)
    have h3 := run_scanLit vBlockSize cBlockSize vOps cOps 3 (Or.inr (Or.inl rfl)) l1.var
      (l2.pos :: (unary l2.var ++ encRest))
      rev cur cntN (l1.pos :: ((unary l0.var).reverse ++ (l0.pos :: save))) (some l1.pos)
    dsimp only at h3; rw [if_neg (by decide), if_pos rfl, if_neg (by decide), List.nil_append] at h3
    have h4 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan 4)) (some false)
          (l2.pos :: (unary l2.var ++ encRest))
            [] rev cur cntN [] ((unary l1.var).reverse ++ (l1.pos :: ((unary l0.var).reverse ++ (l0.pos :: save)))) [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan 5)) (some l2.pos)
          (unary l2.var ++ encRest)
            [] rev cur cntN [] (l2.pos :: ((unary l1.var).reverse ++ (l1.pos :: ((unary l0.var).reverse ++ (l0.pos :: save))))) [] [] []) := by
      rw [step_mkCfg]
      cases l2.pos <;> (simp [mkProg, popCase, mkStk, upd_inp, upd_save, mkCfg]; rfl)
    have h5 := run_scanLit vBlockSize cBlockSize vOps cOps 5 (Or.inr (Or.inr rfl)) l2.var
      encRest rev cur cntN
      (l2.pos :: ((unary l1.var).reverse ++ (l1.pos :: ((unary l0.var).reverse ++ (l0.pos :: save))))) (some l2.pos)
    dsimp only at h5; rw [if_neg (by decide), if_neg (by decide), if_pos rfl] at h5
    have hrec := ih (List.replicate cBlockSize true ++ rev)
      ((unary l2.var).reverse ++ (l2.pos :: ((unary l1.var).reverse ++ (l1.pos :: ((unary l0.var).reverse ++ (l0.pos :: save))))))
      (some false)
    have hcomb := ((((((ReachesIn.step h0).trans h1).trans (ReachesIn.step h2)).trans h3).trans (ReachesIn.step h4)).trans h5).trans hrec
    refine hcomb.of_eq ?_ ?_ ?_
    · unfold mkCfg; congr 2 <;> simp [encodeLiteral, List.append_assoc, encRest]
    · unfold mkCfg; congr 2
      · simp only [List.length_cons, Nat.add_mul, one_mul, List.replicate_add, List.cons_append, List.append_assoc]
      · simp [List.flatMap_cons, encodeLiteral, List.reverse_append, List.append_assoc, encRest]
    · simp only [List.flatMap_cons, List.length_append, encodeLiteral, List.length_cons, unary,
        List.length_replicate, List.length_singleton]
      omega

lemma run_revSave (xs acc rev cur cntN : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some .revSave) v acc [] rev cur cntN [] xs [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some .varLoop) none (xs.reverse ++ acc) [] rev cur cntN [] [] [] [] [])
      (xs.length + 1) := by
  induction xs generalizing acc v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]
    simp [mkProg, popCase, mkStk, upd_save, mkCfg]; rfl
  | cons b xs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some .revSave) v acc [] rev cur cntN [] (b :: xs) [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some .revSave) (some b) (b :: acc) [] rev cur cntN [] xs [] [] []) := by
      rw [step_mkCfg]
      cases b <;> (simp [mkProg, popCase, mkStk, upd_save, upd_inp, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (b :: acc) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.append_assoc]

lemma run_varCopyC (idx : Fin vOps.length) (inp rev cur cntN varIdx save : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varCopyC idx)) v inp [] rev cur cntN varIdx save [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varRestC idx)) none inp []
        (List.replicate cur.length true ++ rev) [] cntN varIdx (cur.reverse ++ save) [] [] [])
      (cur.length + 1) := by
  induction cur generalizing rev save v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]
    simp [mkProg, popCase, mkStk, upd_cur, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.varCopyC idx)) v inp [] rev (b :: bs) cntN varIdx save [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.varCopyC idx)) (some b) inp [] (true :: rev) bs cntN varIdx (b :: save) [] [] []) := by
      rw [step_mkCfg]
      cases b <;> (simp [mkProg, popCase, mkStk, upd_cur, upd_save, upd_rev, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (true :: rev) (b :: save) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.replicate_succ', List.append_assoc]

lemma run_varRestC (idx : Fin vOps.length) (k : ℕ) (hk : vOps[idx.val]'idx.isLt = .curPlus k)
    (inp rev cur cntN varIdx save : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varRestC idx)) v inp [] rev cur cntN varIdx save [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨idx.val + 1, by omega⟩)) none
        inp [] (false :: List.replicate k true ++ rev)
          (save.reverse ++ cur) cntN varIdx [] [] [] [])
      (save.length + 1) := by
  induction save generalizing cur v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]
    simp [mkProg, hk, popCase, mkStk, stepAux_pushMany, upd_save, upd_rev, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.varRestC idx)) v inp [] rev cur cntN varIdx (b :: bs) [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.varRestC idx)) (some b) inp [] rev (b :: cur) cntN varIdx bs [] [] []) := by
      rw [step_mkCfg]
      cases b <;> (simp [mkProg, popCase, mkStk, upd_save, upd_cur, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (b :: cur) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.append_assoc]

lemma run_varCopyV (idx : Fin vOps.length) (inp rev cur cntN varIdx save : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varCopyV idx)) v inp [] rev cur cntN varIdx save [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varRestV idx)) none inp []
        (List.replicate (2 * varIdx.length) true ++ rev)
        cur cntN [] (varIdx.reverse ++ save) [] [] [])
      (varIdx.length + 1) := by
  induction varIdx generalizing rev save v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]
    simp [mkProg, popCase, mkStk, upd_varIdx, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.varCopyV idx)) v inp [] rev cur cntN (b :: bs) save [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.varCopyV idx)) (some b)
          inp [] (List.replicate 2 true ++ rev) cur cntN bs (b :: save) [] [] []) := by
      rw [step_mkCfg]
      cases b <;> (simp [mkProg, popCase, mkStk, stepAux_pushMany, upd_varIdx, upd_save, upd_rev, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (List.replicate 2 true ++ rev) (b :: save) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [Nat.mul_succ, List.replicate_add, List.append_assoc]

lemma run_varRestV (idx : Fin vOps.length) (k : ℕ)
    (hk : (vOps[idx.val]'idx.isLt = .varPos ∧ k = 1) ∨ (vOps[idx.val]'idx.isLt = .varNeg ∧ k = 2))
    (inp rev cur cntN varIdx save : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varRestV idx)) v inp [] rev cur cntN varIdx save [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨idx.val + 1, by omega⟩)) none
        inp [] (false :: List.replicate k true ++ rev)
          cur cntN (save.reverse ++ varIdx) [] [] [] [])
      (save.length + 1) := by
  induction save generalizing varIdx v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]
    rcases hk with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      (simp [mkProg, h1, popCase, mkStk, stepAux_pushMany, upd_save, upd_rev, mkCfg]; rfl)
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.varRestV idx)) v inp [] rev cur cntN varIdx (b :: bs) [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.varRestV idx)) (some b) inp [] rev cur cntN (b :: varIdx) bs [] [] []) := by
      rw [step_mkCfg]
      cases b <;> (simp [mkProg, popCase, mkStk, upd_save, upd_varIdx, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (b :: varIdx) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.append_assoc]

lemma run_varStep_one (idx : Fin vOps.length) (inp rev cur cntN varIdx : List Bool) (v : Option Bool) :
    ∃ v', ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨idx.val, by omega⟩)) v inp [] rev cur cntN varIdx [] [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨idx.val + 1, by omega⟩)) v'
        inp [] ((unary (evalVarOp cur.length varIdx.length (vOps[idx.val]'idx.isLt))).reverse ++ rev)
          cur cntN varIdx [] [] [] [])
      (2 * (cur.length + varIdx.length) + 3) := by
  cases hop : vOps[idx.val]'idx.isLt with
  | zero =>
    refine ⟨v, ReachesIn.mono (ReachesIn.step ?_) (by omega)⟩
    rw [step_mkCfg]; simp [mkProg, idx.isLt, hop, evalVarOp, unary, mkStk, upd_rev, mkCfg]; rfl
  | varPos =>
    have h0 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨idx.val, by omega⟩)) v inp [] rev cur cntN varIdx [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.varCopyV idx)) v inp [] rev cur cntN varIdx [] [] [] []) := by
      rw [step_mkCfg]; simp [mkProg, idx.isLt, hop, mkCfg]; rfl
    have h1 := run_varCopyV vBlockSize cBlockSize vOps cOps idx inp rev cur cntN varIdx [] v
    have h2 := run_varRestV vBlockSize cBlockSize vOps cOps idx 1 (Or.inl ⟨hop, rfl⟩)
      inp (List.replicate (2 * varIdx.length) true ++ rev) cur cntN [] (varIdx.reverse ++ []) none
    refine ⟨none, (((ReachesIn.step h0).trans h1).trans h2).of_eq rfl ?_ (by simp; omega)⟩
    unfold mkCfg; congr 2; · simp only [evalVarOp]; exact rev_unary_add' _ _ _
    · simp
  | varNeg =>
    have h0 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨idx.val, by omega⟩)) v inp [] rev cur cntN varIdx [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.varCopyV idx)) v inp [] rev cur cntN varIdx [] [] [] []) := by
      rw [step_mkCfg]; simp [mkProg, idx.isLt, hop, mkCfg]; rfl
    have h1 := run_varCopyV vBlockSize cBlockSize vOps cOps idx inp rev cur cntN varIdx [] v
    have h2 := run_varRestV vBlockSize cBlockSize vOps cOps idx 2 (Or.inr ⟨hop, rfl⟩)
      inp (List.replicate (2 * varIdx.length) true ++ rev) cur cntN [] (varIdx.reverse ++ []) none
    refine ⟨none, (((ReachesIn.step h0).trans h1).trans h2).of_eq rfl ?_ (by simp; omega)⟩
    unfold mkCfg; congr 2; · simp only [evalVarOp]; exact rev_unary_add' _ _ _
    · simp
  | curPlus k =>
    have h0 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨idx.val, by omega⟩)) v inp [] rev cur cntN varIdx [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.varCopyC idx)) v inp [] rev cur cntN varIdx [] [] [] []) := by
      rw [step_mkCfg]; simp [mkProg, idx.isLt, hop, mkCfg]; rfl
    have h1 := run_varCopyC vBlockSize cBlockSize vOps cOps idx inp rev cur cntN varIdx [] v
    have h2 := run_varRestC vBlockSize cBlockSize vOps cOps idx k hop
      inp (List.replicate cur.length true ++ rev) [] cntN varIdx (cur.reverse ++ []) none
    refine ⟨none, (((ReachesIn.step h0).trans h1).trans h2).of_eq rfl ?_ (by simp; omega)⟩
    unfold mkCfg; congr 2; · simp only [evalVarOp]; exact rev_unary_add _ _ _
    · simp

lemma run_varStep_from (d : ℕ) (hd : d ≤ vOps.length) (inp rev cur cntN varIdx : List Bool) (v : Option Bool) :
    ∃ v', ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨vOps.length - d, by omega⟩)) v inp [] rev cur cntN varIdx [] [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨vOps.length, by omega⟩)) v'
        inp [] (((vOps.drop (vOps.length - d)).flatMap fun op => unary (evalVarOp cur.length varIdx.length op)).reverse ++ rev)
          cur cntN varIdx [] [] [] [])
      (d * (2 * (cur.length + varIdx.length) + 3)) := by
  induction d generalizing rev v with
  | zero =>
    refine ⟨v, by simpa using ReachesIn.refl (mkFinTM2 vBlockSize cBlockSize vOps cOps) _⟩
  | succ d ih =>
    have hlt : vOps.length - (d + 1) < vOps.length := by omega
    obtain ⟨v₁, h1⟩ := run_varStep_one vBlockSize cBlockSize vOps cOps ⟨vOps.length - (d + 1), hlt⟩
      inp rev cur cntN varIdx v
    have hidx : vOps.length - (d + 1) + 1 = vOps.length - d := by omega
    obtain ⟨v₂, h2⟩ := ih (by omega)
      ((unary (evalVarOp cur.length varIdx.length (vOps[vOps.length - (d + 1)]'hlt))).reverse ++ rev) v₁
    refine ⟨v₂, ?_⟩
    have h1' : ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨vOps.length - (d + 1), by omega⟩)) v inp [] rev cur cntN varIdx [] [] [] [])
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨vOps.length - d, by omega⟩)) v₁
          inp [] ((unary (evalVarOp cur.length varIdx.length (vOps[vOps.length - (d + 1)]'hlt))).reverse ++ rev)
            cur cntN varIdx [] [] [] [])
        (2 * (cur.length + varIdx.length) + 3) := by
      refine h1.of_eq rfl ?_ le_rfl
      have hfin : (⟨vOps.length - (d + 1) + 1, by omega⟩ : Fin (vOps.length + 1)) = ⟨vOps.length - d, by omega⟩ := Fin.ext hidx
      exact congrArg (fun x => mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep x)) v₁
        inp [] ((unary (evalVarOp cur.length varIdx.length (vOps[vOps.length - (d + 1)]'hlt))).reverse ++ rev)
        cur cntN varIdx [] [] [] []) hfin
    refine (h1'.trans h2).of_eq rfl ?_ (le_of_eq (by ring))
    unfold mkCfg; congr 2; rw [List.drop_eq_getElem_cons hlt, List.flatMap_cons, List.reverse_append, List.append_assoc, hidx]

lemma run_varLoop (rem : ℕ) (inp rev cur varIdx : List Bool) (v : Option Bool) :
    ∃ v' cur' varIdx',
      cur'.length = cur.length + rem * vBlockSize ∧
      varIdx'.length = varIdx.length + rem ∧
      ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
        (mkCfg vBlockSize cBlockSize vOps cOps (some .varLoop) v inp [] rev cur (List.replicate rem true) varIdx [] [] [] [])
        (mkCfg vBlockSize cBlockSize vOps cOps (some .drainVarIdx) v' inp []
          ((varBlocksBitsAux vBlockSize vOps cur.length varIdx.length rem).reverse ++ rev)
          cur' [] varIdx' [] [] [] [])
        (rem * (vOps.length * (2 * (cur.length + rem * vBlockSize + varIdx.length + rem) + 3) + 2) + 1) := by
  induction rem generalizing rev cur varIdx v with
  | zero =>
    refine ⟨none, cur, varIdx, by simp, by simp, ReachesIn.mono (ReachesIn.step ?_) (by simp)⟩
    rw [step_mkCfg]; simp [mkProg, popCase, mkStk, upd_cntN, varBlocksBitsAux, mkCfg]; rfl
  | succ rem ih =>
    have hpop : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some .varLoop) v inp [] rev cur (List.replicate (rem + 1) true) varIdx [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨0, Nat.zero_lt_succ _⟩)) (some true)
          inp [] rev cur (List.replicate rem true) varIdx [] [] [] []) := by
      rw [step_mkCfg]; simp [mkProg, popCase, List.replicate_succ, mkStk, upd_cntN, mkCfg]; rfl
    obtain ⟨v₁, hbody⟩ := run_varStep_from vBlockSize cBlockSize vOps cOps vOps.length le_rfl
      inp rev cur (List.replicate rem true) varIdx (some true)
    simp only [Nat.sub_self, List.drop_zero] at hbody
    have hend : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.varStep ⟨vOps.length, by omega⟩)) v₁
          inp [] ((vOps.flatMap fun op => unary (evalVarOp cur.length varIdx.length op)).reverse ++ rev)
          cur (List.replicate rem true) varIdx [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some .varLoop) v₁
          inp [] ((vOps.flatMap fun op => unary (evalVarOp cur.length varIdx.length op)).reverse ++ rev)
          (List.replicate vBlockSize true ++ cur) (List.replicate rem true) (true :: varIdx) [] [] [] []) := by
      rw [step_mkCfg]; simp [mkProg, stepAux_pushMany, mkStk, upd_cur, upd_varIdx, mkCfg]; rfl
    obtain ⟨v₂, cur', varIdx', hcur', hvar', hrec⟩ :=
      ih ((vOps.flatMap fun op => unary (evalVarOp cur.length varIdx.length op)).reverse ++ rev)
        (List.replicate vBlockSize true ++ cur) (true :: varIdx) v₁
    have hcur_len : (List.replicate vBlockSize true ++ cur).length = cur.length + vBlockSize := by
      simp [Nat.add_comm]
    have hvar_len : (true :: varIdx).length = varIdx.length + 1 := by simp
    refine ⟨v₂, cur', varIdx', ?_, ?_, ?_⟩
    · rw [hcur', hcur_len, Nat.succ_mul]; omega
    · rw [hvar', hvar_len]; omega
    · have hcomb := (((ReachesIn.step hpop).trans hbody).trans (ReachesIn.step hend)).trans hrec
      refine hcomb.of_eq rfl ?_ ?_
      · unfold mkCfg; congr 2
        rw [varBlocksBitsAux, List.reverse_append, List.append_assoc, hcur_len, hvar_len]
      · rw [hcur_len, hvar_len]
        have h1 : 2 * (cur.length + varIdx.length) + 3 ≤
            2 * (cur.length + (rem + 1) * vBlockSize + varIdx.length + (rem + 1)) + 3 := by rw [Nat.succ_mul]; nlinarith
        have h2 : 2 * (cur.length + vBlockSize + rem * vBlockSize + (varIdx.length + 1) + rem) + 3 ≤
            2 * (cur.length + (rem + 1) * vBlockSize + varIdx.length + (rem + 1)) + 3 := by
          rw [Nat.succ_mul]; nlinarith
        have h3 : vOps.length * (2 * (cur.length + varIdx.length) + 3) ≤
            vOps.length * (2 * (cur.length + (rem + 1) * vBlockSize + varIdx.length + (rem + 1)) + 3) :=
          Nat.mul_le_mul_left _ h1
        have h4 : rem * (vOps.length * (2 * (cur.length + vBlockSize + rem * vBlockSize + (varIdx.length + 1) + rem) + 3) + 2) ≤
            rem * (vOps.length * (2 * (cur.length + (rem + 1) * vBlockSize + varIdx.length + (rem + 1)) + 3) + 2) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _)
        rw [Nat.succ_mul]; nlinarith

lemma run_drainVarIdx (inp rev cur varIdx : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some .drainVarIdx) v inp [] rev cur [] varIdx [] [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some .clauseLoop) none inp [] rev cur [] [] [] [] [] [])
      (varIdx.length + 1) := by
  induction varIdx generalizing v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, popCase, mkStk, upd_varIdx, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some .drainVarIdx) v inp [] rev cur [] (b :: bs) [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some .drainVarIdx) (some b) inp [] rev cur [] bs [] [] [] []) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, popCase, mkStk, upd_varIdx, mkCfg]; rfl)
    exact ReachesIn.mono ((ReachesIn.step hstep).trans (ih (some b))) (by simp; omega)

lemma run_readLit0 (m : ℕ) (rest rev cur l0 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 0)) v (unary m ++ rest) [] rev cur [] [] [] l0 [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.readPol 1)) (some false) rest [] rev cur [] [] []
        (List.replicate (2 * m) true ++ l0) [] [])
      (m + 1) := by
  induction m generalizing l0 v with
  | zero =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, popCase, unary, mkStk, upd_inp, mkCfg]; rfl
  | succ m ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 0)) v (unary (m + 1) ++ rest) [] rev cur [] [] [] l0 [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 0)) (some true)
          (unary m ++ rest) [] rev cur [] [] [] (List.replicate 2 true ++ l0) [] []) := by
      rw [step_mkCfg]; simp [mkProg, popCase, unary, List.replicate_succ, mkStk, stepAux_pushMany, upd_inp, upd_lit0, mkCfg]; rfl
    refine ((ReachesIn.step hstep).trans (ih (List.replicate 2 true ++ l0) (some true))).of_eq rfl ?_ (by omega)
    unfold mkCfg; congr 2 <;> simp [Nat.mul_succ, List.replicate_add, List.append_assoc]

lemma run_readLit1 (m : ℕ) (rest rev cur l0 l1 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 1)) v (unary m ++ rest) [] rev cur [] [] [] l0 l1 [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.readPol 2)) (some false) rest [] rev cur [] [] []
        l0 (List.replicate (2 * m) true ++ l1) [])
      (m + 1) := by
  induction m generalizing l1 v with
  | zero =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, popCase, unary, mkStk, upd_inp, mkCfg]; rfl
  | succ m ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 1)) v (unary (m + 1) ++ rest) [] rev cur [] [] [] l0 l1 []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 1)) (some true)
          (unary m ++ rest) [] rev cur [] [] [] l0 (List.replicate 2 true ++ l1) []) := by
      rw [step_mkCfg]; simp [mkProg, popCase, unary, List.replicate_succ, mkStk, stepAux_pushMany, upd_inp, upd_lit1, mkCfg]; rfl
    refine ((ReachesIn.step hstep).trans (ih (List.replicate 2 true ++ l1) (some true))).of_eq rfl ?_ (by omega)
    unfold mkCfg; congr 2 <;> simp [Nat.mul_succ, List.replicate_add, List.append_assoc]

lemma run_readLit2 (m : ℕ) (rest rev cur l0 l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 2)) v (unary m ++ rest) [] rev cur [] [] [] l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨0, Nat.zero_lt_succ _⟩)) (some false) rest [] rev cur [] [] []
        l0 l1 (List.replicate (2 * m) true ++ l2))
      (m + 1) := by
  induction m generalizing l2 v with
  | zero =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, popCase, unary, mkStk, upd_inp, mkCfg]; rfl
  | succ m ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 2)) v (unary (m + 1) ++ rest) [] rev cur [] [] [] l0 l1 l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 2)) (some true)
          (unary m ++ rest) [] rev cur [] [] [] l0 l1 (List.replicate 2 true ++ l2)) := by
      rw [step_mkCfg]; simp [mkProg, popCase, unary, List.replicate_succ, mkStk, stepAux_pushMany, upd_inp, upd_lit2, mkCfg]; rfl
    refine ((ReachesIn.step hstep).trans (ih (List.replicate 2 true ++ l2) (some true))).of_eq rfl ?_ (by omega)
    unfold mkCfg; congr 2 <;> simp [Nat.mul_succ, List.replicate_add, List.append_assoc]

lemma run_clauseCopyC (idx : Fin cOps.length) (inp rev cur save l0 l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyC idx)) v inp [] rev cur [] [] save l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestC idx)) none inp []
        (List.replicate cur.length true ++ rev) [] [] [] (cur.reverse ++ save) l0 l1 l2)
      (cur.length + 1) := by
  induction cur generalizing rev save v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, popCase, mkStk, upd_cur, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyC idx)) v inp [] rev (b :: bs) [] [] save l0 l1 l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyC idx)) (some b) inp [] (true :: rev) bs [] [] (b :: save) l0 l1 l2) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, popCase, mkStk, upd_cur, upd_save, upd_rev, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (true :: rev) (b :: save) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.replicate_succ', List.append_assoc]

lemma run_clauseRestC (idx : Fin cOps.length) (k : ℕ) (hk : cOps[idx.val]'idx.isLt = .curPlus k)
    (inp rev cur save l0 l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestC idx)) v inp [] rev cur [] [] save l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨idx.val + 1, by omega⟩)) none
        inp [] (false :: List.replicate k true ++ rev) (save.reverse ++ cur) [] [] [] l0 l1 l2)
      (save.length + 1) := by
  induction save generalizing cur v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]
    simp [mkProg, hk, popCase, mkStk, stepAux_pushMany, upd_save, upd_rev, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestC idx)) v inp [] rev cur [] [] (b :: bs) l0 l1 l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestC idx)) (some b) inp [] rev (b :: cur) [] [] bs l0 l1 l2) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, popCase, mkStk, upd_save, upd_cur, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (b :: cur) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.append_assoc]

lemma run_clauseCopyL0 (idx : Fin cOps.length) (hk : cOps[idx.val]'idx.isLt = .lit 0)
    (inp rev cur save l0 l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyL idx)) v inp [] rev cur [] [] save l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) none inp []
        (List.replicate l0.length true ++ rev) cur [] [] (l0.reverse ++ save) [] l1 l2)
      (l0.length + 1) := by
  induction l0 generalizing rev save v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, hk, litStk, popCase, mkStk, upd_lit0, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyL idx)) v inp [] rev cur [] [] save (b :: bs) l1 l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyL idx)) (some b) inp [] (true :: rev) cur [] [] (b :: save) bs l1 l2) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, hk, litStk, popCase, mkStk, upd_lit0, upd_save, upd_rev, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (true :: rev) (b :: save) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.replicate_succ', List.append_assoc]

lemma run_clauseRestL0 (idx : Fin cOps.length) (hk : cOps[idx.val]'idx.isLt = .lit 0)
    (inp rev cur save l0 l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) v inp [] rev cur [] [] save l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨idx.val + 1, by omega⟩)) none
        inp [] (false :: rev) cur [] [] [] (save.reverse ++ l0) l1 l2)
      (save.length + 1) := by
  induction save generalizing l0 v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, hk, litStk, popCase, mkStk, upd_save, upd_rev, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) v inp [] rev cur [] [] (b :: bs) l0 l1 l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) (some b) inp [] rev cur [] [] bs (b :: l0) l1 l2) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, hk, litStk, popCase, mkStk, upd_save, upd_lit0, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (b :: l0) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.append_assoc]

lemma run_clauseCopyL1 (idx : Fin cOps.length) (hk : cOps[idx.val]'idx.isLt = .lit 1)
    (inp rev cur save l0 l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyL idx)) v inp [] rev cur [] [] save l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) none inp []
        (List.replicate l1.length true ++ rev) cur [] [] (l1.reverse ++ save) l0 [] l2)
      (l1.length + 1) := by
  induction l1 generalizing rev save v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, hk, litStk, popCase, mkStk, upd_lit1, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyL idx)) v inp [] rev cur [] [] save l0 (b :: bs) l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyL idx)) (some b) inp [] (true :: rev) cur [] [] (b :: save) l0 bs l2) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, hk, litStk, popCase, mkStk, upd_lit1, upd_save, upd_rev, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (true :: rev) (b :: save) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.replicate_succ', List.append_assoc]

lemma run_clauseRestL1 (idx : Fin cOps.length) (hk : cOps[idx.val]'idx.isLt = .lit 1)
    (inp rev cur save l0 l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) v inp [] rev cur [] [] save l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨idx.val + 1, by omega⟩)) none
        inp [] (false :: rev) cur [] [] [] l0 (save.reverse ++ l1) l2)
      (save.length + 1) := by
  induction save generalizing l1 v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, hk, litStk, popCase, mkStk, upd_save, upd_rev, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) v inp [] rev cur [] [] (b :: bs) l0 l1 l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) (some b) inp [] rev cur [] [] bs l0 (b :: l1) l2) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, hk, litStk, popCase, mkStk, upd_save, upd_lit1, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (b :: l1) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.append_assoc]

lemma run_clauseCopyL2 (idx : Fin cOps.length) (hk : cOps[idx.val]'idx.isLt = .lit 2)
    (inp rev cur save l0 l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyL idx)) v inp [] rev cur [] [] save l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) none inp []
        (List.replicate l2.length true ++ rev) cur [] [] (l2.reverse ++ save) l0 l1 [])
      (l2.length + 1) := by
  induction l2 generalizing rev save v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, hk, litStk, popCase, mkStk, upd_lit2, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyL idx)) v inp [] rev cur [] [] save l0 l1 (b :: bs)) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyL idx)) (some b) inp [] (true :: rev) cur [] [] (b :: save) l0 l1 bs) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, hk, litStk, popCase, mkStk, upd_lit2, upd_save, upd_rev, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (true :: rev) (b :: save) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.replicate_succ', List.append_assoc]

lemma run_clauseRestL2 (idx : Fin cOps.length) (hk : cOps[idx.val]'idx.isLt = .lit 2)
    (inp rev cur save l0 l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) v inp [] rev cur [] [] save l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨idx.val + 1, by omega⟩)) none
        inp [] (false :: rev) cur [] [] [] l0 l1 (save.reverse ++ l2))
      (save.length + 1) := by
  induction save generalizing l2 v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, hk, litStk, popCase, mkStk, upd_save, upd_rev, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) v inp [] rev cur [] [] (b :: bs) l0 l1 l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseRestL idx)) (some b) inp [] rev cur [] [] bs l0 l1 (b :: l2)) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, hk, litStk, popCase, mkStk, upd_save, upd_lit2, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (b :: l2) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.append_assoc]

lemma run_clauseStep_one (idx : Fin cOps.length) (inp rev cur l0 l1 l2 : List Bool) (v : Option Bool) :
    ∃ v', ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨idx.val, by omega⟩)) v inp [] rev cur [] [] [] l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨idx.val + 1, by omega⟩)) v'
        inp [] ((unary (evalClauseOp cur.length l0.length l1.length l2.length (cOps[idx.val]'idx.isLt))).reverse ++ rev)
          cur [] [] [] l0 l1 l2)
      (2 * (cur.length + l0.length + l1.length + l2.length) + 3) := by
  cases hop : cOps[idx.val]'idx.isLt with
  | zero =>
    refine ⟨v, ReachesIn.mono (ReachesIn.step ?_) (by omega)⟩
    rw [step_mkCfg]; simp [mkProg, idx.isLt, hop, evalClauseOp, unary, mkStk, upd_rev, mkCfg]; rfl
  | curPlus k =>
    have h0 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨idx.val, by omega⟩)) v inp [] rev cur [] [] [] l0 l1 l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyC idx)) v inp [] rev cur [] [] [] l0 l1 l2) := by
      rw [step_mkCfg]; simp [mkProg, idx.isLt, hop, mkCfg]; rfl
    have h1 := run_clauseCopyC vBlockSize cBlockSize vOps cOps idx inp rev cur [] l0 l1 l2 v
    have h2 := run_clauseRestC vBlockSize cBlockSize vOps cOps idx k hop
      inp (List.replicate cur.length true ++ rev) [] (cur.reverse ++ []) l0 l1 l2 none
    refine ⟨none, (((ReachesIn.step h0).trans h1).trans h2).of_eq rfl ?_ (by simp; omega)⟩
    unfold mkCfg; congr 2; · simp only [evalClauseOp]; exact rev_unary_add _ _ _
    · simp
  | lit t =>
    have h0 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨idx.val, by omega⟩)) v inp [] rev cur [] [] [] l0 l1 l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseCopyL idx)) v inp [] rev cur [] [] [] l0 l1 l2) := by
      rw [step_mkCfg]; simp [mkProg, idx.isLt, hop, mkCfg]; rfl
    fin_cases t
    · have h1 := run_clauseCopyL0 vBlockSize cBlockSize vOps cOps idx hop inp rev cur [] l0 l1 l2 v
      have h2 := run_clauseRestL0 vBlockSize cBlockSize vOps cOps idx hop
        inp (List.replicate l0.length true ++ rev) cur (l0.reverse ++ []) [] l1 l2 none
      refine ⟨none, (((ReachesIn.step h0).trans h1).trans h2).of_eq rfl ?_ (by simp; omega)⟩
      unfold mkCfg; congr 2 <;> simp [evalClauseOp, unary, List.reverse_append, List.append_assoc]
    · have h1 := run_clauseCopyL1 vBlockSize cBlockSize vOps cOps idx hop inp rev cur [] l0 l1 l2 v
      have h2 := run_clauseRestL1 vBlockSize cBlockSize vOps cOps idx hop
        inp (List.replicate l1.length true ++ rev) cur (l1.reverse ++ []) l0 [] l2 none
      refine ⟨none, (((ReachesIn.step h0).trans h1).trans h2).of_eq rfl ?_ (by simp; omega)⟩
      unfold mkCfg; congr 2 <;> simp [evalClauseOp, unary, List.reverse_append, List.append_assoc]
    · have h1 := run_clauseCopyL2 vBlockSize cBlockSize vOps cOps idx hop inp rev cur [] l0 l1 l2 v
      have h2 := run_clauseRestL2 vBlockSize cBlockSize vOps cOps idx hop
        inp (List.replicate l2.length true ++ rev) cur (l2.reverse ++ []) l0 l1 [] none
      refine ⟨none, (((ReachesIn.step h0).trans h1).trans h2).of_eq rfl ?_ (by simp; omega)⟩
      unfold mkCfg; congr 2 <;> simp [evalClauseOp, unary, List.reverse_append, List.append_assoc]

lemma run_clauseStep_from (d : ℕ) (hd : d ≤ cOps.length) (inp rev cur l0 l1 l2 : List Bool) (v : Option Bool) :
    ∃ v', ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨cOps.length - d, by omega⟩)) v inp [] rev cur [] [] [] l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨cOps.length, by omega⟩)) v'
        inp [] (((cOps.drop (cOps.length - d)).flatMap fun op => unary (evalClauseOp cur.length l0.length l1.length l2.length op)).reverse ++ rev)
          cur [] [] [] l0 l1 l2)
      (d * (2 * (cur.length + l0.length + l1.length + l2.length) + 3)) := by
  induction d generalizing rev v with
  | zero =>
    refine ⟨v, by simpa using ReachesIn.refl (mkFinTM2 vBlockSize cBlockSize vOps cOps) _⟩
  | succ d ih =>
    have hlt : cOps.length - (d + 1) < cOps.length := by omega
    obtain ⟨v₁, h1⟩ := run_clauseStep_one vBlockSize cBlockSize vOps cOps ⟨cOps.length - (d + 1), hlt⟩
      inp rev cur l0 l1 l2 v
    have hidx : cOps.length - (d + 1) + 1 = cOps.length - d := by omega
    obtain ⟨v₂, h2⟩ := ih (by omega)
      ((unary (evalClauseOp cur.length l0.length l1.length l2.length (cOps[cOps.length - (d + 1)]'hlt))).reverse ++ rev) v₁
    refine ⟨v₂, ?_⟩
    have h1' : ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨cOps.length - (d + 1), by omega⟩)) v inp [] rev cur [] [] [] l0 l1 l2)
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨cOps.length - d, by omega⟩)) v₁
          inp [] ((unary (evalClauseOp cur.length l0.length l1.length l2.length (cOps[cOps.length - (d + 1)]'hlt))).reverse ++ rev)
            cur [] [] [] l0 l1 l2)
        (2 * (cur.length + l0.length + l1.length + l2.length) + 3) := by
      refine h1.of_eq rfl ?_ le_rfl
      have hfin : (⟨cOps.length - (d + 1) + 1, by omega⟩ : Fin (cOps.length + 1)) = ⟨cOps.length - d, by omega⟩ := Fin.ext hidx
      exact congrArg (fun x => mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep x)) v₁
        inp [] ((unary (evalClauseOp cur.length l0.length l1.length l2.length (cOps[cOps.length - (d + 1)]'hlt))).reverse ++ rev)
        cur [] [] [] l0 l1 l2) hfin
    refine (h1'.trans h2).of_eq rfl ?_ (le_of_eq (by ring))
    unfold mkCfg; congr 2; rw [List.drop_eq_getElem_cons hlt, List.flatMap_cons, List.reverse_append, List.append_assoc, hidx]

lemma run_drainLit0 (inp rev cur l0 l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 0)) v inp [] rev cur [] [] [] l0 l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 1)) none inp [] rev cur [] [] [] [] l1 l2)
      (l0.length + 1) := by
  induction l0 generalizing v with
  | nil => apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, popCase, mkStk, upd_lit0, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 0)) v inp [] rev cur [] [] [] (b :: bs) l1 l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 0)) (some b) inp [] rev cur [] [] [] bs l1 l2) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, popCase, mkStk, upd_lit0, mkCfg]; rfl)
    exact ReachesIn.mono ((ReachesIn.step hstep).trans (ih (some b))) (by simp; omega)

lemma run_drainLit1 (inp rev cur l1 l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 1)) v inp [] rev cur [] [] [] [] l1 l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 2)) none inp [] rev cur [] [] [] [] [] l2)
      (l1.length + 1) := by
  induction l1 generalizing v with
  | nil => apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, popCase, mkStk, upd_lit1, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 1)) v inp [] rev cur [] [] [] [] (b :: bs) l2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 1)) (some b) inp [] rev cur [] [] [] [] bs l2) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, popCase, mkStk, upd_lit1, mkCfg]; rfl)
    exact ReachesIn.mono ((ReachesIn.step hstep).trans (ih (some b))) (by simp; omega)

lemma run_drainLit2 (inp rev cur l2 : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 2)) v inp [] rev cur [] [] [] [] [] l2)
      (mkCfg vBlockSize cBlockSize vOps cOps (some .clauseLoop) none inp [] rev cur [] [] [] [] [] [])
      (l2.length + 1) := by
  induction l2 generalizing v with
  | nil => apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, popCase, mkStk, upd_lit2, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 2)) v inp [] rev cur [] [] [] [] [] (b :: bs)) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 2)) (some b) inp [] rev cur [] [] [] [] [] bs) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, popCase, mkStk, upd_lit2, mkCfg]; rfl)
    exact ReachesIn.mono ((ReachesIn.step hstep).trans (ih (some b))) (by simp; omega)

lemma run_clauseLoop (cs : List (Literal × Literal × Literal)) (B : ℕ)
    (hB : ∀ c ∈ cs, c.1.var ≤ B ∧ c.2.1.var ≤ B ∧ c.2.2.var ≤ B)
    (rev cur : List Bool) (v : Option Bool) :
    let enc := cs.flatMap fun c => encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2
    ∃ v' cur',
      cur'.length = cur.length + cs.length * cBlockSize ∧
      ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
        (mkCfg vBlockSize cBlockSize vOps cOps (some .clauseLoop) v enc [] rev cur [] [] [] [] [] [])
        (mkCfg vBlockSize cBlockSize vOps cOps (some .drainCur) v' [] []
          ((clauseBlocksBitsAux cBlockSize cOps cur.length cs).reverse ++ rev)
          cur' [] [] [] [] [] [])
        (cs.length * (cOps.length * (2 * (cur.length + cs.length * cBlockSize + 6 * B + 6) + 3) + 9 * B + 16) + 1) := by
  induction cs generalizing rev cur v with
  | nil =>
    refine ⟨none, cur, by simp, ReachesIn.mono (ReachesIn.step ?_) (by simp)⟩
    rw [step_mkCfg]; simp [mkProg, popCase, mkStk, upd_inp, clauseBlocksBitsAux, mkCfg]; rfl
  | cons c cs ih =>
    rcases c with ⟨l0, l1, l2⟩
    have hBc := hB (l0, l1, l2) (List.mem_cons_self ..)
    have hBcs : ∀ c' ∈ cs, c'.1.var ≤ B ∧ c'.2.1.var ≤ B ∧ c'.2.2.var ≤ B :=
      fun c' hc' => hB c' (List.mem_cons_of_mem _ hc')
    let encRest := cs.flatMap fun c => encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2
    let k0 : ℕ := if l0.pos then 2 else 1
    let k1 : ℕ := if l1.pos then 1 else 2
    let k2 : ℕ := if l2.pos then 2 else 1
    have hk0 : 2 * l0.var + k0 = litVertex l0 true := by cases h : l0.pos <;> simp [k0, litVertex, h] <;> omega
    have hk1 : 2 * l1.var + k1 = litVertex l1 false := by cases h : l1.pos <;> simp [k1, litVertex, h] <;> omega
    have hk2 : 2 * l2.var + k2 = litVertex l2 true := by cases h : l2.pos <;> simp [k2, litVertex, h] <;> omega
    have hp0 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some .clauseLoop) v
          (l0.pos :: (unary l0.var ++ (l1.pos :: (unary l1.var ++ (l2.pos :: (unary l2.var ++ encRest))))))
          [] rev cur [] [] [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 0)) (some l0.pos)
          (unary l0.var ++ (l1.pos :: (unary l1.var ++ (l2.pos :: (unary l2.var ++ encRest)))))
          [] rev cur [] [] [] (List.replicate k0 true) [] []) := by
      rw [step_mkCfg]; cases h : l0.pos <;>
        (simp [k0, h, mkProg, popCase, mkStk, stepAux_pushMany, upd_inp, upd_lit0, mkCfg]; rfl)
    have hr0 := run_readLit0 vBlockSize cBlockSize vOps cOps l0.var
      (l1.pos :: (unary l1.var ++ (l2.pos :: (unary l2.var ++ encRest)))) rev cur
      (List.replicate k0 true) (some l0.pos)
    let stkL0 := List.replicate (2 * l0.var) true ++ List.replicate k0 true
    have hp1 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.readPol 1)) (some false)
          (l1.pos :: (unary l1.var ++ (l2.pos :: (unary l2.var ++ encRest))))
          [] rev cur [] [] [] stkL0 [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 1)) (some l1.pos)
          (unary l1.var ++ (l2.pos :: (unary l2.var ++ encRest)))
          [] rev cur [] [] [] stkL0 (List.replicate k1 true) []) := by
      rw [step_mkCfg]; cases h : l1.pos <;>
        (simp [k1, h, mkProg, popCase, mkStk, stepAux_pushMany, upd_inp, upd_lit1, mkCfg]; rfl)
    have hr1 := run_readLit1 vBlockSize cBlockSize vOps cOps l1.var
      (l2.pos :: (unary l2.var ++ encRest)) rev cur stkL0 (List.replicate k1 true) (some l1.pos)
    let stkL1 := List.replicate (2 * l1.var) true ++ List.replicate k1 true
    have hp2 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.readPol 2)) (some false)
          (l2.pos :: (unary l2.var ++ encRest))
          [] rev cur [] [] [] stkL0 stkL1 []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.readLit 2)) (some l2.pos)
          (unary l2.var ++ encRest)
          [] rev cur [] [] [] stkL0 stkL1 (List.replicate k2 true)) := by
      rw [step_mkCfg]; cases h : l2.pos <;>
        (simp [k2, h, mkProg, popCase, mkStk, stepAux_pushMany, upd_inp, upd_lit2, mkCfg]; rfl)
    have hr2 := run_readLit2 vBlockSize cBlockSize vOps cOps l2.var
      encRest rev cur stkL0 stkL1 (List.replicate k2 true) (some l2.pos)
    let stkL2 := List.replicate (2 * l2.var) true ++ List.replicate k2 true
    have hl0_len : stkL0.length = litVertex l0 true := by simp [stkL0, hk0]
    have hl1_len : stkL1.length = litVertex l1 false := by simp [stkL1, hk1]
    have hl2_len : stkL2.length = litVertex l2 true := by simp [stkL2, hk2]
    obtain ⟨v₁, hbody⟩ := run_clauseStep_from vBlockSize cBlockSize vOps cOps cOps.length le_rfl
      encRest rev cur stkL0 stkL1 stkL2 (some false)
    simp only [Nat.sub_self, List.drop_zero] at hbody
    let cBits := cOps.flatMap fun op =>
      unary (evalClauseOp cur.length stkL0.length stkL1.length stkL2.length op)
    have hend : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.clauseStep ⟨cOps.length, by omega⟩)) v₁
          encRest [] (cBits.reverse ++ rev) cur [] [] [] stkL0 stkL1 stkL2) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some (.drainLit 0)) v₁
          encRest [] (cBits.reverse ++ rev) (List.replicate cBlockSize true ++ cur) [] [] [] stkL0 stkL1 stkL2) := by
      rw [step_mkCfg]; simp [mkProg, stepAux_pushMany, mkStk, upd_cur, mkCfg]; rfl
    have hd0 := run_drainLit0 vBlockSize cBlockSize vOps cOps encRest (cBits.reverse ++ rev)
      (List.replicate cBlockSize true ++ cur) stkL0 stkL1 stkL2 v₁
    have hd1 := run_drainLit1 vBlockSize cBlockSize vOps cOps encRest (cBits.reverse ++ rev)
      (List.replicate cBlockSize true ++ cur) stkL1 stkL2 none
    have hd2 := run_drainLit2 vBlockSize cBlockSize vOps cOps encRest (cBits.reverse ++ rev)
      (List.replicate cBlockSize true ++ cur) stkL2 none
    obtain ⟨v₂, cur', hcur', hrec⟩ := ih hBcs (cBits.reverse ++ rev) (List.replicate cBlockSize true ++ cur) none
    have hcur_len : (List.replicate cBlockSize true ++ cur).length = cur.length + cBlockSize := by
      simp [Nat.add_comm]
    refine ⟨v₂, cur', ?_, ?_⟩
    · rw [hcur', hcur_len, List.length_cons, Nat.succ_mul]; omega
    · have hcomb := ((((((((((ReachesIn.step hp0).trans hr0).trans (ReachesIn.step hp1)).trans hr1).trans
        (ReachesIn.step hp2)).trans hr2).trans hbody).trans (ReachesIn.step hend)).trans hd0).trans hd1).trans (hd2.trans hrec)
      refine hcomb.of_eq ?_ ?_ ?_
      · unfold mkCfg; congr 2; simp [encodeLiteral, List.append_assoc, encRest]
      · unfold mkCfg; congr 2
        rw [clauseBlocksBitsAux, List.reverse_append, List.append_assoc, hcur_len]
        simp [cBits, hl0_len, hl1_len, hl2_len]
      · have hk0_le : k0 ≤ 2 := by cases h : l0.pos <;> (simp only [k0, h]; decide)
        have hk1_le : k1 ≤ 2 := by cases h : l1.pos <;> (simp only [k1, h]; decide)
        have hk2_le : k2 ≤ 2 := by cases h : l2.pos <;> (simp only [k2, h]; decide)
        have hv0 := hBc.1; have hv1 := hBc.2.1; have hv2 := hBc.2.2
        dsimp only at hv0 hv1 hv2
        have hlen0 : stkL0.length ≤ 2 * B + 2 := by simp [stkL0]; omega
        have hlen1 : stkL1.length ≤ 2 * B + 2 := by simp [stkL1]; omega
        have hlen2 : stkL2.length ≤ 2 * B + 2 := by simp [stkL2]; omega
        have h1 : 2 * (cur.length + stkL0.length + stkL1.length + stkL2.length) + 3 ≤
            2 * (cur.length + (cs.length + 1) * cBlockSize + 6 * B + 6) + 3 := by omega
        have h2 : 2 * ((List.replicate cBlockSize true ++ cur).length + cs.length * cBlockSize + 6 * B + 6) + 3 ≤
            2 * (cur.length + (cs.length + 1) * cBlockSize + 6 * B + 6) + 3 := by
          rw [hcur_len, Nat.add_mul, one_mul]; omega
        have h3 := Nat.mul_le_mul_left cOps.length h1
        have h4 : cs.length * (cOps.length * (2 * ((List.replicate cBlockSize true ++ cur).length + cs.length * cBlockSize + 6 * B + 6) + 3) + 9 * B + 16) ≤
            cs.length * (cOps.length * (2 * (cur.length + (cs.length + 1) * cBlockSize + 6 * B + 6) + 3) + 9 * B + 16) :=
          Nat.mul_le_mul_left cs.length (by have := Nat.mul_le_mul_left cOps.length h2; omega)
        have hrhs : (cs.length + 1) * (cOps.length * (2 * (cur.length + (cs.length + 1) * cBlockSize + 6 * B + 6) + 3) + 9 * B + 16) + 1 =
            cs.length * (cOps.length * (2 * (cur.length + (cs.length + 1) * cBlockSize + 6 * B + 6) + 3) + 9 * B + 16) +
            (cOps.length * (2 * (cur.length + (cs.length + 1) * cBlockSize + 6 * B + 6) + 3) + 9 * B + 16) + 1 := by ring
        rw [List.length_cons, hrhs]
        omega

lemma run_drainCur (rev cur : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some .drainCur) v [] [] rev cur [] [] [] [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps (some .revOut) none [] [] rev [] [] [] [] [] [] [])
      (cur.length + 1) := by
  induction cur generalizing v with
  | nil => apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, popCase, mkStk, upd_cur, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some .drainCur) v [] [] rev (b :: bs) [] [] [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some .drainCur) (some b) [] [] rev bs [] [] [] [] [] []) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, popCase, mkStk, upd_cur, mkCfg]; rfl)
    exact ReachesIn.mono ((ReachesIn.step hstep).trans (ih (some b))) (by simp; omega)

lemma run_revOut (rev out : List Bool) (v : Option Bool) :
    ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
      (mkCfg vBlockSize cBlockSize vOps cOps (some .revOut) v [] out rev [] [] [] [] [] [] [])
      (mkCfg vBlockSize cBlockSize vOps cOps none none [] (rev.reverse ++ out) [] [] [] [] [] [] [] [])
      (rev.length + 1) := by
  induction rev generalizing out v with
  | nil =>
    apply ReachesIn.step; rw [step_mkCfg]; simp [mkProg, popCase, mkStk, upd_rev, mkCfg]; rfl
  | cons b bs ih =>
    have hstep : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some .revOut) v [] out (b :: bs) [] [] [] [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some .revOut) (some b) [] (b :: out) bs [] [] [] [] [] [] []) := by
      rw [step_mkCfg]; cases b <;> (simp [mkProg, popCase, mkStk, upd_rev, upd_out, mkCfg]; rfl)
    refine ((ReachesIn.step hstep).trans (ih (b :: out) (some b))).of_eq rfl ?_ (by simp; omega)
    unfold mkCfg; congr 2 <;> simp [List.append_assoc]

lemma length_varBlocksBitsAux (cur i rem : ℕ) :
    (varBlocksBitsAux vBlockSize vOps cur i rem).length ≤
      rem * (vOps.length * (cur + rem * vBlockSize + 2 * (i + rem) + (vOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum + 3)) := by
  induction rem generalizing cur i with
  | zero => simp [varBlocksBitsAux]
  | succ rem ih =>
    simp only [varBlocksBitsAux, List.length_append]
    let K := (vOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum
    have h1 : (vOps.flatMap fun op => unary (evalVarOp cur i op)).length ≤
        vOps.length * (cur + 2 * i + K + 3) := by
      have hsub : ∀ xs : List VarOp,
          (xs.flatMap fun op => unary (evalVarOp cur i op)).length ≤
            xs.length * (cur + 2 * i + (xs.map (fun op => match op with | .curPlus k => k | _ => 2)).sum + 3) := by
        intro xs; induction xs with
        | nil => simp
        | cons op ops iho =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
          have hop : (unary (evalVarOp cur i op)).length ≤
              cur + 2 * i + (match op with | .curPlus k => k | _ => 2) + 3 := by
            cases op <;> simp [unary, evalVarOp] <;> omega
          have hle : (ops.map (fun op => match op with | .curPlus k => k | _ => 2)).sum ≤
              (match op with | .curPlus k => k | _ => 2) + (ops.map (fun op => match op with | .curPlus k => k | _ => 2)).sum := by omega
          have hmul := Nat.mul_le_mul_left ops.length (show cur + 2 * i + (ops.map (fun op => match op with | .curPlus k => k | _ => 2)).sum + 3 ≤
              cur + 2 * i + ((match op with | .curPlus k => k | _ => 2) + (ops.map (fun op => match op with | .curPlus k => k | _ => 2)).sum) + 3 by omega)
          rw [Nat.succ_mul]; omega
      exact hsub vOps
    have h2 := ih (cur + vBlockSize) (i + 1)
    have hle1 : vOps.length * (cur + 2 * i + K + 3) ≤
        vOps.length * (cur + (rem + 1) * vBlockSize + 2 * (i + (rem + 1)) + K + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    have hle2 : rem * (vOps.length * (cur + vBlockSize + rem * vBlockSize + 2 * (i + 1 + rem) + K + 3)) ≤
        rem * (vOps.length * (cur + (rem + 1) * vBlockSize + 2 * (i + (rem + 1)) + K + 3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by rw [Nat.add_mul, one_mul]; omega))
    dsimp only [K] at h1 hle1 hle2
    calc (vOps.flatMap fun op => unary (evalVarOp cur i op)).length +
          (varBlocksBitsAux vBlockSize vOps (cur + vBlockSize) (i + 1) rem).length
        ≤ vOps.length * (cur + (rem + 1) * vBlockSize + 2 * (i + (rem + 1)) + (vOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum + 3) +
          rem * (vOps.length * (cur + (rem + 1) * vBlockSize + 2 * (i + (rem + 1)) + (vOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum + 3)) :=
          Nat.add_le_add (le_trans h1 hle1) (le_trans h2 hle2)
      _ = (rem + 1) * (vOps.length * (cur + (rem + 1) * vBlockSize + 2 * (i + (rem + 1)) + (vOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum + 3)) := by
          ring

lemma length_clauseBlocksBitsAux (cur B : ℕ) (cs : List (Literal × Literal × Literal))
    (hB : ∀ c ∈ cs, c.1.var ≤ B ∧ c.2.1.var ≤ B ∧ c.2.2.var ≤ B) :
    (clauseBlocksBitsAux cBlockSize cOps cur cs).length ≤
      cs.length * (cOps.length * (cur + cs.length * cBlockSize + 2 * B + (cOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum + 3)) := by
  induction cs generalizing cur with
  | nil => simp [clauseBlocksBitsAux]
  | cons c cs ih =>
    rcases c with ⟨l0, l1, l2⟩
    have hBc := hB (l0, l1, l2) (List.mem_cons_self ..)
    simp only [clauseBlocksBitsAux, List.length_append, List.length_cons]
    let w : ClauseOp → ℕ := fun op => match op with | .curPlus k => k | _ => 2
    let K := (cOps.map w).sum
    have h1 : (cOps.flatMap fun op => unary (evalClauseOp cur (litVertex l0 true) (litVertex l1 false) (litVertex l2 true) op)).length ≤
        cOps.length * (cur + 2 * B + K + 3) := by
      have hsub : ∀ xs : List ClauseOp,
          (xs.flatMap fun op => unary (evalClauseOp cur (litVertex l0 true) (litVertex l1 false) (litVertex l2 true) op)).length ≤
            xs.length * (cur + 2 * B + (xs.map w).sum + 3) := by
        intro xs; induction xs with
        | nil => simp
        | cons op ops iho =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
          have hop : (unary (evalClauseOp cur (litVertex l0 true) (litVertex l1 false) (litVertex l2 true) op)).length ≤
              cur + 2 * B + w op + 3 := by
            cases op with
            | zero => simp [unary, evalClauseOp, w]
            | curPlus k => simp [unary, evalClauseOp, w]; omega
            | lit t =>
              fin_cases t
              · have hv0 : l0.var ≤ B := hBc.1; cases h : l0.pos <;> (simp only [unary, evalClauseOp, litVertex, h, w, List.length_append, List.length_replicate, List.length_singleton]; dsimp; omega)
              · have hv1 : l1.var ≤ B := hBc.2.1; cases h : l1.pos <;> (simp only [unary, evalClauseOp, litVertex, h, w, List.length_append, List.length_replicate, List.length_singleton]; dsimp; omega)
              · have hv2 : l2.var ≤ B := hBc.2.2; cases h : l2.pos <;> (simp only [unary, evalClauseOp, litVertex, h, w, List.length_append, List.length_replicate, List.length_singleton]; dsimp; omega)
          have hmul : ops.length * (cur + 2 * B + (ops.map w).sum + 3) ≤
              ops.length * (cur + 2 * B + (w op + (ops.map w).sum) + 3) :=
            Nat.mul_le_mul_left ops.length (by omega)
          calc (unary (evalClauseOp cur (litVertex l0 true) (litVertex l1 false) (litVertex l2 true) op)).length +
                (ops.flatMap fun op => unary (evalClauseOp cur (litVertex l0 true) (litVertex l1 false) (litVertex l2 true) op)).length
              ≤ (cur + 2 * B + (w op + (ops.map w).sum) + 3) +
                ops.length * (cur + 2 * B + (w op + (ops.map w).sum) + 3) :=
                Nat.add_le_add (le_trans hop (by omega)) (le_trans iho hmul)
            _ = (ops.length + 1) * (cur + 2 * B + (w op + (ops.map w).sum) + 3) := by
                ring
      exact hsub cOps
    have h2 := ih (cur + cBlockSize) (fun c' hc' => hB c' (List.mem_cons_of_mem _ hc'))
    have hle1 := Nat.mul_le_mul_left cOps.length (show cur + 2 * B + K + 3 ≤ cur + (cs.length + 1) * cBlockSize + 2 * B + K + 3 by omega)
    have hle2 := Nat.mul_le_mul_left cs.length (Nat.mul_le_mul_left cOps.length (show cur + cBlockSize + cs.length * cBlockSize + 2 * B + K + 3 ≤ cur + (cs.length + 1) * cBlockSize + 2 * B + K + 3 by rw [Nat.add_mul, one_mul]; omega))
    dsimp only [K, w] at h1 hle1 hle2
    calc (cOps.flatMap fun op => unary (evalClauseOp cur (litVertex l0 true) (litVertex l1 false) (litVertex l2 true) op)).length +
          (clauseBlocksBitsAux cBlockSize cOps (cur + cBlockSize) cs).length
        ≤ cOps.length * (cur + (cs.length + 1) * cBlockSize + 2 * B + (cOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum + 3) +
          cs.length * (cOps.length * (cur + (cs.length + 1) * cBlockSize + 2 * B + (cOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum + 3)) :=
          Nat.add_le_add (le_trans h1 hle1) (le_trans h2 hle2)
      _ = (cs.length + 1) * (cOps.length * (cur + (cs.length + 1) * cBlockSize + 2 * B + (cOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum + 3)) := by
          ring

lemma polyTime_of_eq_targetBits {β : Type} (encodeOut : β → List Bool) (f : ThreeCNF → β)
    (hEq : ∀ φ : ThreeCNF, encodeOut (f φ) = targetBits vBlockSize cBlockSize vOps cOps φ) :
    PolyTime encodeThreeCNF encodeOut f := by
  let KV := (vOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum
  let KC := (cOps.map (fun op => match op with | .curPlus k => k | _ => 2)).sum
  let C : ℕ := 20 + vBlockSize + cBlockSize + (vOps.length + cOps.length + 1) * (12 + 4 * vBlockSize + 4 * cBlockSize + KV + KC + 50)
  let poly : Polynomial ℕ := Polynomial.C C * (Polynomial.X + 1) ^ 2
  have hrun : ∀ φ : ThreeCNF,
      ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
        (Turing.initList (mkFinTM2 vBlockSize cBlockSize vOps cOps) (encodeThreeCNF φ))
        (Turing.haltList (mkFinTM2 vBlockSize cBlockSize vOps cOps) (encodeOut (f φ)))
        (poly.eval (encodeThreeCNF φ).length) := by
    intro φ
    let n := φ.numVars
    let m := φ.clauses.length
    let encC := φ.clauses.flatMap fun c => encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2
    let L := (encodeThreeCNF φ).length
    have hL_eq : L = n + 1 + encC.length := by
      simp [L, encodeThreeCNF, unary, encC, n]; omega
    have hm_le : m ≤ encC.length := by
      have : ∀ cs : List (Literal × Literal × Literal),
          cs.length ≤ (cs.flatMap fun c => encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2).length := by
        intro cs; induction cs with
        | nil => simp
        | cons c cs ih =>
          rw [List.length_cons, List.flatMap_cons, List.length_append]
          have hpos : 1 ≤ (encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2).length := by
            simp [encodeLiteral, unary]
          omega
      exact this φ.clauses
    have hn_le : n ≤ L := by omega
    have hm_le_L : m ≤ L := by omega
    have hencC_le : encC.length ≤ L := by omega
    have hinit : Turing.initList (mkFinTM2 vBlockSize cBlockSize vOps cOps) (encodeThreeCNF φ) =
        mkCfg vBlockSize cBlockSize vOps cOps (some .start) none (encodeThreeCNF φ) [] [] [] [] [] [] [] [] [] := by
      unfold Turing.initList mkCfg; congr 1
      funext (k : Fin 10); fin_cases k <;> (dsimp [mkFinTM2, mkStk, sInp]; try rfl)
    have hhalt : Turing.haltList (mkFinTM2 vBlockSize cBlockSize vOps cOps) (encodeOut (f φ)) =
        mkCfg vBlockSize cBlockSize vOps cOps none none [] (targetBits vBlockSize cBlockSize vOps cOps φ) [] [] [] [] [] [] [] [] := by
      rw [hEq φ]; unfold Turing.haltList mkCfg; congr 1
      funext (k : Fin 10); fin_cases k <;> (dsimp [mkFinTM2, mkStk, sOut]; try rfl)
    rw [hinit, hhalt]
    -- Phase 0: start
    have hs0 : (mkFinTM2 vBlockSize cBlockSize vOps cOps).step
        (mkCfg vBlockSize cBlockSize vOps cOps (some .start) none (encodeThreeCNF φ) [] [] [] [] [] [] [] [] []) =
        some (mkCfg vBlockSize cBlockSize vOps cOps (some .readN) none (unary n ++ encC) [] [true] [true] [] [] [] [] [] []) := by
      rw [step_mkCfg]; simp [mkProg, encodeThreeCNF, encC, n, mkStk, upd_rev, upd_cur, mkCfg]; rfl
    -- Phase 1a: readN
    have hs1 := run_readN vBlockSize cBlockSize vOps cOps n encC [true] [true] [] none
    -- Phase 1b: scanClauses
    have hs2 := run_scanClauses vBlockSize cBlockSize vOps cOps φ.clauses
      (List.replicate (n * (2 + vBlockSize)) true ++ [true])
      (List.replicate (2 * n) true ++ [true])
      (List.replicate n true ++ []) [] (some false)
    -- Phase 1c: revSave
    have hs3 := run_revSave vBlockSize cBlockSize vOps cOps (encC.reverse ++ []) []
      (false :: List.replicate (m * cBlockSize) true ++ (List.replicate (n * (2 + vBlockSize)) true ++ [true]))
      (List.replicate (2 * n) true ++ [true])
      (List.replicate n true ++ []) none
    let rev1 := false :: List.replicate (m * cBlockSize) true ++ (List.replicate (n * (2 + vBlockSize)) true ++ [true])
    have hrev1 : rev1 = (unary (1 + n * (2 + vBlockSize) + m * cBlockSize)).reverse := by
      dsimp only [rev1]
      unfold unary
      rw [List.reverse_append, List.reverse_singleton, List.reverse_replicate, List.singleton_append,
        List.cons_append]
      congr 1
      have h1 : [true] = List.replicate 1 true := rfl
      rw [h1, ← List.replicate_add, ← List.replicate_add]
      congr 1; omega
    -- Phase 2: varLoop
    obtain ⟨vV, curV, varIdxV, hcurV, hvarIdxV, hs4⟩ :=
      run_varLoop vBlockSize cBlockSize vOps cOps n encC rev1 (List.replicate (2 * n) true ++ [true]) [] none
    have hcur0_len : (List.replicate (2 * n) true ++ [true]).length = 1 + 2 * n := by simp; omega
    -- Phase 2b: drainVarIdx
    have hs5 := run_drainVarIdx vBlockSize cBlockSize vOps cOps encC
      ((varBlocksBitsAux vBlockSize vOps (List.replicate (2 * n) true ++ [true]).length ([] : List Bool).length n).reverse ++ rev1)
      curV varIdxV vV
    -- Phase 3: clauseLoop
    have hB : ∀ c ∈ φ.clauses, c.1.var ≤ n ∧ c.2.1.var ≤ n ∧ c.2.2.var ≤ n := by
      intro c hc; have hw := φ.wellFormed c hc; omega
    obtain ⟨vC, curC, hcurC, hs6⟩ :=
      run_clauseLoop vBlockSize cBlockSize vOps cOps φ.clauses n hB
        ((varBlocksBitsAux vBlockSize vOps (List.replicate (2 * n) true ++ [true]).length ([] : List Bool).length n).reverse ++ rev1)
        curV none
    -- Phase 4a: drainCur
    let revFinal := (clauseBlocksBitsAux cBlockSize cOps curV.length φ.clauses).reverse ++
      ((varBlocksBitsAux vBlockSize vOps (List.replicate (2 * n) true ++ [true]).length ([] : List Bool).length n).reverse ++ rev1)
    have hs7 := run_drainCur vBlockSize cBlockSize vOps cOps revFinal curC vC
    -- Phase 4b: revOut
    have hs8 := run_revOut vBlockSize cBlockSize vOps cOps revFinal [] none
    -- Combine all phases!
    have hs3' : ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
        (mkCfg vBlockSize cBlockSize vOps cOps (some .revSave) none [] [] rev1
          (List.replicate (2 * n) true ++ [true]) (List.replicate n true) [] (encC.reverse ++ []) [] [] [])
        (mkCfg vBlockSize cBlockSize vOps cOps (some .varLoop) none encC [] rev1
          (List.replicate (2 * n) true ++ [true]) (List.replicate n true) [] [] [] [] [])
        ((encC.reverse ++ []).length + 1) := by
      refine hs3.of_eq ?_ ?_ le_rfl <;> (unfold mkCfg; congr 2 <;> simp)
    have hs2' : ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan 0)) (some false) encC []
          (List.replicate (n * (2 + vBlockSize)) true ++ [true])
          (List.replicate (2 * n) true ++ [true]) (List.replicate n true) [] [] [] [] [])
        (mkCfg vBlockSize cBlockSize vOps cOps (some .revSave) none [] [] rev1
          (List.replicate (2 * n) true ++ [true]) (List.replicate n true) [] (encC.reverse ++ []) [] [] [])
        (encC.length + 1) := by
      refine hs2.of_eq ?_ ?_ le_rfl <;> (unfold mkCfg; congr 2 <;> simp [rev1, m, encC])
    have hs1' : ReachesIn (mkFinTM2 vBlockSize cBlockSize vOps cOps)
        (mkCfg vBlockSize cBlockSize vOps cOps (some .readN) none (unary n ++ encC) [] [true] [true] [] [] [] [] [] [])
        (mkCfg vBlockSize cBlockSize vOps cOps (some (.scan 0)) (some false) encC []
          (List.replicate (n * (2 + vBlockSize)) true ++ [true])
          (List.replicate (2 * n) true ++ [true]) (List.replicate n true) [] [] [] [] [])
        (n + 1) := by
      refine hs1.of_eq rfl ?_ le_rfl; unfold mkCfg; congr 2 <;> simp
    have htotal := (((((((ReachesIn.step hs0).trans hs1').trans hs2').trans hs3').trans hs4).trans hs5).trans hs6).trans (hs7.trans hs8)
    have hcurV_eq : curV.length = 1 + 2 * n + n * vBlockSize := by omega
    have hrevFinal_eq : revFinal.reverse ++ [] = targetBits vBlockSize cBlockSize vOps cOps φ := by
      simp only [revFinal, List.append_nil, List.reverse_append, List.reverse_reverse, hrev1,
        hcur0_len, hcurV_eq, List.length_nil, targetBits, n, m, List.append_assoc]
    refine htotal.of_eq rfl ?_ ?_
    · exact congrArg (fun out => mkCfg vBlockSize cBlockSize vOps cOps none none [] out [] [] [] [] [] [] [] []) hrevFinal_eq
    · -- Time bound <= poly.eval L = C * (L + 1)^2
      have hpoly : poly.eval L = C * (L + 1) ^ 2 := by simp [poly]
      rw [hpoly]
      have hrev1_len : rev1.length = 1 + n * (2 + vBlockSize) + m * cBlockSize + 1 := by
        simp [rev1]; omega
      have hvb_len := length_varBlocksBitsAux vBlockSize vOps (1 + 2 * n) 0 n
      have hcb_len := length_clauseBlocksBitsAux cBlockSize cOps (1 + 2 * n + n * vBlockSize) n φ.clauses hB
      have hrevF_len : revFinal.length ≤
          m * (cOps.length * (1 + 2 * n + n * vBlockSize + m * cBlockSize + 2 * n + KC + 3)) +
          n * (vOps.length * (1 + 2 * n + n * vBlockSize + 2 * n + KV + 3)) +
          (1 + n * (2 + vBlockSize) + m * cBlockSize + 1) := by
        simp only [revFinal, List.length_append, List.length_reverse, hcur0_len, hcurV_eq,
          List.length_nil, hrev1_len]
        have h1 : (varBlocksBitsAux vBlockSize vOps (1 + 2 * n) 0 n).length ≤
            n * (vOps.length * (1 + 2 * n + n * vBlockSize + 2 * n + KV + 3)) := by
          simpa [KV] using hvb_len
        have h2 : (clauseBlocksBitsAux cBlockSize cOps (1 + 2 * n + n * vBlockSize) φ.clauses).length ≤
            m * (cOps.length * (1 + 2 * n + n * vBlockSize + m * cBlockSize + 2 * n + KC + 3)) := by
          simpa [KC, m] using hcb_len
        omega
      have hL1 : 1 ≤ L + 1 := by omega
      have hsq : L + 1 ≤ (L + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
      have hnv : n * vBlockSize ≤ (L + 1) * vBlockSize := Nat.mul_le_mul_right _ (by omega)
      have hmc : m * cBlockSize ≤ (L + 1) * cBlockSize := Nat.mul_le_mul_right _ (by omega)
      -- Bound every single summand cleanly by (L + 1) * something <= C * (L + 1)^2
      have hcurV_le : curV.length ≤ (2 + vBlockSize) * (L + 1) := by
        have : (2 + vBlockSize) * (L + 1) = 2 * (L + 1) + (L + 1) * vBlockSize := by ring
        omega
      have hcurC_le : curC.length ≤ (2 + vBlockSize + cBlockSize) * (L + 1) := by
        have : (2 + vBlockSize + cBlockSize) * (L + 1) = 2 * (L + 1) + (L + 1) * vBlockSize + (L + 1) * cBlockSize := by ring
        dsimp only [m] at hmc
        omega
      have hvarIdxV_le : varIdxV.length ≤ L + 1 := by
        rw [hvarIdxV]; simp; omega
      have hstepV : n * (vOps.length * (2 * ((List.replicate (2 * n) true ++ [true]).length + n * vBlockSize + ([] : List Bool).length + n) + 3) + 2) ≤
          (L + 1) * (vOps.length * ((6 + 2 * vBlockSize + 3) * (L + 1)) + 2 * (L + 1)) := by
        have ha : 2 * ((List.replicate (2 * n) true ++ [true]).length + n * vBlockSize + ([] : List Bool).length + n) + 3 ≤
            (6 + 2 * vBlockSize + 3) * (L + 1) := by
          rw [hcur0_len, List.length_nil]
          have : (6 + 2 * vBlockSize + 3) * (L + 1) = 9 * (L + 1) + 2 * ((L + 1) * vBlockSize) := by ring
          omega
        have hb := Nat.mul_le_mul_left vOps.length ha
        exact Nat.mul_le_mul (by omega) (by omega)
      have hstepC : m * (cOps.length * (2 * (curV.length + m * cBlockSize + 6 * n + 6) + 3) + 9 * n + 16) ≤
          (L + 1) * (cOps.length * ((16 + 2 * vBlockSize + 2 * cBlockSize + 15) * (L + 1)) + 25 * (L + 1)) := by
        have ha : 2 * (curV.length + m * cBlockSize + 6 * n + 6) + 3 ≤
            (16 + 2 * vBlockSize + 2 * cBlockSize + 15) * (L + 1) := by
          have : (16 + 2 * vBlockSize + 2 * cBlockSize + 15) * (L + 1) =
              31 * (L + 1) + 2 * ((L + 1) * vBlockSize) + 2 * ((L + 1) * cBlockSize) := by ring
          omega
        have hb := Nat.mul_le_mul_left cOps.length ha
        exact Nat.mul_le_mul (by omega) (by omega)
      have hrevF_le : revFinal.length ≤
          (L + 1) * (cOps.length * ((5 + vBlockSize + cBlockSize + KC + 3) * (L + 1)) +
                     vOps.length * ((5 + vBlockSize + KV + 3) * (L + 1)) +
                     (4 + vBlockSize + cBlockSize) * (L + 1)) := by
        have hKC : KC ≤ KC * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have hKV : KV ≤ KV * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have h1 : 1 + 2 * n + n * vBlockSize + m * cBlockSize + 2 * n + KC + 3 ≤
            (5 + vBlockSize + cBlockSize + KC + 3) * (L + 1) := by
          have : (5 + vBlockSize + cBlockSize + KC + 3) * (L + 1) =
              8 * (L + 1) + (L + 1) * vBlockSize + (L + 1) * cBlockSize + KC * (L + 1) := by ring
          omega
        have h2 : 1 + 2 * n + n * vBlockSize + 2 * n + KV + 3 ≤
            (5 + vBlockSize + KV + 3) * (L + 1) := by
          have : (5 + vBlockSize + KV + 3) * (L + 1) =
              8 * (L + 1) + (L + 1) * vBlockSize + KV * (L + 1) := by ring
          omega
        have h3 : 1 + n * (2 + vBlockSize) + m * cBlockSize + 1 ≤
            (4 + vBlockSize + cBlockSize) * (L + 1) := by
          have hmul2 : n * (2 + vBlockSize) = 2 * n + n * vBlockSize := by ring
          have : (4 + vBlockSize + cBlockSize) * (L + 1) =
              4 * (L + 1) + (L + 1) * vBlockSize + (L + 1) * cBlockSize := by ring
          omega
        have hm1 := Nat.mul_le_mul (show m ≤ L + 1 by omega) (Nat.mul_le_mul_left cOps.length h1)
        have hn1 := Nat.mul_le_mul (show n ≤ L + 1 by omega) (Nat.mul_le_mul_left vOps.length h2)
        have hr1 : 1 + n * (2 + vBlockSize) + m * cBlockSize + 1 ≤ (L + 1) * ((4 + vBlockSize + cBlockSize) * (L + 1)) := by
          calc _ ≤ (4 + vBlockSize + cBlockSize) * (L + 1) := h3
            _ ≤ (L + 1) * ((4 + vBlockSize + cBlockSize) * (L + 1)) := Nat.le_mul_of_pos_left _ (by omega)
        calc revFinal.length
            ≤ _ := hrevF_len
          _ ≤ (L + 1) * (cOps.length * ((5 + vBlockSize + cBlockSize + KC + 3) * (L + 1))) +
              (L + 1) * (vOps.length * ((5 + vBlockSize + KV + 3) * (L + 1))) +
              (L + 1) * ((4 + vBlockSize + cBlockSize) * (L + 1)) := by omega
          _ = _ := by ring
      have hlen_rev : (encC.reverse ++ []).length = encC.length := by simp
      rw [hlen_rev]
      have hsum_bound :
          1 + (n + 1) + (encC.length + 1) + (encC.length + 1) +
          (n * (vOps.length * (2 * ((List.replicate (2 * n) true ++ [true]).length + n * vBlockSize + ([] : List Bool).length + n) + 3) + 2) + 1) +
          (varIdxV.length + 1) +
          (m * (cOps.length * (2 * (curV.length + m * cBlockSize + 6 * n + 6) + 3) + 9 * n + 16) + 1) +
          ((curC.length + 1) + (revFinal.length + 1)) ≤ C * (L + 1) ^ 2 := by
        have hbase1 : 1 + (n + 1) + (encC.length + 1) + (encC.length + 1) + 1 + (varIdxV.length + 1) + 1 + (curC.length + 1) + 1 ≤
            (12 + vBlockSize + cBlockSize) * (L + 1) := by
          have hcurC_exp : (2 + vBlockSize + cBlockSize) * (L + 1) =
              2 * (L + 1) + (L + 1) * vBlockSize + (L + 1) * cBlockSize := by ring
          have : (12 + vBlockSize + cBlockSize) * (L + 1) =
              12 * (L + 1) + (L + 1) * vBlockSize + (L + 1) * cBlockSize := by ring
          omega
        have hbase : 1 + (n + 1) + (encC.length + 1) + (encC.length + 1) + 1 + (varIdxV.length + 1) + 1 + (curC.length + 1) + 1 ≤
            (12 + vBlockSize + cBlockSize) * (L + 1) ^ 2 :=
          le_trans hbase1 (Nat.mul_le_mul_left _ hsq)
        have hv_sq : (L + 1) * (vOps.length * ((6 + 2 * vBlockSize + 3) * (L + 1)) + 2 * (L + 1)) =
            (vOps.length * (9 + 2 * vBlockSize) + 2) * (L + 1) ^ 2 := by ring
        have hc_sq : (L + 1) * (cOps.length * ((16 + 2 * vBlockSize + 2 * cBlockSize + 15) * (L + 1)) + 25 * (L + 1)) =
            (cOps.length * (31 + 2 * vBlockSize + 2 * cBlockSize) + 25) * (L + 1) ^ 2 := by ring
        have hr_sq : (L + 1) * (cOps.length * ((5 + vBlockSize + cBlockSize + KC + 3) * (L + 1)) +
                     vOps.length * ((5 + vBlockSize + KV + 3) * (L + 1)) +
                     (4 + vBlockSize + cBlockSize) * (L + 1)) =
            (cOps.length * (8 + vBlockSize + cBlockSize + KC) + vOps.length * (8 + vBlockSize + KV) +
             (4 + vBlockSize + cBlockSize)) * (L + 1) ^ 2 := by ring
        have hC_ge : (12 + vBlockSize + cBlockSize) + (vOps.length * (9 + 2 * vBlockSize) + 2) +
            (cOps.length * (31 + 2 * vBlockSize + 2 * cBlockSize) + 25) +
            (cOps.length * (8 + vBlockSize + cBlockSize + KC) + vOps.length * (8 + vBlockSize + KV) +
             (4 + vBlockSize + cBlockSize)) ≤ C := by
          have hv_le : vOps.length * (17 + 3 * vBlockSize + KV) ≤
              vOps.length * (12 + 4 * vBlockSize + 4 * cBlockSize + KV + KC + 50) :=
            Nat.mul_le_mul_left _ (by omega)
          have hc_le : cOps.length * (39 + 3 * vBlockSize + 3 * cBlockSize + KC) ≤
              cOps.length * (12 + 4 * vBlockSize + 4 * cBlockSize + KV + KC + 50) :=
            Nat.mul_le_mul_left _ (by omega)
          have hCexp : C = 20 + vBlockSize + cBlockSize +
              vOps.length * (12 + 4 * vBlockSize + 4 * cBlockSize + KV + KC + 50) +
              cOps.length * (12 + 4 * vBlockSize + 4 * cBlockSize + KV + KC + 50) +
              (12 + 4 * vBlockSize + 4 * cBlockSize + KV + KC + 50) := by dsimp only [C]; ring
          have hlhs_eq : (12 + vBlockSize + cBlockSize) + (vOps.length * (9 + 2 * vBlockSize) + 2) +
              (cOps.length * (31 + 2 * vBlockSize + 2 * cBlockSize) + 25) +
              (cOps.length * (8 + vBlockSize + cBlockSize + KC) + vOps.length * (8 + vBlockSize + KV) +
               (4 + vBlockSize + cBlockSize)) =
              (43 + 2 * vBlockSize + 2 * cBlockSize) + vOps.length * (17 + 3 * vBlockSize + KV) +
              cOps.length * (39 + 3 * vBlockSize + 3 * cBlockSize + KC) := by ring
          rw [hCexp, hlhs_eq]; omega
        have hC_mul := Nat.mul_le_mul_right ((L + 1) ^ 2) hC_ge
        calc _ ≤ (12 + vBlockSize + cBlockSize) * (L + 1) ^ 2 +
                 (L + 1) * (vOps.length * ((6 + 2 * vBlockSize + 3) * (L + 1)) + 2 * (L + 1)) +
                 (L + 1) * (cOps.length * ((16 + 2 * vBlockSize + 2 * cBlockSize + 15) * (L + 1)) + 25 * (L + 1)) +
                 (L + 1) * (cOps.length * ((5 + vBlockSize + cBlockSize + KC + 3) * (L + 1)) +
                            vOps.length * ((5 + vBlockSize + KV + 3) * (L + 1)) +
                            (4 + vBlockSize + cBlockSize) * (L + 1)) := by omega
          _ = ((12 + vBlockSize + cBlockSize) + (vOps.length * (9 + 2 * vBlockSize) + 2) +
               (cOps.length * (31 + 2 * vBlockSize + 2 * cBlockSize) + 25) +
               (cOps.length * (8 + vBlockSize + cBlockSize + KC) + vOps.length * (8 + vBlockSize + KV) +
                (4 + vBlockSize + cBlockSize))) * (L + 1) ^ 2 := by rw [hv_sq, hc_sq, hr_sq]; ring
          _ ≤ C * (L + 1) ^ 2 := hC_mul
      dsimp only [m] at hsum_bound
      exact hsum_bound
  refine ⟨⟨⟨mkFinTM2 vBlockSize cBlockSize vOps cOps, Equiv.refl Bool, Equiv.refl Bool⟩, poly, ?_⟩, ?_⟩
  · intro φ
    have h := hrun φ
    refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
    let tm := mkFinTM2 vBlockSize cBlockSize vOps cOps
    have hEqIn : Turing.initList tm (List.map (Equiv.refl Bool).invFun (encodeThreeCNF φ)) =
        Turing.initList tm (encodeThreeCNF φ) :=
      congrArg (Turing.initList tm) (List.map_id (encodeThreeCNF φ))
    have hEqOut : Turing.haltList tm (List.map (Equiv.refl Bool).invFun (encodeOut (f φ))) =
        Turing.haltList tm (encodeOut (f φ)) :=
      congrArg (Turing.haltList tm) (List.map_id (encodeOut (f φ)))
    change (flip bind tm.step)^[Classical.choose h]
      (some (Turing.initList tm (List.map (Equiv.refl Bool).invFun (encodeThreeCNF φ)))) =
      some (Turing.haltList tm (List.map (Equiv.refl Bool).invFun (encodeOut (f φ))))
    rw [hEqIn, hEqOut]
    exact (Classical.choose_spec h).2
  · intro k
    change Finite Bool
    infer_instance

end RunProof


end OMA.P_mo_165782_c3

theorem OMA.solution : type_of% @OMA.S_mo_165782_c3.main := by
  intro r hr
  refine ⟨OMA.P_mo_165782_c3.reducePLS r hr, ?_, OMA.P_mo_165782_c3.satisfiable_iff_hasProperHyperplane hr⟩
  exact OMA.P_mo_165782_c3.polyTime_of_eq_targetBits
    (OMA.P_mo_165782_c3.varBlockSize r) (OMA.P_mo_165782_c3.clauseBlockSize r)
    (OMA.P_mo_165782_c3.varBlockLineOps r).flatten (OMA.P_mo_165782_c3.clauseBlockLineOps r).flatten
    (OMA.S_mo_165782_c3.encodePLS r) (OMA.P_mo_165782_c3.reducePLS r hr)
    (OMA.P_mo_165782_c3.encodePLS_reducePLS hr)
