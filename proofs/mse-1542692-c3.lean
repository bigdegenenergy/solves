import OMAStatements.S_mse_1542692_c3

namespace OMA.P_mse_1542692_c3
open OMA.S_mse_1542692_c3

private def Within (p : Placement) (x y w h : ℕ) : Prop :=
  x ≤ p.gx ∧ y ≤ p.gy ∧ p.gx + gridSide p.dx ≤ x + w ∧
    p.gy + gridSide p.dy ≤ y + h

private theorem emit_within (t : Plan) (x y : ℕ) (p : Placement)
    (hp : p ∈ t.emit x y) : Within p x y t.size.1 t.size.2 := by
  induction t generalizing x y with
  | empty => simp [Plan.emit] at hp
  | tile i r =>
    simp only [Plan.emit, List.mem_singleton] at hp
    subst p
    simp [Plan.size, Within, Placement.dx, Placement.dy]
  | join across a b ha hb =>
    cases across
    · simp only [Plan.emit, Bool.false_eq_true, if_false, List.mem_append] at hp
      simp only [Plan.size, Bool.false_eq_true, if_false, Within]
      rcases hp with hp | hp
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := ha x y hp
        have hw := le_max_left a.size.1 b.size.1
        omega
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hb x (y + a.size.2) hp
        have hw := le_max_right a.size.1 b.size.1
        omega
    · simp only [Plan.emit, if_true, List.mem_append] at hp
      simp only [Plan.size, if_true, Within]
      rcases hp with hp | hp
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := ha x y hp
        have hh := le_max_left a.size.2 b.size.2
        omega
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hb (x + a.size.1) y hp
        have hh := le_max_right a.size.2 b.size.2
        omega

private def GridSeparated (p q : Placement) : Prop :=
  p.gx + gridSide p.dx ≤ q.gx ∨ p.gy + gridSide p.dy ≤ q.gy

private theorem emit_separated (t : Plan) (x y : ℕ) :
    (t.emit x y).Pairwise GridSeparated := by
  induction t generalizing x y with
  | empty => simp [Plan.emit]
  | tile => simp [Plan.emit]
  | join across a b ha hb =>
    cases across
    · simp only [Plan.emit, Bool.false_eq_true, if_false, List.pairwise_append]
      refine ⟨ha x y, hb x (y + a.size.2), ?_⟩
      intro p hp q hq
      exact Or.inr ((emit_within a x y p hp).2.2.2.trans
        (emit_within b x (y + a.size.2) q hq).2.1)
    · simp only [Plan.emit, if_true, List.pairwise_append]
      refine ⟨ha x y, hb (x + a.size.1) y, ?_⟩
      intro p hp q hq
      exact Or.inl ((emit_within a x y p hp).2.2.1.trans
        (emit_within b (x + a.size.1) y q hq).1)

private theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

private theorem reciprocal_le_grid (d : ℕ) (hd : 0 < d) :
    1 / (d : ℝ) ≤ (gridSide d : ℝ) / scale := by
  have hmod := Nat.mod_lt (scale + d - 1) hd
  have hdiv := Nat.div_add_mod (scale + d - 1) d
  have hmul : scale ≤ d * gridSide d := by
    unfold gridSide
    omega
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply (div_le_div_iff₀ hd' scale_pos).2
  simpa only [one_mul, mul_comm (gridSide d : ℝ)] using
    (show (scale : ℝ) ≤ (d : ℝ) * (gridSide d : ℝ) by exact_mod_cast hmul)

private theorem x_end_le (p : Placement) :
    p.x + p.width ≤ ((p.gx + gridSide p.dx : ℕ) : ℝ) / scale := by
  simp only [Placement.x, Placement.width, Nat.cast_add, add_div]
  apply add_le_add_right (reciprocal_le_grid _ ?_) _
  unfold Placement.dx
  split <;> omega

private theorem y_end_le (p : Placement) :
    p.y + p.height ≤ ((p.gy + gridSide p.dy : ℕ) : ℝ) / scale := by
  simp only [Placement.y, Placement.height, Nat.cast_add, add_div]
  apply add_le_add_right (reciprocal_le_grid _ ?_) _
  unfold Placement.dy
  split <;> omega

private theorem within_square (p : Placement) (hw : p.gx + gridSide p.dx ≤ scale)
    (hh : p.gy + gridSide p.dy ≤ scale) : p.InSquare := by
  have s : (scale : ℝ) / scale = 1 := div_self scale_pos.ne'
  refine ⟨div_nonneg (Nat.cast_nonneg _) scale_pos.le,
    div_nonneg (Nat.cast_nonneg _) scale_pos.le, ?_, ?_⟩
  · rw [← s]
    exact (x_end_le p).trans (div_le_div_of_nonneg_right (by exact_mod_cast hw) scale_pos.le)
  · rw [← s]
    exact (y_end_le p).trans (div_le_div_of_nonneg_right (by exact_mod_cast hh) scale_pos.le)

private theorem separated_of_grid {p q : Placement} (h : GridSeparated p q) :
    p.Separated q := by
  rcases h with h | h
  · exact Or.inl ((x_end_le p).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le))
  · exact Or.inr (Or.inr (Or.inl ((y_end_le p).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le))))

/-- A bit records whether the corresponding rectangle index is present. -/
private def mask : Plan → ℕ
  | .empty => 0
  | .tile i _ => 1 <<< i
  | .join _ a b => mask a ||| mask b

/-- Each join must combine two disjoint sets of indices. -/
private def uniqueLabels : Plan → Bool
  | .empty => true
  | .tile .. => true
  | .join _ a b => ((mask a &&& mask b) == 0) && uniqueLabels a && uniqueLabels b

private theorem testBit_mask (t : Plan) (x y i : ℕ) :
    (mask t).testBit i = true ↔ i ∈ (t.emit x y).map Placement.index := by
  induction t generalizing x y with
  | empty => simp [mask, Plan.emit]
  | tile j r =>
    simp [mask, Plan.emit, Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]
  | join across a b ha hb =>
    cases across
    · simp only [mask, Nat.testBit_or, Bool.or_eq_true, Plan.emit, Bool.false_eq_true,
        if_false, List.map_append, List.mem_append, ha x y, hb x (y + a.size.2)]
    · simp only [mask, Nat.testBit_or, Bool.or_eq_true, Plan.emit, if_true, List.map_append,
        List.mem_append, ha x y, hb (x + a.size.1) y]

private theorem nodup_of_unique (t : Plan) (x y : ℕ) (h : uniqueLabels t = true) :
    ((t.emit x y).map Placement.index).Nodup := by
  induction t generalizing x y with
  | empty => simp [Plan.emit]
  | tile => simp [Plan.emit]
  | join across a b ha hb =>
    simp only [uniqueLabels, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hd, ha'⟩, hb'⟩ := h
    have separate (u v : ℕ) : List.Disjoint ((a.emit x y).map Placement.index)
        ((b.emit u v).map Placement.index) := by
      intro i hi hj
      have hb₁ := (testBit_mask a x y i).2 hi
      have hb₂ := (testBit_mask b u v i).2 hj
      have he := congrArg (fun n : ℕ => n.testBit i) hd
      simp [hb₁, hb₂] at he
    cases across <;> simp [Plan.emit, List.nodup_append', ha _ _ ha', hb _ _ hb', separate]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem packing_bounds :
    packingPlan.size.1 ≤ scale ∧ packingPlan.size.2 ≤ scale := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem packing_mask : mask packingPlan = (1 <<< 10000) - 1 := by
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem packing_unique : uniqueLabels packingPlan = true := by
  rfl

private theorem packing_indices : (packing.map Placement.index).Perm (List.range 10000) := by
  apply (List.perm_ext_iff_of_nodup (nodup_of_unique _ 0 0 packing_unique)
    List.nodup_range).2
  intro i
  rw [List.mem_range, ← testBit_mask packingPlan 0 0 i, packing_mask, Nat.one_shiftLeft]
  simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

end OMA.P_mse_1542692_c3

open OMA.S_mse_1542692_c3 OMA.P_mse_1542692_c3 in
theorem OMA.solution : type_of% @OMA.S_mse_1542692_c3.main := by
  refine ⟨packing_indices, ?_, (emit_separated packingPlan 0 0).imp ?_⟩
  · intro p hp
    obtain ⟨_, _, hx, hy⟩ := emit_within packingPlan 0 0 p hp
    exact within_square p ((by simpa using hx : p.gx + gridSide p.dx ≤ _).trans packing_bounds.1)
      ((by simpa using hy : p.gy + gridSide p.dy ≤ _).trans packing_bounds.2)
  · exact separated_of_grid
