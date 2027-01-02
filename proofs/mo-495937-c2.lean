import OMAStatements.S_mo_495937_c2

open OMA.S_mo_495937_c2

theorem OMA.solution : type_of% @OMA.S_mo_495937_c2.main := by
  classical
  intro n
  have preserve (x y : CubeFamily n) (h : CubeEquivalent x y) :
      EuclideanEquivalent x y := by
    obtain ⟨p, q, flip, hf⟩ := h
    refine ⟨p, fun i j => ?_⟩
    unfold squareDistance
    calc
      (∑ k : Fin n, if x (p i) k = x (p j) k then 0 else 1) =
          ∑ k : Fin n, if x (p i) (q k) = x (p j) (q k) then 0 else 1 :=
        (Equiv.sum_comp q _).symm
      _ = ∑ k : Fin n, if y i k = y j k then 0 else 1 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hf i k, hf j k]
        cases flip k <;> cases x (p i) (q k) <;> cases x (p j) (q k) <;> rfl
  refine ⟨preserve, ?_⟩
  let C (x : CubeFamily n) : Set (CubeFamily n) := {y | CubeEquivalent x y}
  let E (x : CubeFamily n) : Set (CubeFamily n) := {y | EuclideanEquivalent x y}
  have reflC (x : CubeFamily n) : x ∈ C x :=
    ⟨Equiv.refl _, Equiv.refl _, fun _ => false, fun _ _ => rfl⟩
  have transE (x y z : CubeFamily n) (hxy : EuclideanEquivalent x y)
      (hyz : EuclideanEquivalent y z) : EuclideanEquivalent x z := by
    obtain ⟨p, hp⟩ := hxy
    obtain ⟨q, hq⟩ := hyz
    exact ⟨q.trans p, fun i j => (hp (q i) (q j)).trans (hq i j)⟩
  let f (s : Set (CubeFamily n)) : Set (CubeFamily n) :=
    if h : ∃ x, C x = s then E h.choose else ∅
  have hf (x : CubeFamily n) : f (C x) = E x := by
    have h : ∃ z, C z = C x := ⟨x, rfl⟩
    change (if h : ∃ z, C z = C x then E h.choose else ∅) = E x
    rw [dif_pos h]
    have heq : C h.choose = C x := h.choose_spec
    have hx : x ∈ C h.choose := heq.symm ▸ reflC x
    have hz : h.choose ∈ C x :=
      (congrArg (fun s : Set (CubeFamily n) => h.choose ∈ s) heq).mp (reflC h.choose)
    ext y
    exact ⟨fun hy => transE x h.choose y (preserve x h.choose hz) hy,
      fun hy => transE h.choose x y (preserve h.choose x hx) hy⟩
  calc
    (euclideanTypes n).card ≤ ((cubeBasisOrbits n).image f).card := by
      apply Finset.card_le_card
      intro s hs
      change s ∈ (fullDimensionalFamilies n).image E at hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨C x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hf x⟩
    _ ≤ (cubeBasisOrbits n).card := Finset.card_image_le
