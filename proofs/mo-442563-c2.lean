import OMAStatements.S_mo_442563_c2

open OMA.S_mo_442563_c2

private theorem component {k A G M : Type} [Field k] [CommRing A] [Algebra k A]
    [Group G] [AddCommGroup M] [Module A M] {ρ : G →* (A ≃ₐ[k] A)}
    (d : Descent ρ M) (x : G → M) (g : G) :
    d.val x g = d.val (fun _ => x g) g := by
  classical
  let b : G → A := fun i => if i = g then 1 else 0
  have hb : ∀ y : G → M, d.val (fun i => b i • y i) g = d.val y g := by
    intro y
    have h := congrFun (d.property.1 b y) g
    simpa [b] using h
  have he : (fun i => b i • x i) = (fun i => b i • x g) := by
    funext i
    by_cases hi : i = g
    · subst i
      rfl
    · simp [b, hi]
  rw [← hb x, he, hb]

private def toEquivariant {k A G M : Type} [Field k] [CommRing A] [Algebra k A]
    [Group G] [AddCommGroup M] [Module A M] {ρ : G →* (A ≃ₐ[k] A)}
    (d : Descent ρ M) : Equivariant ρ M := by
  let r : G → M → M := fun g m => d.val (fun _ => m) g
  have mul (g h : G) (m : M) : r (g * h) m = r g (r h m) :=
    d.property.2 g h m
  have one (m : M) : r 1 m = m := by
    obtain ⟨x, hx⟩ := d.val.surjective (fun _ => m)
    have hm : r 1 (x 1) = m :=
      (component d x 1).symm.trans (congrFun hx 1)
    calc
      r 1 m = r 1 (r 1 (x 1)) := congrArg (r 1) hm.symm
      _ = r 1 (x 1) := by simpa using (mul 1 1 (x 1)).symm
      _ = m := hm
  refine ⟨fun g => {
    toFun := r g
    invFun := r g⁻¹
    left_inv := fun m => ?_
    right_inv := fun m => ?_
    map_add' := fun m n => congrFun (d.val.map_add (fun _ => m) (fun _ => n)) g
  }, ?_, ?_, ?_⟩
  · change r g⁻¹ (r g m) = m
    simpa [one] using (mul g⁻¹ g m).symm
  · change r g (r g⁻¹ m) = m
    simpa [one] using (mul g g⁻¹ m).symm
  · intro g a m
    exact congrFun (d.property.1 (fun _ => a) (fun _ => m)) g
  · ext m
    exact one m
  · intro g h
    ext m
    exact mul g h m

private def toDescent {k A G M : Type} [Field k] [CommRing A] [Algebra k A]
    [Group G] [AddCommGroup M] [Module A M] {ρ : G →* (A ≃ₐ[k] A)}
    (r : Equivariant ρ M) : Descent ρ M := by
  refine ⟨{
    toFun := fun x g => r.val g (x g)
    invFun := fun x g => (r.val g).symm (x g)
    left_inv := fun x => funext fun g => (r.val g).symm_apply_apply (x g)
    right_inv := fun x => funext fun g => (r.val g).apply_symm_apply (x g)
    map_add' := fun x y => funext fun g => (r.val g).map_add (x g) (y g)
  }, ?_, ?_⟩
  · intro b x
    exact funext fun g => r.property.1 g (b g) (x g)
  · intro g h m
    exact DFunLike.congr_fun (r.property.2.2 g h) m

theorem OMA.solution : type_of% @OMA.S_mo_442563_c2.main := by
  intro k A G _ _ _ _ _ ρ
  let E (M : Type) [AddCommGroup M] [Module A M] :
      Descent ρ M ≃ Equivariant ρ M :=
    { toFun := toEquivariant
      invFun := toDescent
      left_inv := by
        intro d
        apply Subtype.ext
        apply AddEquiv.ext
        intro x
        exact funext fun g => (component d x g).symm
      right_inv := by
        intro r
        apply Subtype.ext
        funext g
        apply AddEquiv.ext
        intro m
        rfl }
  refine ⟨E, ?_, ?_⟩
  · intro M _ _ d x g
    exact component d x g
  · intro M N _ _ _ _ d e f
    constructor
    · intro h g m
      exact congrFun (h (fun _ => m)) g
    · intro h x
      funext g
      change f (d.val x g) = e.val (fun i => f (x i)) g
      rw [component d x g, component e (fun i => f (x i)) g]
      exact h g (x g)
