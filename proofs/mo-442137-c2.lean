import OMAStatements.S_mo_442137_c2

open CategoryTheory OMA.S_mo_442137_c2

noncomputable section

namespace Race442137

def lift {X : Type} {Y : D} (f : X ⟶ G.obj Y) : F.obj X ⟶ Y :=
  Arrow.homMk f (f ≫ Y.hom) (by change f ≫ Y.hom = 𝟙 X ≫ (f ≫ Y.hom); simp)

@[simp] theorem lift_left {X : Type} {Y : D} (f : X ⟶ G.obj Y) :
    G.map (lift f) = f := rfl

theorem ext_left {X : Type} {Y : D} {f g : F.obj X ⟶ Y}
    (e : G.map f = G.map g) : f = g := by
  apply Arrow.hom_ext
  · exact e
  · have hf := f.w.symm
    have hg := g.w.symm
    change 𝟙 X ≫ f.right = f.left ≫ Y.hom at hf
    change 𝟙 X ≫ g.right = g.left ≫ Y.hom at hg
    change f.left = g.left at e
    exact (Category.id_comp (show X ⟶ Y.right from f.right)).symm.trans
      (hf.trans ((congrArg (fun k => k ≫ Y.hom) e).trans
        (hg.symm.trans (Category.id_comp (show X ⟶ Y.right from g.right)))))

def adj : F ⊣ G where
  unit.app X := 𝟙 X
  unit.naturality := by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    simp
  counit.app Y := lift (𝟙 (G.obj Y))
  counit.naturality := by
    intro Y Z g
    apply ext_left
    change G.map g ≫ 𝟙 (G.obj Z) = 𝟙 (G.obj Y) ≫ G.map g
    simp
  left_triangle_components X := by
    apply ext_left
    change 𝟙 X ≫ 𝟙 X = 𝟙 X
    simp
  right_triangle_components Y := by
    change 𝟙 (G.obj Y) ≫ 𝟙 (G.obj Y) = 𝟙 (G.obj Y)
    simp

theorem unit_id (X : Type) : adj.unit.app X = 𝟙 X := rfl

theorem point_id (u : UnitData) (hu : PointChecks u) (X : Type) :
    u X = 𝟙 X := by
  ext x
  let f : Unit ⟶ X := TypeCat.ofHom (fun _ => x)
  have h := hu X f
  change f ≫ u X = u Unit ≫ f at h
  exact congrArg (fun k : Unit ⟶ X => k ()) h

def target (n : ℕ) : D :=
  Arrow.mk (TypeCat.ofHom (fun _ : Bool => (0 : Fin (n + 1))))

def twist (n : ℕ) (Y : D) : G.obj Y ≅ G.obj Y := by
  classical
  exact if h : Y = target n then h.symm ▸ (Equiv.swap false true).toIso else Iso.refl _

def counit (n : ℕ) (Y : D) : F.obj (G.obj Y) ⟶ Y :=
  lift (twist n Y).inv

def hom (n : ℕ) (X : Type) (Y : D) : (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y) where
  toFun g := G.map g ≫ (twist n Y).hom
  invFun f := lift (f ≫ (twist n Y).inv)
  left_inv g := by
    apply ext_left
    let k : X ⟶ G.obj Y := g.left
    change (k ≫ (twist n Y).hom) ≫ (twist n Y).inv = k
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv f := by simp [Category.assoc]

theorem not_image (n : ℕ) (X : Type) : F.obj X ≠ target n := by
  intro h
  have he : Function.Injective (F.obj X).hom := fun _ _ e => e
  rw [h] at he
  exact Bool.false_ne_true (he (show (target n).hom false = (target n).hom true from rfl))

theorem twist_image (n : ℕ) (X : Type) : twist n (F.obj X) = Iso.refl _ := by
  unfold twist
  rw [dif_neg (not_image n X)]

theorem twist_ne (n : ℕ) : (twist n (target n)).inv ≠ 𝟙 _ := by
  intro h
  have he := congrArg (fun k : G.obj (target n) ⟶ G.obj (target n) => k false) h
  change (twist n (target n)).inv false = false at he
  unfold twist at he
  rw [dif_pos (show target n = target n from rfl)] at he
  change (Equiv.swap false true).symm false = false at he
  rw [Equiv.symm_swap, Equiv.swap_apply_left] at he
  exact Bool.false_ne_true he.symm

theorem essential (n : ℕ) : Essential adj (target n) := by
  have blocks : adj.unit.app (G.obj (target n)) ≫ G.map (counit n (target n)) ≠ 𝟙 _ := by
    change 𝟙 (G.obj (target n)) ≫ (twist n (target n)).inv ≠ 𝟙 _
    rw [Category.id_comp]
    exact twist_ne n
  have compat (X : Type) (Y : D) (f : X ⟶ G.obj Y) :
      (hom n X Y).symm f = F.map f ≫ counit n Y := by
    apply ext_left
    rfl
  have agrees (Y : D) (hy : Y ≠ target n) : counit n Y = adj.counit.app Y := by
    simp [counit, twist, hy, adj]
  have leftTri (X : Type) : F.map (adj.unit.app X) ≫ counit n (F.obj X) = 𝟙 _ := by
    rw [agrees _ (not_image n X)]
    exact adj.left_triangle_components X
  refine ⟨not_image n, counit n, hom n, ?_, ?_, compat, ?_, ?_, ?_, leftTri, blocks⟩
  · intro Y hy
    refine ⟨agrees Y hy, fun X => ?_⟩
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro f
    rw [compat, agrees _ hy]
    exact (adj.homEquiv_counit X Y f).symm
  · intro X Y g
    refine ⟨hom n X Y g, ?_, fun f hf => ?_⟩
    · change F.map (hom n X Y g) ≫ counit n Y = g
      rw [← compat, Equiv.symm_apply_apply]
    · apply (hom n X Y).symm.injective
      rw [compat, hf, Equiv.symm_apply_apply]
  · intro X X' Y f g
    change (f ≫ G.map g) ≫ _ = f ≫ G.map g ≫ _
    exact Category.assoc _ _ _
  · intro hr
    let T := target n
    have ht := hr (G.obj T) (F.obj (G.obj T)) T (𝟙 _) (counit n T)
    rw [Category.id_comp] at ht
    have hid : hom n (G.obj T) (F.obj (G.obj T)) (𝟙 _) = 𝟙 _ := by
      change 𝟙 (G.obj (F.obj (G.obj T))) ≫ (twist n (F.obj (G.obj T))).hom = 𝟙 (G.obj T)
      rw [twist_image]
      exact Category.id_comp _
    have hc : hom n (G.obj T) T (counit n T) = 𝟙 _ := by
      change (twist n T).inv ≫ (twist n T).hom = 𝟙 _
      simp
    rw [hid, hc] at ht
    change 𝟙 (G.obj T) = 𝟙 (G.obj T) ≫ (twist n T).inv at ht
    exact twist_ne n ((Category.id_comp _).symm.trans ht.symm)
  · intro hn
    let T := target n
    have ht := hn (F.obj (G.obj T)) T (counit n T)
    have he := congrArg (fun g => G.map g) ht
    change (twist n T).inv ≫ (twist n T).inv =
      (twist n (F.obj (G.obj T))).inv ≫ (twist n T).inv at he
    have hi : (twist n (F.obj (G.obj T))).inv = 𝟙 (G.obj T) := by
      rw [twist_image]
      rfl
    have hh : (twist n T).inv ≫ (twist n T).inv = (twist n T).inv := by
      exact he.trans (congrArg (fun k : G.obj T ⟶ G.obj T => k ≫ (twist n T).inv) hi |>.trans (Category.id_comp _))
    exact twist_ne n ((cancel_mono (twist n T).inv).mp (hh.trans (Category.id_comp _).symm))

end Race442137

open Race442137 in
theorem OMA.solution : type_of% @OMA.S_mo_442137_c2.main := by
  constructor
  · intro u hu
    have h := point_id u hu
    refine ⟨?_, adj, fun X => (unit_id X).trans (h X).symm⟩
    intro X Y f
    refine ⟨Race442137.lift f, ?_, fun g hg => ?_⟩
    · rw [h]
      change 𝟙 X ≫ f = f
      simp
    · rw [h] at hg
      change 𝟙 X ≫ g.left = f at hg
      apply ext_left
      change g.left = f
      exact (Category.id_comp (show X ⟶ G.obj Y from g.left)).symm.trans hg
  · refine ⟨adj, ?_, fun n => ⟨target n, ?_, essential n⟩⟩
    · intro X f
      change f ≫ 𝟙 X = 𝟙 Unit ≫ f
      simp
    · change Nat.card (Fin (n + 1)) = n + 1
      simp

