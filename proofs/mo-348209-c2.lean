import OMAStatements.S_mo_348209_c2

/-!
The counterexample is the square-zero extension of seven copies of ℚ by
the eight arrow spaces of the quiver. All products of arrows vanish.
-/

section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ModuleCat.Algebra BigOperators
open TrivSqZeroExt
noncomputable section

namespace OMA.P_mo_348209_c2

abbrev V := Fin 7
abbrev E := Fin 8

def src : E → V := ![0, 0, 1, 2, 1, 3, 4, 5]
def dst : E → V := ![6, 1, 2, 5, 3, 4, 5, 6]
abbrev D := V → ℚ

abbrev J := E → ℚ

def leftMap : D →+* (E → ℚ) where
  toFun d e := d (dst e)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def rightMap : Dᵐᵒᵖ →+* (E → ℚ) where
  toFun d e := d.unop (src e)
  map_one' := rfl
  map_mul' a b := by ext e; exact mul_comm _ _
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module D J := Module.compHom (E → ℚ) leftMap
instance : Module Dᵐᵒᵖ J := Module.compHom (E → ℚ) rightMap
instance : SMulCommClass D Dᵐᵒᵖ J where
  smul_comm d r a := by
    funext e
    exact mul_left_comm (d (dst e)) (r.unop (src e)) (a e)
instance : IsScalarTower ℚ D J where
  smul_assoc q d a := by
    funext e
    exact mul_assoc q (d (dst e)) (a e)
instance : IsScalarTower ℚ Dᵐᵒᵖ J where
  smul_assoc q d a := by
    funext e
    exact mul_assoc q (d.unop (src e)) (a e)

abbrev A := TrivSqZeroExt D J

instance : FiniteDimensional ℚ A := inferInstanceAs (FiniteDimensional ℚ (D × J))

def unitV (v : V) : A := inl (Pi.single v 1)
def unitE (e : E) : A := inr (Pi.single e 1 : E → ℚ)

@[simp] theorem va_va (u v : V) : unitV u * unitV v = if u = v then unitV v else 0 := by
  classical
  by_cases h : u = v
  · subst u
    simp only [if_pos rfl, unitV, inl_mul_inl]
    congr 1
    ext w
    by_cases hw : v = w <;> simp [Pi.single_apply, hw, eq_comm]
  · simp only [h, if_false, unitV, inl_mul_inl, ← inl_zero]
    congr 1
    ext w
    by_cases hu : w = u <;> simp_all [Pi.single_apply]

@[simp] theorem va_ea (v : V) (e : E) :
    unitV v * unitE e = if v = dst e then unitE e else 0 := by
  classical
  apply TrivSqZeroExt.ext
  · split_ifs <;> simp [unitV, unitE]
  · simp only [unitV, unitE, snd_mul, fst_inl, snd_inr, snd_inl, fst_inr, op_zero, smul_zero,
      zero_smul, add_zero]
    change (fun i => (Pi.single v 1 : D) (dst i) * (Pi.single e 1 : E → ℚ) i) = _
    funext i
    split_ifs with h <;> by_cases hi : i = e <;> simp_all [Pi.single_apply, eq_comm]

@[simp] theorem ea_va (e : E) (v : V) :
    unitE e * unitV v = if v = src e then unitE e else 0 := by
  classical
  apply TrivSqZeroExt.ext
  · split_ifs <;> simp [unitV, unitE]
  · simp only [unitV, unitE, snd_mul, fst_inl, snd_inr, snd_inl, fst_inr,
      zero_smul, zero_add]
    change (fun i => (Pi.single v 1 : D) (src i) * (Pi.single e 1 : E → ℚ) i) = _
    funext i
    split_ifs with h <;> by_cases hi : i = e <;> simp_all [Pi.single_apply, eq_comm]

@[simp] theorem ea_ea (e f : E) : unitE e * unitE f = 0 := inr_mul_inr D _ _

theorem va_sum : ∑ v : V, unitV v = 1 := by
  unfold unitV
  rw [← inl_sum, ← inl_one J]
  congr 1
  ext v
  simp [Finset.sum_apply, Pi.single_apply, eq_comm]

theorem expand (a : A) : a =
    (∑ v : V, a.fst v • unitV v) + ∑ e : E, a.snd e • unitE e := by
  classical
  apply TrivSqZeroExt.ext
  · ext v
    simp [unitV, unitE, fst_add, fst_sum, fst_smul, fst_inr, Finset.sum_apply, Pi.single_apply, eq_comm]
  · change a.snd = _
    show (a.snd : E → ℚ) = _
    funext e
    simp [unitV, unitE, snd_add, snd_sum, snd_smul, snd_inr, Finset.sum_apply, Pi.single_apply, eq_comm]

section ModuleParts

variable (M : ModuleCat A)

def action (a : A) : M →ₗ[ℚ] M where
  toFun m := a • m
  map_add' := smul_add a
  map_smul' q m := by
    exact smul_comm a q m

@[simp] theorem action_apply (a : A) (m : M) : action M a m = a • m := rfl

abbrev vspace (v : V) := LinearMap.range (action M (unitV v))
def part (v : V) (m : M) : vspace M v := ⟨unitV v • m, ⟨m, rfl⟩⟩
@[simp] theorem part_coe (v : V) (m : M) : (part M v m : M) = unitV v • m := rfl

theorem vspace_prop (v : V) (m : vspace M v) : unitV v • (m : M) = m := by
  obtain ⟨a, ha⟩ := m.property
  rw [← ha]
  change unitV v • (unitV v • a) = _
  rw [← mul_smul, va_va, if_pos rfl]
  rfl

theorem va_vspace (u v : V) (m : vspace M v) :
    unitV u • (m : M) = if u = v then (m : M) else 0 := by
  rw [← vspace_prop M v m, ← mul_smul, va_va]
  split_ifs <;> simp [vspace_prop]

theorem ea_vspace (e : E) (v : V) (m : vspace M v) :
    unitE e • (m : M) = if v = src e then unitE e • (m : M) else 0 := by
  conv_lhs => rw [← vspace_prop M v m, ← mul_smul, ea_va]
  split_ifs <;> simp

theorem part_sum (m : M) : (∑ v, (part M v m : M)) = m := by simp [← Finset.sum_smul, va_sum]

def arrow (e : E) : vspace M (src e) →ₗ[ℚ] vspace M (dst e) :=
  (action M (unitE e)).restrict (fun m _ =>
    ⟨unitE e • m, by simp [← mul_smul]⟩)

@[simp] theorem arrow_coe (e : E) (m : vspace M (src e)) :
    (arrow M e m : M) = unitE e • (m : M) := rfl

def rad (v : V) : Submodule ℚ (vspace M v) :=
  ⨆ e : {e : E // dst e = v}, (e.property ▸ (arrow M e.val).range)

end ModuleParts

end OMA.P_mo_348209_c2

end
end

/-!
A projective module on specified generator spaces has one copy of a
generator space at its vertex and one copy for each outgoing arrow.
-/

section
open TrivSqZeroExt
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ModuleCat.Algebra BigOperators
noncomputable section

namespace OMA.P_mo_348209_c2

def aLinear {M N : ModuleCat A} (f : M →ₗ[ℚ] N)
    (hv : ∀ v m, f (unitV v • m) = unitV v • f m)
    (he : ∀ e m, f (unitE e • m) = unitE e • f m) : M →ₗ[A] N :=
  { f with
    map_smul' := fun a m => by
      rw [expand a]
      simp [add_smul, Finset.sum_smul, smul_assoc, hv, he] }

section P

variable (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℚ (W v)]

abbrev PRaw := (∀ v, W v) × (∀ e, W (src e))

instance : AddCommGroup (PRaw W) := inferInstanceAs (AddCommGroup (_ × _))

instance : Module A (PRaw W) where
  smul a z := (fun v => a.fst v • z.1 v,
    fun e => a.fst (dst e) • z.2 e + a.snd e • z.1 (src e))
  one_smul z := by
    apply Prod.ext <;> funext i
    · exact one_smul _ _
    · change (1 : ℚ) • z.2 i + (0 : ℚ) • z.1 (src i) = _
      simp
  mul_smul a b z := by
    apply Prod.ext <;> funext i
    · exact mul_smul _ _ _
    · change (a.fst (dst i) * b.fst (dst i)) • z.2 i +
        (a.fst (dst i) * b.snd i + b.fst (src i) * a.snd i) • z.1 (src i) =
        a.fst (dst i) • (b.fst (dst i) • z.2 i + b.snd i • z.1 (src i)) +
          a.snd i • (b.fst (src i) • z.1 (src i))
      simp only [add_smul, smul_add, smul_smul]
      rw [mul_comm (b.fst (src i)) (a.snd i), add_assoc]
  smul_zero a := by
    apply Prod.ext <;> funext i
    · exact smul_zero _
    · change a.fst (dst i) • (0 : W (src i)) + a.snd i • (0 : W (src i)) = _
      simp
  smul_add a x y := by
    apply Prod.ext <;> funext i
    · exact smul_add _ _ _
    · change a.fst (dst i) • (x.2 i + y.2 i) + a.snd i • (x.1 (src i) + y.1 (src i)) =
        (a.fst (dst i) • x.2 i + a.snd i • x.1 (src i)) +
        (a.fst (dst i) • y.2 i + a.snd i • y.1 (src i))
      simp only [smul_add]
      abel
  add_smul a b z := by
    apply Prod.ext <;> funext i
    · exact add_smul _ _ _
    · change (a.fst (dst i) + b.fst (dst i)) • z.2 i + (a.snd i + b.snd i) • z.1 (src i) =
        (a.fst (dst i) • z.2 i + a.snd i • z.1 (src i)) +
        (b.fst (dst i) • z.2 i + b.snd i • z.1 (src i))
      simp only [add_smul]
      abel
  zero_smul z := by
    apply Prod.ext <;> funext i
    · exact zero_smul _ _
    · change (0 : ℚ) • z.2 i + (0 : ℚ) • z.1 (src i) = _
      simp

instance : IsScalarTower ℚ A (PRaw W) where
  smul_assoc q a z := by
    apply Prod.ext <;> funext i
    · exact mul_smul _ _ _
    · change (q * a.fst (dst i)) • z.2 i + (q * a.snd i) • z.1 (src i) =
        q • (a.fst (dst i) • z.2 i + a.snd i • z.1 (src i))
      rw [smul_add, smul_smul, smul_smul]

abbrev PCat := ModuleCat.of A (PRaw W)

@[simp] theorem p_smul_top (a : A) (z : PCat W) (v : V) :
    (a • z).1 v = a.fst v • z.1 v := rfl

@[simp] theorem p_smul_arr (a : A) (z : PCat W) (e : E) :
    (a • z).2 e = a.fst (dst e) • z.2 e + a.snd e • z.1 (src e) := rfl

@[simp] theorem p_qsmul_top (q : ℚ) (z : PCat W) (v : V) :
    (q • z).1 v = q • z.1 v := rfl

@[simp] theorem p_qsmul_arr (q : ℚ) (z : PCat W) (e : E) :
    (q • z).2 e = q • z.2 e := rfl

def gV (v : V) : W v →ₗ[ℚ] PCat W where
  toFun x := (Pi.single v x, 0)
  map_add' x y := by
    apply Prod.ext
    · change Pi.single v (x + y) = Pi.single v x + Pi.single v y
      exact Pi.single_add v x y
    · change 0 = 0 + (0 : ∀ e, W (src e))
      simp
  map_smul' q x := by
    apply Prod.ext <;> funext i
    · change Pi.single v (q • x) i = (q • (show PCat W from (Pi.single v x, 0))).1 i
      rw [p_qsmul_top]
      by_cases h : i = v
      · subst i
        simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne h]
    · change (0 : W (src i)) = (q • (show PCat W from (Pi.single v x, 0))).2 i
      rw [p_qsmul_arr]
      exact (smul_zero q).symm

def gE (e : E) (x : W (src e)) : PCat W := (0, Pi.single e x)

@[simp] theorem gV_top (u v : V) (x : W v) : (gV W v x).1 u = Pi.single v x u := rfl
@[simp] theorem gV_arr (v : V) (x : W v) (e : E) : (gV W v x).2 e = 0 := rfl

@[simp] theorem v_gV (v : V) (x : W v) : unitV v • gV W v x = gV W v x := by
  apply Prod.ext <;> funext i
  · change (Pi.single v 1 : D) i • Pi.single v x i = _
    change (Pi.single v 1 : D) i • Pi.single v x i = Pi.single v x i
    by_cases h : i = v <;> simp_all [Pi.single_eq_of_ne]
  · simp [p_smul_arr (W := W), unitV, gV]

@[simp] theorem e_gV (e : E) (x : W (src e)) : unitE e • gV W (src e) x = gE W e x := by
  apply Prod.ext <;> funext i
  · simp [p_smul_top (W := W), unitE, gE]
  · simp only [p_smul_arr (W := W), unitE, TrivSqZeroExt.fst_inr, Pi.zero_apply, zero_smul, zero_add]
    change (Pi.single e 1 : E → ℚ) i • Pi.single (src e) x (src i) =
      Pi.single (M := fun a : E => W (src a)) e x i
    by_cases h : i = e
    · subst i
      simp
    · simp [Pi.single_eq_of_ne h]

theorem p_expand (z : PCat W) :
    (∑ v, gV W v (z.1 v)) + ∑ e, gE W e (z.2 e) = z := by
  apply Prod.ext
  · change (∑ v, Pi.single v (z.1 v)) + (∑ _ : E, (0 : ∀ v, W v)) = _
    simp [Finset.univ_sum_single]
  · change (∑ _ : V, (0 : ∀ e, W (src e))) + (∑ e, Pi.single e (z.2 e)) = _
    simp [Finset.univ_sum_single]

variable {W}
variable {Y : ModuleCat A}

def pExtend (f : ∀ v, W v →ₗ[ℚ] vspace Y v) : PCat W →ₗ[ℚ] Y where
  toFun z := (∑ v, (f v (z.1 v) : Y)) + ∑ e, unitE e • (f (src e) (z.2 e) : Y)
  map_add' x y := by
    change (∑ v, (f v (x.1 v + y.1 v) : Y)) +
      ∑ e, unitE e • (f (src e) (x.2 e + y.2 e) : Y) = _
    simp only [map_add, Submodule.coe_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' q x := by
    change (∑ v, (f v ((q • x).1 v) : Y)) +
      ∑ e, unitE e • (f (src e) ((q • x).2 e) : Y) = _
    simp only [p_qsmul_top (W := W), p_qsmul_arr (W := W), map_smul, RingHom.id_apply, Submodule.coe_smul,
      smul_comm (unitE _) q, Finset.smul_sum, smul_add]

def pLift (f : ∀ v, W v →ₗ[ℚ] vspace Y v) : PCat W →ₗ[A] Y :=
  { pExtend f with
    map_smul' := fun a z => by
      have hv (v) (z : PCat W) : pExtend f (unitV v • z) = unitV v • pExtend f z := by
        change (∑ w, (f w ((unitV v • z).1 w) : Y)) +
            (∑ e, unitE e • (f (src e) ((unitV v • z).2 e) : Y)) =
          unitV v • ((∑ w, (f w (z.1 w) : Y)) + ∑ e, unitE e • (f (src e) (z.2 e) : Y))
        simp only [smul_add, Finset.smul_sum, p_smul_top (W := W), p_smul_arr (W := W),
          unitV, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, Pi.zero_apply, zero_smul,
          add_zero, map_smul, Submodule.coe_smul]
        congr 1
        · apply Finset.sum_congr rfl
          intro w _
          by_cases h : v = w
          · subst w
            rw [Pi.single_eq_same, one_smul]
            exact (vspace_prop Y v _).symm
          · rw [← unitV.eq_1, va_vspace, if_neg h]
            simp [unitV, Pi.single_eq_of_ne (Ne.symm h)]
        · apply Finset.sum_congr rfl
          intro e _
          rw [← mul_smul, ← unitV.eq_1, va_ea]
          by_cases h : v = dst e
          · simp [unitV, h]
          · simp [unitV, h, Pi.single_eq_of_ne (Ne.symm h)]
      have he (e) (z : PCat W) : pExtend f (unitE e • z) = unitE e • pExtend f z := by
        change (∑ w, (f w ((unitE e • z).1 w) : Y)) +
            (∑ d, unitE d • (f (src d) ((unitE e • z).2 d) : Y)) =
          unitE e • ((∑ w, (f w (z.1 w) : Y)) + ∑ d, unitE d • (f (src d) (z.2 d) : Y))
        simp only [smul_add, Finset.smul_sum, p_smul_top (W := W), p_smul_arr (W := W), unitE,
          TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, Pi.zero_apply, zero_smul, zero_add,
          map_zero, Submodule.coe_zero, Finset.sum_const_zero]
        rw [show (∑ d : E, inr (Pi.single e 1 : E → ℚ) •
          (inr (Pi.single d 1 : E → ℚ) • (f (src d) (z.2 d) : Y))) = 0 by
            simp only [← mul_smul, inr_mul_inr, zero_smul, Finset.sum_const_zero], add_zero]
        rw [Finset.sum_eq_single e, Finset.sum_eq_single (src e)]
        · simp
        · intro w _ hw
          change unitE e • (f w (z.1 w) : Y) = 0
          simpa [hw] using ea_vspace Y e w (f w (z.1 w))
        · simp
        · intro d _ hd
          simp [Pi.single_eq_of_ne hd]
        · simp
      change pExtend f (a • z) = a • pExtend f z
      rw [expand a]
      simp [add_smul, Finset.sum_smul, smul_assoc, hv, he] }

@[simp] theorem pLift_gV (f : ∀ v, W v →ₗ[ℚ] vspace Y v) (v : V) (x : W v) :
    pLift f (gV W v x) = f v x := by
  change (∑ w, (f w (Pi.single v x w) : Y)) + ∑ e : E, unitE e • (f (src e) 0 : Y) = _
  simp only [map_zero, Submodule.coe_zero, smul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [Pi.single_eq_of_ne hw]
  · simp

def pRestrict (f : PCat W →ₗ[A] Y) (v : V) : W v →ₗ[ℚ] vspace Y v :=
  ((f.restrictScalars ℚ).comp (gV W v)).codRestrict _ fun x =>
    ⟨f (gV W v x), by
      change unitV v • f (gV W v x) = f (gV W v x)
      rw [← map_smul, v_gV]⟩

theorem pLift_restrict (f : PCat W →ₗ[A] Y) : pLift (pRestrict f) = f := by
  have h (v : V) (x : W v) : pLift (pRestrict f) (gV W v x) = f (gV W v x) := by rw [pLift_gV]; rfl
  ext z
  rw [← p_expand W z, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun v _ => h v _)
  · exact Finset.sum_congr rfl (fun e _ => by rw [← e_gV, map_smul, map_smul, h])

def pHomEquiv : (PCat W →ₗ[A] Y) ≃ₗ[ℚ] (∀ v, W v →ₗ[ℚ] vspace Y v) where
  toFun := pRestrict
  invFun := pLift
  left_inv := pLift_restrict
  right_inv f := by
    funext v
    apply LinearMap.ext
    intro x
    exact Subtype.ext (pLift_gV f v x)
  map_add' _ _ := rfl
  map_smul' q f := by ext v x; rfl

def mapV {X Y : ModuleCat A} (f : X →ₗ[A] Y) (v : V) :
    vspace X v →ₗ[ℚ] vspace Y v :=
  ((f.restrictScalars ℚ).domRestrict _).codRestrict _ fun x =>
    ⟨f x, by change unitV v • f x = f x; rw [← map_smul, vspace_prop]⟩

theorem mapV_surj {X Y : ModuleCat A} (f : X →ₗ[A] Y) (hf : Function.Surjective f) (v : V) :
    Function.Surjective (mapV f v) := by
  intro y
  obtain ⟨x, hx⟩ := hf y
  refine ⟨part X v x, Subtype.ext ?_⟩
  change f (unitV v • x) = y
  rw [map_smul, hx, vspace_prop]

instance : Module.Projective A (PCat W) := by
  apply Module.Projective.of_lifting_property
  intro X Y _ _ _ _ q f hq
  let X' := ModuleCat.of A X
  let Y' := ModuleCat.of A Y
  change X' →ₗ[A] Y' at q
  change PCat W →ₗ[A] Y' at f
  choose s hs using fun v => (mapV q v).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (mapV_surj q hq v))
  refine ⟨pLift (fun v => (s v).comp (pRestrict f v)), ?_⟩
  apply (pHomEquiv (W := W) (Y := Y')).injective
  ext v x
  change q (pLift (fun v => (s v).comp (pRestrict f v)) (gV W v x)) = f (gV W v x)
  rw [pLift_gV]
  exact congrArg Subtype.val (LinearMap.congr_fun (hs v) (pRestrict f v x))

instance : Projective (PCat W) := (IsProjective.iff_projective _).mp inferInstance

end P

end OMA.P_mo_348209_c2

end
end

/-!
Choose complements of the images of arrows. These give a projective
cover whose kernel is killed by all arrows.
-/

section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ModuleCat.Algebra BigOperators
noncomputable section

namespace OMA.P_mo_348209_c2

abbrev In (v : V) := {e : E // dst e = v}
abbrev Out (v : V) := {e : E // src e = v}

section Cover
variable (M : ModuleCat A)

def arrowAt (v : V) (e : In v) : vspace M (src e) →ₗ[ℚ] vspace M v := by
  obtain ⟨e, he⟩ := e
  subst v
  exact arrow M e

def rmap (v : V) : (∀ e : In v, vspace M (src e)) →ₗ[ℚ] vspace M v :=
  ∑ e : In v, (arrowAt M v e).comp
    (LinearMap.proj e)

theorem rmap_coe (v : V) (z : ∀ e : In v, vspace M (src e)) :
    (rmap M v z : M) = ∑ e : In v, unitE e • (z e : M) := by
  simp only [rmap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨e, he⟩ := e
  subst v
  rfl

abbrev RSub (v : V) := (rmap M v).range

theorem arrow_kill (e : E) (v : V) (x : RSub M v) : unitE e • (x : M) = 0 := by
  obtain ⟨z, hz⟩ := x.property
  rw [← show (rmap M v z : M) = (x : M) from congrArg Subtype.val hz, rmap_coe]
  simp only [Finset.smul_sum, ← mul_smul, ea_ea, zero_smul, Finset.sum_const_zero]

theorem arrow_mem_rad (e : E) (x : vspace M (src e)) : arrow M e x ∈ RSub M (dst e) := by
  refine ⟨Pi.single (⟨e, rfl⟩ : In (dst e)) x, Subtype.ext ?_⟩
  rw [rmap_coe, Finset.sum_eq_single (⟨e, rfl⟩ : In (dst e))]
  · simp
  · intro e' _ hn
    rw [Pi.single_eq_of_ne hn, Submodule.coe_zero, smul_zero]
  · simp

def TSub (v : V) : Submodule ℚ (vspace M v) := (Submodule.exists_isCompl (RSub M v)).choose

theorem tr_compl (v : V) : IsCompl (RSub M v) (TSub M v) :=
  (Submodule.exists_isCompl (RSub M v)).choose_spec

def cover : PCat (fun v => TSub M v) →ₗ[A] M :=
  pLift (fun v => (TSub M v).subtype)

theorem cover_apply (z : PCat (fun v => TSub M v)) :
    cover M z = (∑ v : V, ((z.1 v : vspace M v) : M)) +
      ∑ e : E, unitE e • ((z.2 e : vspace M (src e)) : M) := rfl

theorem cover_at (v : V) (z : PCat (fun v => TSub M v)) :
    unitV v • cover M z = ((z.1 v : vspace M v) : M) +
      (rmap M v (fun e => (z.2 e : vspace M (src e))) : M) := by
  classical
  rw [cover_apply, smul_add, Finset.smul_sum, Finset.smul_sum, rmap_coe,
    Finset.sum_eq_single v]
  · congr 1
    · exact vspace_prop M v _
    · rw [← Finset.sum_subtype (p := fun e : E => dst e = v)
        (s := Finset.univ.filter (fun e : E => dst e = v))
        (f := fun e => unitE e • ((z.2 e : vspace M (src e)) : M)) (by simp)]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      rw [← mul_smul, va_ea]
      by_cases h : dst e = v
      · simp [h]
      · simp [h, Ne.symm h]
  · intro u _ h
    rw [va_vspace, if_neg (Ne.symm h)]
  · simp

theorem cover_surj : Function.Surjective (cover M) := by
  classical
  intro m
  have hdec (v) (x : vspace M v) :
      ∃ r : RSub M v, ∃ t : TSub M v, (r : vspace M v) + t = x := by
    have htop := (tr_compl M v).sup_eq_top
    have hx : x ∈ RSub M v ⊔ TSub M v := by simp [htop]
    obtain ⟨r, hr, t, ht, hx⟩ := Submodule.mem_sup.mp hx
    exact ⟨⟨r, hr⟩, ⟨t, ht⟩, hx⟩
  choose r t hrt using fun v => hdec v (part M v m)
  choose z hz using fun v => (r v).property
  choose r' t' hrt' using fun e : E => hdec (src e) (z (dst e) ⟨e, rfl⟩)
  let p : PCat (fun v => TSub M v) := (t, t')
  refine ⟨p, ?_⟩
  rw [← part_sum M (cover M p), ← part_sum M m]
  apply Finset.sum_congr rfl
  intro v _
  change unitV v • cover M p = _
  rw [cover_at, rmap_coe, ← hrt v, ← hz v]
  change ((t v : vspace M v) : M) + _ =
    ((rmap M v (z v) + (t v : vspace M v) : vspace M v) : M)
  rw [Submodule.coe_add, rmap_coe, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨e, he⟩ := e
  subst v
  rw [← hrt' e, Submodule.coe_add, smul_add, arrow_kill, zero_add]

def K : ModuleCat A := ModuleCat.of A (LinearMap.ker (cover M))

theorem ker_top_zero (z : K M) (v : V) : (z.val.1 v : TSub M v) = 0 := by
  have hz := z.property
  change cover M z.val = 0 at hz
  have ht : (z.val.1 v : vspace M v) = -(rmap M v (fun e =>
      (z.val.2 e : vspace M (src e)))) := by
    apply Subtype.ext
    apply eq_neg_of_add_eq_zero_left
    simpa only [← cover_at, hz, smul_zero] using
      (show ((z.val.1 v : vspace M v) : M) +
        (rmap M v (fun e => (z.val.2 e : vspace M (src e))) : M) = 0 by
          rw [← cover_at, hz, smul_zero])
  apply Subtype.ext
  apply (Submodule.disjoint_def.mp (tr_compl M v).disjoint) _ _ (z.val.1 v).property
  rw [ht]
  exact (RSub M v).neg_mem ⟨_, rfl⟩

theorem ker_arrow_zero (e : E) (z : K M) : unitE e • z = 0 := by
  apply Subtype.ext
  apply Prod.ext <;> funext i
  · change (0 : ℚ) • z.val.1 i = 0
    exact zero_smul _ _
  · change (0 : ℚ) • z.val.2 i + (Pi.single e 1 : J) i • z.val.1 (src i) = 0
    rw [ker_top_zero, smul_zero, zero_smul, add_zero]

def covSES : ShortComplex (ModuleCat A) :=
  ShortComplex.mk (ModuleCat.ofHom (X := K M) (Y := PCat (fun v => TSub M v)) (LinearMap.ker (cover M)).subtype)
    (ModuleCat.ofHom (cover M)) (by ext x; exact (show (cover M) x.val = 0 from x.property))

theorem covExact : (covSES M).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (by
    intro z
    exact ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.property⟩)
  mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (cover_surj M)

end Cover
end OMA.P_mo_348209_c2

end
end

/-!
Projective covers shift positive Ext and give a recurrence for the
alternating dimension sum. The kernel loses the lowest vertices.
-/

section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ModuleCat.Algebra BigOperators
noncomputable section

namespace OMA.P_mo_348209_c2

abbrev dV (X : ModuleCat A) (v : V) := Module.finrank ℚ (vspace X v)
abbrev dn (X Y : ModuleCat A) (i : ℕ) := Module.finrank ℚ (Ext X Y i)

def chi (X Y : ModuleCat A) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (dn X Y i : ℤ)

def preL {X Y Z : ModuleCat A} {a b c : ℕ} (α : Ext X Y a) (h : a + b = c) :
    Ext Y Z b →ₗ[ℚ] Ext X Z c where
  toFun x := α.comp x h
  map_add' x y := by simp
  map_smul' q x := by simp

@[simp] theorem preL_apply {X Y Z : ModuleCat A} {a b c : ℕ} (α : Ext X Y a)
    (h : a + b = c) (x : Ext Y Z b) : preL α h x = α.comp x h := rfl

def shift (M Y : ModuleCat A) (i : ℕ) : Ext (K M) Y i →ₗ[ℚ] Ext M Y (i+1) :=
  preL (covExact M).extClass (add_comm 1 i)

theorem shift_surj (M Y : ModuleCat A) (i : ℕ) : Function.Surjective (shift M Y i) := by
  intro x
  letI : Projective (covSES M).X₂ := inferInstanceAs (Projective (PCat _))
  exact Ext.contravariant_sequence_exact₃ (covExact M) Y x (Ext.eq_zero_of_projective _)
    (add_comm 1 i)

theorem shift_inj (M Y : ModuleCat A) (i : ℕ) (hi : 0 < i) :
    Function.Injective (shift M Y i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  letI : Projective (covSES M).X₂ := inferInstanceAs (Projective (PCat _))
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ (covExact M) Y x (add_comm 1 i) hx
  cases i with
  | zero => omega
  | succ i =>
      have hy := Ext.eq_zero_of_projective (P := (covSES M).X₂) y
      simp [hy]
      rfl

def shiftEquiv (M Y : ModuleCat A) (i : ℕ) (hi : 0 < i) :
    Ext (K M) Y i ≃ₗ[ℚ] Ext M Y (i+1) :=
  LinearEquiv.ofBijective (shift M Y i) ⟨shift_inj M Y i hi, shift_surj M Y i⟩

def h0 (X Y : ModuleCat A) : Ext X Y 0 ≃ₗ[ℚ] (X →ₗ[A] Y) :=
  Ext.linearEquiv₀.trans (ModuleCat.homAddEquiv.toLinearEquiv (by intro q f; rfl))

instance homFinite (X Y : ModuleCat A) [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y] :
    FiniteDimensional ℚ (X →ₗ[A] Y) := by
  let f : (X →ₗ[A] Y) →ₗ[ℚ] (X →ₗ[ℚ] Y) :=
    { toFun := fun g => g.restrictScalars ℚ
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective f (fun a b h => LinearMap.ext fun x =>
    LinearMap.congr_fun h x)

instance kerFinite (M : ModuleCat A) [FiniteDimensional ℚ M] : FiniteDimensional ℚ (K M) := by
  let f : K M →ₗ[ℚ] (∀ v, TSub M v) × (∀ e, TSub M (src e)) :=
    { toFun := Subtype.val
      map_add' _ _ := rfl
      map_smul' q z := by
        apply Prod.ext <;> funext i
        · rfl
        · change ((algebraMap ℚ A q) • z.val).2 i = q • z.val.2 i
          change q • z.val.2 i + (0 : ℚ) • z.val.1 (src i) = _
          simp }
  exact FiniteDimensional.of_injective f Subtype.val_injective

theorem extFinite (i : ℕ) (X Y : ModuleCat A) [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y] :
    FiniteDimensional ℚ (Ext X Y i) := by
  induction i generalizing X with
  | zero => exact (h0 X Y).symm.finiteDimensional
  | succ i ih =>
      letI := ih (K X)
      exact FiniteDimensional.of_surjective (shift X Y i) (shift_surj X Y i)

theorem shortEuler (M Y : ModuleCat A) [FiniteDimensional ℚ M] [FiniteDimensional ℚ Y] :
    (dn M Y 0 : ℤ) - dn M Y 1 = dn (PCat (fun v => TSub M v)) Y 0 - dn (K M) Y 0 := by
  letI := extFinite 0 M Y
  letI := extFinite 0 (K M) Y
  let P := PCat (fun v => TSub M v)
  let ep : Ext P Y 0 ≃ₗ[ℚ] (∀ v, TSub M v →ₗ[ℚ] vspace Y v) :=
    (h0 P Y).trans (pHomEquiv (Y := Y))
  letI : FiniteDimensional ℚ (Ext P Y 0) := ep.symm.finiteDimensional
  letI := extFinite 1 M Y
  let f : Ext M Y 0 →ₗ[ℚ] Ext P Y 0 :=
    preL (Ext.mk₀ (covSES M).g) (zero_add 0)
  let g : Ext P Y 0 →ₗ[ℚ] Ext (K M) Y 0 :=
    preL (Ext.mk₀ (covSES M).f) (zero_add 0)
  letI := (covExact M).epi_g
  have hf : Function.Injective f :=
    Ext.precomp_mk₀_injective_of_epi Y (covSES M).g
  have hfg : Function.Exact f g :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (Ext.contravariant_sequence_exact₂' (covExact M) Y 0)
  have hgδ : Function.Exact g (shift M Y 0) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.contravariant_sequence_exact₁' (covExact M) Y 0 1 (add_comm 1 0))
  have hP := g.finrank_range_add_finrank_ker
  rw [hfg.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf] at hP
  have hK := (shift M Y 0).finrank_range_add_finrank_ker
  rw [hgδ.linearMap_ker_eq, LinearMap.range_eq_top.mpr (shift_surj M Y 0),
    finrank_top] at hK
  change Module.finrank ℚ (LinearMap.range g) + dn M Y 0 = dn (PCat _) Y 0 at hP
  change dn M Y 1 + Module.finrank ℚ (LinearMap.range g) = dn (K M) Y 0 at hK
  omega

theorem chi_shift (M Y : ModuleCat A) (n : ℕ) [FiniteDimensional ℚ M] [FiniteDimensional ℚ Y] :
    chi M Y (n+1) = (dn (PCat (fun v => TSub M v)) Y 0 : ℤ) - chi (K M) Y n := by
  simp only [chi, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, pow_one, Nat.zero_add, pow_succ, mul_assoc]
  have hs : ∀ i : ℕ, dn M Y (i + 1 + 1) = dn (K M) Y (i + 1) :=
    fun i => (shiftEquiv M Y (i+1) (by omega)).finrank_eq.symm
  simp only [hs]
  simp only [neg_one_mul, mul_neg, Finset.sum_neg_distrib]
  have := shortEuler M Y
  linarith

def Absent (M : ModuleCat A) (i : ℕ) : Prop :=
  ∀ v : V, v.val+i < 7 → ∀ x : M, unitV v • x = 0

theorem edge_increasing (e : E) : (src e).val < (dst e).val := by
  fin_cases e <;> decide

theorem absent_ker {M : ModuleCat A} {i : ℕ} (h : Absent M (i+1)) : Absent (K M) i := by
  intro v hv z
  apply Subtype.ext
  apply Prod.ext <;> funext j
  · change (Pi.single v 1 : D) j • z.val.1 j = 0
    rw [ker_top_zero, smul_zero]
  · change (Pi.single v 1 : D) (dst j) • z.val.2 j + (0 : ℚ) • z.val.1 (src j) = 0
    rw [zero_smul, add_zero]
    by_cases hj : dst j = v
    · have hj' : (src j).val+(i+1) < 7 := by have hh := edge_increasing j; rw [hj] at hh; omega
      have hz := vspace_prop M (src j) (z.val.2 j)
      rw [h _ hj'] at hz
      have hz' : z.val.2 j = 0 := Subtype.ext (Subtype.ext hz.symm)
      simp [hz']
    · simp [Pi.single_eq_of_ne hj]

theorem absent_zero {M : ModuleCat A} (h : Absent M 0) : Subsingleton M := by
  refine ⟨fun x y => ?_⟩
  have hz (z : M) : z = 0 := by
    rw [← part_sum M z]
    exact Finset.sum_eq_zero (fun v _ => h v (by omega) z)
  rw [hz x, hz y]

theorem pd_of_absent (i : ℕ) (M : ModuleCat.{0} A) (h : Absent M i) :
    HasProjectiveDimensionLT M (i+1) := by
  induction i generalizing M with
  | zero =>
      letI := absent_zero h
      letI : Projective M := (ModuleCat.isZero_iff_subsingleton.mpr inferInstance).projective
      infer_instance
  | succ i ih =>
      letI : Projective (covSES M).X₂ := inferInstanceAs (Projective (PCat _))
      exact (covExact M).hasProjectiveDimensionLT_X₃ (i+1) (ih (K M) (absent_ker h))
        (hasProjectiveDimensionLT_of_ge _ 1 _ (by omega))

theorem pd_A (M : ModuleCat.{0} A) : projectiveDimension M ≤ (7 : ℕ) := by
  rw [projectiveDimension_le_iff]
  exact pd_of_absent 7 M (fun v hv => by omega)

end OMA.P_mo_348209_c2

end
end

/-!
Solve the recurrence using the dimensions at the vertices.
-/

section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ModuleCat.Algebra BigOperators
noncomputable section

namespace OMA.P_mo_348209_c2

section Rank
variable (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℚ (W v)]

def pvCoord (v : V) : vspace (PCat W) v →ₗ[ℚ] W v × (∀ e : In v, W (src e)) where
  toFun x := (x.val.1 v, fun e => x.val.2 e)
  map_add' _ _ := rfl
  map_smul' q x := by
    apply Prod.ext
    · rfl
    · funext e
      change q • x.val.2 e + (0 : ℚ) • x.val.1 (src e) = q • x.val.2 e
      simp

theorem pvCoord_bij (v : V) : Function.Bijective (pvCoord W v) := by
  classical
  constructor
  · intro x y h
    have ht := congrArg Prod.fst h
    have ha (e : In v) := congrFun (congrArg Prod.snd h) e
    have hx := vspace_prop (PCat W) v x
    have hy := vspace_prop (PCat W) v y
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · by_cases hi : i = v
      · subst i; simpa [pvCoord] using ht
      · have h1 := congrFun (congrArg Prod.fst hx) i
        have h2 := congrFun (congrArg Prod.fst hy) i
        change (Pi.single v 1 : D) i • x.val.1 i = _ at h1
        change (Pi.single v 1 : D) i • y.val.1 i = _ at h2
        rw [Pi.single_eq_of_ne hi, zero_smul] at h1 h2
        exact h1.symm.trans h2
    · by_cases hi : dst i = v
      · simpa [pvCoord] using ha ⟨i, hi⟩
      · have h1 := congrFun (congrArg Prod.snd hx) i
        have h2 := congrFun (congrArg Prod.snd hy) i
        change (Pi.single v 1 : D) (dst i) • x.val.2 i + (0 : ℚ) • x.val.1 (src i) = _ at h1
        change (Pi.single v 1 : D) (dst i) • y.val.2 i + (0 : ℚ) • y.val.1 (src i) = _ at h2
        simp [Pi.single_eq_of_ne hi] at h1 h2
        exact h1.symm.trans h2
  · rintro ⟨x, y⟩
    let z : PCat W := (Pi.single v x, fun e => if h : dst e = v then y ⟨e, h⟩ else 0)
    refine ⟨part (PCat W) v z, Prod.ext ?_ ?_⟩
    · dsimp [pvCoord, part, z]
      change (Pi.single v 1 : D) v • Pi.single v x v = _
      simp
    · funext e
      dsimp [pvCoord, part, z]
      change (Pi.single v 1 : D) (dst e) • (if h : dst e = v then y ⟨e,h⟩ else 0) +
        (0 : ℚ) • Pi.single v x (src e) = y e
      simp [e.property]

theorem pv_rank [∀ v, FiniteDimensional ℚ (W v)] (v : V) :
    dV (PCat W) v = Module.finrank ℚ (W v) + ∑ e : In v, Module.finrank ℚ (W (src e)) := by
  unfold dV
  rw [(LinearEquiv.ofBijective (pvCoord W v) (pvCoord_bij W v)).finrank_eq,
    Module.finrank_prod, Module.finrank_pi_fintype]

theorem pHom_rank [∀ v, FiniteDimensional ℚ (W v)] (Y : ModuleCat A) [FiniteDimensional ℚ Y] :
    dn (PCat W) Y 0 = ∑ v, Module.finrank ℚ (W v) * dV Y v := by
  unfold dn
  rw [(h0 (PCat W) Y).finrank_eq, (pHomEquiv (W := W) (Y := Y)).finrank_eq,
    Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro v _
  exact Module.finrank_linearMap ℚ ℚ _ _

end Rank

section KernelRank
variable (M : ModuleCat A) (v : V)
abbrev PK := PCat (fun w => TSub M w)

def mapK : vspace (K M) v →ₗ[ℚ] vspace (PK M) v :=
  mapV (X := K M) (Y := PK M) (LinearMap.ker (cover M)).subtype v

theorem mapK_inj : Function.Injective (mapK M v) :=
  fun x y h => by
    have hx := congrArg (fun z : vspace (PK M) v => z.val) h
    exact Subtype.ext (Subtype.ext hx)

theorem cover_exact_v : Function.Exact (mapK M v) (mapV (cover M) v) := by
  intro x
  constructor
  · intro hx
    have hx' : cover M (x : PK M) = 0 := congrArg Subtype.val hx
    let z : K M := ⟨x, hx'⟩
    refine ⟨part (K M) v z, Subtype.ext ?_⟩
    exact vspace_prop (PK M) v x
  · rintro ⟨z, rfl⟩
    exact Subtype.ext z.val.property

theorem ker_rank [FiniteDimensional ℚ M] :
    dV (K M) v + dV M v = dV (PK M) v := by
  let h : vspace (PK M) v →ₗ[ℚ] vspace M v := mapV (cover M) v
  have hsurj : Function.Surjective h := mapV_surj (cover M) (cover_surj M) v
  letI : FiniteDimensional ℚ (vspace (PK M) v) :=
    FiniteDimensional.of_injective (pvCoord (fun v => TSub M v) v)
      (pvCoord_bij (fun v => TSub M v) v).1
  have hh := h.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, (cover_exact_v M v).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (mapK_inj M v)] at hh
  exact (Nat.add_comm _ _).trans hh

end KernelRank

def weight (y : V → ℤ) : V → ℤ := ![
  y 0 - y 6 - y 1 + y 2 + y 3 - y 4,
  y 1 - y 2 - y 3 + y 4,
  y 2 - y 5 + y 6,
  y 3 - y 4 + y 5 - y 6,
  y 4 - y 5 + y 6,
  y 5 - y 6,
  y 6]

theorem weight_sum (y : V → ℤ) (v : V) :
    weight y v + (∑ e : E, if src e = v then weight y (dst e) else 0) = y v := by
  fin_cases v <;> simp [Fin.sum_univ_succ, src, dst, weight] <;> ring

def pairing (x y : V → ℤ) : ℤ := ∑ v, x v * weight y v

theorem pairing_proj (t y : V → ℤ) :
    pairing (fun v => t v + ∑ e : In v, t (src e)) y = ∑ v, t v * y v := by
  classical
  unfold pairing
  have h (v : V) :
      (∑ e : In v, t (src e)) = ∑ e : E, if dst e = v then t (src e) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (s := Finset.univ.filter fun e : E => dst e = v)
      (p := fun e : E => dst e = v) (f := fun e => t (src e)) (by simp)).symm
  simp_rw [h, ← weight_sum y]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [Finset.sum_ite_eq]
  simp

theorem chi_pair (i : ℕ) (X Y : ModuleCat A) [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]
    (ha : Absent X i) : chi X Y i = pairing (fun v => dV X v) (fun v => dV Y v) := by
  induction i generalizing X with
  | zero =>
      haveI := absent_zero ha
      haveI : Subsingleton (X →ₗ[A] Y) := ⟨fun a b => LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      haveI : Subsingleton (Ext X Y 0) := (h0 X Y).toEquiv.subsingleton_congr.mpr inferInstance
      simp [chi, pairing, Module.finrank_zero_of_subsingleton]
  | succ i ih =>
      rw [chi_shift, ih (K X) (absent_ker ha), pHom_rank]
      have hp : pairing (fun v => dV (PK X) v) (fun v => dV Y v) =
          ∑ v, (Module.finrank ℚ (TSub X v) : ℤ) * dV Y v := by
        simp only [pv_rank, Nat.cast_add, Nat.cast_sum]
        exact pairing_proj _ _
      simp only [Nat.cast_sum, Nat.cast_mul]
      rw [← hp]
      unfold pairing
      rw [show (∑ v, (dV (PK X) v : ℤ) * weight (fun v => dV Y v) v) =
          (∑ v, (dV (K X) v : ℤ) * weight (fun v => dV Y v) v) +
          ∑ v, (dV X v : ℤ) * weight (fun v => dV Y v) v by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        rw [← add_mul, ← Nat.cast_add, ker_rank]]
      abel

end OMA.P_mo_348209_c2

end
end

/-!
An oriented path with four vertices admits a projection onto a
nonzero interval whenever a vertex space is nonzero.
-/

section
open Classical
noncomputable section

namespace OMA.P_mo_348209_c2

section Vector
variable {U W : Type} [AddCommGroup U] [AddCommGroup W] [Module ℚ U] [Module ℚ W]

theorem separating (S : Submodule ℚ U) (u : U) (hu : u ∉ S) :
    ∃ f : Module.Dual ℚ U, f u = 1 ∧ ∀ x ∈ S, f x = 0 := by
  obtain ⟨f, hf, hz⟩ := S.exists_dual_map_eq_bot_of_notMem hu inferInstance
  refine ⟨(f u)⁻¹ • f, inv_mul_cancel₀ hf, fun x hx => ?_⟩
  have hfx : f x = 0 := by
    have : f x ∈ S.map f := Submodule.mem_map_of_mem hx
    rwa [hz, Submodule.mem_bot] at this
  simp [hfx]

theorem form_one (u : U) (hu : u ≠ 0) : ∃ f : Module.Dual ℚ U, f u = 1 := by
  obtain ⟨f, hf, _⟩ := separating ⊥ u (by simpa)
  exact ⟨f, hf⟩

theorem form_factor (f : U →ₗ[ℚ] W) (r : Module.Dual ℚ U) (h : f.ker ≤ r.ker) :
    ∃ s : Module.Dual ℚ W, s.comp f = r := by
  let rr := f.ker.liftQ r h
  let q := rr.comp f.quotKerEquivRange.symm.toLinearMap
  let p := f.range.projectionOnto _ (Submodule.exists_isCompl f.range).choose_spec
  refine ⟨q.comp p, LinearMap.ext fun x => ?_⟩
  change rr (f.quotKerEquivRange.symm (p (f x))) = r x
  rw [show p (f x) = f.rangeRestrict x from
    Submodule.projectionOnto_apply_left _ (f.rangeRestrict x)]
  rw [show f.rangeRestrict x = f.quotKerEquivRange (f.ker.mkQ x) from rfl]
  exact congrArg rr (f.quotKerEquivRange.symm_apply_apply _)

def pin (u : U) (l : Module.Dual ℚ U) : U →ₗ[ℚ] U := l.smulRight u

@[simp] theorem pin_apply (u : U) (l : Module.Dual ℚ U) (x : U) : pin u l x = l x • u := rfl

theorem pin_idem (u : U) (l : Module.Dual ℚ U) (h : u ≠ 0 → l u = 1) (x : U) :
    pin u l (pin u l x) = pin u l x := by
  by_cases hu : u = 0
  · simp [hu]
  · simp [h hu]

theorem pin_finrank [FiniteDimensional ℚ U] {u : U} {l : Module.Dual ℚ U}
    (h : ∀ x, pin u l x = x) : Module.finrank ℚ U = if u = 0 then 0 else 1 := by
  classical
  by_cases hu : u = 0
  · subst u
    haveI : Subsingleton U := ⟨fun x y =>
      (by simpa using (h x).symm : x = 0).trans (by simpa using h y)⟩
    simp [Module.finrank_zero_of_subsingleton]
  · rw [if_neg hu]
    have ht : Submodule.span ℚ {u} = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro x
      rw [← h x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    rw [← finrank_top (R := ℚ) (M := U), ← ht]
    exact finrank_span_singleton hu

end Vector

section Line
variable {L X Y R : Type}
  [AddCommGroup L] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup R]
  [Module ℚ L] [Module ℚ X] [Module ℚ Y] [Module ℚ R]
  (f : X →ₗ[ℚ] L) (g : X →ₗ[ℚ] Y) (h : R →ₗ[ℚ] Y)

structure LinePin where
  l : L
  x : X
  y : Y
  r : R
  fl : Module.Dual ℚ L
  fx : Module.Dual ℚ X
  fy : Module.Dual ℚ Y
  fr : Module.Dual ℚ R
  nl : l ≠ 0 → fl l = 1
  nx : x ≠ 0 → fx x = 1
  ny : y ≠ 0 → fy y = 1
  nr : r ≠ 0 → fr r = 1
  cf : ∀ z, f (pin x fx z) = pin l fl (f z)
  cg : ∀ z, g (pin x fx z) = pin y fy (g z)
  ch : ∀ z, h (pin r fr z) = pin y fy (h z)
  af : l ≠ 0 → x ≠ 0 → f x = l
  ag : x ≠ 0 → y ≠ 0 → g x = y
  ah : y ≠ 0 → r ≠ 0 → h r = y
  nonzero : l ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ r ≠ 0
  gap₁ : l ≠ 0 → (y ≠ 0 ∨ r ≠ 0) → x ≠ 0
  gap₂ : (l ≠ 0 ∨ x ≠ 0) → r ≠ 0 → y ≠ 0

theorem LinePin.count (p : LinePin f g h) :
    let a : ℤ := if p.l = 0 then 0 else 1
    let b : ℤ := if p.x = 0 then 0 else 1
    let c : ℤ := if p.y = 0 then 0 else 1
    let d : ℤ := if p.r = 0 then 0 else 1
    a+b+c+d-a*b-b*c-c*d = 1 := by
  classical
  dsimp
  have := p.nonzero
  have := p.gap₁
  have := p.gap₂
  split_ifs <;> norm_num at * <;> tauto

theorem LinePin.scales (p : LinePin f g h) (a b c d : ℚ)
    (h₁ : p.l ≠ 0 → p.x ≠ 0 → a = b)
    (h₂ : p.x ≠ 0 → p.y ≠ 0 → b = c)
    (h₃ : p.y ≠ 0 → p.r ≠ 0 → c = d) :
    ∃ t : ℚ, (p.l ≠ 0 → a = t) ∧ (p.x ≠ 0 → b = t) ∧
      (p.y ≠ 0 → c = t) ∧ (p.r ≠ 0 → d = t) := by
  by_cases hx : p.x = 0
  · by_cases hy : p.y = 0
    · by_cases hl : p.l = 0
      · exact ⟨d, by simp [hl, hx, hy]⟩
      · exact ⟨a, by simp [hx, hy]; exact fun hr => False.elim ((p.gap₂ (Or.inl hl) hr) hy)⟩
    · refine ⟨c, ?_, by simp [hx], by simp, fun hr => (h₃ hy hr).symm⟩
      intro hl
      exact False.elim ((p.gap₁ hl (Or.inl hy)) hx)
  · refine ⟨b, (fun hl => h₁ hl hx), by simp, (fun hy => (h₂ hx hy).symm), ?_⟩
    intro hr
    have hy := p.gap₂ (Or.inr hx) hr
    exact ((h₂ hx hy).trans (h₃ hy hr)).symm

theorem pickMiddle (hg : g ≠ 0) :
    ∃ x : X, g x ≠ 0 ∧
      ∃ r : Module.Dual ℚ Y, r (g x) = 1 ∧
        (f x = 0 ∨ f.ker ≤ (r.comp g).ker) ∧
        (g x ∈ h.range ∨ h.range ≤ r.ker) := by
  let B := f.ker.map g
  let H := h.range
  by_cases b : B = ⊥
  · by_cases s : g.range ⊓ H = ⊥
    · obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
        by_contra! hh
        exact hg (LinearMap.ext hh)
      have hxH : g x ∉ H := by
        intro hh
        have hh' : g x ∈ g.range ⊓ H := ⟨⟨x,rfl⟩, hh⟩
        rw [s, Submodule.mem_bot] at hh'
        exact hx hh'
      obtain ⟨r, hr, hz⟩ := separating H (g x) hxH
      refine ⟨x, hx, r, hr, Or.inr ?_, Or.inr hz⟩
      intro w hw
      have hw' : g w ∈ B := Submodule.mem_map_of_mem hw
      rw [b, Submodule.mem_bot] at hw'
      simp [hw']
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s
      obtain ⟨x, rfl⟩ := hy.1
      obtain ⟨r, hr⟩ := form_one (g x) hy0
      refine ⟨x, hy0, r, hr, Or.inr ?_, Or.inl hy.2⟩
      intro w hw
      have hw' : g w ∈ B := Submodule.mem_map_of_mem hw
      rw [b, Submodule.mem_bot] at hw'
      simp [hw']
  · by_cases s : B ⊓ H = ⊥
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
      have hyH : y ∉ H := by
        intro hh
        have hh' : y ∈ B ⊓ H := ⟨hy, hh⟩
        rw [s, Submodule.mem_bot] at hh'
        exact hy0 hh'
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨r, hr, hz⟩ := separating H (g x) hyH
      exact ⟨x, hy0, r, hr, Or.inl hx, Or.inr hz⟩
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s
      obtain ⟨x, hx, rfl⟩ := hy.1
      obtain ⟨r, hr⟩ := form_one (g x) hy0
      exact ⟨x, hy0, r, hr, Or.inl hx, Or.inl hy.2⟩

theorem lineMiddle (hg : g ≠ 0) : Nonempty (LinePin f g h) := by
  obtain ⟨x, hx, η, η1, hl, hr⟩ := pickMiddle f g h hg
  have hx0 : x ≠ 0 := fun hx0 => hx (by simp [hx0])
  obtain ⟨α, hα, hα1⟩ : ∃ α : Module.Dual ℚ L,
      (∀ z, (η (g z)) • f x = α (f z) • f x) ∧ (f x ≠ 0 → α (f x) = 1) := by
    rcases hl with hl | hl
    · exact ⟨0, by simp [hl], by simp [hl]⟩
    · obtain ⟨α, ha⟩ := form_factor f (η.comp g) hl
      have ha' (z) : α (f z) = η (g z) := LinearMap.congr_fun ha z
      exact ⟨α, fun z => by rw [ha'], fun _ => (ha' x).trans η1⟩
  obtain ⟨r, β, hb, hb1, hhr⟩ : ∃ (r : R) (β : Module.Dual ℚ R),
      (∀ z, β z • h r = η (h z) • g x) ∧ (r ≠ 0 → β r = 1) ∧ (r ≠ 0 → h r = g x) := by
    rcases hr with ⟨r, hr⟩ | hh
    · exact ⟨r, η.comp h, fun z => by rw [hr]; rfl,
        fun _ => by change η (h r) = 1; rw [hr, η1], fun _ => hr⟩
    · exact ⟨0, 0, fun z => by have hh' : η (h z) = 0 := hh ⟨z,rfl⟩; simp [hh'],
        by simp, by simp⟩
  refine ⟨⟨f x, x, g x, r, α, η.comp g, η, β, hα1, fun _ => η1, fun _ => η1, hb1,
    ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ => hhr,
    Or.inr (Or.inl hx0), fun _ _ => hx0, fun _ _ => hx⟩⟩
  · intro z
    simpa using hα z
  · intro z
    simp
  · intro z
    simpa using hb z

theorem lineLeft (hf : f ≠ 0) (hg : g = 0) : Nonempty (LinePin f g h) := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hh
    exact hf (LinearMap.ext hh)
  have hx' : x ≠ 0 := fun e => hx (by simp [e])
  obtain ⟨α, ha⟩ := form_one (f x) hx
  exact ⟨⟨f x, x, 0, 0, α, α.comp f, 0, 0, fun _ => ha, fun _ => ha,
    by simp, by simp, by simp, by simp [hg], by simp, by simp, by simp, by simp,
    Or.inl hx, fun _ _ => hx', by simp⟩⟩

theorem lineRight (hh : h ≠ 0) (hg : g = 0) : Nonempty (LinePin f g h) := by
  obtain ⟨r, hr⟩ : ∃ r, h r ≠ 0 := by
    by_contra! hh'
    exact hh (LinearMap.ext hh')
  obtain ⟨η, he⟩ := form_one (h r) hr
  exact ⟨⟨0, 0, h r, r, 0, 0, η, η.comp h, by simp, by simp, fun _ => he,
    fun _ => he, by simp, by simp [hg], by simp, by simp, by simp, by simp,
    Or.inr (Or.inr (Or.inl hr)), by simp, fun _ _ => hr⟩⟩

theorem linePin_exists
    (hn : (∃ l : L, l ≠ 0) ∨ (∃ x : X, x ≠ 0) ∨ (∃ y : Y, y ≠ 0) ∨ (∃ r : R, r ≠ 0)) :
    Nonempty (LinePin f g h) := by
  by_cases hg : g = 0
  · by_cases hf : f = 0
    · by_cases hh : h = 0
      · subst f
        subst g
        subst h
        rcases hn with ⟨l, hl⟩ | ⟨x, hx⟩ | ⟨y, hy⟩ | ⟨r, hr⟩
        · obtain ⟨α, ha⟩ := form_one l hl
          exact ⟨⟨l, 0, 0, 0, α, 0, 0, 0, fun _ => ha, by simp, by simp, by simp,
            by simp, by simp, by simp, by simp, by simp, by simp, Or.inl hl, by simp, by simp⟩⟩
        · obtain ⟨ξ, hx1⟩ := form_one x hx
          exact ⟨⟨0, x, 0, 0, 0, ξ, 0, 0, by simp, fun _ => hx1, by simp, by simp,
            by simp, by simp, by simp, by simp, by simp, by simp, Or.inr (Or.inl hx), by simp, by simp⟩⟩
        · obtain ⟨η, hy1⟩ := form_one y hy
          exact ⟨⟨0, 0, y, 0, 0, 0, η, 0, by simp, by simp, fun _ => hy1, by simp,
            by simp, by simp, by simp, by simp, by simp, by simp, Or.inr (Or.inr (Or.inl hy)), by simp, by simp⟩⟩
        · obtain ⟨β, hb⟩ := form_one r hr
          exact ⟨⟨0, 0, 0, r, 0, 0, 0, β, by simp, by simp, by simp, fun _ => hb,
            by simp, by simp, by simp, by simp, by simp, by simp, Or.inr (Or.inr (Or.inr hr)), by simp, by simp⟩⟩
      · exact lineRight f g h hh hg
    · exact lineLeft f g h hf hg
  · exact lineMiddle f g h hg

end Line
end OMA.P_mo_348209_c2

end
end

/-!
Split each vertex space into its incoming arrow images and a
complement. Arrows act from complements to image spaces.
-/

section
open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra BigOperators
noncomputable section

namespace OMA.P_mo_348209_c2

abbrev Point := V ⊕ V
def vertex : Point → V := Sum.elim id id

variable (M : ModuleCat.{0} A)

abbrev space : Point → Type
  | .inl v => TSub M v
  | .inr v => RSub M v

instance (p : Point) : AddCommGroup (space M p) := by cases p <;> exact inferInstanceAs (AddCommGroup ↥(_ : Submodule ℚ _))
instance (p : Point) : Module ℚ (space M p) := by cases p <;> exact inferInstanceAs (Module ℚ ↥(_ : Submodule ℚ _))

def tproj (v : V) : vspace M v →ₗ[ℚ] TSub M v :=
  (TSub M v).projectionOnto (RSub M v) (tr_compl M v).symm

def rproj (v : V) : vspace M v →ₗ[ℚ] RSub M v :=
  (RSub M v).projectionOnto (TSub M v) (tr_compl M v)

def partL (v : V) : M →ₗ[ℚ] vspace M v := (action M (unitV v)).rangeRestrict

def read : (p : Point) → M →ₗ[ℚ] space M p
  | .inl v => (tproj M v).comp (partL M v)
  | .inr v => (rproj M v).comp (partL M v)

def write : (p : Point) → space M p →ₗ[ℚ] M
  | .inl v => (vspace M v).subtype.comp (TSub M v).subtype
  | .inr v => (vspace M v).subtype.comp (RSub M v).subtype

@[simp] theorem read_write (p : Point) (x : space M p) : read M p (write M p x) = x := by
  cases p with
  | inl v =>
    change tproj M v (part M v x) = x
    rw [show part M v x = (x : vspace M v) from Subtype.ext (vspace_prop M v _)]
    exact Submodule.projectionOnto_apply_left _ _
  | inr v =>
    change rproj M v (part M v x) = x
    rw [show part M v x = (x : vspace M v) from Subtype.ext (vspace_prop M v _)]
    exact Submodule.projectionOnto_apply_left _ _

theorem read_write_ne {p q : Point} (h : p ≠ q) (x : space M q) :
    read M p (write M q x) = 0 := by
  cases p <;> cases q
  all_goals rename_i u v
  · have huv : u ≠ v := fun hv => h (hv ▸ rfl)
    change tproj M u (part M u x) = 0
    have h0 : part M u x = 0 := Subtype.ext (by simpa [huv] using va_vspace M u v x)
    rw [h0, map_zero]
  · change tproj M u (part M u x) = 0
    by_cases huv : u = v
    · subst v
      rw [show part M u x = (x : vspace M u) from Subtype.ext (vspace_prop M u _)]
      exact Submodule.projectionOnto_apply_right _ _
    · have h0 : part M u x = 0 := Subtype.ext (by simpa [huv] using va_vspace M u v x)
      rw [h0, map_zero]
  · change rproj M u (part M u x) = 0
    by_cases huv : u = v
    · subst v
      rw [show part M u x = (x : vspace M u) from Subtype.ext (vspace_prop M u _)]
      exact Submodule.projectionOnto_apply_right _ _
    · have h0 : part M u x = 0 := Subtype.ext (by simpa [huv] using va_vspace M u v x)
      rw [h0, map_zero]
  · have huv : u ≠ v := fun hv => h (hv ▸ rfl)
    change rproj M u (part M u x) = 0
    have h0 : part M u x = 0 := Subtype.ext (by simpa [huv] using va_vspace M u v x)
    rw [h0, map_zero]

theorem va_write (v : V) (p : Point) (x : space M p) :
    unitV v • write M p x = if v = vertex p then write M p x else 0 := by
  cases p with
  | inl u => exact va_vspace M v u x
  | inr u => exact va_vspace M v u x

theorem read_va (v : V) (p : Point) (x : M) :
    read M p (unitV v • x) = if v = vertex p then read M p x else 0 := by
  cases p with
  | inl u =>
    have hh : part M u (unitV v • x) = if v = u then part M u x else 0 := by
      apply Subtype.ext
      change unitV u • unitV v • x = _
      rw [← mul_smul, va_va]
      by_cases h : u = v
      · subst v; simp
      · simp [h, Ne.symm h]
    change tproj M u (part M u (unitV v • x)) = _
    rw [hh]
    change _ = (if v = u then _ else _)
    split_ifs
    · rfl
    · exact map_zero _
  | inr u =>
    have hh : part M u (unitV v • x) = if v = u then part M u x else 0 := by
      apply Subtype.ext
      change unitV u • unitV v • x = _
      rw [← mul_smul, va_va]
      by_cases h : u = v
      · subst v; simp
      · simp [h, Ne.symm h]
    change rproj M u (part M u (unitV v • x)) = _
    rw [hh]
    change _ = (if v = u then _ else _)
    split_ifs
    · rfl
    · exact map_zero _

theorem tr_add (v : V) (z : vspace M v) :
    (rproj M v z : vspace M v) + (tproj M v z : vspace M v) = z := by
  let e := Submodule.prodEquivOfIsCompl _ _ (tr_compl M v)
  have he : ((e.symm z).2 : vspace M v) = tproj M v z := by
    have he' := congrArg (fun k : (TSub M v × RSub M v) ≃ₗ[ℚ] vspace M v => (k.symm z).1)
      (Submodule.prodComm_trans_prodEquivOfIsCompl _ _ (tr_compl M v))
    exact congrArg Subtype.val he'
  rw [← he]
  exact e.apply_symm_apply z

theorem read_total (x : M) : (∑ p : Point, write M p (read M p x)) = x := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  calc
    _ = ∑ v, (part M v x : M) := Finset.sum_congr rfl fun v _ =>
      congrArg Subtype.val ((add_comm _ _).trans (tr_add M v (part M v x)))
    _ = x := part_sum M x

theorem read_injective {x y : M} (h : ∀ p, read M p x = read M p y) : x = y := by
  rw [← read_total M x, ← read_total M y]
  exact Finset.sum_congr rfl fun p _ => congrArg (write M p) (h p)

def edgeMap (e : E) : space M (.inl (src e)) →ₗ[ℚ] space M (.inr (dst e)) :=
  ((arrow M e).domRestrict _).codRestrict _ (fun x => arrow_mem_rad M e (x : vspace M (src e)))

theorem edge_action (e : E) (x : M) :
    unitE e • x = write M (.inr (dst e)) (edgeMap M e (read M (.inl (src e)) x)) := by
  change unitE e • x = unitE e • (tproj M (src e) (part M (src e) x) : M)
  conv_lhs => rw [← show unitE e * unitV (src e) = unitE e by simp, mul_smul]
  have hz := congrArg (fun z : vspace M (src e) => (z : M)) (tr_add M (src e) (part M (src e) x))
  change (rproj M (src e) (part M (src e) x) : M) +
    (tproj M (src e) (part M (src e) x) : M) = unitV (src e) • x at hz
  rw [← hz, smul_add, arrow_kill, zero_add]

def adjust (φ : ∀ p : Point, space M p →ₗ[ℚ] space M p) : M →ₗ[ℚ] M :=
  ∑ p : Point, (write M p).comp ((φ p).comp (read M p))

@[simp] theorem read_adjust (φ : ∀ p : Point, space M p →ₗ[ℚ] space M p) (p : Point) (x : M) :
    read M p (adjust M φ x) = φ p (read M p x) := by
  classical
  simp only [adjust, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  rw [Finset.sum_eq_single p]
  · exact read_write M _ _
  · intro q _ hq
    exact read_write_ne M (Ne.symm hq) _
  · simp

def adjustA (φ : ∀ p : Point, space M p →ₗ[ℚ] space M p)
    (hc : ∀ e t, φ (.inr (dst e)) (edgeMap M e t) = edgeMap M e (φ (.inl (src e)) t)) :
    M →ₗ[A] M :=
  aLinear (adjust M φ)
    (fun v x => by
      apply read_injective M
      intro p
      simp only [read_adjust, read_va]
      split_ifs <;> simp)
    (fun e x => by
      apply read_injective M
      intro p
      by_cases hp : p = .inr (dst e)
      · subst p
        rw [edge_action, edge_action, read_adjust, read_write, read_write, read_adjust, hc]
      · simp only [edge_action, read_adjust, read_write_ne M hp, map_zero])

theorem adjustA_apply (φ) (hc) (z : M) : adjustA M φ hc z = adjust M φ z := rfl

theorem line_idem (hM : Indecomposable M) (f : M →ₗ[A] M)
    (hf : ∀ x, f (f x) = f x) : f = 0 ∨ f = LinearMap.id := by
  have hi : IsIdempotentElem f := LinearMap.ext hf
  have split := f.range.prodEquivOfIsCompl f.ker (LinearMap.IsIdempotentElem.isCompl hi)
  let Y := ModuleCat.of A f.range
  let Z := ModuleCat.of A f.ker
  let e : M ≅ Y ⊞ Z := split.symm.toModuleIso ≪≫ (ModuleCat.biprodIsoProd Y Z).symm
  rcases hM.2 Y Z e with hh | hh
  · haveI := ModuleCat.isZero_iff_subsingleton.mp hh
    left
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict x) 0)
  · haveI := ModuleCat.isZero_iff_subsingleton.mp hh
    right
    apply LinearMap.ext
    intro x
    have hh' : f x - x ∈ f.ker := by simp [hf]
    have := Subsingleton.elim (⟨f x - x, hh'⟩ : f.ker) 0
    exact sub_eq_zero.mp (congrArg Subtype.val this)

end OMA.P_mo_348209_c2

end
end

/-!
The module on the arrow from vertex 0 to vertex 6 has nonzero
self-Ext in degree five. The fifth kernel contains vertex 6.
-/

section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Classical
open scoped ModuleCat.Algebra BigOperators
noncomputable section

namespace OMA.P_mo_348209_c2

abbrev MW := ℚ × ℚ

instance : Module A MW where
  smul a x := (a.fst 0 * x.1, a.fst 6 * x.2 + a.snd 0 * x.1)
  one_smul x := by
    apply Prod.ext
    · exact one_mul _
    · change 1 * x.2 + 0 * x.1 = _
      ring
  mul_smul a b x := by
    apply Prod.ext
    · exact mul_assoc _ _ _
    · change (a.fst 6 * b.fst 6) * x.2 + (a.fst 6 * b.snd 0 + b.fst 0 * a.snd 0) * x.1 =
        a.fst 6 * (b.fst 6 * x.2 + b.snd 0 * x.1) + a.snd 0 * (b.fst 0 * x.1)
      ring
  smul_zero a := by
    apply Prod.ext
    · exact mul_zero _
    · change a.fst 6 * 0 + a.snd 0 * 0 = 0
      ring
  smul_add a x y := by
    apply Prod.ext
    · exact mul_add _ _ _
    · change a.fst 6 * (x.2 + y.2) + a.snd 0 * (x.1 + y.1) =
        (a.fst 6 * x.2 + a.snd 0 * x.1) + (a.fst 6 * y.2 + a.snd 0 * y.1)
      ring
  add_smul a b x := by
    apply Prod.ext
    · exact add_mul _ _ _
    · change (a.fst 6 + b.fst 6) * x.2 + (a.snd 0 + b.snd 0) * x.1 =
        (a.fst 6 * x.2 + a.snd 0 * x.1) + (b.fst 6 * x.2 + b.snd 0 * x.1)
      ring
  zero_smul x := by
    apply Prod.ext
    · exact zero_mul _
    · change 0 * x.2 + 0 * x.1 = 0
      ring

def Wt : ModuleCat A := ModuleCat.of A MW

def wx : Wt := (1,0)
def wy : Wt := (0,1)

theorem w_smul (a : A) (x : Wt) :
    a • x = (a.fst 0 * x.1, a.fst 6 * x.2 + a.snd 0 * x.1) := rfl

theorem w_vsmul (v : V) (x : Wt) :
    unitV v • x = (if v = 0 then (x.1,0) else if v = 6 then (0,x.2) else 0) := by
  rw [w_smul]
  by_cases h0 : v = 0
  · subst v
    simp [unitV, Pi.single_apply] <;> rfl
  · by_cases h6 : v = 6
    · subst v
      simp [unitV, Pi.single_apply] <;> rfl
    · simp [unitV, Pi.single_apply, h0, h6, Ne.symm h0, Ne.symm h6] <;> rfl

theorem w_asmul (e : E) (x : Wt) :
    unitE e • x = (if e = 0 then (0,x.1) else 0) := by
  rw [w_smul]
  by_cases h : e = 0
  · subst e
    simp [unitE, Pi.single_apply] <;> rfl
  · simp [h, Ne.symm h, unitE, Pi.single_apply] <;> rfl

theorem w_qsmul (q : ℚ) (x : Wt) : q • x = (q*x.1, q*x.2) := by
  change algebraMap ℚ A q • x = _
  rw [w_smul]
  change (q * x.1, q * x.2 + 0 * x.1) = _
  simp

instance : FiniteDimensional ℚ Wt := by
  let f : Wt →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := id
      map_add' _ _ := rfl
      map_smul' := by intro q x; exact w_qsmul q x }
  exact FiniteDimensional.of_injective f Function.injective_id

theorem wx_nonzero : wx ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Prod.fst h)

theorem wy_nonzero : wy ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Prod.snd h)

theorem wt_scalar (f : Wt →ₗ[A] Wt) : ∃ q : ℚ, f = q • LinearMap.id := by
  have hx : unitV 0 • wx = wx := by rw [w_vsmul]; rfl
  have hy : unitE 0 • wx = wy := by rw [w_asmul]; rfl
  let q := (f wx).1
  have hfx : f wx = q • wx := by
    have t : unitV 0 • f wx = f wx := by rw [← map_smul, hx]
    rw [w_vsmul] at t
    rw [w_qsmul]
    simpa [q, wx] using t.symm
  have hfy : f wy = q • wy := by
    rw [← hy, map_smul, hfx, smul_comm, hy]
  refine ⟨q, LinearMap.ext fun z => ?_⟩
  have hz : z = z.1 • wx + z.2 • wy := by
    rw [w_qsmul, w_qsmul]
    apply Prod.ext <;> change _ = _ + _ <;> simp [wx,wy]
  conv_lhs => rw [hz]
  have hm (a : ℚ) (x : Wt) : f (a • x) = a • f x := (f.restrictScalars ℚ).map_smul a x
  rw [map_add, hm, hm, hfx, hfy]
  change z.1 • q • wx + z.2 • q • wy = q • z
  rw [smul_comm z.1 q, smul_comm z.2 q, ← smul_add, ← hz]

theorem wt_indecomp : Indecomposable Wt := by
  refine ⟨fun h => wx_nonzero ((ModuleCat.isZero_iff_subsingleton.mp h).elim _ _), ?_⟩
  intro X Y e
  classical
  by_contra! hh
  let eqv := (e ≪≫ ModuleCat.biprodIsoProd X Y).toLinearEquiv
  let r : Wt →ₗ[A] Wt := eqv.symm.toLinearMap.comp
    ((LinearMap.inl A X Y).comp ((LinearMap.fst A X Y).comp eqv.toLinearMap))
  obtain ⟨q, hq⟩ := wt_scalar r
  have hX : ∃ x : X, x ≠ 0 := by
    by_contra! hn
    exact hh.1 (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hn a).trans (hn b).symm⟩)
  have hY : ∃ y : Y, y ≠ 0 := by
    by_contra! hn
    exact hh.2 (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hn a).trans (hn b).symm⟩)
  obtain ⟨x,hx⟩ := hX
  obtain ⟨y,hy⟩ := hY
  have hq0 : q = 0 := by
    have hh' := congrArg eqv (LinearMap.congr_fun hq (eqv.symm (0,y)))
    change eqv (eqv.symm ((eqv (eqv.symm (0,y))).1, 0)) = eqv (q • eqv.symm (0,y)) at hh'
    have hmap (a : ℚ) (z : Wt) : eqv (a • z) = a • eqv z := (eqv.restrictScalars ℚ).map_smul a z
    rw [hmap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hh'
    have hy' := congrArg (fun z : X × Y => z.2) hh'.symm
    change q • y = 0 at hy'
    exact (smul_eq_zero.mp hy').resolve_right hy
  have hh' := congrArg eqv (LinearMap.congr_fun hq (eqv.symm (x,0)))
  change eqv (eqv.symm ((eqv (eqv.symm (x,0))).1, 0)) = eqv (q • eqv.symm (x,0)) at hh'
  rw [hq0, zero_smul, map_zero, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hh'
  exact hx (congrArg Prod.fst hh')

theorem w_span (v : V) (x : vspace Wt v) :
    (x : Wt) = if v = 0 then x.val.1 • wx else if v = 6 then x.val.2 • wy else 0 := by
  have hx := vspace_prop Wt v x
  rw [w_vsmul] at hx
  calc
    _ = _ := hx.symm
    _ = _ := by
      split_ifs
      · rw [w_qsmul]
        simp [wx] <;> rfl
      · rw [w_qsmul]
        simp [wy] <;> rfl
      · rfl

theorem wv_rank (v : V) : dV Wt v = if v = 0 ∨ v = 6 then 1 else 0 := by
  have hdim (u : Wt) (hu : u ≠ 0) (huv : unitV v • u = u)
      (f : vspace Wt v → ℚ) (hf : ∀ x : vspace Wt v, (x : Wt) = f x • u) :
      dV Wt v = 1 := by
    let y : vspace Wt v := ⟨u, ⟨u, huv⟩⟩
    have hy : y ≠ 0 := fun hy => hu (congrArg Subtype.val hy)
    have he : Submodule.span ℚ {y} = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro x
      rw [show x = f x • y from Subtype.ext (hf x)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
    unfold dV
    rw [← finrank_top (R := ℚ) (M := vspace Wt v), ← he]
    exact finrank_span_singleton hy
  by_cases h0 : v = 0
  · subst v
    simpa using hdim wx wx_nonzero (by rw [w_vsmul]; rfl) (fun x => x.val.1)
      (fun x => by simpa using w_span 0 x)
  · by_cases h6 : v = 6
    · subst v
      simpa using hdim wy wy_nonzero (by rw [w_vsmul]; rfl) (fun x => x.val.2)
        (fun x => by simpa using w_span 6 x)
    · haveI : Subsingleton (vspace Wt v) := ⟨fun a b => Subtype.ext (by
        rw [w_span v a, w_span v b]
        simp [h0, h6])⟩
      simp [h0, h6, Module.finrank_zero_of_subsingleton]

theorem wr_bottom (v : V) (hv : v ≠ 6) : RSub Wt v = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  rintro x ⟨w,rfl⟩
  apply Subtype.ext
  rw [rmap_coe]
  apply Finset.sum_eq_zero
  intro e _
  have he : (e : E) ≠ 0 := fun he => hv (by simpa [he, dst] using e.property.symm)
  rw [w_asmul, if_neg he]
  rfl

theorem wr_top : RSub Wt 6 = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  let y : vspace Wt (src (0 : E)) := ⟨x.val.2 • wx, ⟨x.val.2 • wx, by
    change unitV 0 • (x.val.2 • wx) = x.val.2 • wx
    rw [w_vsmul, w_qsmul]
    simp [wx] <;> rfl⟩⟩
  have he : dst (0 : E) = 6 := rfl
  refine ⟨Pi.single (⟨0,he⟩ : In 6) y, Subtype.ext ?_⟩
  rw [rmap_coe, Finset.sum_eq_single (⟨0,he⟩ : In 6)]
  · erw [Pi.single_eq_same]
    change unitE 0 • (x.val.2 • wx) = x.val
    rw [w_asmul, if_pos rfl]
    have hx := (w_span 6 x).symm
    rw [if_neg (by decide), if_pos rfl, w_qsmul] at hx
    rw [w_qsmul]
    simpa [wx, wy] using hx
  · intro e _ he
    erw [Pi.single_eq_of_ne he, Submodule.coe_zero, smul_zero]
  · simp

abbrev dt (X : ModuleCat A) (v : V) := Module.finrank ℚ (TSub X v)

theorem wt_rank (v : V) : dt Wt v = if v = 0 then 1 else 0 := by
  unfold dt
  by_cases h6 : v = 6
  · subst v
    have hp := (tr_compl Wt 6).inf_eq_bot
    rw [wr_top, top_inf_eq] at hp
    simp [hp]
  · have hp := (tr_compl Wt v).sup_eq_top
    rw [wr_bottom v h6, bot_sup_eq] at hp
    rw [hp, finrank_top]
    change dV Wt v = _
    rw [wv_rank]
    simp [h6]

theorem semi_top (X : ModuleCat A) (hX : ∀ e (x : X), unitE e • x = 0) (v : V) :
    TSub X v = ⊤ := by
  have hr : RSub X v = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro x ⟨z,rfl⟩
    apply Subtype.ext
    rw [rmap_coe]
    simp [hX]
  simpa [hr] using (tr_compl X v).sup_eq_top

theorem k_dim (X : ModuleCat A) [FiniteDimensional ℚ X] (v : V) :
    (dV (K X) v : ℤ) = (dt X v : ℤ) +
      ∑ e : E, (if dst e = v then dt X (src e) else 0 : ℤ) - dV X v := by
  have hh := ker_rank X v
  rw [pv_rank] at hh
  have hh' : (dV (K X) v : ℤ) + dV X v = (dt X v : ℤ) +
      ∑ e : In v, (dt X (src e) : ℤ) := by exact_mod_cast hh
  have hsum : (∑ e : In v, (dt X (src e) : ℤ)) =
      ∑ e : E, if dst e = v then (dt X (src e) : ℤ) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (s := Finset.univ.filter fun e : E => dst e = v)
      (p := fun e : E => dst e = v) (f := fun e => (dt X (src e) : ℤ)) (by simp)).symm
  rw [hsum] at hh'
  linarith

theorem k_semi_dim (X : ModuleCat A) [FiniteDimensional ℚ X]
    (hX : ∀ e (x : X), unitE e • x = 0) (v : V) :
    (dV (K X) v : ℤ) = ∑ e : E, (if dst e = v then dV X (src e) else 0 : ℤ) := by
  have hh (u : V) : dt X u = dV X u := by
    unfold dt dV
    rw [semi_top X hX, finrank_top]
  rw [k_dim]
  simp_rw [hh]
  abel

def wK : ℕ → ModuleCat.{0} A
  | 0 => Wt
  | n + 1 => K (wK n)

instance wKF (i : ℕ) : FiniteDimensional ℚ (wK i) := by
  induction i with
  | zero => exact inferInstanceAs (FiniteDimensional ℚ Wt)
  | succ i ih =>
    letI := ih
    exact inferInstanceAs (FiniteDimensional ℚ (K (wK i)))

theorem wK1_dim (v : V) : dV (wK 1) v = if v = 1 then 1 else 0 := by
  have hh := k_dim Wt v
  simp only [wv_rank, wt_rank] at hh
  change (dV (wK 1) v : ℤ) = _ at hh
  apply Int.ofNat.inj
  exact hh.trans (by fin_cases v <;> decide)

theorem wKdims (i : ℕ) (v : V) :
    (dV (wK (i+2)) v : ℤ) = ∑ e : E, (if dst e = v then dV (wK (i+1)) (src e) else 0 : ℤ) :=
  k_semi_dim _ (ker_arrow_zero _) v

theorem wK2_dim (v : V) : dV (wK 2) v = if v = 2 ∨ v = 3 then 1 else 0 := by
  have hh := wKdims 0 v
  change (dV (wK 2) v : ℤ) = ∑ e : E, (if dst e = v then dV (wK 1) (src e) else 0 : ℤ) at hh
  simp only [wK1_dim] at hh
  apply Int.ofNat.inj
  exact hh.trans (by fin_cases v <;> decide)

theorem wK3_dim (v : V) : dV (wK 3) v = if v = 4 ∨ v = 5 then 1 else 0 := by
  have hh := wKdims 1 v
  change (dV (wK 3) v : ℤ) = ∑ e : E, (if dst e = v then dV (wK 2) (src e) else 0 : ℤ) at hh
  simp only [wK2_dim] at hh
  apply Int.ofNat.inj
  exact hh.trans (by fin_cases v <;> decide)

theorem wK4_dim (v : V) : dV (wK 4) v = if v = 5 ∨ v = 6 then 1 else 0 := by
  have hh := wKdims 2 v
  change (dV (wK 4) v : ℤ) = ∑ e : E, (if dst e = v then dV (wK 3) (src e) else 0 : ℤ) at hh
  simp only [wK3_dim] at hh
  apply Int.ofNat.inj
  exact hh.trans (by fin_cases v <;> decide)

theorem wK5_dim6 : dV (wK 5) 6 = 1 := by
  have hh := wKdims 3 6
  change (dV (wK 5) 6 : ℤ) = ∑ e : E, (if dst e = 6 then dV (wK 4) (src e) else 0 : ℤ) at hh
  simp only [wK4_dim] at hh
  apply Int.ofNat.inj
  exact hh.trans (by decide)

set_option maxHeartbeats 1200000 in
theorem wk5_hom : ¬Subsingleton (wK 5 →ₗ[A] Wt) := by
  have hex : ∃ x : vspace (wK 5) 6, x ≠ 0 := by
    by_contra! hh
    haveI : Subsingleton (vspace (wK 5) 6) := ⟨fun a b => (hh a).trans (hh b).symm⟩
    have hh' : dV (wK 5) 6 = 0 := Module.finrank_zero_of_subsingleton
    rw [wK5_dim6] at hh'
    contradiction
  obtain ⟨x,hx⟩ := hex
  obtain ⟨l,hl⟩ := form_one x hx
  let g : wK 5 →ₗ[ℚ] Wt := (l.comp (partL (wK 5) 6)).smulRight wy
  let f := aLinear g
    (fun v z => by
      change l (part (wK 5) 6 (unitV v • z)) • wy = unitV v • (l (part (wK 5) 6 z) • wy)
      have hh : part (wK 5) 6 (unitV v • z) = if v = 6 then part (wK 5) 6 z else 0 := by
        apply Subtype.ext
        change unitV 6 • unitV v • z = _
        rw [← mul_smul, va_va]
        by_cases hv : v = 6
        · subst v; simp
        · simp [hv, Ne.symm hv]
      rw [hh, smul_comm, w_vsmul]
      by_cases hv : v = 6
      · subst v; simp [wy]
      · by_cases h0 : v = 0
        · rw [if_neg hv, if_pos h0, map_zero, zero_smul]
          change 0 = l (part (wK 5) 6 z) • (0 : Wt)
          rw [smul_zero]
        · rw [if_neg hv, if_neg h0, if_neg hv, map_zero, zero_smul]
          exact (smul_zero _).symm)
    (fun e z => by
      have hz : unitE e • z = 0 := ker_arrow_zero (wK 4) e z
      rw [hz, map_zero]
      change 0 = unitE e • (l (part (wK 5) 6 z) • wy)
      rw [smul_comm, w_asmul]
      split_ifs <;> change 0 = _ • (0 : Wt) <;> rw [smul_zero])
  intro hsub
  have hh := LinearMap.congr_fun (hsub.elim f 0) (x : wK 5)
  change l (part (wK 5) 6 x) • wy = 0 at hh
  rw [show part (wK 5) 6 x = x from Subtype.ext (vspace_prop (wK 5) 6 x), hl, one_smul] at hh
  exact wy_nonzero hh

set_option maxHeartbeats 1200000 in
theorem kill_cover (g : (covSES (wK 4)).X₂ ⟶ Wt) : (covSES (wK 4)).f ≫ g = 0 := by
  have hn : dV (wK 4) 0 = 0 := by simpa using wK4_dim 0
  haveI : Subsingleton (vspace (wK 4) 0) :=
    (Module.finrank_zero_iff.mp hn)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change wK 5 at z
  change g.hom z.val = 0
  rw [← pLift_restrict g.hom]
  change (∑ v, (pRestrict g.hom v (z.val.1 v) : Wt)) +
    ∑ e, unitE e • (pRestrict g.hom (src e) (z.val.2 e) : Wt) = 0
  simp only [ker_top_zero (wK 4) z, map_zero, Submodule.coe_zero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : e = 0
  · subst e
    have he' : z.val.2 0 = 0 := Subtype.ext (Subsingleton.elim (α := vspace (wK 4) 0) _ _)
    simp [he']
  · simp [w_asmul, he]
    rfl

theorem w_ext1 : ¬Subsingleton (Ext (wK 4) Wt 1) := by
  have hi : Function.Injective (shift (wK 4) Wt 0) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ (covExact (wK 4)) Wt x (add_comm 1 0) hx
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀, kill_cover, Ext.mk₀_zero]
    rfl
  intro h
  letI := h
  exact wk5_hom ((h0 (wK 5) Wt).toEquiv.subsingleton_congr.mp hi.subsingleton)

theorem w_ext5 : ¬Subsingleton (Ext Wt Wt 5) := by
  let e34 : Ext (wK 4) Wt 1 ≃ₗ[ℚ] Ext (wK 3) Wt 2 := shiftEquiv (wK 3) Wt 1 (by decide)
  let e23 : Ext (wK 3) Wt 2 ≃ₗ[ℚ] Ext (wK 2) Wt 3 := shiftEquiv (wK 2) Wt 2 (by decide)
  let e12 : Ext (wK 2) Wt 3 ≃ₗ[ℚ] Ext (wK 1) Wt 4 := shiftEquiv (wK 1) Wt 3 (by decide)
  let e01 : Ext (wK 1) Wt 4 ≃ₗ[ℚ] Ext Wt Wt 5 := shiftEquiv (wK 0) Wt 4 (by decide)
  exact fun hx => w_ext1 ((e34.trans (e23.trans (e12.trans e01))).toEquiv.subsingleton_congr.mpr hx)

end OMA.P_mo_348209_c2

end
end

/-!
The separated quiver, formed by the two parts at each vertex,
has six components, each a path with at most four vertices.
-/

section
open CategoryTheory CategoryTheory.Limits Classical
open scoped ModuleCat.Algebra BigOperators
noncomputable section

namespace OMA.P_mo_348209_c2

abbrev Cmp := Fin 6
abbrev Slot := Fin 4

def slots (c : Cmp) : Slot → Option Point := (![
  ![some (.inr 1), some (.inl 0), some (.inr 6), some (.inl 5)],
  ![some (.inr 2), some (.inl 1), some (.inr 3), none],
  ![none, some (.inl 2), some (.inr 5), some (.inl 4)],
  ![none, some (.inl 3), some (.inr 4), none],
  ![none, some (.inl 6), none, none],
  ![some (.inr 0), none, none, none]]) c

abbrev Link := Fin 3
def fromS : Link → Slot := ![1, 1, 3]
def intoS : Link → Slot := ![0, 2, 2]

def edges (c : Cmp) : Link → Option E := (![
  ![some 1, some 0, some 7],
  ![some 2, some 4, none],
  ![none, some 3, some 6],
  ![none, some 5, none],
  ![none, none, none],
  ![none, none, none]]) c

theorem slots_cover : ∀ p : Point, ∃ c j, slots c j = some p := by decide

theorem slots_vertex_unique : ∀ (c : Cmp) (j k : Slot) (p q : Point),
    slots c j = some p → slots c k = some q → vertex p = vertex q → j = k := by decide

theorem edges_endpoints : ∀ (c : Cmp) (k : Link) (e : E), edges c k = some e →
    slots c (fromS k) = some (.inl (src e)) ∧ slots c (intoS k) = some (.inr (dst e)) := by decide

theorem edges_filled : ∀ (c : Cmp) (k : Link), edges c k = none →
    slots c (fromS k) = none ∨ slots c (intoS k) = none := by decide

theorem edges_closed : ∀ (c : Cmp) (e : E),
    (∃ j, slots c j = some (.inl (src e)) ∨ slots c j = some (.inr (dst e))) →
    ∃ k, edges c k = some e := by decide

section Slots
variable (M : ModuleCat.{0} A)

abbrev optspace : Option Point → Type
  | none => PUnit
  | some p => space M p

instance (p : Option Point) : AddCommGroup (optspace M p) := by
  cases p
  · exact inferInstanceAs (AddCommGroup PUnit)
  · exact inferInstanceAs (AddCommGroup (space M _))

instance (p : Option Point) : Module ℚ (optspace M p) := by
  cases p
  · exact inferInstanceAs (Module ℚ PUnit)
  · exact inferInstanceAs (Module ℚ (space M _))

def oread : (p : Option Point) → M →ₗ[ℚ] optspace M p
  | none => 0
  | some p => read M p

def owrite : (p : Option Point) → optspace M p →ₗ[ℚ] M
  | none => 0
  | some p => write M p

theorem oread_owrite (p : Option Point) (x : optspace M p) :
    oread M p (owrite M p x) = x := by
  cases p
  · exact Subsingleton.elim _ _
  · exact read_write M _ _

theorem oread_owrite_ne {p q : Option Point} (h : p ≠ q) (x : optspace M q) :
    oread M p (owrite M q x) = 0 := by
  cases p <;> cases q
  · contradiction
  · rfl
  · exact map_zero _
  · apply read_write_ne M
    exact fun h' => h (congrArg some h')

def transS {a b : Option Point} (h : a = b) : optspace M a ≃ₗ[ℚ] optspace M b := by
  subst b
  exact LinearEquiv.refl _ _

@[simp] theorem write_trans {a b : Option Point} (h : a = b) (x : optspace M a) :
    owrite M b (transS M h x) = owrite M a x := by subst b; rfl

@[simp] theorem write_trans_symm {a b : Option Point} (h : a = b) (x : optspace M b) :
    owrite M a ((transS M h).symm x) = owrite M b x := by subst b; rfl

@[simp] theorem read_trans {a b : Option Point} (h : a = b) (x : M) :
    transS M h (oread M a x) = oread M b x := by subst b; rfl

@[simp] theorem read_trans_symm {a b : Option Point} (h : a = b) (x : M) :
    (transS M h).symm (oread M b x) = oread M a x := by subst b; rfl

def slotArrow (c : Cmp) (k : Link) :
    optspace M (slots c (fromS k)) →ₗ[ℚ] optspace M (slots c (intoS k)) :=
  match a : edges c k with
  | none => 0
  | some e =>
    ((transS M (edges_endpoints c k e a).2).symm.toLinearMap).comp
      ((edgeMap M e).comp (transS M (edges_endpoints c k e a).1).toLinearMap)

theorem slotArrow_eq (c : Cmp) (k : Link) (e : E) (he : edges c k = some e)
    (z : optspace M (slots c (fromS k))) :
    slotArrow M c k z =
      (transS M (edges_endpoints c k e he).2).symm
        (edgeMap M e (transS M (edges_endpoints c k e he).1 z)) := by
  unfold slotArrow
  split
  · simp_all
  · rename_i k' he'
    rw [he] at he'
    have hk : e = k' := Option.some.inj he'
    subst k'
    rfl

theorem slotArrowWrite (c : Cmp) (k : Link) (e : E) (he : edges c k = some e)
    (z : optspace M (slots c (fromS k))) :
    owrite M (slots c (intoS k)) (slotArrow M c k z) =
      unitE e • owrite M (slots c (fromS k)) z := by
  rw [slotArrow_eq M c k e he, write_trans_symm]
  let t := transS M (edges_endpoints c k e he).1 z
  have ht := write_trans M (edges_endpoints c k e he).1 z
  rw [← ht]
  rfl

def lArrow (c : Cmp) : optspace M (slots c 1) →ₗ[ℚ] optspace M (slots c 0) :=
  slotArrow M c 0
def mArrow (c : Cmp) : optspace M (slots c 1) →ₗ[ℚ] optspace M (slots c 2) :=
  slotArrow M c 1
def rArrow (c : Cmp) : optspace M (slots c 3) →ₗ[ℚ] optspace M (slots c 2) :=
  slotArrow M c 2

abbrev SPin (c : Cmp) := LinePin (lArrow M c) (mArrow M c) (rArrow M c)

variable {M}
variable {c : Cmp}

def SV (p : SPin M c) (j : Slot) : optspace M (slots c j) :=
  Fin.cases p.l (Fin.cases p.x (Fin.cases p.y (Fin.cases p.r (fun j => Fin.elim0 j)))) j

def SF (p : SPin M c) (j : Slot) : Module.Dual ℚ (optspace M (slots c j)) :=
  Fin.cases p.fl (Fin.cases p.fx (Fin.cases p.fy (Fin.cases p.fr (fun j => Fin.elim0 j)))) j

def SM (p : SPin M c) (j : Slot) : optspace M (slots c j) →ₗ[ℚ] optspace M (slots c j) :=
  pin (SV p j) (SF p j)

theorem SF_one (p : SPin M c) (j : Slot) (hz : SV p j ≠ 0) : SF p j (SV p j) = 1 := by
  fin_cases j
  · exact p.nl hz
  · exact p.nx hz
  · exact p.ny hz
  · exact p.nr hz

theorem SM_comm (p : SPin M c) (k : Link) (z : optspace M (slots c (fromS k))) :
    slotArrow M c k (SM p (fromS k) z) = SM p (intoS k) (slotArrow M c k z) := by
  fin_cases k
  · exact p.cf z
  · exact p.cg z
  · exact p.ch z

theorem SV_arrow (p : SPin M c) (k : Link) (hs : SV p (fromS k) ≠ 0)
    (ht : SV p (intoS k) ≠ 0) : slotArrow M c k (SV p (fromS k)) = SV p (intoS k) := by
  fin_cases k
  · exact p.af ht hs
  · exact p.ag hs ht
  · exact p.ah ht hs

def onOpt (o : Option Point) (F : optspace M o →ₗ[ℚ] optspace M o) (i : Point) :
    space M i →ₗ[ℚ] space M i :=
  if h : o = some i then (transS M h).conj F else 0

def shapeM (p : SPin M c) (i : Point) : space M i →ₗ[ℚ] space M i :=
  ∑ j, onOpt (slots c j) (SM p j) i

theorem shapeM_in (p : SPin M c) (j : Slot) (i : Point) (hi : slots c j = some i) :
    shapeM p i = (transS M hi).conj (SM p j) := by
  classical
  unfold shapeM
  rw [Finset.sum_eq_single j]
  · simp [onOpt, hi]
  · intro k _ hk
    have hh : slots c k ≠ some i := fun h =>
      hk (slots_vertex_unique c k j i i h hi rfl)
    simp [onOpt, hh]
  · simp

theorem shapeM_out (p : SPin M c) (i : Point) (hi : ∀ j, slots c j ≠ some i) :
    shapeM p i = 0 := by simp [shapeM, onOpt, hi]

theorem shape_comm (p : SPin M c) (e : E) (z : space M (.inl (src e))) :
    shapeM p (.inr (dst e)) (edgeMap M e z) = edgeMap M e (shapeM p (.inl (src e)) z) := by
  by_cases h : ∃ k, edges c k = some e
  · obtain ⟨k, hk⟩ := h
    obtain ⟨hi, hj⟩ := edges_endpoints c k e hk
    rw [shapeM_in p _ _ hi, shapeM_in p _ _ hj]
    have H := SM_comm p k ((transS M hi).symm z)
    rw [slotArrow_eq M c k e hk, slotArrow_eq M c k e hk] at H
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply] using (congrArg (transS M hj) H).symm
  · have hn (j : Slot) : slots c j ≠ some (.inl (src e)) ∧ slots c j ≠ some (.inr (dst e)) := by
      constructor
      · exact fun hs => h (edges_closed c e ⟨j, Or.inl hs⟩)
      · exact fun ht => h (edges_closed c e ⟨j, Or.inr ht⟩)
    rw [shapeM_out p _ (fun j => (hn j).1), shapeM_out p _ (fun j => (hn j).2)]
    simp

def shapeEnd (p : SPin M c) : M →ₗ[A] M := adjustA M (shapeM p) (shape_comm p)

theorem onOpt_read (o : Option Point) (F : optspace M o →ₗ[ℚ] optspace M o) (i : Point) (m : M) :
    onOpt o F i (read M i m) = read M i (owrite M o (F (oread M o m))) := by
  cases o with
  | none => simp [onOpt, owrite]
  | some j =>
    by_cases h : j = i
    · subst j
      simpa [onOpt, transS, owrite, oread] using (read_write M i (F (read M i m))).symm
    · rw [onOpt, dif_neg (fun hh => h (Option.some.inj hh)), LinearMap.zero_apply]
      exact (read_write_ne M (Ne.symm h) _).symm

theorem shapeEnd_apply (p : SPin M c) (m : M) :
    shapeEnd p m = ∑ j, owrite M (slots c j) (SM p j (oread M (slots c j) m)) := by
  classical
  apply read_injective M
  intro i
  simp only [shapeEnd, adjustA_apply, read_adjust, map_sum, shapeM, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => onOpt_read (slots c j) (SM p j) i m

theorem read_shape (p : SPin M c) (j : Slot) (m : M) :
    oread M (slots c j) (shapeEnd p m) = SM p j (oread M (slots c j) m) := by
  by_cases h : slots c j = none
  · apply (transS M h).injective
    exact Subsingleton.elim (α := PUnit) _ _
  · obtain ⟨i,hi⟩ : ∃ i, slots c j = some i := Option.ne_none_iff_exists'.mp h
    apply (transS M hi).injective
    rw [read_trans, show oread M (some i) = read M i from rfl, shapeEnd, adjustA_apply,
      read_adjust, shapeM_in p j i hi, LinearEquiv.conj_apply_apply]
    have hh := read_trans_symm M hi m
    change (transS M hi).symm (read M i m) = oread M (slots c j) m at hh
    rw [hh]

theorem shape_id (p : SPin M c) (hM : Indecomposable M) : shapeEnd p = LinearMap.id := by
  have hp (i : Point) (x : space M i) : shapeM p i (shapeM p i x) = shapeM p i x := by
    by_cases h : ∃ j, slots c j = some i
    · obtain ⟨j, hj⟩ := h
      rw [shapeM_in p j i hj]
      simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      rw [SM, pin_idem _ _ (SF_one p j)]
    · rw [shapeM_out p i (fun j hj => h ⟨j,hj⟩)]
      rfl
  have hh (m : M) : shapeEnd p (shapeEnd p m) = shapeEnd p m := by
    apply read_injective M
    intro i
    simp only [shapeEnd, adjustA_apply, read_adjust, hp]
  rcases line_idem M hM (shapeEnd p) hh with hz | hh'
  · have hj : ∃ j, SV p j ≠ 0 := by
      rcases p.nonzero with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    obtain ⟨j,hj⟩ := hj
    have hzero := congrArg (oread M (slots c j))
      (LinearMap.congr_fun hz (owrite M (slots c j) (SV p j)))
    rw [read_shape, oread_owrite, LinearMap.zero_apply, map_zero, SM, pin_apply,
      SF_one p j hj, one_smul] at hzero
    exact (hj hzero).elim
  · exact hh'

theorem exists_shape (hM : Indecomposable M) : ∃ c : Cmp, Nonempty (SPin M c) := by
  have hn : ∃ x : M, x ≠ 0 := by
    by_contra! hh
    exact hM.1 (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hh a).trans (hh b).symm⟩)
  obtain ⟨x, hx⟩ := hn
  have hp : ∃ p : Point, read M p x ≠ 0 := by
    by_contra! hz
    exact hx (read_injective M fun p => by rw [hz p, map_zero])
  obtain ⟨p, hp⟩ := hp
  obtain ⟨c, j, hj⟩ := slots_cover p
  refine ⟨c, linePin_exists _ _ _ ?_⟩
  have h : oread M (slots c j) x ≠ 0 := by
    intro h0
    apply hp
    change oread M (some p) x = 0
    rw [← read_trans M hj, h0, map_zero]
  fin_cases j
  · exact Or.inl ⟨_, h⟩
  · exact Or.inr (Or.inl ⟨_, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, h⟩))

end Slots
end OMA.P_mo_348209_c2

end
end

/-!
For an indecomposable module the nonzero interval projection
is the identity. Each interval has Euler value and endomorphism
dimension one.
-/

section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Classical
open scoped ModuleCat.Algebra BigOperators
noncomputable section

namespace OMA.P_mo_348209_c2

section Numeric

def placed (c : Cmp) (z : Slot → ℤ) (v : V) : ℤ :=
  ∑ j : Slot, if (slots c j).map vertex = some v then z j else 0

theorem shape_pair (c : Cmp) (z : Slot → ℤ) (hz : ∀ j, slots c j = none → z j = 0) :
    pairing (placed c z) (placed c z) =
      z 0 * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 -
        z 0 * z 1 - z 1 * z 2 - z 2 * z 3 := by
  fin_cases c
  · simp [pairing, placed, weight, slots, vertex, Fin.sum_univ_succ]
    ring
  · have h3 := hz 3 rfl
    simp [pairing, placed, weight, slots, vertex, Fin.sum_univ_succ, h3]
    ring
  · have h0 := hz 0 rfl
    simp [pairing, placed, weight, slots, vertex, Fin.sum_univ_succ, h0]
    ring
  · have h0 := hz 0 rfl
    have h3 := hz 3 rfl
    simp [pairing, placed, weight, slots, vertex, Fin.sum_univ_succ, h0, h3]
    ring
  · have h0 := hz 0 rfl
    have h2 := hz 2 rfl
    have h3 := hz 3 rfl
    simp [pairing, placed, weight, slots, vertex, Fin.sum_univ_succ, h0, h2, h3]
  · have h1 := hz 1 rfl
    have h2 := hz 2 rfl
    have h3 := hz 3 rfl
    simp [pairing, placed, weight, slots, vertex, Fin.sum_univ_succ, h1, h2, h3]

end Numeric

section CaseProof
variable {M : ModuleCat.{0} A} {c : Cmp}

instance opFinite [FiniteDimensional ℚ M] (o : Option Point) :
    FiniteDimensional ℚ (optspace M o) := by
  cases o with
  | none => exact inferInstanceAs (FiniteDimensional ℚ PUnit)
  | some i =>
    cases i <;> exact inferInstanceAs (FiniteDimensional ℚ ↥(_ : Submodule ℚ _))

def basisS (p : SPin M c) (j : Slot) : M := owrite M (slots c j) (SV p j)

theorem basisS_zero_iff (p : SPin M c) (j : Slot) : basisS p j = 0 ↔ SV p j = 0 := by
  constructor
  · intro h
    have h' := congrArg (oread M (slots c j)) h
    rw [basisS, oread_owrite, map_zero] at h'
    exact h'
  · intro h
    simp [basisS, h]

theorem basisS_expand (p : SPin M c) (H : shapeEnd p = LinearMap.id) (m : M) :
    m = ∑ j, SF p j (oread M (slots c j) m) • basisS p j := by
  have h := shapeEnd_apply p m
  rw [H, LinearMap.id_apply] at h
  simpa [SM, pin_apply, basisS, map_smul] using h

theorem basisS_vertex (p : SPin M c) (j : Slot) (v : V) :
    unitV v • basisS p j =
      if (slots c j).map vertex = some v then basisS p j else 0 := by
  have h (o : Option Point) (x : optspace M o) :
      unitV v • owrite M o x = if o.map vertex = some v then owrite M o x else 0 := by
    cases o with
    | none => simp [owrite]
    | some i =>
      change unitV v • write M i x = _
      rw [va_write]
      by_cases hi : v = vertex i
      · simp [hi, owrite]
      · simp [hi, Ne.symm hi]
  exact h _ _

theorem basisS_none (p : SPin M c) (j : Slot) (hj : slots c j = none) :
    basisS p j = 0 := by
  apply (basisS_zero_iff p j).mpr
  exact (transS M hj).injective (Subsingleton.elim (α := PUnit) _ _)

theorem basisS_arrow (p : SPin M c) (k : Link)
    (hs : basisS p (fromS k) ≠ 0) (ht : basisS p (intoS k) ≠ 0) :
    ∃ e : E, unitE e • basisS p (fromS k) = basisS p (intoS k) := by
  cases he : edges c k with
  | none =>
    rcases edges_filled c k he with hh | hh
    · exact (hs (basisS_none p _ hh)).elim
    · exact (ht (basisS_none p _ hh)).elim
  | some e =>
    refine ⟨e, ?_⟩
    rw [basisS, ← slotArrowWrite M c k e he, SV_arrow p k
      (fun h => hs ((basisS_zero_iff p _).mpr h))
      (fun h => ht ((basisS_zero_iff p _).mpr h))]
    rfl

theorem end_coeff (p : SPin M c) (H : shapeEnd p = LinearMap.id) (f : M →ₗ[A] M)
    (j : Slot) : ∃ a : ℚ, f (basisS p j) = a • basisS p j := by
  cases hj : slots c j with
  | none =>
    exact ⟨0, by rw [basisS_none p j hj, map_zero, smul_zero]⟩
  | some i =>
    let v := vertex i
    have hv : unitV v • basisS p j = basisS p j := by rw [basisS_vertex, hj]; simp [v]
    have hh : unitV v • f (basisS p j) = f (basisS p j) := by rw [← map_smul, hv]
    refine ⟨SF p j (oread M (slots c j) (f (basisS p j))), ?_⟩
    conv_lhs => rw [← hh]
    conv_lhs => rw [basisS_expand p H (f (basisS p j))]
    rw [Finset.smul_sum, Finset.sum_eq_single j]
    · rw [smul_comm, hv]
    · intro k _ hk
      have hk' : (slots c k).map vertex ≠ some v := by
        cases he : slots c k with
        | none => simp
        | some p' =>
          intro ht
          have ht' : vertex p' = vertex i := Option.some.inj (by simpa [he, v] using ht)
          exact hk (slots_vertex_unique c k j p' i he hj ht')
      rw [smul_comm, basisS_vertex, if_neg hk', smul_zero]
    · simp

theorem end_scalar (p : SPin M c) (H : shapeEnd p = LinearMap.id) (f : M →ₗ[A] M) :
    ∃ t : ℚ, f = t • LinearMap.id := by
  choose a ha using end_coeff p H f
  have hEdge (k : Link) (hs : SV p (fromS k) ≠ 0) (ht : SV p (intoS k) ≠ 0) :
      a (fromS k) = a (intoS k) := by
    have hs' : basisS p (fromS k) ≠ 0 := fun h => hs ((basisS_zero_iff p _).mp h)
    have ht' : basisS p (intoS k) ≠ 0 := fun h => ht ((basisS_zero_iff p _).mp h)
    obtain ⟨e,he⟩ := basisS_arrow p k hs' ht'
    have hh := ha (intoS k)
    conv_lhs at hh => rw [← he, map_smul, ha, smul_comm, he]
    exact (smul_left_injective ℚ ht') hh
  obtain ⟨t,h0,h1,h2,h3⟩ := LinePin.scales _ _ _ p (a 0) (a 1) (a 2) (a 3)
    (fun hl hx => (hEdge 0 hx hl).symm)
    (fun hx hy => hEdge 1 hx hy)
    (fun hy hr => (hEdge 2 hr hy).symm)
  have hh (j : Slot) : f (basisS p j) = t • basisS p j := by
    rw [ha]
    by_cases hz : SV p j = 0
    · simp [(basisS_zero_iff p j).mpr hz]
    · congr 1
      fin_cases j
      · exact h0 hz
      · exact h1 hz
      · exact h2 hz
      · exact h3 hz
  refine ⟨t, LinearMap.ext fun x => ?_⟩
  change f x = t • x
  rw [basisS_expand p H x, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hmap (a : ℚ) (z : M) : f (a • z) = a • f z := (f.restrictScalars ℚ).map_smul a z
  rw [hmap, hh, smul_comm]

theorem hom_one (p : SPin M c) (hM : Indecomposable M) :
    Module.finrank ℚ (M ⟶ M) = 1 := by
  have H := shape_id p hM
  let i : ℚ →ₗ[ℚ] (M →ₗ[A] M) := (LinearMap.id (R := ℚ)).smulRight LinearMap.id
  have hs : Function.Surjective i := by
    intro f
    obtain ⟨t, ht⟩ := end_scalar p H f
    exact ⟨t, ht.symm⟩
  have hnonzero : ∃ x : M, x ≠ 0 := by
    by_contra! hh
    exact hM.1 (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hh a).trans (hh b).symm⟩)
  obtain ⟨x,hx⟩ := hnonzero
  have hi : Function.Injective i := fun a b h =>
    smul_left_injective ℚ hx (LinearMap.congr_fun h x)
  rw [(ModuleCat.homLinearEquiv (S := ℚ) (M := M) (N := M)).finrank_eq,
    ← (LinearEquiv.ofBijective i ⟨hi,hs⟩).finrank_eq, Module.finrank_self]

def bits (p : SPin M c) (j : Slot) : ℤ := if SV p j = 0 then 0 else 1

theorem bits_none (p : SPin M c) (j : Slot) (hj : slots c j = none) : bits p j = 0 := by
  have hh : SV p j = 0 := (transS M hj).injective (Subsingleton.elim (α := PUnit) _ _)
  simp [bits, hh]

theorem bits_sq (p : SPin M c) (j : Slot) : bits p j * bits p j = bits p j := by
  unfold bits
  split_ifs <;> norm_num

theorem slot_rank [FiniteDimensional ℚ M] (p : SPin M c) (H : shapeEnd p = LinearMap.id)
    (j : Slot) : (Module.finrank ℚ (optspace M (slots c j)) : ℤ) = bits p j := by
  have hr (x : optspace M (slots c j)) : SM p j x = x := by
    have h := read_shape p j (owrite M (slots c j) x)
    rw [H, LinearMap.id_apply, oread_owrite] at h
    exact h.symm
  have hh := pin_finrank (u := SV p j) (l := SF p j) hr
  rw [hh]
  unfold bits
  split_ifs <;> norm_num

theorem point_rank [FiniteDimensional ℚ M] (p : SPin M c) (H : shapeEnd p = LinearMap.id)
    (i : Point) : (Module.finrank ℚ (space M i) : ℤ) =
      ∑ j : Slot, if slots c j = some i then bits p j else 0 := by
  by_cases hi : ∃ j, slots c j = some i
  · obtain ⟨j,hj⟩ := hi
    rw [Finset.sum_eq_single j, if_pos hj, ← slot_rank p H j, (transS M hj).finrank_eq]
    · intro k _ hk
      exact if_neg fun hk' => hk (slots_vertex_unique c k j i i hk' hj rfl)
    · simp
  · have he (j : Slot) : slots c j ≠ some i := fun hj => hi ⟨j,hj⟩
    have hzero (x : space M i) : x = 0 := by
      have h := read_adjust M (shapeM p) i (write M i x)
      rw [← adjustA_apply M (shapeM p) (shape_comm p), ← shapeEnd, H,
        LinearMap.id_apply, read_write, shapeM_out p i he, LinearMap.zero_apply] at h
      exact h
    haveI : Subsingleton (space M i) := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
    simp [he, Module.finrank_zero_of_subsingleton]

theorem shape_dim [FiniteDimensional ℚ M] (p : SPin M c) (H : shapeEnd p = LinearMap.id) (v : V) :
    (dV M v : ℤ) = placed c (bits p) v := by
  have hr := (Submodule.prodEquivOfIsCompl _ _ (tr_compl M v)).finrank_eq
  rw [Module.finrank_prod] at hr
  have hr' : (dV M v : ℤ) = (Module.finrank ℚ (space M (.inr v)) : ℤ) +
      Module.finrank ℚ (space M (.inl v)) := by exact_mod_cast hr.symm
  rw [hr', point_rank p H, point_rank p H, placed, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases h : slots c j with
  | none => simp
  | some i =>
    cases i with
    | inl u => simp [vertex]
    | inr u => simp [vertex]

theorem euler_all (M : ModuleCat.{0} A) (hm : FiniteDimensional ℚ M) (hM : Indecomposable M) :
    chi M M 7 = (Module.finrank ℚ (M ⟶ M) : ℤ) := by
  letI := hm
  obtain ⟨c,⟨p⟩⟩ := exists_shape hM
  have H := shape_id p hM
  rw [chi_pair 7 M M (fun v hv => by omega), hom_one p hM, Nat.cast_one]
  simp_rw [shape_dim p H]
  rw [shape_pair c (bits p) (bits_none p)]
  simp only [bits_sq]
  exact p.count

end CaseProof
end OMA.P_mo_348209_c2

end
end

open CategoryTheory CategoryTheory.Abelian OMA.P_mo_348209_c2
open scoped ModuleCat.Algebra

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348209_c2.main) := by
  intro H
  have vanish := (H ℚ A 7 pd_A).mpr euler_all
  exact w_ext5 (vanish Wt inferInstance wt_indecomp 5 (by decide))
