import OMAStatements.S_mo_117570_c3

/-!
The integer tripotent computation comes from mo-117570-c2. Applied to each
coordinate of integer pairs congruent modulo two, it shows that the swap moves
only two tripotents. Translating three fixed points by a moved point would
give three distinct moved points if the swap preserved a group law.
-/

namespace OMA.P_mo_117570_c3

open OMA.S_mo_117570_c3
open MvPolynomial

universe u

private abbrev Poly := MvPolynomial (Fin 2) ℤ

private noncomputable def relation (i : Fin 2) : Poly := X i ^ 3 - X i

private noncomputable def relations : Ideal Poly := Ideal.span (Set.range relation)

private abbrev Universal := Poly ⧸ relations

private noncomputable def generator (i : Fin 2) : T (ULift.{u} Universal) := by
  let q := ULift.ringEquiv.symm.toRingHom.comp (Ideal.Quotient.mk relations)
  refine ⟨q (X i), ?_⟩
  have h : Ideal.Quotient.mk relations (relation i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  have hq : q (relation i) = 0 := by
    change ULift.ringEquiv.symm (Ideal.Quotient.mk relations (relation i)) = 0
    rw [h, map_zero]
  simpa only [relation, map_sub, map_pow, sub_eq_zero] using hq

private noncomputable def evaluate {R : Type u} [CommRing R]
    (v : Fin 2 → T R) : Universal →+* R := by
  let ev := (aeval (fun i => (v i).val) : Poly →ₐ[ℤ] R).toRingHom
  refine Ideal.Quotient.lift relations ev ?_
  have h : relations ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change aeval (fun j => (v j).val) (relation i) = 0
    simp [relation, (v i).property]
  exact fun a ha => h ha

private lemma evaluate_mk {R : Type u} [CommRing R] (v : Fin 2 → T R) (p : Poly) :
    evaluate v (Ideal.Quotient.mk relations p) = aeval (fun i => (v i).val) p := rfl

private theorem natural_iff_polynomial (op : LawFamily.{u}) :
    IsNatural op ↔ IsPolynomial op := by
  constructor
  · intro natural
    let : Nontrivial Universal := (evaluate (R := ℤ) (fun _ => ⟨0, by simp⟩)).domain_nontrivial
    let x₀ : T (ULift.{u} Universal) := generator 0
    let y₀ : T (ULift.{u} Universal) := generator 1
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (op _ x₀ y₀).val.down
    refine ⟨p, ?_⟩
    intro R _ _ x y
    let v : Fin 2 → T R := ![x, y]
    let f : ULift.{u} Universal →+* R := (evaluate v).comp ULift.ringEquiv.toRingHom
    have hgen (i : Fin 2) : map f (generator i) = v i := by
      apply Subtype.ext
      change evaluate v (Ideal.Quotient.mk relations (X i)) = (v i).val
      rw [evaluate_mk, aeval_X]
    have hx : map f x₀ = x := hgen 0
    have hy : map f y₀ = y := hgen 1
    have h := natural _ _ f x₀ y₀
    rw [hx, hy] at h
    calc
      (op R x y).val = evaluate v (op _ x₀ y₀).val.down :=
        (congrArg Subtype.val h).symm
      _ = aeval (fun i => (v i).val) p := by rw [← hp, evaluate_mk]
      _ = aeval ![x.val, y.val] p := by
        congr 2
        funext i
        fin_cases i <;> rfl
  · rintro ⟨p, hp⟩ R S _ _ _ _ f x y
    apply Subtype.ext
    change f (op R x y).val = (op S (map f x) (map f y)).val
    rw [hp R x y, hp S (map f x) (map f y)]
    change f.toIntAlgHom (aeval ![x.val, y.val] p) =
      aeval ![(map f x).val, (map f y).val] p
    rw [comp_aeval_apply]
    congr 2
    funext i
    fin_cases i <;> rfl

private lemma integer_cases {x : ℤ} (h : x ^ 3 = x) : x = -1 ∨ x = 0 ∨ x = 1 := by
  have hz : x * ((x - 1) * (x + 1)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with hx | hx
  · exact Or.inr (Or.inl hx)
  · rcases mul_eq_zero.mp hx with hx | hx
    · right; right; omega
    · left; omega

private def paritySubring : Subring (ℤ × ℤ) :=
  let cast := Int.castRingHom (ZMod 2)
  (cast.comp (RingHom.fst ℤ ℤ)).eqLocus (cast.comp (RingHom.snd ℤ ℤ))

private abbrev ParityRing := ULift.{u} paritySubring

private def baseSwap : paritySubring ≃+* paritySubring where
  toFun a := ⟨a.val.swap, a.property.symm⟩
  invFun a := ⟨a.val.swap, a.property.symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private def swap : ParityRing.{u} ≃+* ParityRing.{u} :=
  ULift.ringEquiv.trans (baseSwap.trans ULift.ringEquiv.symm)

private def coords (x : T ParityRing.{u}) : ℤ × ℤ := x.val.down.val

private theorem coords_injective : Function.Injective coords.{u} := by
  intro a b h
  apply Subtype.ext
  apply ULift.ext
  exact Subtype.ext h

private def pairTrip (a b : ℤ) (h : (a : ZMod 2) = (b : ZMod 2))
    (ha : a ^ 3 = a) (hb : b ^ 3 = b) : T ParityRing.{u} := by
  refine ⟨⟨⟨(a, b), h⟩⟩, ?_⟩
  apply ULift.ext
  exact Subtype.ext (Prod.ext ha hb)

private def offLeft : T ParityRing.{u} :=
  pairTrip (-1) 1 (by decide) (by decide) (by decide)

private def offRight : T ParityRing.{u} :=
  pairTrip 1 (-1) (by decide) (by decide) (by decide)

private lemma swap_cases (x : T ParityRing.{u}) :
    map swap.toRingHom x = x ∨ x = offLeft ∨ x = offRight := by
  have hx : (coords x).1 ^ 3 = (coords x).1 :=
    congrArg (fun a : ParityRing.{u} => a.down.val.1) x.property
  have hy : (coords x).2 ^ 3 = (coords x).2 :=
    congrArg (fun a : ParityRing.{u} => a.down.val.2) x.property
  have hpar : ((coords x).1 : ZMod 2) = ((coords x).2 : ZMod 2) := x.val.down.property
  rcases integer_cases hx with ha | ha | ha <;>
    rcases integer_cases hy with hb | hb | hb
  all_goals
    first
    | exact Or.inl (coords_injective (Prod.ext (hb.trans ha.symm) (ha.trans hb.symm)))
    | exact Or.inr (Or.inl (coords_injective (Prod.ext ha hb)))
    | exact Or.inr (Or.inr (coords_injective (Prod.ext ha hb)))
    | exfalso
      rw [ha, hb] at hpar
      revert hpar
      decide

private theorem no_iso_group (op : LawFamily.{u}) (invariant : IsIsoInvariant op)
    (groups : GivesGroups op) : False := by
  obtain ⟨g, hg⟩ := groups ParityRing.{u}
  let : Group (T ParityRing.{u}) := g
  have swapped : map swap.toRingHom offLeft.{u} ≠ offLeft := by
    intro h
    have hval := congrArg (fun x => (coords x).1) h
    change (1 : ℤ) = -1 at hval
    omega
  have moves (x : T ParityRing.{u}) (fixed : map swap.toRingHom x = x) :
      x * offLeft = offLeft ∨ x * offLeft = offRight := by
    rcases swap_cases (x * offLeft) with h | h
    · have hm := invariant _ _ swap x offLeft
      rw [fixed, ← hg, ← hg] at hm
      change map swap.toRingHom (x * offLeft) = x * map swap.toRingHom offLeft at hm
      exact (swapped (mul_left_cancel (hm.symm.trans h))).elim
    · exact h
  let a : T ParityRing.{u} := pairTrip (-1) (-1) rfl (by decide) (by decide)
  let b : T ParityRing.{u} := pairTrip 0 0 rfl (by decide) (by decide)
  let c : T ParityRing.{u} := pairTrip 1 1 rfl (by decide) (by decide)
  have hab : a * offLeft ≠ b * offLeft := by
    intro h
    have hval := congrArg (fun x => (coords x).1) (mul_right_cancel h)
    change (-1 : ℤ) = 0 at hval
    omega
  have hac : a * offLeft ≠ c * offLeft := by
    intro h
    have hval := congrArg (fun x => (coords x).1) (mul_right_cancel h)
    change (-1 : ℤ) = 1 at hval
    omega
  have hbc : b * offLeft ≠ c * offLeft := by
    intro h
    have hval := congrArg (fun x => (coords x).1) (mul_right_cancel h)
    change (0 : ℤ) = 1 at hval
    omega
  rcases moves a rfl with h₁ | h₁ <;>
    rcases moves b rfl with h₂ | h₂ <;>
    rcases moves c rfl with h₃ | h₃ <;>
    first
    | exact hab (h₁.trans h₂.symm)
    | exact hac (h₁.trans h₃.symm)
    | exact hbc (h₂.trans h₃.symm)

private theorem group_of_nonempty (α : Type u) [Nonempty α] : Nonempty (Group α) := by
  classical
  cases fintypeOrInfinite α with
  | inl finite =>
    let : Fintype α := finite
    let : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
    let e : α ≃ Multiplicative (Fin (Fintype.card α)) := Fintype.equivFin α
    exact ⟨e.group⟩
  | inr infinite =>
    let : Infinite α := infinite
    have hc : Cardinal.mk α = Cardinal.mk (FreeAbelianGroup α) := by
      rw [Cardinal.mk_freeAbelianGroup, max_eq_left (Cardinal.aleph0_le_mk α)]
    obtain ⟨e⟩ := Cardinal.eq.mp hc
    let e' : α ≃ Multiplicative (FreeAbelianGroup α) := e
    exact ⟨e'.group⟩

end OMA.P_mo_117570_c3

open OMA.S_mo_117570_c3 OMA.P_mo_117570_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_117570_c3.main := by
  refine ⟨⟨?_, ?_⟩, natural_iff_polynomial, ?_, ?_⟩
  · intro R S _ _ _ _ f x y
    exact Subtype.ext (map_mul f x.val y.val)
  · intro R _ _ x y z
    exact Subtype.ext (mul_assoc x.val y.val z.val)
  · rintro ⟨op, invariant, groups⟩
    exact no_iso_group op invariant groups
  · intro R _ _
    let : Nonempty (T R) := ⟨⟨0, by simp⟩⟩
    exact group_of_nonempty (T R)
