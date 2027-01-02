import OMAStatements.S_mo_383627_c3

/-!
The cell representatives and the normalization argument use mo-383627-c2.
The additional arguments identify the folded root groups and prove that the
four parametrizations are full flag orbits of the coordinate long root groups.
-/
open OMA.S_mo_383627_c3
namespace OMA.P_mo_383627_c3
variable {F : Type} [Field F] [Fintype F] [CharP F 2]

private theorem fourth (q : Fintype.card F = 4) (a : F) : (a^2)^2 = a := by
  rw [← pow_mul]
  simpa [q] using FiniteField.pow_card a

private theorem composeIso {f g : V F → V F} (u : Isometry f) (v : Isometry g) : Isometry (f ∘ g) :=
  ⟨fun x y => (u.iso _ _).trans (v.iso x y),
    by intro x y s; simp [v.lin, u.lin], u.bij.comp v.bij⟩

private theorem isoA (q : Fintype.card F = 4) (a : F) : Isometry (A a) := by
  constructor
  · intro x y
    simp [h, A, CharTwo.add_sq, mul_pow, fourth q]
    grind
  · intro x y s
    obtain ⟨_,_,_,_⟩ := x
    obtain ⟨_,_,_,_⟩ := y
    simp [A, Prod.smul_mk, smul_eq_mul]
    grind
  · apply Function.Involutive.bijective
    intro x
    simp [A, add_assoc, CharTwo.add_self_eq_zero]

private theorem isoB (q : Fintype.card F = 4) (a : F) : Isometry (B a) := by
  constructor
  · intro x y
    simp [h, B, CharTwo.add_sq, mul_pow, fourth q]
    grind
  · intro x y s
    obtain ⟨_,_,_,_⟩ := x
    obtain ⟨_,_,_,_⟩ := y
    simp [B, Prod.smul_mk, smul_eq_mul]
    grind
  · apply Function.Involutive.bijective
    intro x
    simp [B, add_assoc, CharTwo.add_self_eq_zero]

private theorem isoC (q : Fintype.card F = 4) (a : Bool) : Isometry (F := F) (C a) := by
  constructor
  · intro x y
    cases a <;> simp [bit, h, C, CharTwo.add_sq, mul_pow]
    all_goals grind
  · intro x y s
    obtain ⟨_,_,_,_⟩ := x
    obtain ⟨_,_,_,_⟩ := y
    simp [C, Prod.smul_mk, smul_eq_mul]
    grind
  · apply Function.Involutive.bijective
    intro x
    simp [C, add_assoc, CharTwo.add_self_eq_zero]

private theorem isoD (q : Fintype.card F = 4) (a : Bool) : Isometry (F := F) (D a) := by
  constructor
  · intro x y
    cases a <;> simp [bit, h, D, CharTwo.add_sq, mul_pow]
    all_goals grind
  · intro x y s
    obtain ⟨_,_,_,_⟩ := x
    obtain ⟨_,_,_,_⟩ := y
    simp [D, Prod.smul_mk, smul_eq_mul]
    grind
  · apply Function.Involutive.bijective
    intro x
    simp [D, add_assoc, CharTwo.add_self_eq_zero]

private theorem moving (q : Fintype.card F = 4) (p : Cells F) : Isometry (move p) := by
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩
  · exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, Function.bijective_id⟩
  · exact isoA q a
  · exact composeIso (f := B a) (g := D b) (isoB q a) (isoD q b)
  · have inner := composeIso (f := B (c^2)) (g := C b) (isoB q (c^2)) (isoC q b)
    exact composeIso (f := A (a^2)) (g := B (c^2) ∘ C b) (isoA q (a^2)) inner

private theorem base (p : Cells F) :
    Function.Involutive (T (seed p)) ∧
    (∀ x y, h (T (seed p) x) (T (seed p) y) = h x y) ∧
    h (seed p) (seed p) = 0 := by
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩ <;>
    simp [Function.Involutive, seed, T, h, Prod.smul_mk, smul_eq_mul,
      CharTwo.add_sq, add_assoc, CharTwo.add_self_eq_zero] <;> grind

private def rep (p : Cells F) := move p (seed p)

private theorem pivot (p : Cells F) : ∃ x, h x (rep p) = 1 := by
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩
  · exact ⟨(0,0,0,1), by simp [h, rep, move, seed]⟩
  · exact ⟨(0,0,1,0), by simp [h, rep, move, seed, A]⟩
  · exact ⟨(0,1,0,0), by simp [h, rep, move, seed, B, D]⟩
  · exact ⟨(1,0,0,0), by simp [h, rep, move, seed, A, B, C]⟩

private theorem bits (a b : Bool) (e : (bit a : F) = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

private theorem unique (q : Fintype.card F = 4) :
    Function.Injective (generator (F := F)) := by
  intro p r e
  obtain ⟨x,hx⟩ := pivot p
  have eq : rep p = h x (rep r) • rep r := by
    have t : x + h x (rep p) • rep p = x + h x (rep r) • rep r := congrFun e x
    simpa [hx] using add_left_cancel t
  generalize h x (rep r) = s at eq
  clear e hx
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩ <;>
    rcases r with _ | u | ⟨u,v⟩ | ⟨u,w,v⟩ <;>
    simp [rep, move, seed, A, B, C, D, fourth q, Prod.smul_mk, smul_eq_mul] at eq ⊢ <;>
    grind [bits]

private theorem fixed (a : F) (e : a^2 = a) : ∃ b, (bit b : F) = a := by
  have t : a * (a - 1) = 0 := by grind
  rcases mul_eq_zero.mp t with z | z
  · exact ⟨false,z.symm⟩
  · exact ⟨true,(sub_eq_zero.mp z).symm⟩

private theorem normal (q : Fintype.card F = 4) (v : V F)
    (hv : h v v = 0)
    (hn : v.2.2.2 = 1 ∨ v.2.2.2 = 0 ∧ (v.2.2.1 = 1 ∨
      v.2.2.1 = 0 ∧ (v.2.1 = 1 ∨ v.2.1 = 0 ∧ v.1 = 1))) :
    ∃ p, rep p = v := by
  obtain ⟨x,y,z,t⟩ := v
  simp only at hn
  rcases hn with rfl | ⟨rfl, rfl | ⟨rfl, rfl | ⟨rfl,rfl⟩⟩⟩
  · simp [h] at hv
    obtain ⟨b,hb⟩ := fixed (x+z^2*y) (by
      rw [CharTwo.add_sq, mul_pow, fourth q]
      grind)
    refine ⟨.inr (.inr (.inr (z,y,b))), ?_⟩
    simp [rep, move, seed, A, B, C, fourth q, hb, add_assoc, CharTwo.add_self_eq_zero]
  · simp [h] at hv
    obtain ⟨b,hb⟩ := fixed y (by grind)
    exact ⟨.inr (.inr (.inl (x,b))), by simp [rep, move, seed, B, D, hb]⟩
  · exact ⟨.inr (.inl x), by simp [rep, move, seed, A]⟩
  · exact ⟨.inl (), rfl⟩

private theorem cover (q : Fintype.card F = 4) (v : V F) (nv : v ≠ 0) (hv : h v v = 0) :
    ∃ p, generator p = T v := by
  have choice : ∃ s : F, s ≠ 0 ∧ ∃ p, rep p = s • v := by
    have scale (s : F) : h (s • v) (s • v) = 0 := by
      simp [h, mul_pow, smul_eq_mul] at hv ⊢
      grind
    obtain ⟨x,y,z,t⟩ := v
    by_cases ht : t = 0
    · subst t
      by_cases hz : z = 0
      · subst z
        by_cases hy : y = 0
        · subst y
          have hx : x ≠ 0 := by intro e; subst x; exact nv rfl
          exact ⟨x⁻¹, inv_ne_zero hx, normal q _ (scale _) (by simp [smul_eq_mul,hx])⟩
        exact ⟨y⁻¹, inv_ne_zero hy, normal q _ (scale _) (by simp [smul_eq_mul,hy])⟩
      exact ⟨z⁻¹, inv_ne_zero hz, normal q _ (scale _) (by simp [smul_eq_mul,hz])⟩
    exact ⟨t⁻¹, inv_ne_zero ht, normal q _ (scale _) (by simp [smul_eq_mul,ht])⟩
  obtain ⟨s,hs,p,hp⟩ := choice
  refine ⟨p, ?_⟩
  change T (rep p) = T v
  rw [hp]
  have cube : s^3 = 1 := by simpa [q] using FiniteField.pow_card_sub_one_eq_one s hs
  funext x
  unfold T
  rw [smul_smul]
  congr 2
  simp [h, mul_pow, smul_eq_mul]
  grind

private theorem nonzero (p : Cells F) : rep p ≠ 0 := by
  obtain ⟨x,hx⟩ := pivot p
  intro e
  simp [e,h] at hx

private theorem restrictions (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l) :
    relative i j = relative k l ↔
      (i,j) = (k,l) ∨ (Fin.rev j, Fin.rev i) = (k,l) := by
  revert hij hkl
  revert i j k l
  decide

private theorem rootLengths (i j : Fin 4) (hij : i ≠ j) :
    relative i j ∈ longs ↔ j = Fin.rev i := by
  revert hij
  revert i j
  decide

private theorem rootValues : longs ∪ shorts =
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)).image
      (fun p => relative p.1 p.2) := by
  decide

private theorem weylData (i : Fin 4) :
    weylRep i 0 = i ∧ (∀ j, weylRep i (Fin.rev j) = Fin.rev (weylRep i j)) ∧
      weylRep i 1 < weylRep i 2 ∧ inversions i = (wordRoots i).toFinset := by
  revert i
  decide

private theorem coordAdd (x y : V F) (i : Fin 4) :
    coord (x + y) i = coord x i + coord y i := by
  fin_cases i <;> rfl

private theorem coordScale (a : F) (x : V F) (i : Fin 4) :
    coord (a • x) i = a * coord x i := by
  fin_cases i <;> rfl

private theorem coordBasis (i j : Fin 4) : coord (basis (F := F) j) i =
    if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem revNe (i : Fin 4) : Fin.rev i ≠ i := by
  revert i
  decide

private theorem rootFormula (i j : Fin 4) (a : F) (x : V F) :
    rootElement i j a x =
      if j = Fin.rev i then x + (a * coord x j) • basis i
      else x + (a * coord x j) • basis i +
        (a^2 * coord x (Fin.rev i)) • basis (Fin.rev j) := by
  by_cases hj : j = Fin.rev i <;>
    simp [rootElement, absoluteElement, hj, coordAdd, coordScale, coordBasis, revNe]

private theorem orbitPartner (q : Fintype.card F = 4)
    (i j : Fin 4) (a : F) (hij : j ≠ Fin.rev i) :
    rootElement (Fin.rev j) (Fin.rev i) (a^2) = rootElement i j a := by
  have hji : Fin.rev i ≠ j := Ne.symm hij
  funext x
  simp [rootFormula, hij, hji, fourth q, add_left_comm, add_comm, add_assoc]

private theorem groupImage (q : Fintype.card F = 4) (i j : Fin 4) (hij : i ≠ j) :
    rootGroup F (relative i j) =
      rootElement i j '' {a : F | j = Fin.rev i → a^2 = a} := by
  ext f
  constructor
  · rintro ⟨k,l,hkl,e,a,ha,rfl⟩
    rcases (restrictions i j k l hij hkl).mp e.symm with e | e
    · cases e
      exact ⟨a,ha,rfl⟩
    · cases e
      by_cases hj : j = Fin.rev i
      · subst j
        simpa using (show ∃ b : F, (Fin.rev i = Fin.rev i → b^2 = b) ∧
          rootElement i (Fin.rev i) b = rootElement (Fin.rev (Fin.rev i)) (Fin.rev i) a
          from ⟨a, by simpa using ha, by simp⟩)
      · refine ⟨a^2, fun e => (hj e).elim, ?_⟩
        exact (orbitPartner q i j (a^2) hj).symm.trans
          (congrArg (rootElement (Fin.rev j) (Fin.rev i)) (fourth q a))
  · rintro ⟨a,ha,rfl⟩
    exact ⟨i,j,hij,rfl,a,ha,rfl⟩

private theorem rootProbe (i j : Fin 4) (hij : i ≠ j) (a : F) :
    coord (rootElement i j a (basis j)) i = a := by
  fin_cases i <;> fin_cases j <;>
    simp [rootFormula, basis, coord, Fin.rev, Prod.smul_mk, smul_eq_mul] at hij ⊢

private theorem rootInjective (i j : Fin 4) (hij : i ≠ j) :
    Function.Injective (rootElement (F := F) i j) := by
  intro a b e
  simpa [rootProbe i j hij] using congrArg (fun f : V F → V F => coord (f (basis j)) i) e

private theorem rootAdd (i j : Fin 4) (hij : i ≠ j) (a b : F) :
    rootElement i j a ∘ rootElement i j b = rootElement i j (a+b) := by
  funext x
  rcases x with ⟨x,y,z,t⟩
  fin_cases i <;> fin_cases j <;>
    simp [rootFormula, basis, coord, Fin.rev, Prod.smul_mk, smul_eq_mul,
      CharTwo.add_sq] at hij ⊢ <;>
    ring_nf <;> simp

private theorem rootIso (q : Fintype.card F = 4) (i j : Fin 4) (hij : i ≠ j)
    (a : F) (ha : j = Fin.rev i → a^2 = a) :
    Isometry (rootElement i j a) := by
  have zero : rootElement (F := F) i j 0 = id := by
    funext x
    simp [rootFormula]
  refine ⟨?_, ?_, Function.Involutive.bijective (fun x => ?_)⟩
  · intro x y
    fin_cases i <;> fin_cases j <;>
      simp [rootFormula, basis, coord, Fin.rev, h, Prod.smul_mk, smul_eq_mul,
        CharTwo.add_sq, mul_pow, fourth q] at hij ha ⊢ <;> grind
  · intro x y s
    rcases x with ⟨x₁,x₂,x₃,x₄⟩
    rcases y with ⟨y₁,y₂,y₃,y₄⟩
    fin_cases i <;> fin_cases j <;>
      simp [rootFormula, basis, coord, Fin.rev, Prod.smul_mk, smul_eq_mul] at hij ⊢ <;>
      ring_nf <;> simp
  · change (rootElement i j a ∘ rootElement i j a) x = x
    rw [rootAdd i j hij, CharTwo.add_self_eq_zero, zero]
    rfl

private theorem notTransvection (q : Fintype.card F = 4) (i j : Fin 4)
    (hij : i ≠ j) (hshort : j ≠ Fin.rev i) :
    Disjoint (rootGroup F (relative i j)) (T '' {v : V F | v ≠ 0 ∧ h v v = 0}) := by
  rw [groupImage q i j hij, Set.disjoint_left]
  rintro g ⟨a,_,rfl⟩ ⟨v,⟨hn,hiso⟩,eq⟩
  by_cases ha : a = 0
  · subst a
    obtain ⟨p,ep⟩ := cover q v hn hiso
    obtain ⟨x,hx⟩ := pivot p
    have ex : x + h x (rep p) • rep p = rootElement i j 0 x :=
      congrFun (ep.trans eq) x
    have ex' : x + rep p = x + (0 : V F) := by
      simpa [hx, rootFormula] using ex
    exact nonzero p (add_left_cancel ex')
  · have e₁ : h (basis j) v • v = a • basis i := by
      apply add_left_cancel (a := basis j)
      simpa [T, rootFormula, hshort, Ne.symm hshort, coordBasis] using congrFun eq (basis j)
    have e₂ : h (basis (Fin.rev i)) v • v = a^2 • basis (Fin.rev j) := by
      apply add_left_cancel (a := basis (Fin.rev i))
      simpa [T, rootFormula, hshort, Ne.symm hshort, coordBasis] using
        congrFun eq (basis (Fin.rev i))
    have ev : h (basis j) v * coord v i = a := by
      simpa [coordScale, coordBasis] using congrArg (fun x => coord x i) e₁
    have hv : coord v i ≠ 0 := by
      intro e
      rw [e, mul_zero] at ev
      exact ha ev.symm
    have ez : h (basis (Fin.rev i)) v * coord v i = 0 := by
      have he : i ≠ Fin.rev j := by
        intro e
        apply hshort
        simp [e]
      simpa [coordScale, coordBasis, he] using congrArg (fun x => coord x i) e₂
    have hz := (mul_eq_zero.mp ez).resolve_right hv
    have ea : a^2 = h (basis (Fin.rev i)) v * coord v (Fin.rev j) := by
      simpa only [coordScale, coordBasis, ite_true, mul_one] using
        (congrArg (fun x => coord x (Fin.rev j)) e₂).symm
    rw [hz, zero_mul] at ea
    exact ha (by simpa using ea)

private theorem bitsRange : {a : F | a^2 = a} = {0, 1} := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb⟩ := fixed a ha
    cases b <;> simp [← hb, bit]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl) <;> simp

private theorem rootOrder (q : Fintype.card F = 4) (i j : Fin 4) (hij : i ≠ j) :
    (rootGroup F (relative i j)).ncard = if j = Fin.rev i then 2 else 4 := by
  rw [groupImage q i j hij, Set.ncard_image_of_injective _ (rootInjective i j hij)]
  split_ifs with he
  · simp only [he, true_implies]
    rw [bitsRange, Set.ncard_pair zero_ne_one]
  · have eq : {a : F | j = Fin.rev i → a^2 = a} = Set.univ := by simp [he]
    rw [eq, Set.ncard_univ, Nat.card_eq_fintype_card, q]

private theorem longRoots (q : Fintype.card F = 4) (i : Fin 4) :
    rootGroup F (relative i (Fin.rev i)) = {id, T (basis i)} := by
  have hi : ∀ k : Fin 4, k ≠ Fin.rev k := by decide
  rw [groupImage q i (Fin.rev i) (hi i)]
  simp only [true_implies]
  rw [bitsRange, Set.image_insert_eq, Set.image_singleton]
  have e₀ : rootElement (F := F) i (Fin.rev i) 0 = id := by
    funext x
    simp [rootFormula]
  have e₁ : rootElement (F := F) i (Fin.rev i) 1 = T (basis i) := by
    funext x
    fin_cases i <;> simp [rootFormula, T, h, basis, coord, Fin.rev]
  rw [e₀, e₁]

private theorem shortPositive (a : F) :
    A a = rootElement 0 1 a ∧ B a = rootElement 0 2 a := by
  constructor <;> funext x <;>
    rcases x with ⟨x,y,z,t⟩ <;>
    simp [A, B, rootFormula, coord, basis, Fin.rev, Prod.smul_mk, smul_eq_mul]

private theorem longPositive (b : Bool) :
    C (F := F) b = rootElement 0 3 (bit b) ∧
      D (F := F) b = rootElement 1 2 (bit b) := by
  constructor <;> funext x <;>
    rcases x with ⟨x,y,z,t⟩ <;>
    simp [C, D, rootFormula, coord, basis, Fin.rev, Prod.smul_mk, smul_eq_mul]

private theorem moveWord (p : Cells F) : ∃ a : Fin 4 × Fin 4 → F,
    (∀ r ∈ wordRoots (cell p), r.2 = Fin.rev r.1 → (a r)^2 = a r) ∧
    move p = rootWord (cell p) a := by
  have bitSq (b : Bool) : (bit b : F)^2 = bit b := by cases b <;> simp [bit]
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩
  · exact ⟨fun _ => 0, by simp [wordRoots, cell, rootWord, move]⟩
  · refine ⟨fun _ => a, ?_⟩
    simp [wordRoots, cell, rootWord, move, (shortPositive a).1, Fin.rev]
  · refine ⟨fun r => if r = (0,2) then a else bit b, ?_⟩
    simp (disch := decide) [wordRoots, cell, rootWord, move, (shortPositive a).2,
      (longPositive b).2, Fin.rev, bitSq]
  · refine ⟨fun r => if r = (0,1) then a^2 else if r = (0,2) then c^2 else bit b, ?_⟩
    simp (disch := decide) [wordRoots, cell, rootWord, move, (shortPositive (a^2)).1,
      (shortPositive (c^2)).2, (longPositive b).1, Fin.rev, bitSq]

private theorem pivotCases (x : V F) (i : Fin 4) :
    pivotAt x i ↔
      (![x.1 ≠ 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2 = 0,
         x.2.1 ≠ 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2 = 0,
         x.2.2.1 ≠ 0 ∧ x.2.2.2 = 0, x.2.2.2 ≠ 0] : Fin 4 → Prop) i := by
  fin_cases i <;> simp [pivotAt, coord, Fin.forall_fin_succ] <;> grind

private theorem moveFlag (q : Fintype.card F = 4) (p : Cells F) :
    FlagIsometry (move p) := by
  refine ⟨moving q p, ?_⟩
  intro x i
  simp only [pivotCases]
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩ <;> fin_cases i <;>
    simp [move, A, B, C, D] <;> grind

private theorem repPivot (p : Cells F) : pivotAt (rep p) (cell p) := by
  simp only [pivotCases]
  rcases p with _ | a | ⟨a,b⟩ | ⟨a,c,b⟩ <;>
    simp [rep, seed, cell, move, A, B, C, D]

private theorem basisPivot (i : Fin 4) : pivotAt (basis (F := F) i) i := by
  fin_cases i <;> simp [pivotCases, basis]

private theorem uniquePivot {x : V F} {i j : Fin 4} (hi : pivotAt x i)
    (hj : pivotAt x j) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (hj.1 (hi.2 j lt)).elim
  · exact eq
  · exact (hi.1 (hj.2 i gt)).elim

private theorem scalePivot (x : V F) (s : F) (hs : s ≠ 0) (i : Fin 4) :
    pivotAt (s • x) i ↔ pivotAt x i := by
  fin_cases i <;> simp [pivotCases, smul_eq_mul, hs]

private theorem orbitImage (q : Fintype.card F = 4) (i : Fin 4) :
    orbit F i = generator '' {p : Cells F | cell p = i} := by
  ext g
  constructor
  · rintro ⟨f,hf,eq⟩
    have hpiv := (hf.2 (basis i) i).mp (basisPivot i)
    have hn : f (basis i) ≠ 0 := by
      intro hz
      apply hpiv.1
      rw [hz]
      fin_cases i <;> rfl
    have hiz : h (f (basis i)) (f (basis i)) = 0 := by
      rw [hf.1.iso]
      fin_cases i <;> simp [basis,h]
    obtain ⟨p,ep⟩ := cover q _ hn hiz
    have eg : generator p = g := by
      funext y
      obtain ⟨x,rfl⟩ := hf.1.bij.2 y
      rw [ep]
      have hx := congrFun eq x
      simpa [T, hf.1.lin, hf.1.iso] using hx
    refine ⟨p, ?_, eg⟩
    obtain ⟨z,hz⟩ := pivot p
    have e : rep p = h z (f (basis i)) • f (basis i) := by
      have ee : z + h z (rep p) • rep p = z + h z (f (basis i)) • f (basis i) :=
        congrFun ep z
      simpa [hz] using add_left_cancel ee
    have hs : h z (f (basis i)) ≠ 0 := by
      intro hs
      exact nonzero p (by simpa [hs] using e)
    apply uniquePivot (repPivot p)
    rw [e]
    exact (scalePivot _ _ hs _).mpr hpiv
  · rintro ⟨p,hp,rfl⟩
    refine ⟨move p, moveFlag q p, ?_⟩
    have es : seed p = basis (cell p) := by
      rcases p with _ | _ | _ | _ <;> rfl
    change cell p = i at hp
    rw [← hp, ← es]
    funext x
    simp [Function.comp_def, generator, T, (moving q p).lin, (moving q p).iso]

private theorem cardinalOfCell (q : Fintype.card F = 4) (i : Fin 4) :
    ({p : Cells F | cell p = i} : Set (Cells F)).ncard = ![1,4,4*2,4*4*2] i := by
  fin_cases i
  · change ({p : Cells F | cell p = 0} : Set (Cells F)).ncard = 1
    have e : {p : Cells F | cell p = 0} = Set.range (fun x : Unit => Sum.inl x) := by
      ext p
      rcases p with _ | _ | _ | _ <;> simp [cell]
    rw [e, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]
    rfl
  · change ({p : Cells F | cell p = 1} : Set (Cells F)).ncard = 4
    have e : {p : Cells F | cell p = 1} =
        Set.range (fun x : F => Sum.inr (Sum.inl x)) := by
      ext p
      rcases p with _ | _ | _ | _ <;> simp [cell]
    have inj : Function.Injective (fun x : F => (Sum.inr (Sum.inl x) : Cells F)) :=
      Sum.inr_injective.comp Sum.inl_injective
    rw [e, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, q]
  · change ({p : Cells F | cell p = 2} : Set (Cells F)).ncard = 4*2
    have e : {p : Cells F | cell p = 2} =
        Set.range (fun x : F × Bool => Sum.inr (Sum.inr (Sum.inl x))) := by
      ext p
      rcases p with _ | _ | _ | _ <;> simp [cell]
    have inj : Function.Injective
        (fun x : F × Bool => (Sum.inr (Sum.inr (Sum.inl x)) : Cells F)) :=
      Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective)
    rw [e, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
    simp [q]
  · change ({p : Cells F | cell p = 3} : Set (Cells F)).ncard = 4*4*2
    have e : {p : Cells F | cell p = 3} =
        Set.range (fun x : F × F × Bool => Sum.inr (Sum.inr (Sum.inr x))) := by
      ext p
      rcases p with _ | _ | _ | _ <;> simp [cell]
    have inj : Function.Injective
        (fun x : F × F × Bool => (Sum.inr (Sum.inr (Sum.inr x)) : Cells F)) :=
      Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective)
    rw [e, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
    simp [q]

private theorem inversionProduct (q : Fintype.card F = 4) (i : Fin 4) :
    (∏ r ∈ inversions i, (rootGroup F (relative r.1 r.2)).ncard) =
      ![1, 4, 4*2, 4*4*2] i := by
  rw [(weylData i).2.2.2]
  fin_cases i <;>
    simp (disch := decide) [wordRoots, Finset.prod_insert, rootOrder q, Fin.rev]

end OMA.P_mo_383627_c3

open OMA.P_mo_383627_c3

theorem OMA.solution : type_of% @OMA.S_mo_383627_c3.main := by
  refine ⟨?_, restrictions, rootLengths, weylData, ?_⟩
  · intro r
    rw [rootValues, Finset.mem_image]
    simp [Prod.exists]
  intro F inst ft q
  haveI : CharP F 2 := by
    apply (CharP.charP_iff_prime_eq_zero (R := F) Nat.prime_two).mpr
    have e := FiniteField.pow_card (-1 : F)
    rw [q] at e
    norm_num at e ⊢
    linear_combination e
  have inj := unique q
  refine ⟨?_, notTransvection q, longRoots q, shortPositive, longPositive, ?_,
    moveWord, orbitImage q, ?_, inj, ?_, ?_⟩
  · intro i j hij
    exact ⟨groupImage q i j hij, rootInjective i j hij,
      rootIso q i j hij 0 (by simp), rootIso q i j hij, rootAdd i j hij,
      rootOrder q i j hij⟩
  · intro p
    have u := moving q p
    have eq (x : V F) : move p (T (seed p) x) = generator p (move p x) := by
      simp [generator, T, u.lin, u.iso]
    have es : seed p = basis (cell p) := by
      rcases p with _ | _ | _ | _ <;> rfl
    refine ⟨es, moveFlag q p, funext eq, ?_, ?_, ?_⟩
    · obtain ⟨x,hx⟩ := pivot p
      intro e
      have t : x + h x (rep p) • rep p = x := congrFun e x
      exact nonzero p (by simpa [hx] using t)
    · intro y
      obtain ⟨x,rfl⟩ := u.bij.2 y
      rw [← eq, ← eq, (base p).1 x]
    · intro y z
      obtain ⟨x,rfl⟩ := u.bij.2 y
      obtain ⟨w,rfl⟩ := u.bij.2 z
      rw [← eq, ← eq, u.iso, u.iso, (base p).2.1]
  · intro i
    rw [orbitImage q i, Set.ncard_image_of_injective _ inj]
    exact ⟨(cardinalOfCell q i).trans (inversionProduct q i).symm, cardinalOfCell q i⟩
  · ext f
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨rep p, ⟨nonzero p, ((moving q p).iso _ _).trans (base p).2.2⟩, rfl⟩
    · rintro ⟨v,⟨nv,hv⟩,rfl⟩
      exact cover q v nv hv
  · rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
    simp [Cells, q]
