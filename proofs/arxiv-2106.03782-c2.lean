import OMAStatements.S_arxiv_2106_03782_c2

open OMA.S_arxiv_2106_03782_c2

namespace OMA.P_arxiv_2106_03782_c2

abbrev V (E : Type) := (Bool × Bool) ⊕ E

def graph (E : Type) : SimpleGraph (V E) where
  Adj u v := match u, v with
    | .inl x, .inl y => x.1 ≠ y.1
    | _, _ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> simp [ne_comm]⟩
  loopless := ⟨by intro u; cases u <;> simp⟩

abbrev base {E : Type} : Set (V E) := Set.range Sum.inl

def squarePt {E : Type} {A : Set (V E)} (h : base ⊆ A) (x : Bool × Bool) : A :=
  ⟨.inl x, h ⟨x, rfl⟩⟩

theorem reduced (E : Type) : Reduced (graph E) := by
  intro u v huv
  have test (w : V E) : w ∈ OMA.S_arxiv_2106_03782_c2.star (graph E) u ↔ w ∈ OMA.S_arxiv_2106_03782_c2.star (graph E) v := by rw [huv]
  cases u with
  | inr u =>
    simpa [OMA.S_arxiv_2106_03782_c2.star, graph] using ((test (.inr u)).mp (by simp [OMA.S_arxiv_2106_03782_c2.star]))
  | inl u =>
    cases v with
    | inr v => exact False.elim (by simpa [OMA.S_arxiv_2106_03782_c2.star, graph] using ((test (.inr v)).mpr (by simp [OMA.S_arxiv_2106_03782_c2.star])))
    | inl v =>
      rcases u with ⟨a,b⟩
      rcases v with ⟨c,d⟩
      have hx := test (.inl (a,!b))
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [OMA.S_arxiv_2106_03782_c2.star, graph, SimpleGraph.neighborSet] at hx ⊢

set_option maxHeartbeats 2000000 in
theorem nonred {E : Type} {A : Set (V E)} (h : base ⊆ A) (x : Bool × Bool) :
    ¬ Redundant ((graph E).induce A) (squarePt h x) := by
  classical
  rintro ⟨hweak, W, hW, hnot, he⟩
  rcases x with ⟨a,b⟩
  let p := squarePt h (a,!b)
  have hp : p ∉ ((graph E).induce A).neighborSet (squarePt h (a,b)) := by
    simp [p, squarePt, graph, SimpleGraph.neighborSet]
  rw [← he] at hp
  simp only [Set.mem_iInter, not_forall] at hp
  obtain ⟨w, hw, hpw⟩ := hp
  have hn (t : Bool) : squarePt h (!a,t) ∈ OMA.S_arxiv_2106_03782_c2.star ((graph E).induce A) w := by
    have : squarePt h (!a,t) ∈ ((graph E).induce A).neighborSet (squarePt h (a,b)) := by
      cases a <;> simp [squarePt, graph, SimpleGraph.neighborSet]
    rw [← he] at this
    exact Set.mem_iInter.mp (Set.mem_iInter.mp this w) hw
  have hne : w ≠ squarePt h (a,b) := fun eq => hnot (eq ▸ hw)
  rcases w with ⟨u,hu⟩
  cases u with
  | inr u => simpa [OMA.S_arxiv_2106_03782_c2.star, squarePt, graph, SimpleGraph.neighborSet] using hn false
  | inl u =>
    rcases u with ⟨c,d⟩
    have h0 := hn false
    have h1 := hn true
    clear hn he hnot hw hW W hweak
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [p, OMA.S_arxiv_2106_03782_c2.star, squarePt, graph, SimpleGraph.neighborSet] at h0 h1 hpw hne ⊢

theorem red {E : Type} {A : Set (V E)} (h : base ⊆ A) (v : A)
    (hv : v.val ∉ base) : Redundant ((graph E).induce A) v := by
  classical
  let W := Finset.univ.image (squarePt h)
  have hin (x : Bool × Bool) : squarePt h x ∈ W := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hvw : v ∉ W := by
    intro hm
    obtain ⟨x, _, eq⟩ := Finset.mem_image.mp hm
    exact hv ⟨x, congrArg Subtype.val eq⟩
  obtain ⟨u,hu⟩ := v
  cases u with
  | inl x => exact (hv ⟨x,rfl⟩).elim
  | inr u =>
    have he : ⋂ w ∈ W, OMA.S_arxiv_2106_03782_c2.star ((graph E).induce A) w =
        ((graph E).induce A).neighborSet ⟨.inr u,hu⟩ := by
      ext ⟨x,hx⟩
      simp only [Set.mem_iInter, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj]
      constructor
      · intro hxall
        cases x with
        | inr x => simpa [OMA.S_arxiv_2106_03782_c2.star, squarePt, graph, SimpleGraph.neighborSet] using hxall _ (hin (false,false))
        | inl x =>
          rcases x with ⟨a,b⟩
          cases b
          · simpa [OMA.S_arxiv_2106_03782_c2.star, squarePt, graph, SimpleGraph.neighborSet] using hxall _ (hin (a,true))
          · simpa [OMA.S_arxiv_2106_03782_c2.star, squarePt, graph, SimpleGraph.neighborSet] using hxall _ (hin (a,false))
      · simp [graph]
    exact ⟨⟨W, ⟨_,hin (false,false)⟩, by simp [graph], he⟩,
      W, ⟨_,hin (false,false)⟩, hvw, he⟩

theorem retained {E : Type} {A : Set (V E)} (hr : RemovesTo (graph E) A) : base ⊆ A := by
  induction hr with
  | start => exact Set.subset_univ _
  | remove A v _ hv ih =>
    rintro _ ⟨x,rfl⟩
    refine ⟨ih ⟨x,rfl⟩, ?_⟩
    intro eq
    apply nonred ih x
    rwa [show squarePt ih x = v from Subtype.ext eq]

theorem core_eq {E : Type} {A : Set (V E)} (hA : IsCore (graph E) A) : A = base := by
  have h := retained hA.1
  exact Set.Subset.antisymm (fun x hx => by
    by_contra hn
    exact hA.2 ⟨x,hx⟩ (red h ⟨x,hx⟩ hn)) h

theorem core_exists (E : Type) [Finite E] : ∃ A, IsCore (graph E) A := by
  classical
  have go (n : ℕ) : ∀ A : Set (V E), A.ncard = n → RemovesTo (graph E) A →
      ∃ B, IsCore (graph E) B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hA hr
      by_cases h : ∀ v : A, ¬ Redundant ((graph E).induce A) v
      · exact ⟨A,hr,h⟩
      push_neg at h
      obtain ⟨v,hv⟩ := h
      have hlt : (A \ {v.val}).ncard < n := by
        rw [← hA]
        apply Set.ncard_lt_ncard _ (Set.toFinite A)
        exact Set.sdiff_ssubset_left_iff.mpr (Set.nonempty_of_mem (show v.val ∈ A ∩ {v.val} from ⟨v.property,rfl⟩))
      exact ih _ hlt _ rfl (.remove A v hr hv)
  exact go _ _ rfl .start

def baseEquiv (E : Type) : (Bool × Bool) ≃ (base : Set (V E)) where
  toFun x := ⟨.inl x,x,rfl⟩
  invFun x := match x.val with
    | .inl a => a
    | .inr _ => (false,false)
  left_inv _ := rfl
  right_inv := by rintro ⟨_,x,rfl⟩; rfl

theorem sameCore : SameCore (graph Empty) (graph (Fin 5)) :=
  ⟨core_exists _, core_exists _, by
    intro A B hA hB
    rw [core_eq hA, core_eq hB]
    exact ⟨{ toEquiv := (baseEquiv Empty).symm.trans (baseEquiv (Fin 5))
             map_rel_iff' := by rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩; rfl }⟩⟩

def liftG {U K : Type} [Group K] {G : SimpleGraph U} (f : U → K)
    (h : ∀ u v, G.Adj u v → Commute (f u) (f v)) : RAAG G →* K :=
  PresentedGroup.toGroup (f := f) (by
    rintro _ ⟨u,v,huv,rfl⟩
    simpa only [commutatorElement_def, map_mul, map_inv, FreeGroup.lift_apply_of]
      using (h u v huv).commutator_eq)

@[simp] theorem liftG_of {U K : Type} [Group K] {G : SimpleGraph U} (f : U → K)
    (h : ∀ u v, G.Adj u v → Commute (f u) (f v)) (u : U) :
    liftG f h (PresentedGroup.of u) = f u := PresentedGroup.toGroup.of _

theorem gen_comm {U : Type} {G : SimpleGraph U} {u v : U} (h : G.Adj u v) :
    Commute (PresentedGroup.of u : RAAG G) (PresentedGroup.of v) := by
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [commutatorElement_def, PresentedGroup.of, map_mul, map_inv] using
    (PresentedGroup.one_of_mem (rels := relators G) ⟨u,v,h,rfl⟩ :
      PresentedGroup.mk _ (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) = 1)

abbrev L := RAAG (graph Empty)
abbrev R := RAAG (graph (Fin 5))
abbrev F := FreeGroup Bool

def side (b : Bool) : F →* L := FreeGroup.lift fun d => PresentedGroup.of (.inl (b,d))

theorem sides_commute (x y : F) : Commute (side false x) (side true y) := by
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    induction y using FreeGroup.induction_on with
    | C1 => simp
    | of y => exact gen_comm (by simp [graph] : (graph Empty).Adj (.inl (false,x)) (.inl (true,y)))
    | inv_of y h => rw [map_inv]; exact h.inv_right
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | inv_of x h => rw [map_inv]; exact h.inv_left
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb

def join : F × F →* L := (side false).noncommCoprod (side true) sides_commute

def splitGen : V Empty → F × F
  | .inr e => nomatch e
  | .inl (false,d) => (FreeGroup.of d, 1)
  | .inl (true,d) => (1, FreeGroup.of d)

def split : L →* F × F := liftG splitGen (by
  rintro (⟨a,d⟩ | e) (⟨b,f⟩ | g) h
  all_goals try contradiction
  cases a <;> cases b <;> simp_all [graph, splitGen, commute_iff_eq, Prod.ext_iff])

theorem join_split : join.comp split = MonoidHom.id L := by
  apply PresentedGroup.ext
  rintro (⟨b,d⟩ | e)
  · cases b <;> simp [split, splitGen, join, MonoidHom.noncommCoprod_apply, side]
  · exact e.elim

theorem split_injective : Function.Injective split := by
  intro x y h
  simpa [← MonoidHom.comp_apply, join_split] using congrArg join h

abbrev Fac : Option (Fin 5) → Type
  | none => L
  | some _ => FreeGroup Unit

instance : (i : Option (Fin 5)) → Group (Fac i)
  | none => inferInstanceAs (Group L)
  | some _ => inferInstanceAs (Group (FreeGroup Unit))

open Monoid.CoprodI in
def toFree : R →* Monoid.CoprodI Fac :=
  liftG (fun u => match u with
    | .inl x => of (i := none) (PresentedGroup.of (.inl x) : L)
    | .inr i => of (i := some i) (FreeGroup.of () : FreeGroup Unit)) (by
      rintro (x | i) (y | j) h
      · exact (gen_comm (G := graph Empty) (u := .inl x) (v := .inl y) h).map (of (M := Fac) (i := none))
      all_goals contradiction)

def emb : (i : Option (Fin 5)) → Fac i →* R
  | none => liftG (G := graph Empty) (fun u => match u with
      | .inl x => PresentedGroup.of (.inl x)
      | .inr e => nomatch e) (by
        rintro (x | e) (y | f) h
        · exact gen_comm (G := graph (Fin 5)) h
        all_goals contradiction)
  | some i => FreeGroup.lift fun _ => PresentedGroup.of (.inr i)

def fromFree : Monoid.CoprodI Fac →* R := Monoid.CoprodI.lift emb

theorem from_to : fromFree.comp toFree = MonoidHom.id R := by
  apply PresentedGroup.ext
  rintro (x | i) <;> simp [toFree, fromFree, emb]

theorem to_from : toFree.comp fromFree = MonoidHom.id (Monoid.CoprodI Fac) := by
  apply Monoid.CoprodI.ext_hom
  intro i
  cases i with
  | none =>
    apply PresentedGroup.ext
    rintro (x | e)
    · simp [fromFree, emb, toFree]
    · exact e.elim
  | some i =>
    apply FreeGroup.ext_hom _ _
    intro x
    simp [fromFree, emb, toFree]

open Monoid.CoprodI in
theorem free_separator (a b : Monoid.CoprodI Fac) (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ t, ¬ Commute a (t * b * t⁻¹) := by
  classical
  letI (i : Option (Fin 5)) : DecidableEq (Fac i) := Classical.decEq _
  have decomp (g : Monoid.CoprodI Fac) (hg : g ≠ 1) :
      ∃ i j, ∃ w : NeWord Fac i j, w.prod = g := by
    obtain ⟨w,rfl⟩ := (Word.equiv (M := Fac)).symm.surjective g
    have hn : w ≠ Word.empty := by
      rintro rfl
      exact hg Word.prod_empty
    obtain ⟨i,j,u,hu⟩ := NeWord.of_word w hn
    exact ⟨i,j,u,congrArg Word.prod hu⟩
  obtain ⟨i,j,A,rfl⟩ := decomp a ha
  obtain ⟨k,l,B,rfl⟩ := decomp b hb
  have choose : ∀ i j k l : Option (Fin 5), ∃ m : Fin 5,
      i ≠ some m ∧ j ≠ some m ∧ k ≠ some m ∧ l ≠ some m := by decide +kernel
  obtain ⟨m,hi,hj,hk,hl⟩ := choose i j k l
  let T : NeWord Fac (some m) (some m) := .singleton (FreeGroup.of ()) (FreeGroup.of_ne_one ())
  let C := (T.append hk.symm B).append hl T.inv
  refine ⟨T.prod, fun hc => hi ?_⟩
  have h : (A.append hj C).prod = (C.append hi.symm A).prod := by
    simpa [C, NeWord.append_prod, NeWord.inv_prod] using hc.eq
  have hw : (A.append hj C).toWord = (C.append hi.symm A).toWord :=
    (Word.equiv (M := Fac)).symm.injective h
  have hh := congrArg (fun w : Word Fac => w.fstIdx) hw
  exact Option.some.inj (by
    simpa [Word.fstIdx, NeWord.toWord, NeWord.toList_head?] using hh)

def termVar {n : ℕ} (i : Fin n) : groupLanguage.Term (Empty ⊕ Fin n) := .var (.inr i)
def termOne {n : ℕ} : groupLanguage.Term (Empty ⊕ Fin n) := .func GroupSymbol.one Fin.elim0
def termMul {α : Type} (a b : groupLanguage.Term α) : groupLanguage.Term α :=
  .func GroupSymbol.mul ![a,b]
def termInv {α : Type} (a : groupLanguage.Term α) : groupLanguage.Term α :=
  .func GroupSymbol.inv (fun _ => a)

def sentence : groupLanguage.Sentence :=
  let a := termVar (n := 3) 0
  let b := termVar (n := 3) 1
  let t := termVar (n := 3) 2
  let c := termMul (termMul t b) (termInv t)
  (((FirstOrder.Language.BoundedFormula.equal (termVar (n := 2) 0) termOne).not ⊓
    (FirstOrder.Language.BoundedFormula.equal (termVar (n := 2) 1) termOne).not) ⊓
    (FirstOrder.Language.BoundedFormula.equal (termMul a c) (termMul c a)).all).ex.ex

theorem sentence_iff (K : Type) [Group K] :
    sentence.Realize K ↔ ∃ a b : K, a ≠ 1 ∧ b ≠ 1 ∧ ∀ t, Commute a (t * b * t⁻¹) := by
  simp only [sentence, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_not, FirstOrder.Language.BoundedFormula.realize_inf]
  change (∃ a b : K, (a ≠ 1 ∧ b ≠ 1) ∧ ∀ t, Commute a (t * b * t⁻¹)) ↔ _
  tauto

theorem holds : sentence.Realize L := by
  apply (sentence_iff L).mpr
  let a := PresentedGroup.of (rels := relators (graph Empty)) (.inl (false,false))
  let b := PresentedGroup.of (rels := relators (graph Empty)) (.inl (true,false))
  have ha : split a = (FreeGroup.of false,1) := by simp [a,split,splitGen]
  have hb : split b = (1,FreeGroup.of false) := by simp [b,split,splitGen]
  refine ⟨a,b,?_,?_,?_⟩
  · intro h
    exact FreeGroup.of_ne_one false (by simpa [h] using (congrArg Prod.fst ha).symm)
  · intro h
    exact FreeGroup.of_ne_one false (by simpa [h] using (congrArg Prod.snd hb).symm)
  · intro t
    apply split_injective
    simp [map_mul, map_inv, ha, hb, Prod.ext_iff]

theorem fails : ¬ sentence.Realize R := by
  intro h
  obtain ⟨a,b,ha,hb,h⟩ := (sentence_iff R).mp h
  have inj : Function.Injective toFree := fun x y eq => by
    simpa [← MonoidHom.comp_apply, from_to] using congrArg fromFree eq
  obtain ⟨t,ht⟩ := free_separator (toFree a) (toFree b)
    (fun e => ha (inj (e.trans toFree.map_one.symm)))
    (fun e => hb (inj (e.trans toFree.map_one.symm)))
  apply ht
  have hh := (h (fromFree t)).map toFree
  simpa [map_mul, map_inv, ← MonoidHom.comp_apply, to_from] using hh

end OMA.P_arxiv_2106_03782_c2

open OMA.P_arxiv_2106_03782_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_03782_c2.main := by
  intro h
  exact fails ((FirstOrder.Language.elementarilyEquivalent_iff.mp
    (h _ _ _ _ (reduced _) (reduced _) sameCore) sentence).mp holds)
