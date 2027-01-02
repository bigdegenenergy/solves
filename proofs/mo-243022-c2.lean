import OMAStatements.S_mo_243022_c2

open OMA.S_mo_243022_c2

namespace CycloidWords

variable {X : Type} (p : X → X → X)

def row (x : X) : List X → List X
  | [] => []
  | y :: ys => p x y :: row (p y x) ys

def col : List X → X → X
  | [], x => x
  | y :: ys, x => col ys (p y x)

def act : List X → List X → List X
  | [], v => v
  | x :: u, v => act u (row p x v)

theorem act_append (u v w : List X) :
    act p (u ++ v) w = act p v (act p u w) := by
  induction u generalizing w with
  | nil => rfl
  | cons x u ih => exact ih _

theorem act_cons (v : List X) (x : X) (u : List X) :
    act p v (x :: u) = col p v x :: act p (row p x v) u := by
  induction v generalizing x u with
  | nil => rfl
  | cons y v ih => exact ih (p y x) (row p (p x y) u)

theorem row_append (x : X) (v w : List X) :
    row p x (v ++ w) = row p x v ++ row p (col p v x) w := by
  induction v generalizing x with
  | nil => rfl
  | cons y v ih => simp only [List.cons_append, row, col, ih]

theorem act_split (u v w : List X) :
    act p u (v ++ w) = act p u v ++ act p (act p v u) w := by
  induction u generalizing v w with
  | nil =>
    have hn (l : List X) : act p l [] = [] := by
      induction l with
      | nil => rfl
      | cons x l ih => exact ih
    simp only [act, hn]
  | cons x u ih =>
    simp only [act, row_append, ih, act_cons]

theorem row_pair (hc : Cycloid p) (v : List X) (x y : X) :
    row p (p x y) (row p x v) = row p (p y x) (row p y v) := by
  induction v generalizing x y with
  | nil => rfl
  | cons z v ih =>
    simp only [row]
    rw [hc x y z, hc x z y, hc y z x, ih (p z x) (p z y)]

inductive Step : List X → List X → Prop
  | swap (x y : X) (w : List X) :
      Step (x :: p x y :: w) (y :: p y x :: w)
  | cons (a : X) {u v : List X} : Step u v → Step (a :: u) (a :: v)

def Rel := Relation.EqvGen (Step p)

theorem liftRel {u v : List X} (h : Rel p u v) (a : X) :
    Rel p (a :: u) (a :: v) := by
  induction h with
  | rel _ _ r => exact .rel _ _ (.cons a r)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

theorem append_left {u v : List X} (h : Rel p u v) (w : List X) :
    Rel p (w ++ u) (w ++ v) := by
  induction w with
  | nil => exact h
  | cons a w ih => exact liftRel p ih a

theorem append_right {u v : List X} (h : Rel p u v) (w : List X) :
    Rel p (u ++ w) (v ++ w) := by
  induction h with
  | rel u v r =>
    apply Relation.EqvGen.rel
    induction r with
    | swap x y t => exact .swap x y (t ++ w)
    | cons a _ ih => exact .cons a ih
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

theorem row_step (hc : Cycloid p) {u v : List X} (h : Step p u v) (a : X) :
    Step p (row p a u) (row p a v) := by
  induction h generalizing a with
  | swap x y w =>
    simp only [row]
    rw [hc x a y, hc y a x, hc x y a]
    exact .swap _ _ _
  | cons b _ ih => exact .cons _ (ih _)

theorem act_left (hc : Cycloid p) {u v : List X} (h : Rel p u v) (w : List X) :
    act p u w = act p v w := by
  induction h generalizing w with
  | rel u v r =>
    induction r generalizing w with
    | swap x y t => simp only [act, row_pair p hc w x y]
    | cons a _ ih => exact ih _
  | refl => rfl
  | symm _ _ _ ih => exact (ih _).symm
  | trans _ _ _ _ _ h₁ h₂ => exact (h₁ _).trans (h₂ _)

theorem act_right (hc : Cycloid p) {u v : List X} (h : Rel p u v) (w : List X) :
    Rel p (act p w u) (act p w v) := by
  induction h generalizing w with
  | rel u v r =>
    induction w generalizing u v with
    | nil => exact .rel _ _ r
    | cons a w ih => exact ih _ _ (row_step p hc r a)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ (ih _)
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ (h₁ _) (h₂ _)

theorem single_cross (x : X) (v : List X) :
    Rel p (x :: row p x v) (v ++ [col p v x]) := by
  induction v generalizing x with
  | nil => exact .refl _
  | cons y v ih =>
    exact .trans _ _ _ (.rel _ _ (.swap x y _)) (liftRel p (ih (p y x)) y)

theorem cross (u v : List X) :
    Rel p (u ++ act p u v) (v ++ act p v u) := by
  induction u generalizing v with
  | nil =>
    have hn (l : List X) : act p l [] = [] := by
      induction l with
      | nil => rfl
      | cons x l ih => exact ih
    simpa only [Rel, act, hn, List.nil_append, List.append_nil] using
      (Relation.EqvGen.refl v : Rel p v v)
  | cons x u ih =>
    simpa only [Rel, List.cons_append, act, act_cons, List.append_assoc, List.nil_append] using
      (Relation.EqvGen.trans _ _ _
        (liftRel p (ih (row p x v)) x)
        (append_right p (single_cross p x v) (act p (row p x v) u)))

theorem singleton_eq {x y : X} (h : Rel p [x] [y]) : x = y := by
  have hs {u v : List X} (r : Step p u v) : u.length = v.length ∧
      (u.length < 2 → u = v) := by
    induction r with
    | swap => simp
    | cons a r ih =>
      simp only [List.length_cons, List.cons.injEq, true_and]
      exact ⟨congrArg (· + 1) ih.1, fun ht => ih.2 (by omega)⟩
  have hr {u v : List X} (r : Rel p u v) : u.length = v.length ∧
      (u.length < 2 → u = v) := by
    induction r with
    | rel u v r => exact hs r
    | refl => exact ⟨rfl, fun _ => rfl⟩
    | symm u v _ ih => exact ⟨ih.1.symm, fun ht => (ih.2 (by omega)).symm⟩
    | trans u v w _ _ h₁ h₂ =>
      exact ⟨h₁.1.trans h₂.1, fun ht => (h₁.2 ht).trans (h₂.2 (by omega))⟩
  exact (List.cons.inj (hr h |>.2 (by simp))).1

def wordSetoid : Setoid (List X) :=
  ⟨Rel p, ⟨Relation.EqvGen.refl, Relation.EqvGen.symm _ _, Relation.EqvGen.trans _ _ _⟩⟩

def W := Quotient (wordSetoid p)

def mk (u : List X) : W p := Quotient.mk _ u

theorem eq_mk {u v : List X} (h : Rel p u v) : mk p u = mk p v :=
  Quotient.sound h

def mul : W p → W p → W p :=
  fun a b => Quotient.liftOn₂ a b (fun u v => mk p (v ++ u)) fun _ _ _ _ h₁ h₂ =>
    eq_mk p (.trans _ _ _ (append_left p h₁ _) (append_right p h₂ _))

instance : Monoid (W p) where
  mul := mul p
  one := mk p []
  mul_assoc := by
    intro a b c
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    exact congrArg (mk p) (List.append_assoc ..).symm
  one_mul := by
    intro a
    induction a using Quotient.inductionOn with
    | _ u => exact congrArg (mk p) (List.append_nil u)
  mul_one := by
    intro a
    induction a using Quotient.inductionOn
    rfl

def action (hc : Cycloid p) : W p → W p → W p :=
  fun a b => Quotient.liftOn₂ a b (fun u v => mk p (act p u v)) fun u v u' v' h₁ h₂ =>
    (congrArg (mk p) (act_left p hc h₁ v)).trans (eq_mk p (act_right p hc h₂ u'))

theorem action_laws (hc : Cycloid p) : Laws (action p hc) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    exact congrArg (mk p) (act_append p ..)
  · intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact eq_mk p (cross p ..)
  · intro a b c
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    exact congrArg (mk p) (act_split p ..)

end CycloidWords

theorem OMA.solution : type_of% @OMA.S_mo_243022_c2.main := by
  have cyc {G : Type} [Semigroup G] {a : G → G → G} (h : Laws a) :
      Cycloid a := fun x y z => by rw [← h.1, ← h.1, h.2.1]
  refine ⟨?_, ?_, ?_⟩
  · intro G _ a h
    dsimp
    refine ⟨cyc h, h.2.1, ?_, ?_⟩
    · intro x y z
      rw [h.1, ← mul_assoc, h.2.2 x (a y z) y, cyc h x y z]
    · intro x y z
      rw [h.2.2, cyc h]
  · intro X p
    constructor
    · intro hc
      open CycloidWords in
      refine ⟨W p, inferInstance, action p hc, fun x => mk p [x], action_laws p hc,
        ?_, ?_, ?_, fun x y => rfl⟩
      · intro a
        induction a using Quotient.inductionOn
        rfl
      · intro a
        induction a using Quotient.inductionOn with
        | _ u =>
          change mk p (act p u []) = mk p []
          induction u with
          | nil => rfl
          | cons x u ih => exact ih
      · intro x y h
        exact singleton_eq p (Quotient.exact h)
    · rintro ⟨M, inst, a, i, h, _, _, hi, he⟩ x y z
      apply hi
      simp only [he]
      exact cyc h _ _ _
  · intro M _ a
    constructor
    · rintro ⟨⟨A, H, S⟩, E⟩
      have norm₁ (x : M) : a 1 x = x := by
        have hp (y z : M) : a y (a 1 z) = a y z := by rw [← A, mul_one]
        have hh := H (a 1 x) x
        rw [← hp (a 1 x) x, E, hp, E, one_mul, one_mul] at hh
        exact hh
      have norm₂ (x : M) : a x 1 = 1 := by
        have hh := S x x 1
        rw [mul_one, norm₁, E, one_mul] at hh
        exact hh.symm
      refine ⟨E, A, H, fun x => ⟨?_, ?_⟩⟩
      · intro u v huv
        apply Subtype.ext
        have hu := H x u.val
        have hv := H x v.val
        change a x u.val = a x v.val at huv
        rw [u.property, one_mul, huv, hv, v.property, one_mul] at hu
        exact hu.symm
      · intro y
        refine ⟨⟨y * x, by rw [A, E, norm₂]⟩, ?_⟩
        change a x (y * x) = y
        rw [S, E, norm₁, mul_one]
    · rintro ⟨E, A, H, B⟩
      have cancel (x y : M) : a x (y * x) = y := by
        obtain ⟨u, hu⟩ := (B x).2 y
        have he := H x u.val
        change a x u.val = y at hu
        rw [hu, u.property, one_mul] at he
        rw [he, hu]
      refine ⟨⟨A, H, fun f h g => ?_⟩, E⟩
      have he : a f (h * g) * f = (a (a g f) h * a f g) * f := by
        rw [H f (h * g), A, mul_assoc, H f g, ← mul_assoc (a (a g f) h) (a g f) g, H (a g f) h, mul_assoc]
      simpa only [cancel] using congrArg (a f) he
